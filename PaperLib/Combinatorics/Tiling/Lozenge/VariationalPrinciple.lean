module

public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension

import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTensionConcavity
import PaperLib.Combinatorics.Tiling.Lozenge.VariationalExistence
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Variational Principle for Planar Lozenge Tilings

This module completes the proof of the continuum Cohn–Kenyon–Propp / De Silva–Savin variational
principle for planar lozenge-tiling height functions under standard Lean axioms by proving
uniqueness of the entropy maximizer on `closure R` and combining it with
`PaperLib.Combinatorics.Tiling.Lozenge.exists_entropy_maximizer`:

1. **Stampacchia's lemma** (`ae_gradientPair_eq_of_eqOn`): via the Lebesgue density theorem
   (`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`), two `2`-Lipschitz height functions on
   `closure R` that agree on a measurable subset `E ⊆ R` have equal gradients a.e. on `E`.
2. **Modular lattice identity** (`lozengeEntropy_min_add_max`): for any two admissible extensions
   `H₁, H₂ ∈ admissibleExtensions R h`,
   `lozengeEntropy R (min H₁ H₂) + lozengeEntropy R (max H₁ H₂) = lozengeEntropy R H₁ +
   lozengeEntropy R H₂`.
3. **Uniqueness on `closure R`** (`eqOn_closure_of_isEntropyMaximizer`): reducing to ordered
   maximizers `H₁ ≤ H₂`, concavity forces a.e. equality of surface tension with the midpoint
   `H_mid = (H₁ + H₂) / 2`. If `∇ H₁ = ∇ H₂` a.e. on `W = {u ∈ R | H₁ u < H₂ u}`, local constancy
   on a connected component of `W` contradicts the boundary condition on `frontier R`; otherwise a
   small barycenter-tilt competitor `G_ε = max H₁ (min H₂ ((1 - ε) H_mid + ε A))` strictly increases
   entropy, contradicting maximality.

## Main results

- `PaperLib.Combinatorics.Tiling.Lozenge.ae_gradientPair_eq_of_eqOn`: Stampacchia's lemma for
  `2`-Lipschitz height functions on open domains in `ℝ × ℝ`.
- `PaperLib.Combinatorics.Tiling.Lozenge.lozengeEntropy_min_add_max`: modular entropy identity for
  pointwise `min` and `max`.
- `PaperLib.Combinatorics.Tiling.Lozenge.eqOn_closure_of_isEntropyMaximizer`: any two entropy
  maximizers in `admissibleExtensions R h` agree identically on `closure R`.
- `PaperLib.Combinatorics.Tiling.Lozenge.exists_unique_entropy_maximizer`: existence and
  uniqueness on `closure R` of the continuum variational entropy maximizer on any nonempty bounded
  open domain `R ⊆ ℝ × ℝ`.

## References

- H. Cohn, R. Kenyon, and J. Propp, *A variational principle for domino tilings*, J. Amer. Math.
  Soc. 14 (2001), no. 2, 297–346, Section 2, DOI `10.1090/S0894-0347-00-00355-6`.
- D. De Silva and O. Savin, *Minimizers of convex functionals arising in random surfaces*, Duke
  Math. J. 151 (2010), no. 3, 487–532, Proposition 4.5, DOI `10.1215/00127094-2010-004`.
-/

public section

namespace PaperLib.Combinatorics.Tiling.Lozenge

open Combinatorics.LozengeTiling Filter MeasureTheory Real Set Topology

private lemma volume_prod_isAddHaarMeasure :
    (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma isClosed_le_on_closure {R : Set (ℝ × ℝ)} {H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hLip₁ : LipschitzOnWith 2 H₁ (closure R)) (hLip₂ : LipschitzOnWith 2 H₂ (closure R)) :
    IsClosed {u ∈ closure R | H₁ u ≤ H₂ u} := by
  have hsub : IsClosed {x : closure R | H₁ x.1 ≤ H₂ x.1} :=
    isClosed_le hLip₁.continuousOn.domRestrict hLip₂.continuousOn.domRestrict
  have himg : IsClosed ((Subtype.val : closure R → ℝ × ℝ) '' {x : closure R | H₁ x.1 ≤ H₂ x.1}) :=
    isClosed_closure.isClosedMap_subtype_val _ hsub
  convert himg using 1
  ext u
  constructor
  · rintro ⟨hu, hle⟩
    exact ⟨⟨u, hu⟩, hle, rfl⟩
  · rintro ⟨⟨v, hv⟩, hle, rfl⟩
    exact ⟨hv, hle⟩

private lemma eqOn_closure_of_eqOn {R : Set (ℝ × ℝ)} {H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hLip₁ : LipschitzOnWith 2 H₁ (closure R)) (hLip₂ : LipschitzOnWith 2 H₂ (closure R))
    (heq : EqOn H₁ H₂ R) : EqOn H₁ H₂ (closure R) := by
  intro u hu
  have hcl : IsClosed {x ∈ closure R | H₁ x = H₂ x} := by
    have h1 := isClosed_le_on_closure hLip₁ hLip₂
    have h2 := isClosed_le_on_closure hLip₂ hLip₁
    convert h1.inter h2 using 1
    ext x
    constructor
    · rintro ⟨hx, hx_eq⟩
      exact ⟨⟨hx, hx_eq.le⟩, ⟨hx, hx_eq.ge⟩⟩
    · rintro ⟨⟨hx, h12⟩, ⟨_, h21⟩⟩
      exact ⟨hx, le_antisymm h12 h21⟩
  have hsub : R ⊆ {x ∈ closure R | H₁ x = H₂ x} := fun x hx ↦ ⟨subset_closure hx, heq hx⟩
  exact (closure_minimal hsub hcl hu).2

/-- **Stampacchia's Lemma**: if two `2`-Lipschitz height functions on `closure R` agree on a
measurable subset `E ⊆ R` of an open set `R ⊆ ℝ × ℝ`, then their gradients agree almost
everywhere on `E`. -/
lemma ae_gradientPair_eq_of_eqOn {R E : Set (ℝ × ℝ)} (hopen : IsOpen R)
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ R)
    {H₁ H₂ : (ℝ × ℝ) → ℝ} (hLip₁ : LipschitzOnWith 2 H₁ (closure R))
    (hLip₂ : LipschitzOnWith 2 H₂ (closure R)) (heq : EqOn H₁ H₂ E) :
    ∀ᵐ u ∂(volume.restrict E), gradientPair H₁ u = gradientPair H₂ u := by
  have := volume_prod_isAddHaarMeasure
  have hdiff₁ :=
    ae_restrict_of_ae_restrict_of_subset hE_sub (ae_diff_meas_bound_gradientPair hopen hLip₁).1
  have hdiff₂ :=
    ae_restrict_of_ae_restrict_of_subset hE_sub (ae_diff_meas_bound_gradientPair hopen hLip₂).1
  have hdens :=
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure (ℝ × ℝ))) E 1
  filter_upwards [ae_restrict_mem hE_meas, hdiff₁, hdiff₂, hdens] with u huE hd₁ hd₂ hdu
  have hdir : ∀ v : ℝ × ℝ, ‖v‖ = 1 → fderiv ℝ H₁ u v = fderiv ℝ H₂ u v := by
    intro v hv
    have habs_le : ∀ ε : ℝ, 0 < ε → |fderiv ℝ H₁ u v - fderiv ℝ H₂ u v| ≤ 4 * ε := by
      intro ε hε
      obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hopen u (hE_sub huE)
      have hρ_pos : 0 < r₀ / 2 := half_pos hr₀
      have hcl_sub : Metric.closedBall u (r₀ / 2) ⊆ R :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball₀
      let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
      have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
      have ht_lim0 : Tendsto t atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let δ : ℕ → ℝ := fun k ↦ (1 + ε) * t k
      have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
      have hδ_lim : Tendsto δ atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun k ↦ hδ_pos k)
        simpa [δ] using ht_lim0.const_mul (1 + ε)
      have hu_mem : ∀ᶠ k in atTop, u ∈ Metric.closedBall u (1 * δ k) :=
        Eventually.of_forall fun k ↦ by
          rw [one_mul]
          exact Metric.mem_closedBall_self (hδ_pos k).le
      have hratio_lim := hdu (fun _ ↦ u) δ hδ_lim hu_mem
      have hq_pos : 0 < (ε / (1 + ε)) ^ 2 := by positivity
      have hq_lt1 : (ε / (1 + ε)) ^ 2 < 1 := by
        have h1 : ε / (1 + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have h0 : 0 ≤ ε / (1 + ε) := by positivity
        nlinarith
      have hthr_lt1 : ENNReal.ofReal (1 - (ε / (1 + ε)) ^ 2) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
      have hev_ratio : ∀ᶠ k in atTop,
          ENNReal.ofReal (1 - (ε / (1 + ε)) ^ 2) <
            volume (E ∩ Metric.closedBall u (δ k)) / volume (Metric.closedBall u (δ k)) :=
        hratio_lim.eventually (Ioi_mem_nhds hthr_lt1)
      have hev_small : ∀ᶠ k in atTop, δ k ≤ r₀ / 2 :=
        (tendsto_nhds_of_tendsto_nhdsWithin hδ_lim).eventually (Iic_mem_nhds hρ_pos)
      have hstep : ∀ᶠ k in atTop,
          |(t k)⁻¹ * (H₁ (u + t k • v) - H₁ u) - (t k)⁻¹ * (H₂ (u + t k • v) - H₂ u)| ≤ 4 * ε := by
        filter_upwards [hev_ratio, hev_small] with k hk_ratio hk_small
        let B_small : Set (ℝ × ℝ) := Metric.closedBall (u + t k • v) (ε * t k)
        have hB_sub : B_small ⊆ Metric.closedBall u (δ k) := by
          intro z hz
          rw [Metric.mem_closedBall] at hz ⊢
          have hd : dist (u + t k • v) u = t k := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le, hv,
              mul_one]
          have htri := dist_triangle z (u + t k • v) u
          dsimp only [δ]
          linarith
        have hne_inter : (E ∩ B_small).Nonempty := by
          by_contra hempty
          rw [not_nonempty_iff_eq_empty] at hempty
          have hdisj : Disjoint (E ∩ Metric.closedBall u (δ k)) B_small := by
            rw [Set.disjoint_iff]
            intro z ⟨⟨hzE, _⟩, hzB⟩
            have : z ∈ E ∩ B_small := ⟨hzE, hzB⟩
            rw [hempty] at this
            exact this
          have hunion_sub :
              (E ∩ Metric.closedBall u (δ k)) ∪ B_small ⊆ Metric.closedBall u (δ k) :=
            union_subset inter_subset_right hB_sub
          have hvol_le : volume (E ∩ Metric.closedBall u (δ k)) + volume B_small ≤
              volume (Metric.closedBall u (δ k)) := by
            rw [← measure_union hdisj Metric.isClosed_closedBall.measurableSet]
            exact measure_mono hunion_sub
          have hvol_big : volume (Metric.closedBall u (δ k)) = ENNReal.ofReal (4 * (δ k) ^ 2) :=
            volume_closedBall_prod u (hδ_pos k)
          have hvol_sm : volume B_small = ENNReal.ofReal (4 * (ε * t k) ^ 2) :=
            volume_closedBall_prod (u + t k • v) (by positivity)
          have hvol_diff :
              ENNReal.ofReal (4 * (δ k) ^ 2) - ENNReal.ofReal (4 * (ε * t k) ^ 2) =
                ENNReal.ofReal (1 - (ε / (1 + ε)) ^ 2) * ENNReal.ofReal (4 * (δ k) ^ 2) := by
            rw [← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by linarith)]
            congr 1
            dsimp only [δ]
            have h1ε : (1 + ε) ≠ 0 := by linarith
            field_simp [h1ε]
          have hle_mul : volume (E ∩ Metric.closedBall u (δ k)) ≤
              ENNReal.ofReal (1 - (ε / (1 + ε)) ^ 2) * volume (Metric.closedBall u (δ k)) := by
            rw [hvol_big, ← hvol_diff, ← hvol_big, ← hvol_sm]
            exact ENNReal.le_sub_of_add_le_right (by rw [hvol_sm]; exact ENNReal.ofReal_ne_top)
              hvol_le
          have hdiv_le :
              volume (E ∩ Metric.closedBall u (δ k)) / volume (Metric.closedBall u (δ k)) ≤
                ENNReal.ofReal (1 - (ε / (1 + ε)) ^ 2) := by
            refine ENNReal.div_le_of_le_mul' ?_
            simpa [mul_comm] using hle_mul
          exact not_lt_of_ge hdiv_le hk_ratio
        obtain ⟨z, hzE, hzB⟩ := hne_inter
        have hz_cl : z ∈ closure R :=
          subset_closure (hcl_sub (Metric.closedBall_subset_closedBall hk_small (hB_sub hzB)))
        have hpt_cl : u + t k • v ∈ closure R :=
          subset_closure (hcl_sub (Metric.closedBall_subset_closedBall hk_small
            (hB_sub (Metric.mem_closedBall_self (by positivity)))))
        have hl1 := hLip₁.dist_le_mul (u + t k • v) hpt_cl z hz_cl
        have hl2 := hLip₂.dist_le_mul z hz_cl (u + t k • v) hpt_cl
        rw [Real.dist_eq] at hl1 hl2
        have hdz : dist (u + t k • v) z ≤ ε * t k := by
          rw [dist_comm]
          exact Metric.mem_closedBall.mp hzB
        have hdiff_pt : |H₁ (u + t k • v) - H₂ (u + t k • v)| ≤ 4 * (ε * t k) := by
          have htri : H₁ (u + t k • v) - H₂ (u + t k • v) =
              (H₁ (u + t k • v) - H₁ z) + (H₂ z - H₂ (u + t k • v)) := by
            rw [heq hzE]; ring
          rw [htri]
          have h1 : |H₁ (u + t k • v) - H₁ z| ≤ 2 * (ε * t k) := by
            norm_num at hl1; linarith
          have h2 : |H₂ z - H₂ (u + t k • v)| ≤ 2 * (ε * t k) := by
            rw [dist_comm] at hl2; norm_num at hl2; linarith
          exact (abs_add_le _ _).trans (by linarith)
        have hrew : (t k)⁻¹ * (H₁ (u + t k • v) - H₁ u) - (t k)⁻¹ * (H₂ (u + t k • v) - H₂ u) =
            (t k)⁻¹ * (H₁ (u + t k • v) - H₂ (u + t k • v)) := by
          rw [heq huE]; ring
        rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr (ht_pos k))]
        have hmul := mul_le_mul_of_nonneg_left hdiff_pt (inv_pos.mpr (ht_pos k)).le
        have hsimp : (t k)⁻¹ * (4 * (ε * t k)) = 4 * ε := by
          field_simp [(ht_pos k).ne']
        linarith
      have hlim_d : ∀ H : (ℝ × ℝ) → ℝ, DifferentiableAt ℝ H u →
          Tendsto (fun k ↦ (t k)⁻¹ * (H (u + t k • v) - H u)) atTop (𝓝 (fderiv ℝ H u v)) := by
        intro H hH
        have hline : HasDerivAt (fun s : ℝ ↦ u + s • v) v 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u
        have hH' : HasFDerivAt H (fderiv ℝ H u) (u + (0 : ℝ) • v) := by
          simpa using hH.hasFDerivAt
        have hcomp : HasDerivAt (fun s : ℝ ↦ H (u + s • v)) (fderiv ℝ H u v) 0 :=
          hH'.comp_hasDerivAt (0 : ℝ) hline
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        have ht_ne : Tendsto t atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim0
            (Eventually.of_forall fun k ↦ (ht_pos k).ne')
        simpa [Function.comp_def, smul_eq_mul] using hslope.comp ht_ne
      have hlim_abs :
          Tendsto (fun k ↦ |(t k)⁻¹ * (H₁ (u + t k • v) - H₁ u) -
              (t k)⁻¹ * (H₂ (u + t k • v) - H₂ u)|) atTop
            (𝓝 |fderiv ℝ H₁ u v - fderiv ℝ H₂ u v|) :=
        ((hlim_d H₁ hd₁).sub (hlim_d H₂ hd₂)).abs
      exact le_of_tendsto hlim_abs hstep
    by_contra hne
    have hpos : 0 < |fderiv ℝ H₁ u v - fderiv ℝ H₂ u v| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hle := habs_le (|fderiv ℝ H₁ u v - fderiv ℝ H₂ u v| / 8) (by positivity)
    linarith
  ext
  · rw [gradientPair_fst, gradientPair_fst]
    exact hdir (1, 0) (by simp [Prod.norm_def])
  · rw [gradientPair_snd, gradientPair_snd]
    exact hdir (0, 1) (by simp [Prod.norm_def])

/-- **Modular Lattice Identity for Lozenge Entropy**: on any bounded open set `R ⊆ ℝ × ℝ`,
`lozengeEntropy R (min H₁ H₂) + lozengeEntropy R (max H₁ H₂) = lozengeEntropy R H₁ +
lozengeEntropy R H₂` for any two admissible extensions `H₁, H₂ ∈ admissibleExtensions R h`. -/
lemma lozengeEntropy_min_add_max {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    (hbdd : Bornology.IsBounded R) {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (h₁ : H₁ ∈ admissibleExtensions R h) (h₂ : H₂ ∈ admissibleExtensions R h) :
    lozengeEntropy R (fun u ↦ min (H₁ u) (H₂ u)) +
      lozengeEntropy R (fun u ↦ max (H₁ u) (H₂ u)) =
      lozengeEntropy R H₁ + lozengeEntropy R H₂ := by
  let H_min : (ℝ × ℝ) → ℝ := fun u ↦ min (H₁ u) (H₂ u)
  let H_max : (ℝ × ℝ) → ℝ := fun u ↦ max (H₁ u) (H₂ u)
  have hmin_adm := min_mem_admissibleExtensions hopen h₁ h₂
  have hmax_adm := max_mem_admissibleExtensions hopen h₁ h₂
  have hLip₁ := lipschitzOnWith_of_tri_bound h₁.1.1
  have hLip₂ := lipschitzOnWith_of_tri_bound h₂.1.1
  have hLip_min := lipschitzOnWith_of_tri_bound hmin_adm.1.1
  have hLip_max := lipschitzOnWith_of_tri_bound hmax_adm.1.1
  let E₁ : Set (ℝ × ℝ) := R ∩ {u ∈ closure R | H₁ u ≤ H₂ u}
  let E₂ : Set (ℝ × ℝ) := R \ E₁
  have hE₁_meas : MeasurableSet E₁ :=
    hopen.measurableSet.inter (isClosed_le_on_closure hLip₁ hLip₂).measurableSet
  have hE₂_meas : MeasurableSet E₂ := hopen.measurableSet.diff hE₁_meas
  have hdisj : Disjoint E₁ E₂ := disjoint_sdiff_self_right
  have hunion : E₁ ∪ E₂ = R := union_sdiff_cancel inter_subset_left
  have hmin_E₁ : EqOn H_min H₁ E₁ := fun u hu ↦ min_eq_left hu.2.2
  have hmax_E₁ : EqOn H_max H₂ E₁ := fun u hu ↦ max_eq_right hu.2.2
  have hE₂_lt : ∀ u ∈ E₂, H₂ u < H₁ u := by
    intro u ⟨huR, huE₁⟩
    by_contra hle
    exact huE₁ ⟨huR, subset_closure huR, not_lt.mp hle⟩
  have hmin_E₂ : EqOn H_min H₂ E₂ := fun u hu ↦ min_eq_right (hE₂_lt u hu).le
  have hmax_E₂ : EqOn H_max H₁ E₂ := fun u hu ↦ max_eq_left (hE₂_lt u hu).le
  have hgrad_min₁ := ae_gradientPair_eq_of_eqOn hopen hE₁_meas inter_subset_left hLip_min hLip₁
    hmin_E₁
  have hgrad_max₁ := ae_gradientPair_eq_of_eqOn hopen hE₁_meas inter_subset_left hLip_max hLip₂
    hmax_E₁
  have hgrad_min₂ := ae_gradientPair_eq_of_eqOn hopen hE₂_meas sdiff_subset hLip_min hLip₂ hmin_E₂
  have hgrad_max₂ := ae_gradientPair_eq_of_eqOn hopen hE₂_meas sdiff_subset hLip_max hLip₁ hmax_E₂
  have hint₁ := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip₁
  have hint₂ := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip₂
  have hint_min := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip_min
  have hint_max := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip_max
  have hsplit : ∀ H : (ℝ × ℝ) → ℝ,
      IntegrableOn (fun z ↦ lozengeSurfaceTension (gradientPair H z)) R volume →
      lozengeEntropy R H =
        (∫ z in E₁, lozengeSurfaceTension (gradientPair H z) ∂volume) +
          ∫ z in E₂, lozengeSurfaceTension (gradientPair H z) ∂volume := by
    intro H hint
    rw [lozengeEntropy_def, ← hunion, setIntegral_union hdisj hE₂_meas
      (hint.mono_set inter_subset_left) (hint.mono_set sdiff_subset)]
  have heq_min₁ : ∫ z in E₁, lozengeSurfaceTension (gradientPair H_min z) ∂volume =
      ∫ z in E₁, lozengeSurfaceTension (gradientPair H₁ z) ∂volume :=
    integral_congr_ae (by filter_upwards [hgrad_min₁] with z hz; rw [hz])
  have heq_max₁ : ∫ z in E₁, lozengeSurfaceTension (gradientPair H_max z) ∂volume =
      ∫ z in E₁, lozengeSurfaceTension (gradientPair H₂ z) ∂volume :=
    integral_congr_ae (by filter_upwards [hgrad_max₁] with z hz; rw [hz])
  have heq_min₂ : ∫ z in E₂, lozengeSurfaceTension (gradientPair H_min z) ∂volume =
      ∫ z in E₂, lozengeSurfaceTension (gradientPair H₂ z) ∂volume :=
    integral_congr_ae (by filter_upwards [hgrad_min₂] with z hz; rw [hz])
  have heq_max₂ : ∫ z in E₂, lozengeSurfaceTension (gradientPair H_max z) ∂volume =
      ∫ z in E₂, lozengeSurfaceTension (gradientPair H₁ z) ∂volume :=
    integral_congr_ae (by filter_upwards [hgrad_max₂] with z hz; rw [hz])
  rw [hsplit H_min hint_min, hsplit H_max hint_max, hsplit H₁ hint₁, hsplit H₂ hint₂,
    heq_min₁, heq_max₁, heq_min₂, heq_max₂]
  ring

private lemma gradientPair_linear_comb {H₁ H₂ : (ℝ × ℝ) → ℝ} {u : ℝ × ℝ}
    (hd₁ : DifferentiableAt ℝ H₁ u) (hd₂ : DifferentiableAt ℝ H₂ u) (a b : ℝ) :
    gradientPair (fun z ↦ a * H₁ z + b * H₂ z) u =
      a • gradientPair H₁ u + b • gradientPair H₂ u := by
  have hfd : HasFDerivAt (fun z ↦ a * H₁ z + b * H₂ z)
      (a • fderiv ℝ H₁ u + b • fderiv ℝ H₂ u) u :=
    (hd₁.hasFDerivAt.const_mul a).add (hd₂.hasFDerivAt.const_mul b)
  ext
  · simp [gradientPair_fst, hfd.fderiv]
  · simp [gradientPair_snd, hfd.fderiv]

private lemma eqOn_closure_of_isEntropyMaximizer_le {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    (hbdd : Bornology.IsBounded R) {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (h₁ : H₁ ∈ admissibleExtensions R h) (h₂ : H₂ ∈ admissibleExtensions R h)
    (hmax₁ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₁)
    (hmax₂ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₂)
    (hle : ∀ u ∈ closure R, H₁ u ≤ H₂ u) :
    EqOn H₁ H₂ (closure R) := by
  have hLip₁ := lipschitzOnWith_of_tri_bound h₁.1.1
  have hLip₂ := lipschitzOnWith_of_tri_bound h₂.1.1
  by_contra hne_cl
  have hne_R : ¬ EqOn H₁ H₂ R := fun heq ↦ hne_cl (eqOn_closure_of_eqOn hLip₁ hLip₂ heq)
  let W : Set (ℝ × ℝ) := {u ∈ R | H₁ u < H₂ u}
  have hW_ne : W.Nonempty := by
    by_contra hW_empty
    rw [not_nonempty_iff_eq_empty] at hW_empty
    apply hne_R
    intro u hu
    have h12 : H₁ u ≤ H₂ u := hle u (subset_closure hu)
    by_contra hneq
    have hlt : H₁ u < H₂ u := lt_of_le_of_ne h12 hneq
    have : u ∈ W := ⟨hu, hlt⟩
    rw [hW_empty] at this
    exact this
  have hW_open : IsOpen W := by
    have hcl := isClosed_le_on_closure hLip₂ hLip₁
    have heqW : W = R ∩ {u ∈ closure R | H₂ u ≤ H₁ u}ᶜ := by
      ext u
      constructor
      · rintro ⟨huR, hlt⟩
        exact ⟨huR, fun ⟨_, h21⟩ ↦ not_lt_of_ge h21 hlt⟩
      · rintro ⟨huR, hnot⟩
        refine ⟨huR, lt_of_le_of_ne (hle u (subset_closure huR)) fun heq ↦ hnot ?_⟩
        exact ⟨subset_closure huR, heq.ge⟩
    rw [heqW]
    exact hopen.inter hcl.isOpen_compl
  let H_mid : (ℝ × ℝ) → ℝ := fun u ↦ (1 / 2 : ℝ) * H₁ u + (1 / 2 : ℝ) * H₂ u
  have hmid_adm : H_mid ∈ admissibleExtensions R h := by
    refine ⟨convex_comb_isAdmissibleHeight hopen h₁.1 h₂.1 (by norm_num) (by norm_num)
      (by norm_num), fun w hw ↦ ?_⟩
    dsimp only [H_mid]
    rw [h₁.2 w hw, h₂.2 w hw]
    ring
  have hLip_mid := lipschitzOnWith_of_tri_bound hmid_adm.1.1
  have hdiff₁ := (ae_diff_meas_bound_gradientPair hopen hLip₁).1
  have hdiff₂ := (ae_diff_meas_bound_gradientPair hopen hLip₂).1
  have hgrad_mid : ∀ᵐ u ∂(volume.restrict R),
      gradientPair H_mid u =
        (1 / 2 : ℝ) • gradientPair H₁ u + (1 / 2 : ℝ) • gradientPair H₂ u := by
    filter_upwards [hdiff₁, hdiff₂] with u hd₁ hd₂
    exact gradientPair_linear_comb hd₁ hd₂ (1 / 2) (1 / 2)
  have hint₁ := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip₁
  have hint₂ := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip₂
  have hint_mid := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip_mid
  let gap : (ℝ × ℝ) → ℝ := fun u ↦
    lozengeSurfaceTension (gradientPair H_mid u) -
      ((1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₁ u) +
        (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₂ u))
  have hgap_nonneg : ∀ᵐ u ∂(volume.restrict R), 0 ≤ gap u := by
    filter_upwards [hgrad_mid, h₁.1.2, h₂.1.2] with u hgm hp₁ hp₂
    dsimp only [gap]
    rw [hgm]
    have hconc := concaveOn_lozengeSurfaceTension.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconc
    linarith
  have hadd_int : IntegrableOn
      (fun u ↦ (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₁ u) +
        (1 / 2 : ℝ) * lozengeSurfaceTension (gradientPair H₂ u)) R volume :=
    (hint₁.const_mul (1 / 2)).add (hint₂.const_mul (1 / 2))
  have hgap_int : IntegrableOn gap R volume := hint_mid.sub hadd_int
  have hgap_eval : ∫ u in R, gap u ∂volume =
      lozengeEntropy R H_mid -
        ((1 / 2 : ℝ) * lozengeEntropy R H₁ + (1 / 2 : ℝ) * lozengeEntropy R H₂) := by
    dsimp only [gap]
    simp only [lozengeEntropy_def]
    rw [integral_sub hint_mid hadd_int,
      integral_add (hint₁.const_mul (1 / 2)) (hint₂.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
  have hgap_integral : ∫ u in R, gap u ∂volume = 0 := by
    have hge0 : 0 ≤ ∫ u in R, gap u ∂volume := integral_nonneg_of_ae hgap_nonneg
    have hle0 : ∫ u in R, gap u ∂volume ≤ 0 := by
      have h1 := hmax₁ H_mid hmid_adm
      have h2 := hmax₂ H_mid hmid_adm
      linarith
    exact le_antisymm hle0 hge0
  have hgap_zero : gap =ᵐ[volume.restrict R] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_nonneg hgap_int).mp hgap_integral
  have hcases : ∀ᵐ u ∂(volume.restrict R),
      lozengeSurfaceTension (gradientPair H₁ u) = lozengeSurfaceTension (gradientPair H_mid u) ∧
        lozengeSurfaceTension (gradientPair H₂ u) = lozengeSurfaceTension (gradientPair H_mid u) ∧
        (gradientPair H₁ u = gradientPair H₂ u ∨
          lozengeSurfaceTension (gradientPair H_mid u) = 0) := by
    filter_upwards [hgap_zero, hgrad_mid, h₁.1.2, h₂.1.2] with u hgz hgm hp₁ hp₂
    have hmid_eq :
        lozengeSurfaceTension
          ((1 / 2 : ℝ) • gradientPair H₁ u + (1 / 2 : ℝ) • gradientPair H₂ u) =
          (lozengeSurfaceTension (gradientPair H₁ u) +
            lozengeSurfaceTension (gradientPair H₂ u)) / 2 := by
      have hz : gap u = 0 := hgz
      dsimp only [gap] at hz
      rw [hgm] at hz
      linarith
    rw [hgm]
    exact lozengeSurfaceTension_midpoint_eq_cases hp₁ hp₂ hmid_eq
  let D : Set (ℝ × ℝ) := {u ∈ W | gradientPair H₁ u ≠ gradientPair H₂ u}
  by_cases hD_null : volume D = 0
  · have hae_W : ∀ᵐ z ∂(volume.restrict W), gradientPair H₁ z = gradientPair H₂ z := by
      rw [ae_restrict_iff' hW_open.measurableSet, ae_iff]
      have hsub : {z | ¬ (z ∈ W → gradientPair H₁ z = gradientPair H₂ z)} ⊆ D := by
        intro z hz
        simp only [mem_ofPred_eq, not_imp] at hz
        exact hz
      exact measure_mono_null hsub hD_null
    obtain ⟨u₀, hu₀⟩ := hW_ne
    let W₀ : Set (ℝ × ℝ) := connectedComponentIn W u₀
    have hW₀_sub_W : W₀ ⊆ W := connectedComponentIn_subset W u₀
    have hW₀_sub_R : W₀ ⊆ R := hW₀_sub_W.trans fun _ hu ↦ hu.1
    have hu₀_W₀ : u₀ ∈ W₀ := mem_connectedComponentIn hu₀
    have hW₀_pre : IsPreconnected W₀ := isPreconnected_connectedComponentIn
    have hW₀_open : IsOpen W₀ := by
      rw [Metric.isOpen_iff]
      intro x hx
      obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hW_open x (hW₀_sub_W hx)
      refine ⟨r, hr, ?_⟩
      have hB_pre : IsPreconnected (Metric.ball x r) := (convex_ball x r).isPreconnected
      have hx_B : x ∈ Metric.ball x r := Metric.mem_ball_self hr
      have hsub_x : Metric.ball x r ⊆ connectedComponentIn W x :=
        hB_pre.subset_connectedComponentIn hx_B hB
      have hcomp_eq : connectedComponentIn W x = W₀ := by
        dsimp only [W₀] at hx ⊢
        exact (connectedComponentIn_eq hx).symm
      rwa [hcomp_eq] at hsub_x
    let c : ℝ := H₂ u₀ - H₁ u₀
    have hc_pos : 0 < c := sub_pos.mpr hu₀.2
    have hconst : ∀ x ∈ W₀, H₂ x - H₁ x = c := by
      let U₁ : Set (ℝ × ℝ) := {x ∈ W₀ | H₂ x - H₁ x = c}
      let U₂ : Set (ℝ × ℝ) := {x ∈ W₀ | H₂ x - H₁ x ≠ c}
      have hloc : ∀ x ∈ W₀, ∃ r > 0, Metric.ball x r ⊆ W₀ ∧
          ∀ y ∈ Metric.ball x r, H₂ y - H₁ y = H₂ x - H₁ x := by
        intro x hx
        obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hW₀_open x hx
        refine ⟨r, hr, hB, fun y hy ↦ ?_⟩
        have hsub_cl : closure W ⊆ closure R := closure_mono fun _ hz ↦ hz.1
        have heq_sub := eq_sub_of_ae_gradientPair_eq_ball hW_open (hLip₁.mono hsub_cl)
          (hLip₂.mono hsub_cl) hae_W (hB.trans hW₀_sub_W) hy (Metric.mem_ball_self hr)
        linarith
      have hU₁_open : IsOpen U₁ := by
        rw [Metric.isOpen_iff]
        intro x ⟨hx, hxc⟩
        obtain ⟨r, hr, hB, hval⟩ := hloc x hx
        exact ⟨r, hr, fun y hy ↦ ⟨hB hy, (hval y hy).trans hxc⟩⟩
      have hU₂_open : IsOpen U₂ := by
        rw [Metric.isOpen_iff]
        intro x ⟨hx, hxc⟩
        obtain ⟨r, hr, hB, hval⟩ := hloc x hx
        exact ⟨r, hr, fun y hy ↦ ⟨hB hy, fun hEq ↦ hxc ((hval y hy).symm.trans hEq)⟩⟩
      intro x hx
      by_contra hneq
      have hcov : W₀ ⊆ U₁ ∪ U₂ := fun z hz ↦ by
        by_cases hzc : H₂ z - H₁ z = c
        · exact Or.inl ⟨hz, hzc⟩
        · exact Or.inr ⟨hz, hzc⟩
      have hne1 : (W₀ ∩ U₁).Nonempty := ⟨u₀, hu₀_W₀, hu₀_W₀, rfl⟩
      have hne2 : (W₀ ∩ U₂).Nonempty := ⟨x, hx, hx, hneq⟩
      obtain ⟨z, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hW₀_pre U₁ U₂ hU₁_open hU₂_open hcov hne1 hne2
      exact h2 h1
    obtain ⟨w, hw_fr⟩ :=
      frontier_nonempty_of_isOpen_isBounded_nonempty hW₀_open (hbdd.subset hW₀_sub_R) ⟨u₀, hu₀_W₀⟩
    have hw_clR : w ∈ closure R := closure_mono hW₀_sub_R hw_fr.1
    have hw_diff : H₂ w - H₁ w = c := by
      have hcont : ContinuousOn (fun z ↦ H₂ z - H₁ z) (closure R) :=
        hLip₂.continuousOn.sub hLip₁.continuousOn
      have hcl_eq : IsClosed {z ∈ closure R | H₂ z - H₁ z = c} := by
        have hsub : IsClosed {x : closure R | H₂ x.1 - H₁ x.1 = c} :=
          isClosed_eq hcont.domRestrict continuous_const
        have himg := isClosed_closure.isClosedMap_subtype_val _ hsub
        convert himg using 1
        ext z
        constructor
        · rintro ⟨hz, hzc⟩; exact ⟨⟨z, hz⟩, hzc, rfl⟩
        · rintro ⟨⟨z, hz⟩, hzc, rfl⟩; exact ⟨hz, hzc⟩
      have hsub_W₀ : W₀ ⊆ {z ∈ closure R | H₂ z - H₁ z = c} :=
        fun z hz ↦ ⟨subset_closure (hW₀_sub_R hz), hconst z hz⟩
      exact (closure_minimal hsub_W₀ hcl_eq hw_fr.1).2
    by_cases hwR : w ∈ R
    · have hwW : w ∈ W := ⟨hwR, by linarith⟩
      obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hW_open w hwW
      obtain ⟨y, hyW₀, hyB⟩ := Metric.mem_closure_iff.mp hw_fr.1 r hr
      have hB_pre : IsPreconnected (Metric.ball w r) := (convex_ball w r).isPreconnected
      have hy_mem : y ∈ Metric.ball w r := by simpa [Metric.mem_ball, dist_comm] using hyB
      have hB_sub_W₀ : Metric.ball w r ⊆ W₀ := by
        dsimp only [W₀] at hyW₀ ⊢
        rw [connectedComponentIn_eq hyW₀]
        exact hB_pre.subset_connectedComponentIn hy_mem hB
      have hw_W₀ : w ∈ W₀ := hB_sub_W₀ (Metric.mem_ball_self hr)
      exact hw_fr.2 (hW₀_open.interior_eq.symm ▸ hw_W₀)
    · have hw_frR : w ∈ frontier R := by
        refine ⟨hw_clR, ?_⟩
        rwa [hopen.interior_eq]
      have heq_w : H₁ w = H₂ w := by rw [h₁.2 w hw_frR, h₂.2 w hw_frR]
      linarith
  · let A : (ℝ × ℝ) → ℝ := fun u ↦ (2 / 3 : ℝ) * u.1 - (1 / 3 : ℝ) * u.2
    have hA_adm : IsAdmissibleHeight R A := by
      refine isAdmissibleHeight_of_asymmetricSlopeGauge R fun u v ↦ ?_
      dsimp only [A]
      rw [asymmetricSlopeGauge_def]
      simp only [Prod.fst_sub, Prod.snd_sub]
      have h1 : (0 : ℝ) ≤ max 0 (max (u.1 - v.1) (u.1 - v.1 - (u.2 - v.2))) := le_max_left _ _
      have h2 : u.1 - v.1 ≤ max 0 (max (u.1 - v.1) (u.1 - v.1 - (u.2 - v.2))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h3 : u.1 - v.1 - (u.2 - v.2) ≤ max 0 (max (u.1 - v.1) (u.1 - v.1 - (u.2 - v.2))) :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hA_diff : ∀ u : ℝ × ℝ, DifferentiableAt ℝ A u := fun u ↦
      ((differentiableAt_fst.const_mul (2 / 3 : ℝ)).sub
        (differentiableAt_snd.const_mul (1 / 3 : ℝ)))
    have hA_grad : ∀ u : ℝ × ℝ, gradientPair A u = (2 / 3, -1 / 3) := by
      intro u
      have hfd : HasFDerivAt A
          ((2 / 3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).const_mul (2 / 3 : ℝ)).sub
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).const_mul (1 / 3 : ℝ))
      ext
      · simp [gradientPair_fst, hfd.fderiv]
      · simp [gradientPair_snd, hfd.fderiv]; ring
    let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    let T : ℝ → (ℝ × ℝ) → ℝ := fun ε u ↦ (1 - ε) * H_mid u + ε * A u
    let S_set : ℝ → Set (ℝ × ℝ) := fun ε ↦ {u ∈ R | H₁ u < T ε u ∧ T ε u < H₂ u}
    have hD_cov : D ⊆ ⋃ n : ℕ, D ∩ S_set (eps n) := by
      intro u hu
      have huR : u ∈ R := hu.1.1
      have hlt : H₁ u < H₂ u := hu.1.2
      have h1m : H₁ u < H_mid u := by dsimp only [H_mid]; linarith
      have hm2 : H_mid u < H₂ u := by dsimp only [H_mid]; linarith
      have heps_lim : Tendsto eps atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hT_lim : Tendsto (fun n ↦ T (eps n) u) atTop (𝓝 (H_mid u)) := by
        have h1 : Tendsto (fun n ↦ (1 - eps n) * H_mid u + eps n * A u) atTop
            (𝓝 ((1 - 0) * H_mid u + 0 * A u)) :=
          ((tendsto_const_nhds.sub heps_lim).mul_const _).add (heps_lim.mul_const _)
        simpa using h1
      have hev : ∀ᶠ n in atTop, H₁ u < T (eps n) u ∧ T (eps n) u < H₂ u :=
        (hT_lim.eventually (Ioi_mem_nhds h1m)).and (hT_lim.eventually (Iio_mem_nhds hm2))
      obtain ⟨n, hn⟩ := hev.exists
      exact mem_iUnion.mpr ⟨n, hu, huR, hn⟩
    have hex_n : ∃ n : ℕ, volume (D ∩ S_set (eps n)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hD_null (measure_mono_null hD_cov (measure_iUnion_null hall))
    obtain ⟨n, hn_pos⟩ := hex_n
    let ε : ℝ := eps n
    have hε_pos : 0 < ε := by dsimp only [ε, eps]; positivity
    have hε_lt1 : ε < 1 := by
      dsimp only [ε, eps]
      exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hT_adm : IsAdmissibleHeight R (T ε) :=
      convex_comb_isAdmissibleHeight hopen hmid_adm.1 hA_adm (by linarith) hε_pos.le (by ring)
    have hLip_T := lipschitzOnWith_of_tri_bound hT_adm.1
    let G : (ℝ × ℝ) → ℝ := fun u ↦ max (H₁ u) (min (H₂ u) (T ε u))
    have hG_adm : G ∈ admissibleExtensions R h := by
      refine ⟨max_isAdmissibleHeight hopen h₁.1 (min_isAdmissibleHeight hopen h₂.1 hT_adm),
        fun w hw ↦ ?_⟩
      dsimp only [G]
      rw [h₁.2 w hw, h₂.2 w hw]
      exact max_eq_left (min_le_left _ _)
    have hLip_G := lipschitzOnWith_of_tri_bound hG_adm.1.1
    let P₁ : Set (ℝ × ℝ) := R ∩ {u ∈ closure R | T ε u ≤ H₁ u}
    let P₂ : Set (ℝ × ℝ) := (R \ P₁) ∩ {u ∈ closure R | H₂ u ≤ T ε u}
    let Sε : Set (ℝ × ℝ) := S_set ε
    have hP₁_meas : MeasurableSet P₁ :=
      hopen.measurableSet.inter (isClosed_le_on_closure hLip_T hLip₁).measurableSet
    have hP₂_meas : MeasurableSet P₂ :=
      (hopen.measurableSet.diff hP₁_meas).inter (isClosed_le_on_closure hLip₂ hLip_T).measurableSet
    have hSε_open : IsOpen Sε := by
      have h1 := (isClosed_le_on_closure hLip_T hLip₁).isOpen_compl
      have h2 := (isClosed_le_on_closure hLip₂ hLip_T).isOpen_compl
      have heqS : Sε = R ∩ ({u ∈ closure R | T ε u ≤ H₁ u}ᶜ ∩ {u ∈ closure R | H₂ u ≤ T ε u}ᶜ) := by
        ext u
        constructor
        · rintro ⟨huR, h1u, h2u⟩
          exact ⟨huR, fun ⟨_, h⟩ ↦ not_lt_of_ge h h1u, fun ⟨_, h⟩ ↦ not_lt_of_ge h h2u⟩
        · rintro ⟨huR, hn1, hn2⟩
          refine ⟨huR, not_le.mp fun h ↦ hn1 ⟨subset_closure huR, h⟩,
            not_le.mp fun h ↦ hn2 ⟨subset_closure huR, h⟩⟩
      rw [heqS]
      exact hopen.inter (h1.inter h2)
    have hG_P₁ : EqOn G H₁ P₁ := by
      intro u ⟨huR, _, hle1⟩
      dsimp only [G]
      have h12 : H₁ u ≤ H₂ u := hle u (subset_closure huR)
      rw [min_eq_right (hle1.trans h12), max_eq_left hle1]
    have hG_P₂ : EqOn G H₂ P₂ := by
      intro u ⟨⟨huR, _⟩, _, hle2⟩
      dsimp only [G]
      have h12 : H₁ u ≤ H₂ u := hle u (subset_closure huR)
      rw [min_eq_left hle2, max_eq_right h12]
    have hG_Sε : EqOn G (T ε) Sε := by
      intro u ⟨_, h1u, h2u⟩
      dsimp only [G]
      rw [min_eq_right h2u.le, max_eq_right h1u.le]
    have hgrad_P₁ := ae_gradientPair_eq_of_eqOn hopen hP₁_meas inter_subset_left hLip_G hLip₁ hG_P₁
    have hgrad_P₂ := ae_gradientPair_eq_of_eqOn hopen hP₂_meas
      (inter_subset_left.trans sdiff_subset) hLip_G hLip₂ hG_P₂
    have hgrad_Sε := ae_gradientPair_eq_of_eqOn hopen hSε_open.measurableSet (fun _ hu ↦ hu.1)
      hLip_G hLip_T hG_Sε
    have hdiff_mid := (ae_diff_meas_bound_gradientPair hopen hLip_mid).1
    have hgrad_T : ∀ᵐ u ∂(volume.restrict R),
        gradientPair (T ε) u =
          (1 - ε) • gradientPair H_mid u + ε • ((2 / 3 : ℝ), (-1 / 3 : ℝ)) := by
      filter_upwards [hdiff_mid] with u hdm
      rw [gradientPair_linear_comb hdm (hA_diff u) (1 - ε) ε, hA_grad u]
    have hP₁_ae : ∀ᵐ u ∂(volume.restrict R), u ∈ P₁ → gradientPair G u = gradientPair H₁ u := by
      rw [ae_restrict_iff' hopen.measurableSet]
      filter_upwards [(ae_restrict_iff' hP₁_meas).mp hgrad_P₁] with u hu _ huP₁
      exact hu huP₁
    have hP₂_ae : ∀ᵐ u ∂(volume.restrict R), u ∈ P₂ → gradientPair G u = gradientPair H₂ u := by
      rw [ae_restrict_iff' hopen.measurableSet]
      filter_upwards [(ae_restrict_iff' hP₂_meas).mp hgrad_P₂] with u hu _ huP₂
      exact hu huP₂
    have hSε_ae : ∀ᵐ u ∂(volume.restrict R), u ∈ Sε → gradientPair G u = gradientPair (T ε) u := by
      rw [ae_restrict_iff' hopen.measurableSet]
      filter_upwards [(ae_restrict_iff' hSε_open.measurableSet).mp hgrad_Sε] with u hu _ huSε
      exact hu huSε
    let δf : (ℝ × ℝ) → ℝ := fun u ↦
      lozengeSurfaceTension (gradientPair G u) - lozengeSurfaceTension (gradientPair H_mid u)
    have hδf_nonneg : ∀ᵐ u ∂(volume.restrict R), 0 ≤ δf u := by
      filter_upwards [ae_restrict_mem hopen.measurableSet, hcases, hgrad_T, hmid_adm.1.2,
        hP₁_ae, hP₂_ae, hSε_ae] with u huR hc hgt hpm h1a h2a hsa
      dsimp only [δf]
      by_cases hle1 : T ε u ≤ H₁ u
      · have huP₁ : u ∈ P₁ := ⟨huR, subset_closure huR, hle1⟩
        rw [h1a huP₁, hc.1, sub_self]
      · by_cases hle2 : H₂ u ≤ T ε u
        · have huP₂ : u ∈ P₂ := ⟨⟨huR, fun h ↦ hle1 h.2.2⟩, subset_closure huR, hle2⟩
          rw [h2a huP₂, hc.2.1, sub_self]
        · have huS : u ∈ Sε := ⟨huR, not_le.mp hle1, not_le.mp hle2⟩
          rw [hsa huS, hgt]
          have hbar_mem : ((2 / 3 : ℝ), (-1 / 3 : ℝ)) ∈ closedSlopeTriangle := by
            refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
          have hconc := concaveOn_lozengeSurfaceTension.2 hpm hbar_mem
            (by linarith : (0 : ℝ) ≤ 1 - ε) hε_pos.le (by ring : (1 - ε) + ε = 1)
          simp only [smul_eq_mul] at hconc
          have hle_bar := lozengeSurfaceTension_le_barycenter (gradientPair H_mid u)
          nlinarith
    have hint_G := integrableOn_lozengeSurfaceTension_gradientPair hopen hbdd hLip_G
    have hδf_int : IntegrableOn δf R volume := hint_G.sub hint_mid
    have hδf_integral : ∫ u in R, δf u ∂volume = 0 := by
      have hge0 : 0 ≤ ∫ u in R, δf u ∂volume := integral_nonneg_of_ae hδf_nonneg
      have hle0 : ∫ u in R, δf u ∂volume ≤ 0 := by
        have heval : ∫ u in R, δf u ∂volume = lozengeEntropy R G - lozengeEntropy R H_mid :=
          integral_sub hint_G hint_mid
        have hmid_val : lozengeEntropy R H_mid =
            (1 / 2 : ℝ) * lozengeEntropy R H₁ + (1 / 2 : ℝ) * lozengeEntropy R H₂ := by
          linarith [hgap_eval, hgap_integral]
        have h1 := hmax₁ G hG_adm
        have h2 := hmax₂ G hG_adm
        linarith
      exact le_antisymm hle0 hge0
    have hδf_zero : δf =ᵐ[volume.restrict R] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hδf_nonneg hδf_int).mp hδf_integral
    have hnull_DS : volume (D ∩ Sε) = 0 := by
      have hae_not : ∀ᵐ u ∂(volume.restrict R), u ∉ D ∩ Sε := by
        filter_upwards [hδf_zero, hcases, hgrad_T, hmid_adm.1.2, hSε_ae] with
          u hdz hc hgt hpm hsa huDS
        have hmid0 : lozengeSurfaceTension (gradientPair H_mid u) = 0 :=
          hc.2.2.resolve_left huDS.1.2
        have hbar_mem : ((2 / 3 : ℝ), (-1 / 3 : ℝ)) ∈ closedSlopeTriangle := by
          refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
        have hconc := concaveOn_lozengeSurfaceTension.2 hpm hbar_mem
          (by linarith : (0 : ℝ) ≤ 1 - ε) hε_pos.le (by ring : (1 - ε) + ε = 1)
        simp only [smul_eq_mul] at hconc
        have hG_ge : ε * lozengeSurfaceTension (2 / 3, -1 / 3) ≤
            lozengeSurfaceTension (gradientPair G u) := by
          rw [hsa huDS.2, hgt]
          rw [hmid0, mul_zero, zero_add] at hconc
          exact hconc
        have hz : δf u = 0 := hdz
        dsimp only [δf] at hz
        have hbar_pos : 0 < lozengeSurfaceTension (2 / 3, -1 / 3) :=
          lozengeSurfaceTension_barycenter_pos
        nlinarith
      rw [ae_restrict_iff' hopen.measurableSet, ae_iff] at hae_not
      have hsub : D ∩ Sε ⊆ {u | ¬ (u ∈ R → u ∉ D ∩ Sε)} := fun u hu ↦ by
        simp only [mem_ofPred_eq, not_imp, not_not]
        exact ⟨hu.2.1, hu⟩
      exact measure_mono_null hsub hae_not
    exact hn_pos hnull_DS

/-- **Uniqueness of Continuum Entropy Maximizers**: on any bounded open set `R ⊆ ℝ × ℝ`, any two
admissible extensions maximizing `lozengeEntropy R` agree identically on `closure R`. -/
theorem eqOn_closure_of_isEntropyMaximizer {R : Set (ℝ × ℝ)} (hopen : IsOpen R)
    (hbdd : Bornology.IsBounded R) {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (h₁ : H₁ ∈ admissibleExtensions R h) (h₂ : H₂ ∈ admissibleExtensions R h)
    (hmax₁ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₁)
    (hmax₂ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₂) :
    EqOn H₁ H₂ (closure R) := by
  let H_min : (ℝ × ℝ) → ℝ := fun u ↦ min (H₁ u) (H₂ u)
  let H_max : (ℝ × ℝ) → ℝ := fun u ↦ max (H₁ u) (H₂ u)
  have hmin_adm := min_mem_admissibleExtensions hopen h₁ h₂
  have hmax_adm := max_mem_admissibleExtensions hopen h₁ h₂
  have hsum := lozengeEntropy_min_add_max hopen hbdd h₁ h₂
  have heq12 : lozengeEntropy R H₁ = lozengeEntropy R H₂ :=
    le_antisymm (hmax₂ H₁ h₁) (hmax₁ H₂ h₂)
  have hmin_le : lozengeEntropy R H_min ≤ lozengeEntropy R H₁ := hmax₁ H_min hmin_adm
  have hmax_le : lozengeEntropy R H_max ≤ lozengeEntropy R H₁ := hmax₁ H_max hmax_adm
  have hmin_eq : lozengeEntropy R H_min = lozengeEntropy R H₁ := by linarith
  have hmax_eq : lozengeEntropy R H_max = lozengeEntropy R H₁ := by linarith
  have hmin_max : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_min :=
    fun H hH ↦ hmin_eq.symm ▸ hmax₁ H hH
  have hmax_max : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_max :=
    fun H hH ↦ hmax_eq.symm ▸ hmax₁ H hH
  have heq_mm : EqOn H_min H_max (closure R) :=
    eqOn_closure_of_isEntropyMaximizer_le hopen hbdd hmin_adm hmax_adm hmin_max hmax_max
      (fun u _ ↦ min_le_max)
  intro u hu
  have h := heq_mm hu
  dsimp only [H_min, H_max] at h
  exact le_antisymm ((le_max_left _ _).trans (h.symm.trans_le (min_le_right _ _)))
    ((le_max_right _ _).trans (h.symm.trans_le (min_le_left _ _)))

/-- **Cohn–Kenyon–Propp / De Silva–Savin Continuum Variational Principle**: on any nonempty bounded
open domain `R ⊆ ℝ × ℝ` and boundary function `h : (ℝ × ℝ) → ℝ` admitting at least one admissible
extension, `lozengeEntropy R` attains its maximum on `admissibleExtensions R h` at an admissible
extension `H_star` that is unique on `closure R`. -/
theorem exists_unique_entropy_maximizer (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hne_adm : (admissibleExtensions R h).Nonempty) :
    ∃ H_star ∈ admissibleExtensions R h,
      (∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star) ∧
      (∀ H ∈ admissibleExtensions R h, lozengeEntropy R H_star ≤ lozengeEntropy R H →
        EqOn H H_star (closure R)) := by
  obtain ⟨H_star, hH_star, hmax⟩ := exists_entropy_maximizer R h hopen hbdd hne_R hne_adm
  refine ⟨H_star, hH_star, hmax, fun H hH hge ↦ ?_⟩
  exact eqOn_closure_of_isEntropyMaximizer hopen hbdd hH hH_star
    (fun G hG ↦ (hmax G hG).trans hge) hmax

end PaperLib.Combinatorics.Tiling.Lozenge
