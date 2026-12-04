module

public import PaperLib.Topology.InfiniteDimensionalManifolds.ModelSpace

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniqueness of Compact-Absorbing Sets in $\ell_2$

This module develops, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
infinite-dimensional Hilbert-space extension and back-and-forth machinery of Anderson (1967) and
Bessaga–Pełczyński (1970, 1975):

1. **Radial retractions and uniformly continuous bounded extensions**: a $2$-Lipschitz radial
   retraction onto $\overline{B}(0, r) \subseteq \ell_2$ and a McShane–Lipschitz series extension
   producing a uniformly continuous extension $F : \ell_2 \to \overline{B}(0, r)$ of any continuous
   map $f : K \to \overline{B}(0, r)$ on a compact set $K \subseteq \ell_2$.
2. **Coordinate-subspace flattening**: for every compact $K \subseteq \ell_2$ and $\delta > 0$, a
   uniform homeomorphism $\Phi : \ell_2 \simeq_t \ell_2$ moving points by at most $2\delta$ and
   flattening $\Phi(K)$ into the first complementary coordinate copy (all odd-tail coordinates
   vanish).
3. **Anderson's $\varepsilon$-controlled uniform homeomorphism extension**: extending any
   $\varepsilon$-small homeomorphism $h : K_1 \simeq_t K_2$ between compact subsets of $\ell_2$ to a
   uniform homeomorphism $H : \ell_2 \simeq_t \ell_2$ moving every point by at most $4\varepsilon$.
4. **Bessaga–Pełczyński uniqueness of compact-absorbing sets**: any two compact-absorbing sets
   $A, B \subseteq \ell_2$ (`IsCompactAbsorbingSet`) satisfy $(\ell_2, A) \cong (\ell_2, B)$.

## Main declarations

- `PaperLib.Topology.InfiniteDimensionalManifolds.IsCompactAbsorbingSet`: compact-absorbing subset
  predicate in `TopologicalSpace.ell2Space`.
- `PaperLib.Topology.InfiniteDimensionalManifolds.exists_uniformContinuous_extension_closedBall`:
  uniformly continuous extension of continuous maps from compact subsets into $\overline{B}(0, r)$.
- `PaperLib.Topology.InfiniteDimensionalManifolds.exists_uniformHomeomorph_into_fst_of_isCompact`:
  $2\delta$-controlled uniform homeomorphism flattening a compact set into the first coordinate
  half-space.
- `PaperLib.Topology.InfiniteDimensionalManifolds.exists_uniformHomeomorph_extend_of_isCompact`:
  Anderson's $\varepsilon$-controlled uniform homeomorphism extension theorem on $\ell_2$.
- `PaperLib.Topology.InfiniteDimensionalManifolds.isPairHomeomorphic_of_isCompactAbsorbingSet`:
  Bessaga–Pełczyński uniqueness theorem $(\ell_2, A) \cong (\ell_2, B)$ for compact-absorbing sets.

## References

- R. D. Anderson, "On topological infinite deficiency", *Michigan Math. J.* **14** (1967),
  365–383, DOI: `10.1307/mmj/1028999787`.
- C. Bessaga and A. Pełczyński, "The estimated extension theorem, homogeneous collections and
  skeletons, and their applications to the topological classification of linear metric spaces and
  convex sets", *Fundamenta Mathematicae* **69** (1970), 153–190,
  DOI: `10.4064/fm-69-2-153-190`.
- C. Bessaga and A. Pełczyński, *Selected Topics in Infinite-Dimensional Topology*, Monografie
  Matematyczne **58**, PWN, Warsaw, 1975.
- D. W. Curtis, T. Dobrowolski, and J. Mogilski, "Some applications of the topological
  characterizations of the sigma-compact spaces $\ell_2^f$ and $\Sigma$", *Trans. Amer. Math. Soc.*
  **284** (1984), 837–846, DOI: `10.1090/S0002-9947-1984-0743748-7`.
-/

public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal

namespace PaperLib.Topology.InfiniteDimensionalManifolds

/-! ### 1. Radial Retraction and Uniformly Continuous Bounded Extensions -/

private lemma ell2_norm_sq_eq_tsum (x : ell2Space) :
    ‖x‖ ^ 2 = ∑' k : ℕ, (x k) ^ 2 := by
  have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  have h := lp.norm_rpow_eq_tsum h2pos x
  rw [htoReal, Real.rpow_two] at h
  rw [h]
  refine tsum_congr fun k ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma ell2_summable_sq (x : ell2Space) : Summable fun k : ℕ ↦ (x k) ^ 2 := by
  have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  refine ((lp.memℓp x).summable h2pos).congr fun k ↦ ?_
  rw [htoReal, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma memℓp_of_summable_sq {f : ℕ → ℝ} (hf : Summable fun k : ℕ ↦ (f k) ^ 2) :
    Memℓp f 2 := by
  have htoReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  refine memℓp_gen ?_
  refine hf.congr fun k ↦ ?_
  rw [htoReal, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma exists_uniformLimit_of_geometric {f : ℕ → ell2Space → ell2Space} {C : ℝ}
    (hC : 0 < C) (hf_step : ∀ n x, dist (f (n + 1) x) (f n x) ≤ (1 / 2 : ℝ) ^ (n + 1) * C) :
    ∃ g : ell2Space → ell2Space,
      TendstoUniformly f g atTop ∧
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
      (∀ n x, dist (f n x) (g x) ≤ (1 / 2 : ℝ) ^ n * C) := by
  have hdist_le : ∀ n m x, n ≤ m → dist (f n x) (f m x) ≤ (1 / 2 : ℝ) ^ n * C := by
    intro n m x hnm
    have hsum : ∀ j, n ≤ j → dist (f n x) (f j x) ≤ ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ j) * C := by
      intro j hnj
      induction j, hnj using Nat.le_induction with
      | base => simp [dist_self]
      | succ k hnk ih =>
        have hk : dist (f k x) (f (k + 1) x) ≤ (1 / 2 : ℝ) ^ (k + 1) * C := by
          rw [dist_comm]; exact hf_step k x
        calc dist (f n x) (f (k + 1) x)
            ≤ dist (f n x) (f k x) + dist (f k x) (f (k + 1) x) := dist_triangle _ _ _
          _ ≤ ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ k) * C + (1 / 2 : ℝ) ^ (k + 1) * C :=
              add_le_add ih hk
          _ = ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (k + 1)) * C := by ring
    have h1 := hsum m hnm
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ m * C := by positivity
    linarith
  have hconv : ∀ x, ∃ y, Tendsto (fun n ↦ f n x) atTop (𝓝 y) := fun x ↦ by
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hC)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hdist_le N m x hm
    rw [dist_comm] at h1
    have h2 := hdist_le N n x hn
    have h3 : (1 / 2 : ℝ) ^ N * C < ε / 2 := (lt_div_iff₀ hC).mp hN
    calc dist (f m x) (f n x)
        ≤ dist (f m x) (f N x) + dist (f N x) (f n x) := dist_triangle _ _ _
      _ < ε := by linarith
  choose g hg using hconv
  have hdist_lim : ∀ n x, dist (f n x) (g x) ≤ (1 / 2 : ℝ) ^ n * C := fun n x ↦ by
    have h1 : Tendsto (fun m ↦ dist (f n x) (f m x)) atTop (𝓝 (dist (f n x) (g x))) :=
      tendsto_const_nhds.dist (hg x)
    exact le_of_tendsto h1 (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hdist_le n m x hm⟩)
  have hunif : TendstoUniformly f g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) (by norm_num : (1 / 2 : ℝ) < 1)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    rw [dist_comm]
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    have h3 : (1 / 2 : ℝ) ^ N * C < ε := (lt_div_iff₀ hC).mp hN
    calc dist (f n x) (g x)
        ≤ (1 / 2 : ℝ) ^ n * C := hdist_lim n x
      _ ≤ (1 / 2 : ℝ) ^ N * C := mul_le_mul_of_nonneg_right hpow hC.le
      _ < ε := h3
  exact ⟨g, hunif, hg, hdist_lim⟩

private noncomputable def radialRetract (r : ℝ) (x : ell2Space) : ell2Space :=
  if ‖x‖ ≤ r then x else (r / ‖x‖) • x

private lemma radialRetract_eq_self_of_norm_le {r : ℝ} {x : ell2Space} (hx : ‖x‖ ≤ r) :
    radialRetract r x = x := by
  simp [radialRetract, hx]

private lemma norm_radialRetract_le {r : ℝ} (hr : 0 ≤ r) (x : ell2Space) :
    ‖radialRetract r x‖ ≤ r := by
  unfold radialRetract
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hr (not_le.mp hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']

private lemma norm_radialRetract_sub_le_two_mul {r : ℝ} (hr : 0 ≤ r) (x y : ell2Space) :
    ‖radialRetract r x - radialRetract r y‖ ≤ 2 * ‖x - y‖ := by
  have hgt_le : ∀ a b : ell2Space, r < ‖a‖ → ‖b‖ ≤ r →
      ‖radialRetract r a - radialRetract r b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha hb
    rw [radialRetract_eq_self_of_norm_le hb]
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hr ha
    have hrad : radialRetract r a = (r / ‖a‖) • a := by simp [radialRetract, not_le.mpr ha]
    have hdiff : radialRetract r a - a = (r / ‖a‖ - 1) • a := by rw [hrad, sub_smul, one_smul]
    have hnorm_diff : ‖radialRetract r a - a‖ = ‖a‖ - r := by
      rw [hdiff, norm_smul, Real.norm_of_nonpos (by
        have : r / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr ha.le
        linarith)]
      field_simp [ha_pos.ne']
      ring
    have h1 : ‖a‖ - r ≤ ‖a - b‖ := by linarith [norm_sub_norm_le a b]
    calc ‖radialRetract r a - b‖
        = ‖(radialRetract r a - a) + (a - b)‖ := by abel_nf
      _ ≤ ‖radialRetract r a - a‖ + ‖a - b‖ := norm_add_le _ _
      _ = (‖a‖ - r) + ‖a - b‖ := by rw [hnorm_diff]
      _ ≤ 2 * ‖a - b‖ := by linarith
  have hgt_gt : ∀ a b : ell2Space, r < ‖a‖ → r < ‖b‖ → ‖b‖ ≤ ‖a‖ →
      ‖radialRetract r a - radialRetract r b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha hb hba
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hr ha
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hr hb
    have hrad_a : radialRetract r a = (r / ‖a‖) • a := by simp [radialRetract, not_le.mpr ha]
    have hrad_b : radialRetract r b = (r / ‖b‖) • b := by simp [radialRetract, not_le.mpr hb]
    have hdecomp : radialRetract r a - radialRetract r b =
        (r / ‖a‖) • (a - b) + (r / ‖a‖ - r / ‖b‖) • b := by
      rw [hrad_a, hrad_b, smul_sub, sub_smul]; abel
    have hle1 : r / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr ha.le
    have hnonpos : r / ‖a‖ - r / ‖b‖ ≤ 0 := by
      linarith [div_le_div_of_nonneg_left hr hb_pos hba]
    have hterm2 : ‖(r / ‖a‖ - r / ‖b‖) • b‖ = (r / ‖a‖) * (‖a‖ - ‖b‖) := by
      rw [norm_smul, Real.norm_of_nonpos hnonpos]
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    calc ‖radialRetract r a - radialRetract r b‖
        ≤ ‖(r / ‖a‖) • (a - b)‖ + ‖(r / ‖a‖ - r / ‖b‖) • b‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ = (r / ‖a‖) * ‖a - b‖ + (r / ‖a‖) * (‖a‖ - ‖b‖) := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr ha_pos.le), hterm2]
      _ ≤ 1 * ‖a - b‖ + 1 * (‖a‖ - ‖b‖) := by gcongr
      _ ≤ 2 * ‖a - b‖ := by linarith [norm_sub_norm_le a b]
  by_cases hx : ‖x‖ ≤ r
  · by_cases hy : ‖y‖ ≤ r
    · rw [radialRetract_eq_self_of_norm_le hx, radialRetract_eq_self_of_norm_le hy]
      linarith [norm_nonneg (x - y)]
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact hgt_le y x (not_le.mp hy) hx
  · by_cases hy : ‖y‖ ≤ r
    · exact hgt_le x y (not_le.mp hx) hy
    · by_cases hxy : ‖y‖ ≤ ‖x‖
      · exact hgt_gt x y (not_le.mp hx) (not_le.mp hy) hxy
      · rw [norm_sub_rev, norm_sub_rev x y]
        exact hgt_gt y x (not_le.mp hy) (not_le.mp hx) (le_of_not_ge hxy)

private lemma lipschitzWith_radialRetract {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith 2 (radialRetract r) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using norm_radialRetract_sub_le_two_mul hr x y

private lemma exists_lipschitz_approx_real_of_isCompact {K : Set ell2Space} (hK : IsCompact K)
    (hKne : K.Nonempty) {u : ell2Space → ℝ} (hu : ContinuousOn u K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ≥0) (v : ell2Space → ℝ), LipschitzWith L v ∧ ∀ x ∈ K, |v x - u x| < ε := by
  obtain ⟨M₀, hM₀⟩ := (hK.image_of_continuousOn hu).isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hMbound : ∀ a ∈ K, |u a| ≤ M := fun a ha ↦ by
    have hmem : u a ∈ Metric.closedBall (0 : ℝ) M₀ := hM₀ ⟨a, ha, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_left M₀ 1)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hu) (ε / 2) (half_pos hε)
  let C : ℝ := 2 * M / δ + 1
  have hCpos : 0 < C := by positivity
  let L : ℝ≥0 := ⟨C, hCpos.le⟩
  let v : ell2Space → ℝ := fun x ↦ sInf ((fun a ↦ u a + C * dist x a) '' K)
  have hne_img : ∀ x : ell2Space, ((fun a ↦ u a + C * dist x a) '' K).Nonempty := fun x ↦
    hKne.image _
  have hbdd_img : ∀ x : ell2Space, BddBelow ((fun a ↦ u a + C * dist x a) '' K) := fun x ↦ by
    refine ⟨-M, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h1 : -M ≤ u a := neg_le_of_abs_le (hMbound a ha)
    have h2 : 0 ≤ C * dist x a := mul_nonneg hCpos.le dist_nonneg
    linarith
  have hv_lip : LipschitzWith L v := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hle : ∀ p q : ell2Space, v p - v q ≤ C * dist p q := fun p q ↦ by
      have hsub : v p - C * dist p q ≤ v q := by
        refine le_csInf (hne_img q) ?_
        rintro _ ⟨a, ha, rfl⟩
        have h1 : v p ≤ u a + C * dist p a := csInf_le (hbdd_img p) ⟨a, ha, rfl⟩
        have htri : dist p a ≤ dist p q + dist q a := dist_triangle p q a
        nlinarith [hCpos]
      linarith
    have hL : (L : ℝ) = C := rfl
    rw [hL, Real.dist_eq, abs_le]
    have h1 := hle y x
    rw [dist_comm] at h1
    exact ⟨by linarith, hle x y⟩
  refine ⟨L, v, hv_lip, fun x hx ↦ ?_⟩
  have hupper : v x ≤ u x := by
    have h1 : v x ≤ u x + C * dist x x := csInf_le (hbdd_img x) ⟨x, hx, rfl⟩
    simpa [dist_self] using h1
  have hlower : u x - ε / 2 ≤ v x := by
    refine le_csInf (hne_img x) ?_
    rintro _ ⟨a, ha, rfl⟩
    by_cases hxa : dist x a < δ
    · have hdiff := hδ_prop x hx a ha hxa
      rw [Real.dist_eq, abs_lt] at hdiff
      have hcd : 0 ≤ C * dist x a := mul_nonneg hCpos.le dist_nonneg
      linarith
    · have hge : δ ≤ dist x a := not_lt.mp hxa
      have hCδ : 2 * M ≤ C * δ := by
        have : C * δ = 2 * M + δ := by dsimp [C]; field_simp [hδ.ne']
        linarith
      have hCdist : 2 * M ≤ C * dist x a := hCδ.trans (mul_le_mul_of_nonneg_left hge hCpos.le)
      have hux : u x ≤ M := le_of_abs_le (hMbound x hx)
      have hua : -M ≤ u a := neg_le_of_abs_le (hMbound a ha)
      linarith
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

private noncomputable def truncEll2 (N : ℕ) (x : ell2Space) : ell2Space :=
  ∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)

private lemma truncEll2_apply (N : ℕ) (x : ell2Space) (k : ℕ) :
    truncEll2 N x k = if k < N then x k else 0 := by
  unfold truncEll2
  have hsum : (∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) k =
      ∑ i ∈ Finset.range N, (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (x i)) k := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum]
  by_cases hk : k < N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Pi.single_eq_of_ne (Ne.symm hbk)]
    · intro hkmem; exact absurd (Finset.mem_range.mpr hk) hkmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbk : k ≠ b := by have := Finset.mem_range.mp hb; omega
    simp [Pi.single_eq_of_ne hbk]

private lemma norm_sub_truncEll2_sq (N : ℕ) (x : ell2Space) :
    ‖x - truncEll2 N x‖ ^ 2 = ∑' k : ℕ, if k < N then (0 : ℝ) else (x k) ^ 2 := by
  rw [ell2_norm_sq_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, truncEll2_apply]
  split_ifs <;> simp

private lemma norm_truncEll2_le (N : ℕ) (x : ell2Space) : ‖truncEll2 N x‖ ≤ ‖x‖ := by
  have hsq : ‖truncEll2 N x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
    refine (ell2_summable_sq (truncEll2 N x)).tsum_le_tsum (fun k ↦ ?_) (ell2_summable_sq x)
    rw [truncEll2_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  nlinarith [norm_nonneg (truncEll2 N x), norm_nonneg x]

private lemma tendsto_norm_sub_truncEll2 (x : ell2Space) :
    Tendsto (fun N : ℕ ↦ ‖x - truncEll2 N x‖) atTop (𝓝 0) := by
  have hsum : Summable fun k : ℕ ↦ (x k) ^ 2 := ell2_summable_sq x
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, if k < N then (0 : ℝ) else (x k) ^ 2)
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, (x k) ^ 2) - ∑ k ∈ Finset.range N, (x k) ^ 2)
        atTop (𝓝 ((∑' k : ℕ, (x k) ^ 2) - ∑' k : ℕ, (x k) ^ 2)) :=
      tendsto_const_nhds.sub hsum.tendsto_sum_tsum_nat
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    have hsplit : (∑ k ∈ Finset.range N, (x k) ^ 2) +
        (∑' k : ℕ, if k < N then (0 : ℝ) else (x k) ^ 2) = ∑' k : ℕ, (x k) ^ 2 := by
      have hhead : ∑ k ∈ Finset.range N, (x k) ^ 2 =
          ∑' k : ℕ, if k < N then (x k) ^ 2 else (0 : ℝ) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk) h)]
        · intro k hk
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr h) hk)]
      have hs1 : Summable fun k : ℕ ↦ if k < N then (x k) ^ 2 else (0 : ℝ) :=
        hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      have hs2 : Summable fun k : ℕ ↦ if k < N then (0 : ℝ) else (x k) ^ 2 :=
        hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      rw [hhead, ← hs1.tsum_add hs2]
      refine tsum_congr fun k ↦ ?_
      split_ifs <;> ring
    linarith
  have hsq : Tendsto (fun N : ℕ ↦ ‖x - truncEll2 N x‖ ^ 2) atTop (𝓝 0) :=
    htail.congr fun N ↦ (norm_sub_truncEll2_sq N x).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

private lemma exists_truncEll2_approx_of_isCompact {S : Set ell2Space} (hS : IsCompact S)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ y ∈ S, ‖y - truncEll2 N y‖ < η := by
  obtain ⟨t, -, ht_cov⟩ :=
    hS.elim_nhds_subcover (fun y ↦ Metric.ball y (η / 3))
      fun y _ ↦ Metric.ball_mem_nhds y (by positivity)
  have hchoose : ∀ y : ell2Space, ∃ N : ℕ, ∀ n ≥ N, ‖y - truncEll2 n y‖ < η / 3 := fun y ↦ by
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.mp (tendsto_norm_sub_truncEll2 y)) (η / 3) (by positivity)
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn⟩
  choose Nf hNf using hchoose
  let N : ℕ := t.sup Nf
  refine ⟨N, fun y hy ↦ ?_⟩
  obtain ⟨z, hz_mem, hyz⟩ := mem_iUnion₂.mp (ht_cov hy)
  have hNge : Nf z ≤ N := Finset.le_sup (f := Nf) hz_mem
  have hz_small : ‖z - truncEll2 N z‖ < η / 3 := hNf z N hNge
  have hyz' : ‖y - z‖ < η / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hyz
  have hlin : truncEll2 N y - truncEll2 N z = truncEll2 N (y - z) := by
    ext k
    rw [lp.coeFn_sub, Pi.sub_apply, truncEll2_apply, truncEll2_apply, truncEll2_apply,
      lp.coeFn_sub, Pi.sub_apply]
    split_ifs <;> ring
  have htrunc_diff : ‖truncEll2 N y - truncEll2 N z‖ ≤ ‖y - z‖ := by
    rw [hlin]; exact norm_truncEll2_le N (y - z)
  calc ‖y - truncEll2 N y‖
      = ‖(y - z) + (z - truncEll2 N z) - (truncEll2 N y - truncEll2 N z)‖ := by abel_nf
    _ ≤ ‖(y - z) + (z - truncEll2 N z)‖ + ‖truncEll2 N y - truncEll2 N z‖ := norm_sub_le _ _
    _ ≤ ‖y - z‖ + ‖z - truncEll2 N z‖ + ‖y - z‖ := by
        linarith [norm_add_le (y - z) (z - truncEll2 N z)]
    _ < η := by linarith

private lemma exists_lipschitz_approx_ell2_of_isCompact {K : Set ell2Space} (hK : IsCompact K)
    (hKne : K.Nonempty) {h : ell2Space → ell2Space} (hh : ContinuousOn h K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℝ≥0) (g : ell2Space → ell2Space), LipschitzWith L g ∧ ∀ x ∈ K, ‖g x - h x‖ < δ := by
  obtain ⟨N, hN⟩ := exists_truncEll2_approx_of_isCompact (hK.image_of_continuousOn hh) (half_pos hδ)
  have hcoord : ∀ i : ℕ, ∃ (Li : ℝ≥0) (vi : ell2Space → ℝ),
      LipschitzWith Li vi ∧ ∀ x ∈ K, |vi x - h x i| < δ / (2 * ((N : ℝ) + 1)) := fun i ↦ by
    have hcont_i : ContinuousOn (fun x ↦ h x i) K :=
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i).continuous.comp_continuousOn hh
    exact exists_lipschitz_approx_real_of_isCompact hK hKne hcont_i (by positivity)
  choose Lf vf hLf hvf using hcoord
  let g : ell2Space → ell2Space :=
    fun x ↦ ∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (vf i x)
  have hg_lip : LipschitzWith (∑ i ∈ Finset.range N, Lf i) g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm]
    have hsub : g x - g y =
        ∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (vf i x - vf i y) := by
      dsimp [g]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext k; simp [lp.single_apply, Pi.single_apply]
    rw [hsub]
    calc ‖∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (vf i x - vf i y)‖
        ≤ ∑ i ∈ Finset.range N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (vf i x - vf i y)‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ Finset.range N, |vf i x - vf i y| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lp.norm_single (by norm_num), Real.norm_eq_abs]
      _ ≤ ∑ i ∈ Finset.range N, (Lf i : ℝ) * dist x y := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa [Real.dist_eq] using (hLf i).dist_le_mul x y
      _ = (∑ i ∈ Finset.range N, Lf i : ℝ≥0) * dist x y := by
          rw [← Finset.sum_mul]; norm_cast
  refine ⟨∑ i ∈ Finset.range N, Lf i, g, hg_lip, fun x hx ↦ ?_⟩
  have htrunc_err : ‖h x - truncEll2 N (h x)‖ < δ / 2 := hN (h x) ⟨x, hx, rfl⟩
  have hg_err : ‖g x - truncEll2 N (h x)‖ < δ / 2 := by
    have hsub : g x - truncEll2 N (h x) =
        ∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (vf i x - h x i) := by
      dsimp [g, truncEll2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext k; simp [lp.single_apply, Pi.single_apply]
    rw [hsub]
    calc ‖∑ i ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (vf i x - h x i)‖
        ≤ ∑ i ∈ Finset.range N, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (vf i x - h x i)‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ Finset.range N, |vf i x - h x i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lp.norm_single (by norm_num), Real.norm_eq_abs]
      _ ≤ ∑ _i ∈ Finset.range N, (δ / (2 * ((N : ℝ) + 1))) :=
          Finset.sum_le_sum fun i _ ↦ (hvf i x hx).le
      _ = (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) := by simp
      _ < δ / 2 := by
          have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have hrew : (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) =
              (δ / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by field_simp [hNpos.ne']
          rw [hrew]
          have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one hNpos).mpr (by linarith)
          nlinarith
  calc ‖g x - h x‖
      = ‖(g x - truncEll2 N (h x)) - (h x - truncEll2 N (h x))‖ := by abel_nf
    _ ≤ ‖g x - truncEll2 N (h x)‖ + ‖h x - truncEll2 N (h x)‖ := norm_sub_le _ _
    _ < δ := by linarith

/-- **Uniformly continuous bounded extension in $\ell_2$**: every continuous map from a compact
subset $K \subseteq \ell_2$ into the closed ball $\overline{B}(0, r) \subseteq \ell_2$ extends to
a uniformly continuous map $F : \ell_2 \to \overline{B}(0, r)$. -/
theorem exists_uniformContinuous_extension_closedBall {K : Set ell2Space} (hK : IsCompact K)
    {r : ℝ} (hr : 0 ≤ r) {f : ell2Space → ell2Space} (hf : ContinuousOn f K)
    (hfb : ∀ x ∈ K, ‖f x‖ ≤ r) :
    ∃ F : ell2Space → ell2Space,
      UniformContinuous F ∧ (∀ x, ‖F x‖ ≤ r) ∧ (∀ x ∈ K, F x = f x) := by
  by_cases hKne : K.Nonempty
  · by_cases hr0 : r = 0
    · refine ⟨fun _ ↦ 0, uniformContinuous_const, fun _ ↦ by simp [hr0], fun x hx ↦ ?_⟩
      have h0 : ‖f x‖ ≤ 0 := hr0 ▸ hfb x hx
      exact (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))).symm
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hstep : ∀ (n : ℕ) (S : ell2Space → ell2Space),
          UniformContinuous S → (∀ x ∈ K, ‖f x - S x‖ ≤ (1 / 2 : ℝ) ^ n * r) →
          ∃ g : ell2Space → ell2Space,
            UniformContinuous g ∧ (∀ x, ‖g x‖ ≤ (1 / 2 : ℝ) ^ n * r) ∧
            (∀ x ∈ K, ‖f x - (S x + g x)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * r) := by
        intro n S hSuc hSb
        let bn : ℝ := (1 / 2 : ℝ) ^ n * r
        have hbn : 0 < bn := by positivity
        obtain ⟨L, gt, hgt_lip, hgt_err⟩ := exists_lipschitz_approx_ell2_of_isCompact hK hKne
          (hf.sub hSuc.continuous.continuousOn) (by positivity : 0 < bn / 4)
        let g : ell2Space → ell2Space := fun x ↦ radialRetract bn (gt x)
        refine ⟨g, ((lipschitzWith_radialRetract hbn.le).comp hgt_lip).uniformContinuous,
          fun x ↦ norm_radialRetract_le hbn.le (gt x), fun x hx ↦ ?_⟩
        have hfix : radialRetract bn (f x - S x) = f x - S x :=
          radialRetract_eq_self_of_norm_le (hSb x hx)
        have hrew : f x - (S x + g x) = radialRetract bn (f x - S x) - radialRetract bn (gt x) := by
          rw [hfix]; dsimp [g]; abel
        rw [hrew]
        have h2 := norm_radialRetract_sub_le_two_mul hbn.le (f x - S x) (gt x)
        have herr : ‖(f x - S x) - gt x‖ < bn / 4 := by rw [norm_sub_rev]; exact hgt_err x hx
        have hpow : (1 / 2 : ℝ) ^ (n + 1) * r = bn / 2 := by dsimp [bn]; ring
        linarith
      let StepState (n : ℕ) : Type :=
        { p : (ell2Space → ell2Space) × (ell2Space → ell2Space) //
          UniformContinuous p.1 ∧ UniformContinuous p.2 ∧
          (∀ x, ‖p.1 x‖ ≤ (1 / 2 : ℝ) ^ n * r) ∧
          (∀ x ∈ K, ‖f x - p.2 x‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * r) }
      let build : (n : ℕ) → StepState n :=
        Nat.rec
          (let h := hstep 0 (fun _ ↦ 0) uniformContinuous_const (fun x hx ↦ by
            simpa using hfb x hx)
          ⟨(h.choose, h.choose), h.choose_spec.1, h.choose_spec.1, h.choose_spec.2.1,
            fun x hx ↦ by simpa using h.choose_spec.2.2 x hx⟩)
          fun n prev ↦
            let h := hstep (n + 1) prev.1.2 prev.2.2.1 prev.2.2.2.2
            ⟨(h.choose, fun x ↦ prev.1.2 x + h.choose x), h.choose_spec.1,
              prev.2.2.1.add h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩
      let P : ℕ → ell2Space → ell2Space := fun n ↦ (build n).1.2
      have hP_uc : ∀ n, UniformContinuous (P n) := fun n ↦ (build n).2.2.1
      have hP_step : ∀ n x, dist (P (n + 1) x) (P n x) ≤ (1 / 2 : ℝ) ^ (n + 1) * r := fun n x ↦ by
        rw [dist_eq_norm]
        have heq : P (n + 1) x - P n x = (build (n + 1)).1.1 x := add_sub_cancel_left _ _
        rw [heq]
        exact (build (n + 1)).2.2.2.1 x
      have hP_err : ∀ n x, x ∈ K → ‖f x - P n x‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * r :=
        fun n x hx ↦ (build n).2.2.2.2 x hx
      obtain ⟨S, hS_unif, hS_tendsto, _⟩ := exists_uniformLimit_of_geometric hrpos hP_step
      have hS_uc : UniformContinuous S :=
        hS_unif.uniformContinuous (Filter.Eventually.of_forall hP_uc).frequently
      have hS_eq : ∀ x ∈ K, S x = f x := fun x hx ↦ by
        have hto : Tendsto (fun n ↦ P n x) atTop (𝓝 (f x)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hrpos)
            (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [dist_comm, dist_eq_norm]
          have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ_of_le hn)
          have h3 : (1 / 2 : ℝ) ^ N * r < ε := (lt_div_iff₀ hrpos).mp hN
          calc ‖f x - P n x‖
              ≤ (1 / 2 : ℝ) ^ (n + 1) * r := hP_err n x hx
            _ ≤ (1 / 2 : ℝ) ^ N * r := mul_le_mul_of_nonneg_right hpow hr
            _ < ε := h3
        exact tendsto_nhds_unique (hS_tendsto x) hto
      refine ⟨fun x ↦ radialRetract r (S x),
        (lipschitzWith_radialRetract hr).uniformContinuous.comp hS_uc,
        fun x ↦ norm_radialRetract_le hr (S x),
        fun x hx ↦ by dsimp; rw [hS_eq x hx, radialRetract_eq_self_of_norm_le (hfb x hx)]⟩
  · refine ⟨fun _ ↦ 0, uniformContinuous_const, fun _ ↦ by simpa using hr, fun x hx ↦ ?_⟩
    exact absurd ⟨x, hx⟩ hKne

/-! ### 2. Coordinate Splitting and Flattening Compact Sets into a Half-Space -/

private def splitEquiv (N : ℕ) : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl k => if k < N then k else N + 2 * (k - N)
    | Sum.inr k => N + 2 * k + 1
  invFun m :=
    if m < N then Sum.inl m
    else if (m - N) % 2 = 0 then Sum.inl (N + (m - N) / 2)
    else Sum.inr ((m - N) / 2)
  left_inv x := by
    rcases x with k | k
    · dsimp
      by_cases hk : k < N
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ by omega)]
        exact congrArg Sum.inl (by omega)
    · dsimp
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact congrArg Sum.inr (by omega)
  right_inv m := by
    dsimp
    split_ifs with h1 h2
    · dsimp; rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    · dsimp; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]; omega
    · dsimp; omega

private lemma splitEquiv_inr (N k : ℕ) : splitEquiv N (Sum.inr k) = N + 2 * k + 1 := rfl

private lemma splitInl_injective (N : ℕ) : Function.Injective (fun k ↦ splitEquiv N (Sum.inl k)) :=
  (splitEquiv N).injective.comp Sum.inl_injective

private lemma splitInr_injective (N : ℕ) : Function.Injective (fun k ↦ splitEquiv N (Sum.inr k)) :=
  (splitEquiv N).injective.comp Sum.inr_injective

private noncomputable def splitFst (N : ℕ) (x : ell2Space) : ell2Space :=
  ⟨fun k ↦ x (splitEquiv N (Sum.inl k)),
    memℓp_of_summable_sq ((ell2_summable_sq x).comp_injective (splitInl_injective N))⟩

private noncomputable def splitSnd (N : ℕ) (x : ell2Space) : ell2Space :=
  ⟨fun k ↦ x (splitEquiv N (Sum.inr k)),
    memℓp_of_summable_sq ((ell2_summable_sq x).comp_injective (splitInr_injective N))⟩

private lemma splitFst_apply (N : ℕ) (x : ell2Space) (k : ℕ) :
    splitFst N x k = x (splitEquiv N (Sum.inl k)) := rfl

private lemma splitSnd_apply (N : ℕ) (x : ell2Space) (k : ℕ) :
    splitSnd N x k = x (splitEquiv N (Sum.inr k)) := rfl

private lemma memℓp_embed_of_inj {f : ℕ → ℕ} (hf : Function.Injective f) (g : ℕ → ℝ)
    (hzero : ∀ m, m ∉ Set.range f → g m = 0) (y : ell2Space) (hval : ∀ k, g (f k) = y k) :
    Memℓp g 2 ∧ ∑' m : ℕ, (g m) ^ 2 = ∑' k : ℕ, (y k) ^ 2 := by
  have hzero_sq : ∀ m, m ∉ Set.range f → (g m) ^ 2 = 0 := fun m hm ↦ by
    rw [hzero m hm, zero_pow two_ne_zero]
  have hcomp : Summable (fun k ↦ (g (f k)) ^ 2) := (ell2_summable_sq y).congr fun k ↦ by
    rw [hval k]
  have hsum : Summable (fun m ↦ (g m) ^ 2) := (Function.Injective.summable_iff hf hzero_sq).mp hcomp
  refine ⟨memℓp_of_summable_sq hsum, ?_⟩
  rw [← Function.Injective.tsum_eq hf (fun m hm ↦ by by_contra hm'; exact hm (hzero_sq m hm'))]
  refine tsum_congr fun k ↦ by rw [hval k]

private noncomputable def embedFst (N : ℕ) (y : ell2Space) : ell2Space :=
  ⟨fun m ↦ Sum.elim (⇑y) (fun _ ↦ (0 : ℝ)) ((splitEquiv N).symm m),
    (memℓp_embed_of_inj (splitInl_injective N) _
      (fun m hm ↦ by
        cases h : (splitEquiv N).symm m with
        | inl k => exact absurd ⟨k, by dsimp; rw [← h, Equiv.apply_symm_apply]⟩ hm
        | inr k => rfl)
      y (fun k ↦ by simp)).1⟩

private noncomputable def embedSnd (N : ℕ) (z : ell2Space) : ell2Space :=
  ⟨fun m ↦ Sum.elim (fun _ ↦ (0 : ℝ)) (⇑z) ((splitEquiv N).symm m),
    (memℓp_embed_of_inj (splitInr_injective N) _
      (fun m hm ↦ by
        cases h : (splitEquiv N).symm m with
        | inl k => rfl
        | inr k => exact absurd ⟨k, by dsimp; rw [← h, Equiv.apply_symm_apply]⟩ hm)
      z (fun k ↦ by simp)).1⟩

private lemma splitFst_embedFst (N : ℕ) (y : ell2Space) : splitFst N (embedFst N y) = y := by
  ext k; simp [splitFst, embedFst]

private lemma splitSnd_embedFst (N : ℕ) (y : ell2Space) : splitSnd N (embedFst N y) = 0 := by
  ext k; simp [splitSnd, embedFst]

private lemma splitFst_embedSnd (N : ℕ) (z : ell2Space) : splitFst N (embedSnd N z) = 0 := by
  ext k; simp [splitFst, embedSnd]

private lemma splitSnd_embedSnd (N : ℕ) (z : ell2Space) : splitSnd N (embedSnd N z) = z := by
  ext k; simp [splitSnd, embedSnd]

private lemma embedFst_add_embedSnd (N : ℕ) (x : ell2Space) :
    embedFst N (splitFst N x) + embedSnd N (splitSnd N x) = x := by
  ext m
  rw [lp.coeFn_add, Pi.add_apply]
  change Sum.elim (⇑(splitFst N x)) (fun _ ↦ (0 : ℝ)) ((splitEquiv N).symm m) +
    Sum.elim (fun _ ↦ (0 : ℝ)) (⇑(splitSnd N x)) ((splitEquiv N).symm m) = x m
  cases h : (splitEquiv N).symm m with
  | inl k =>
    have hm : splitEquiv N (Sum.inl k) = m := by rw [← h, Equiv.apply_symm_apply]
    simp [splitFst_apply, hm]
  | inr k =>
    have hm : splitEquiv N (Sum.inr k) = m := by rw [← h, Equiv.apply_symm_apply]
    simp [splitSnd_apply, hm]

private lemma splitFst_add (N : ℕ) (x y : ell2Space) :
    splitFst N (x + y) = splitFst N x + splitFst N y := by ext k; rfl

private lemma splitFst_sub (N : ℕ) (x y : ell2Space) :
    splitFst N (x - y) = splitFst N x - splitFst N y := by ext k; rfl

private lemma splitSnd_add (N : ℕ) (x y : ell2Space) :
    splitSnd N (x + y) = splitSnd N x + splitSnd N y := by ext k; rfl

private lemma splitSnd_sub (N : ℕ) (x y : ell2Space) :
    splitSnd N (x - y) = splitSnd N x - splitSnd N y := by ext k; rfl

private lemma embedFst_sub (N : ℕ) (x y : ell2Space) :
    embedFst N (x - y) = embedFst N x - embedFst N y := by
  ext m; rw [lp.coeFn_sub, Pi.sub_apply]
  change Sum.elim (⇑(x - y)) (fun _ ↦ (0 : ℝ)) ((splitEquiv N).symm m) =
    Sum.elim (⇑x) (fun _ ↦ (0 : ℝ)) ((splitEquiv N).symm m) -
    Sum.elim (⇑y) (fun _ ↦ (0 : ℝ)) ((splitEquiv N).symm m)
  cases (splitEquiv N).symm m with
  | inl k => exact congrFun (lp.coeFn_sub x y) k
  | inr k => simp only [Sum.elim_inr, sub_self]

private lemma embedSnd_sub (N : ℕ) (x y : ell2Space) :
    embedSnd N (x - y) = embedSnd N x - embedSnd N y := by
  ext m; rw [lp.coeFn_sub, Pi.sub_apply]
  change Sum.elim (fun _ ↦ (0 : ℝ)) (⇑(x - y)) ((splitEquiv N).symm m) =
    Sum.elim (fun _ ↦ (0 : ℝ)) (⇑x) ((splitEquiv N).symm m) -
    Sum.elim (fun _ ↦ (0 : ℝ)) (⇑y) ((splitEquiv N).symm m)
  cases (splitEquiv N).symm m with
  | inl k => simp only [Sum.elim_inl, sub_self]
  | inr k => exact congrFun (lp.coeFn_sub x y) k

private lemma embedSnd_zero (N : ℕ) : embedSnd N 0 = 0 := by
  ext m
  change Sum.elim (fun _ ↦ (0 : ℝ)) (⇑(0 : ell2Space)) ((splitEquiv N).symm m) = 0
  cases (splitEquiv N).symm m <;> rfl

private lemma norm_embedFst (N : ℕ) (y : ell2Space) : ‖embedFst N y‖ = ‖y‖ := by
  have hsq : ‖embedFst N y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
    exact (memℓp_embed_of_inj (splitInl_injective N) (⇑(embedFst N y))
      (fun m hm ↦ by
        cases h : (splitEquiv N).symm m with
        | inl k => exact absurd ⟨k, by dsimp; rw [← h, Equiv.apply_symm_apply]⟩ hm
        | inr k => simp [embedFst, h])
      y (fun k ↦ by simp [embedFst])).2
  nlinarith [norm_nonneg (embedFst N y), norm_nonneg y]

private lemma norm_embedSnd (N : ℕ) (z : ell2Space) : ‖embedSnd N z‖ = ‖z‖ := by
  have hsq : ‖embedSnd N z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
    exact (memℓp_embed_of_inj (splitInr_injective N) (⇑(embedSnd N z))
      (fun m hm ↦ by
        cases h : (splitEquiv N).symm m with
        | inl k => simp [embedSnd, h]
        | inr k => exact absurd ⟨k, by dsimp; rw [← h, Equiv.apply_symm_apply]⟩ hm)
      z (fun k ↦ by simp [embedSnd])).2
  nlinarith [norm_nonneg (embedSnd N z), norm_nonneg z]

private lemma norm_splitFst_le (N : ℕ) (x : ell2Space) : ‖splitFst N x‖ ≤ ‖x‖ := by
  have hsq : ‖splitFst N x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← norm_embedFst N (splitFst N x), ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
    refine (ell2_summable_sq (embedFst N (splitFst N x))).tsum_le_tsum (fun m ↦ ?_)
      (ell2_summable_sq x)
    change (Sum.elim (⇑(splitFst N x)) (fun _ ↦ (0 : ℝ)) ((splitEquiv N).symm m)) ^ 2 ≤ (x m) ^ 2
    cases h : (splitEquiv N).symm m with
    | inl k =>
      have hm : splitEquiv N (Sum.inl k) = m := by rw [← h, Equiv.apply_symm_apply]
      simp [splitFst_apply, hm]
    | inr k =>
      rw [Sum.elim_inr, zero_pow two_ne_zero]; exact sq_nonneg _
  nlinarith [norm_nonneg (splitFst N x), norm_nonneg x]

private lemma norm_splitSnd_le (N : ℕ) (x : ell2Space) : ‖splitSnd N x‖ ≤ ‖x‖ := by
  have hsq : ‖splitSnd N x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← norm_embedSnd N (splitSnd N x), ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
    refine (ell2_summable_sq (embedSnd N (splitSnd N x))).tsum_le_tsum (fun m ↦ ?_)
      (ell2_summable_sq x)
    change (Sum.elim (fun _ ↦ (0 : ℝ)) (⇑(splitSnd N x)) ((splitEquiv N).symm m)) ^ 2 ≤ (x m) ^ 2
    cases h : (splitEquiv N).symm m with
    | inl k =>
      rw [Sum.elim_inl, zero_pow two_ne_zero]; exact sq_nonneg _
    | inr k =>
      have hm : splitEquiv N (Sum.inr k) = m := by rw [← h, Equiv.apply_symm_apply]
      simp [splitSnd_apply, hm]
  nlinarith [norm_nonneg (splitSnd N x), norm_nonneg x]

private lemma norm_splitSnd_le_norm_sub_truncEll2 (N : ℕ) (x : ell2Space) :
    ‖splitSnd N x‖ ≤ ‖x - truncEll2 N x‖ := by
  have h : splitSnd N (x - truncEll2 N x) = splitSnd N x := by
    ext k
    rw [splitSnd_apply, lp.coeFn_sub, Pi.sub_apply, truncEll2_apply, splitEquiv_inr]
    have hge : ¬ N + 2 * k + 1 < N := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hge), sub_zero]; rfl
  rw [← h]
  exact norm_splitSnd_le N (x - truncEll2 N x)

private lemma lipschitzWith_splitFst (N : ℕ) : LipschitzWith 1 (splitFst N) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, splitFst_sub] using norm_splitFst_le N (x - y)

private lemma lipschitzWith_splitSnd (N : ℕ) : LipschitzWith 1 (splitSnd N) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, splitSnd_sub] using norm_splitSnd_le N (x - y)

private lemma lipschitzWith_embedFst (N : ℕ) : LipschitzWith 1 (embedFst N) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← embedFst_sub, norm_embedFst, NNReal.coe_one, one_mul]

private lemma lipschitzWith_embedSnd (N : ℕ) : LipschitzWith 1 (embedSnd N) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← embedSnd_sub, norm_embedSnd, NNReal.coe_one, one_mul]

private lemma dyadicPair_injective :
    Function.Injective (fun p : ℕ × ℕ ↦ 2 ^ p.1 * (2 * p.2 + 1)) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  dsimp at h
  have hk : k₁ = k₂ := by
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂ j₁ j₂
    · exact this k₂ j₂ k₁ j₁ h.symm (Ne.symm hne) (by omega)
    have hdvd : 2 ^ (k₁ + 1) ∣ 2 ^ k₁ * (2 * j₁ + 1) := by
      rw [h]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hlt) _
    have hpow : 2 ^ (k₁ + 1) = 2 ^ k₁ * 2 := by ring
    rw [hpow] at hdvd
    have h2dvd : 2 ∣ 2 * j₁ + 1 := (mul_dvd_mul_iff_left (by positivity : 2 ^ k₁ ≠ 0)).mp hdvd
    omega
  subst hk
  have hj : 2 * j₁ + 1 = 2 * j₂ + 1 := Nat.eq_of_mul_eq_mul_left (by positivity) h
  ext <;> omega

private lemma exists_linear_avoid_isCompact {W : Set ell2Space} (hW : IsCompact W) :
    ∃ G : ell2Space → ell2Space,
      (∀ x y, G (x - y) = G x - G y) ∧ (∀ x, ‖G x‖ ≤ ‖x‖) ∧ (∀ z, G z ∈ W → z = 0) := by
  classical
  have hM : ∀ m : ℕ, ∃ M : ℕ, ∀ w ∈ W, ‖w - truncEll2 M w‖ < (1 / 4 : ℝ) ^ m := fun m ↦
    exists_truncEll2_approx_of_isCompact hW (by positivity)
  choose M hM using hM
  let a : ℕ → ℕ := Nat.rec (M 0) fun t prev ↦ max (prev + 1) (M (t + 1))
  have ha_strict : StrictMono a :=
    strictMono_nat_of_lt_succ fun t ↦ lt_of_lt_of_le (Nat.lt_succ_self (a t)) (le_max_left _ _)
  have ha_ge : ∀ t, M t ≤ a t := fun t ↦ by
    cases t with
    | zero => exact le_rfl
    | succ t => exact le_max_right _ _
  let idx : ℕ × ℕ → ℕ := fun p ↦ a (2 ^ p.1 * (2 * p.2 + 1))
  have hidx_inj : Function.Injective idx := ha_strict.injective.comp dyadicPair_injective
  have hidx_ge : ∀ k j, M j ≤ idx (k, j) := fun k j ↦ by
    have hj : j ≤ 2 ^ k * (2 * j + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      calc j ≤ 1 * (2 * j + 1) := by omega
        _ ≤ 2 ^ k * (2 * j + 1) := Nat.mul_le_mul_right _ h1
    exact (ha_ge j).trans (ha_strict.monotone hj)
  let rawG (z : ell2Space) (n : ℕ) : ℝ :=
    @dite _ (∃ p : ℕ × ℕ, idx p = n) (Classical.propDecidable _)
      (fun h ↦ let p := Classical.choose h; z p.1 * (1 / 2 : ℝ) ^ (p.2 + 1)) (fun _ ↦ 0)
  have hrawG_idx : ∀ z k j, rawG z (idx (k, j)) = z k * (1 / 2 : ℝ) ^ (j + 1) := fun z k j ↦ by
    have hex : ∃ p : ℕ × ℕ, idx p = idx (k, j) := ⟨(k, j), rfl⟩
    have hch : Classical.choose hex = (k, j) := hidx_inj (Classical.choose_spec hex)
    simp [rawG, hch]
  have hrawG_sub : ∀ x y n, rawG (x - y) n = rawG x n - rawG y n := fun x y n ↦ by
    dsimp [rawG]; by_cases h : ∃ p : ℕ × ℕ, idx p = n <;> simp only [h, ↓reduceDIte] <;> ring
  have hsum_raw : ∀ z : ell2Space,
      Summable (fun n : ℕ ↦ (rawG z n) ^ 2) ∧ ∑' n : ℕ, (rawG z n) ^ 2 ≤ ‖z‖ ^ 2 := by
    intro z
    have hz_sum : Summable (fun k : ℕ ↦ (z k) ^ 2) := ell2_summable_sq z
    have hpow_eq :
        ∀ j : ℕ, ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := fun j ↦ by
      rw [← pow_mul, mul_comm, pow_mul, pow_succ']; norm_num
    have hgeom : Summable (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) :=
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 4 : ℝ)).congr fun j ↦ (hpow_eq j).symm
    have hgeom_le : ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 ≤ 1 := by
      rw [funext hpow_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hprod : Summable (fun p : ℕ × ℕ ↦ (z p.1) ^ 2 * ((1 / 2 : ℝ) ^ (p.2 + 1)) ^ 2) :=
      hz_sum.mul_of_nonneg hgeom (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    have hpair_sum : Summable (fun p : ℕ × ℕ ↦ (rawG z (idx p)) ^ 2) :=
      hprod.congr fun p ↦ by rw [hrawG_idx]; ring
    have hzero : ∀ n, n ∉ Set.range idx → (rawG z n) ^ 2 = 0 := fun n hn ↦ by
      have h0 : rawG z n = 0 := by
        dsimp [rawG]
        exact dite_eq_right_iff.mpr fun h ↦ absurd (by simpa [Set.mem_range] using h) hn
      rw [h0, zero_pow two_ne_zero]
    have hnsum : Summable (fun n : ℕ ↦ (rawG z n) ^ 2) :=
      (Function.Injective.summable_iff hidx_inj hzero).mp hpair_sum
    refine ⟨hnsum, ?_⟩
    rw [← Function.Injective.tsum_eq hidx_inj
      (fun n hn ↦ by by_contra hn'; exact hn (hzero n hn'))]
    refine hpair_sum.tsum_le_of_sum_le fun s ↦ ?_
    let S₁ := s.image Prod.fst; let S₂ := s.image Prod.snd
    calc ∑ p ∈ s, (rawG z (idx p)) ^ 2
        ≤ ∑ p ∈ S₁ ×ˢ S₂, (z p.1) ^ 2 * ((1 / 2 : ℝ) ^ (p.2 + 1)) ^ 2 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
            (fun _ _ _ ↦ sq_nonneg _)).trans_eq
            (Finset.sum_congr rfl fun p _ ↦ by rw [hrawG_idx]; ring)
      _ = (∑ k ∈ S₁, (z k) ^ 2) * (∑ j ∈ S₂, ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ (∑' k, (z k) ^ 2) * (∑' j, ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) :=
          mul_le_mul (hz_sum.sum_le_tsum S₁ fun _ _ ↦ sq_nonneg _)
            (hgeom.sum_le_tsum S₂ fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
      _ ≤ ‖z‖ ^ 2 := by
          rw [← ell2_norm_sq_eq_tsum z]; exact mul_le_of_le_one_right (sq_nonneg _) hgeom_le
  let G : ell2Space → ell2Space := fun z ↦ ⟨rawG z, memℓp_of_summable_sq (hsum_raw z).1⟩
  refine ⟨G, fun x y ↦ by ext n; exact hrawG_sub x y n, fun z ↦ ?_, fun z hzW ↦ ?_⟩
  · have hsq : ‖G z‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [ell2_norm_sq_eq_tsum]; exact (hsum_raw z).2
    nlinarith [norm_nonneg (G z), norm_nonneg z]
  · ext k
    rw [lp.coeFn_zero, Pi.zero_apply]
    by_contra hzk
    have hpos : 0 < |z k| / 2 := div_pos (abs_pos.mpr hzk) two_pos
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    have hbound : |G z (idx (k, j))| < (1 / 4 : ℝ) ^ j := by
      have hge : ¬ idx (k, j) < M j := not_lt.mpr (hidx_ge k j)
      have hcoord_eq : (G z - truncEll2 (M j) (G z)) (idx (k, j)) = G z (idx (k, j)) := by
        rw [lp.coeFn_sub, Pi.sub_apply, truncEll2_apply]
        simp only [hge, ↓reduceIte, sub_zero]
      have hle : |G z (idx (k, j))| ≤ ‖G z - truncEll2 (M j) (G z)‖ := by
        rw [← hcoord_eq, ← Real.norm_eq_abs]
        exact lp.norm_apply_le_norm (by norm_num) (G z - truncEll2 (M j) (G z)) (idx (k, j))
      exact lt_of_le_of_lt hle (hM j (G z) hzW)
    have hval : |G z (idx (k, j))| = |z k| * (1 / 2 : ℝ) ^ (j + 1) := by
      change |rawG z (idx (k, j))| = _
      rw [hrawG_idx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1))]
    rw [hval] at hbound
    have hpow_eq : (1 / 4 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by
      rw [← mul_pow]; norm_num
    have hpow2 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by ring
    rw [hpow_eq, hpow2] at hbound
    have hjp : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    nlinarith

private noncomputable def fstShearHomeomorph (N : ℕ) (u : ell2Space → ell2Space)
    (hu : Continuous u) : ell2Space ≃ₜ ell2Space where
  toFun x := x + embedFst N (u (splitSnd N x))
  invFun x := x - embedFst N (u (splitSnd N x))
  left_inv x := by dsimp; rw [splitSnd_add, splitSnd_embedFst, add_zero, add_sub_cancel_right]
  right_inv x := by dsimp; rw [splitSnd_sub, splitSnd_embedFst, sub_zero, sub_add_cancel]
  continuous_toFun := continuous_id.add
    ((lipschitzWith_embedFst N).continuous.comp (hu.comp (lipschitzWith_splitSnd N).continuous))
  continuous_invFun := continuous_id.sub
    ((lipschitzWith_embedFst N).continuous.comp (hu.comp (lipschitzWith_splitSnd N).continuous))

private noncomputable def sndShearHomeomorph (N : ℕ) (v : ell2Space → ell2Space)
    (hv : Continuous v) : ell2Space ≃ₜ ell2Space where
  toFun x := x + embedSnd N (v (splitFst N x))
  invFun x := x - embedSnd N (v (splitFst N x))
  left_inv x := by dsimp; rw [splitFst_add, splitFst_embedSnd, add_zero, add_sub_cancel_right]
  right_inv x := by dsimp; rw [splitFst_sub, splitFst_embedSnd, sub_zero, sub_add_cancel]
  continuous_toFun := continuous_id.add
    ((lipschitzWith_embedSnd N).continuous.comp (hv.comp (lipschitzWith_splitFst N).continuous))
  continuous_invFun := continuous_id.sub
    ((lipschitzWith_embedSnd N).continuous.comp (hv.comp (lipschitzWith_splitFst N).continuous))

private lemma uniformContinuous_fstShear {N : ℕ} {u : ell2Space → ell2Space}
    (hu : UniformContinuous u) :
    UniformContinuous (fstShearHomeomorph N u hu.continuous) ∧
      UniformContinuous (fstShearHomeomorph N u hu.continuous).symm := by
  have hcomp : UniformContinuous (fun x ↦ embedFst N (u (splitSnd N x))) :=
    (lipschitzWith_embedFst N).uniformContinuous.comp
      (hu.comp (lipschitzWith_splitSnd N).uniformContinuous)
  exact ⟨uniformContinuous_id.add hcomp, uniformContinuous_id.sub hcomp⟩

private lemma uniformContinuous_sndShear {N : ℕ} {v : ell2Space → ell2Space}
    (hv : UniformContinuous v) :
    UniformContinuous (sndShearHomeomorph N v hv.continuous) ∧
      UniformContinuous (sndShearHomeomorph N v hv.continuous).symm := by
  have hcomp : UniformContinuous (fun x ↦ embedSnd N (v (splitFst N x))) :=
    (lipschitzWith_embedSnd N).uniformContinuous.comp
      (hv.comp (lipschitzWith_splitFst N).uniformContinuous)
  exact ⟨uniformContinuous_id.add hcomp, uniformContinuous_id.sub hcomp⟩

/-- **Controlled flattening of a compact subset of $\ell_2$**: for every compact
$K \subseteq \ell_2$ and $\delta > 0$, there exist $N \in \mathbb{N}$ and a uniform homeomorphism
$\Phi : \ell_2 \simeq_t \ell_2$ moving points by at most $2\delta$ such that every point of
$\Phi(K)$ has vanishing odd-tail coordinates `N + 2 * k + 1`. -/
theorem exists_uniformHomeomorph_into_fst_of_isCompact {K : Set ell2Space} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (Φ : ell2Space ≃ₜ ell2Space),
      UniformContinuous Φ ∧ UniformContinuous Φ.symm ∧
      (∀ x, dist (Φ x) x ≤ 2 * δ) ∧
      (∀ x ∈ K, ∀ k : ℕ, Φ x (N + 2 * k + 1) = 0) := by
  classical
  obtain ⟨N, hN⟩ := exists_truncEll2_approx_of_isCompact hK hδ
  have hK_snd : ∀ x ∈ K, ‖splitSnd N x‖ < δ := fun x hx ↦
    lt_of_le_of_lt (norm_splitSnd_le_norm_sub_truncEll2 N x) (hN x hx)
  let K₁ : Set ell2Space := splitFst N '' K
  have hK₁ : IsCompact K₁ := hK.image (lipschitzWith_splitFst N).continuous
  let W : Set ell2Space := (fun p : ell2Space × ell2Space ↦ p.1 - p.2) '' (K₁ ×ˢ K₁)
  have hW : IsCompact W := (hK₁.prod hK₁).image continuous_sub
  obtain ⟨G, hG_sub, hG_norm, hG_avoid⟩ := exists_linear_avoid_isCompact hW
  have hG_lip : LipschitzWith 1 G := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, hG_sub] using hG_norm (x - y)
  let u : ell2Space → ell2Space := fun z ↦ G (radialRetract δ z)
  have hu_uc : UniformContinuous u :=
    (hG_lip.comp (lipschitzWith_radialRetract hδ.le)).uniformContinuous
  let Φ₁ : ell2Space ≃ₜ ell2Space := fstShearHomeomorph N u hu_uc.continuous
  have hΦ₁_uc := uniformContinuous_fstShear (N := N) hu_uc
  have hΦ₁_move : ∀ x, dist (Φ₁ x) x ≤ δ := fun x ↦ by
    rw [dist_eq_norm]
    change ‖x + embedFst N (u (splitSnd N x)) - x‖ ≤ δ
    rw [add_sub_cancel_left, norm_embedFst]
    exact (hG_norm _).trans (norm_radialRetract_le hδ.le _)
  let K' : Set ell2Space := Φ₁ '' K
  have hK' : IsCompact K' := hK.image Φ₁.continuous
  have hinj_K' : Set.InjOn (splitFst N) K' := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    have hf1 : splitFst N (Φ₁ x₁) = splitFst N x₁ + G (splitSnd N x₁) := by
      change splitFst N (x₁ + embedFst N (G (radialRetract δ (splitSnd N x₁)))) = _
      rw [splitFst_add, splitFst_embedFst, radialRetract_eq_self_of_norm_le (hK_snd x₁ hx₁).le]
    have hf2 : splitFst N (Φ₁ x₂) = splitFst N x₂ + G (splitSnd N x₂) := by
      change splitFst N (x₂ + embedFst N (G (radialRetract δ (splitSnd N x₂)))) = _
      rw [splitFst_add, splitFst_embedFst, radialRetract_eq_self_of_norm_le (hK_snd x₂ hx₂).le]
    rw [hf1, hf2] at heq
    have hGeq : G (splitSnd N x₁ - splitSnd N x₂) = splitFst N x₂ - splitFst N x₁ := by
      rw [hG_sub]
      have h1 : splitFst N x₁ + G (splitSnd N x₁) - G (splitSnd N x₂) = splitFst N x₂ := by
        rw [heq, add_sub_cancel_right]
      calc G (splitSnd N x₁) - G (splitSnd N x₂)
          = (splitFst N x₁ + G (splitSnd N x₁) - G (splitSnd N x₂)) - splitFst N x₁ := by abel
        _ = splitFst N x₂ - splitFst N x₁ := by rw [h1]
    have hmemW : G (splitSnd N x₁ - splitSnd N x₂) ∈ W := by
      rw [hGeq]
      exact ⟨(splitFst N x₂, splitFst N x₁), ⟨⟨x₂, hx₂, rfl⟩, ⟨x₁, hx₁, rfl⟩⟩, rfl⟩
    have hsnd_eq : splitSnd N x₁ = splitSnd N x₂ := sub_eq_zero.mp (hG_avoid _ hmemW)
    have hfst_eq : splitFst N x₁ = splitFst N x₂ := by
      rw [hsnd_eq] at heq; exact add_right_cancel heq
    have hx_eq : x₁ = x₂ := by
      rw [← embedFst_add_embedSnd N x₁, ← embedFst_add_embedSnd N x₂, hfst_eq, hsnd_eq]
    rw [hx_eq]
  let L : Set ell2Space := splitFst N '' K'
  have hL : IsCompact L := hK'.image (lipschitzWith_splitFst N).continuous
  have : CompactSpace ↥K' := isCompact_iff_compactSpace.mp hK'
  let projMap : ↥K' → ↥L := fun x ↦ ⟨splitFst N x.1, ⟨x.1, x.2, rfl⟩⟩
  have hproj_bij : Function.Bijective projMap :=
    ⟨fun a b h ↦ Subtype.ext (hinj_K' a.2 b.2 (congrArg Subtype.val h)),
     fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let projHomeo : ↥K' ≃ₜ ↥L :=
    ((lipschitzWith_splitFst N).continuous.comp continuous_subtype_val).subtype_mk _
      |>.homeoOfEquivCompactToT2 (f := Equiv.ofBijective projMap hproj_bij)
  let graphMap : ell2Space → ell2Space := fun y ↦
    if hy : y ∈ L then -splitSnd N (projHomeo.symm ⟨y, hy⟩).1 else 0
  have hgraph_cont : ContinuousOn graphMap L := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous (fun y : ↥L ↦ -splitSnd N (projHomeo.symm y).1) :=
      ((lipschitzWith_splitSnd N).continuous.comp
        (continuous_subtype_val.comp projHomeo.symm.continuous)).neg
    exact hsub.congr fun y ↦ by simp [Set.domRestrict, graphMap, y.2]
  have hgraph_bound : ∀ y ∈ L, ‖graphMap y‖ ≤ δ := fun y hy ↦ by
    have heq : graphMap y = -splitSnd N (projHomeo.symm ⟨y, hy⟩).1 := by simp [graphMap, hy]
    rw [heq, norm_neg]
    obtain ⟨x, hxK, hx_eq⟩ := (projHomeo.symm ⟨y, hy⟩).2
    rw [← hx_eq]
    have hsnd : splitSnd N (Φ₁ x) = splitSnd N x := by
      change splitSnd N (x + embedFst N (u (splitSnd N x))) = splitSnd N x
      rw [splitSnd_add, splitSnd_embedFst, add_zero]
    rw [hsnd]; exact (hK_snd x hxK).le
  obtain ⟨F, hF_uc, hF_bound, hF_ext⟩ :=
    exists_uniformContinuous_extension_closedBall hL hδ.le hgraph_cont hgraph_bound
  let Φ₂ : ell2Space ≃ₜ ell2Space := sndShearHomeomorph N F hF_uc.continuous
  have hΦ₂_uc := uniformContinuous_sndShear (N := N) hF_uc
  have hΦ₂_move : ∀ x, dist (Φ₂ x) x ≤ δ := fun x ↦ by
    rw [dist_eq_norm]
    change ‖x + embedSnd N (F (splitFst N x)) - x‖ ≤ δ
    rw [add_sub_cancel_left, norm_embedSnd]; exact hF_bound _
  let Φ : ell2Space ≃ₜ ell2Space := Φ₁.trans Φ₂
  refine ⟨N, Φ, hΦ₂_uc.1.comp hΦ₁_uc.1, hΦ₁_uc.2.comp hΦ₂_uc.2, fun x ↦ ?_, fun x hx k ↦ ?_⟩
  · calc dist (Φ x) x
        ≤ dist (Φ₂ (Φ₁ x)) (Φ₁ x) + dist (Φ₁ x) x := dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add (hΦ₂_move (Φ₁ x)) (hΦ₁_move x)
      _ = 2 * δ := by ring
  · have hx' : Φ₁ x ∈ K' := ⟨x, hx, rfl⟩
    have hyL : splitFst N (Φ₁ x) ∈ L := ⟨Φ₁ x, hx', rfl⟩
    have hinv : projHomeo.symm ⟨splitFst N (Φ₁ x), hyL⟩ = ⟨Φ₁ x, hx'⟩ :=
      projHomeo.symm_apply_apply ⟨Φ₁ x, hx'⟩
    have hFval : F (splitFst N (Φ₁ x)) = -splitSnd N (Φ₁ x) := by
      rw [hF_ext _ hyL]
      simp only [graphMap, hyL, ↓reduceDIte, hinv]
    have hsnd0 : splitSnd N (Φ x) = 0 := by
      change splitSnd N (Φ₁ x + embedSnd N (F (splitFst N (Φ₁ x)))) = 0
      rw [splitSnd_add, splitSnd_embedSnd, hFval, add_neg_cancel]
    have hcoord := congrArg (fun v : ell2Space ↦ v k) hsnd0
    simpa [splitSnd_apply, splitEquiv_inr] using hcoord

/-! ### 3. Anderson's $\varepsilon$-Controlled Uniform Homeomorphism Extension -/

private lemma exists_klee_threeShear_extend (N : ℕ) {L₁ L₂ : Set ell2Space}
    (hL₁ : IsCompact L₁) (hL₂ : IsCompact L₂) (ht : ↥L₁ ≃ₜ ↥L₂) {η : ℝ} (hη : 0 < η)
    (hht_move : ∀ y : ↥L₁, ‖(ht y).1 - y.1‖ ≤ η) :
    ∃ Ψ : ell2Space ≃ₜ ell2Space,
      UniformContinuous Ψ ∧ UniformContinuous Ψ.symm ∧
      (∀ y : ↥L₁, Ψ (embedFst N y.1) = embedFst N (ht y).1) ∧
      (∀ x : ell2Space, dist (Ψ x) x ≤ 3 * η) := by
  classical
  let d₁ : ell2Space → ell2Space := fun y ↦ if hy : y ∈ L₁ then (ht ⟨y, hy⟩).1 - y else 0
  have hd₁_cont : ContinuousOn d₁ L₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_subtype_val.comp ht.continuous).sub continuous_subtype_val).congr
      fun y ↦ by simp [Set.domRestrict, d₁, y.2]
  have hd₁_bound : ∀ y ∈ L₁, ‖d₁ y‖ ≤ η := fun y hy ↦ by
    have heq : d₁ y = (ht ⟨y, hy⟩).1 - y := by simp [d₁, hy]
    rw [heq]; exact hht_move ⟨y, hy⟩
  obtain ⟨f₁, hf₁_uc, hf₁_bound, hf₁_ext⟩ :=
    exists_uniformContinuous_extension_closedBall hL₁ hη.le hd₁_cont hd₁_bound
  let d₂ : ell2Space → ell2Space := fun y' ↦ if hy' : y' ∈ L₂ then (ht.symm ⟨y', hy'⟩).1 - y' else 0
  have hd₂_cont : ContinuousOn d₂ L₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_subtype_val.comp ht.symm.continuous).sub continuous_subtype_val).congr
      fun y' ↦ by simp [Set.domRestrict, d₂, y'.2]
  have hd₂_bound : ∀ y' ∈ L₂, ‖d₂ y'‖ ≤ η := fun y' hy' ↦ by
    have heq : d₂ y' = (ht.symm ⟨y', hy'⟩).1 - y' := by simp [d₂, hy']
    rw [heq]
    have h1 := hht_move (ht.symm ⟨y', hy'⟩)
    rw [ht.apply_symm_apply] at h1
    simpa [norm_sub_rev] using h1
  obtain ⟨g₁, hg₁_uc, hg₁_bound, hg₁_ext⟩ :=
    exists_uniformContinuous_extension_closedBall hL₂ hη.le hd₂_cont hd₂_bound
  let Ψ₁ : ell2Space ≃ₜ ell2Space := sndShearHomeomorph N f₁ hf₁_uc.continuous
  let Ψ₂ : ell2Space ≃ₜ ell2Space :=
    fstShearHomeomorph N (radialRetract η) (lipschitzWith_radialRetract hη.le).continuous
  let Ψ₃ : ell2Space ≃ₜ ell2Space := sndShearHomeomorph N g₁ hg₁_uc.continuous
  have hΨ₁_uc := uniformContinuous_sndShear (N := N) hf₁_uc
  have hΨ₂_uc := uniformContinuous_fstShear (N := N)
    (lipschitzWith_radialRetract hη.le).uniformContinuous
  have hΨ₃_uc := uniformContinuous_sndShear (N := N) hg₁_uc
  have hΨ₁_move : ∀ x, dist (Ψ₁ x) x ≤ η := fun x ↦ by
    rw [dist_eq_norm]; change ‖x + embedSnd N (f₁ (splitFst N x)) - x‖ ≤ η
    rw [add_sub_cancel_left, norm_embedSnd]; exact hf₁_bound _
  have hΨ₂_move : ∀ x, dist (Ψ₂ x) x ≤ η := fun x ↦ by
    rw [dist_eq_norm]; change ‖x + embedFst N (radialRetract η (splitSnd N x)) - x‖ ≤ η
    rw [add_sub_cancel_left, norm_embedFst]; exact norm_radialRetract_le hη.le _
  have hΨ₃_move : ∀ x, dist (Ψ₃ x) x ≤ η := fun x ↦ by
    rw [dist_eq_norm]; change ‖x + embedSnd N (g₁ (splitFst N x)) - x‖ ≤ η
    rw [add_sub_cancel_left, norm_embedSnd]; exact hg₁_bound _
  let Ψ : ell2Space ≃ₜ ell2Space := (Ψ₁.trans Ψ₂).trans Ψ₃
  refine ⟨Ψ, hΨ₃_uc.1.comp (hΨ₂_uc.1.comp hΨ₁_uc.1), hΨ₁_uc.2.comp (hΨ₂_uc.2.comp hΨ₃_uc.2),
    ?_, ?_⟩
  · intro y
    have hΨ₁_val : Ψ₁ (embedFst N y.1) = embedFst N y.1 + embedSnd N ((ht y).1 - y.1) := by
      change embedFst N y.1 + embedSnd N (f₁ (splitFst N (embedFst N y.1))) = _
      rw [splitFst_embedFst, hf₁_ext y.1 y.2]; simp [d₁, y.2]
    have hΨ₂_val :
        Ψ₂ (Ψ₁ (embedFst N y.1)) = embedFst N (ht y).1 + embedSnd N ((ht y).1 - y.1) := by
      change Ψ₁ (embedFst N y.1) +
        embedFst N (radialRetract η (splitSnd N (Ψ₁ (embedFst N y.1)))) = _
      rw [hΨ₁_val, splitSnd_add, splitSnd_embedFst, splitSnd_embedSnd, zero_add,
        radialRetract_eq_self_of_norm_le (hht_move y)]
      have hadd : embedFst N y.1 + embedFst N ((ht y).1 - y.1) = embedFst N (ht y).1 := by
        rw [embedFst_sub]; abel
      calc embedFst N y.1 + embedSnd N ((ht y).1 - y.1) + embedFst N ((ht y).1 - y.1)
          = (embedFst N y.1 + embedFst N ((ht y).1 - y.1)) + embedSnd N ((ht y).1 - y.1) := by abel
        _ = embedFst N (ht y).1 + embedSnd N ((ht y).1 - y.1) := by rw [hadd]
    change Ψ₂ (Ψ₁ (embedFst N y.1)) + embedSnd N (g₁ (splitFst N (Ψ₂ (Ψ₁ (embedFst N y.1))))) = _
    rw [hΨ₂_val, splitFst_add, splitFst_embedFst, splitFst_embedSnd, add_zero,
      hg₁_ext (ht y).1 (ht y).2]
    have hg2 : d₂ (ht y).1 = y.1 - (ht y).1 := by have hhy := (ht y).2; simp [d₂, hhy]
    rw [hg2]
    have hsub0 : embedSnd N ((ht y).1 - y.1) + embedSnd N (y.1 - (ht y).1) = 0 := by
      rw [embedSnd_sub, embedSnd_sub]; abel
    rw [add_assoc, hsub0, add_zero]
  · intro x
    change dist (Ψ₃ (Ψ₂ (Ψ₁ x))) x ≤ 3 * η
    have t1 := dist_triangle (Ψ₃ (Ψ₂ (Ψ₁ x))) (Ψ₂ (Ψ₁ x)) x
    have t2 := dist_triangle (Ψ₂ (Ψ₁ x)) (Ψ₁ x) x
    linarith [hΨ₃_move (Ψ₂ (Ψ₁ x)), hΨ₂_move (Ψ₁ x), hΨ₁_move x]

/-- **Anderson's $\varepsilon$-controlled uniform homeomorphism extension theorem**: any
$\varepsilon$-small homeomorphism $h : K_1 \simeq_t K_2$ between compact subsets of $\ell_2$
extends to a uniform homeomorphism $H : \ell_2 \simeq_t \ell_2$ moving every point by at most
$4\varepsilon$. -/
theorem exists_uniformHomeomorph_extend_of_isCompact {K₁ K₂ : Set ell2Space}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (h : ↥K₁ ≃ₜ ↥K₂) {ε : ℝ} (hε : 0 < ε)
    (hmove : ∀ x : ↥K₁, dist (h x : ell2Space) x.1 < ε) :
    ∃ H : ell2Space ≃ₜ ell2Space,
      UniformContinuous H ∧ UniformContinuous H.symm ∧
      (∀ x : ↥K₁, H x.1 = (h x).1) ∧
      (∀ x : ell2Space, dist (H x) x ≤ 4 * ε) := by
  let δ : ℝ := ε / 16
  have hδ : 0 < δ := by positivity
  obtain ⟨N, Φ, hΦ_uc, hΦs_uc, hΦ_move, hΦ_flat⟩ :=
    exists_uniformHomeomorph_into_fst_of_isCompact (hK₁.union hK₂) hδ
  have hΦ_embed : ∀ x ∈ K₁ ∪ K₂, embedFst N (splitFst N (Φ x)) = Φ x := fun x hx ↦ by
    have hsnd : splitSnd N (Φ x) = 0 := by ext k; exact hΦ_flat x hx k
    have heq := embedFst_add_embedSnd N (Φ x)
    rw [hsnd, embedSnd_zero, add_zero] at heq; exact heq
  have hΦs_move : ∀ y, dist (Φ.symm y) y ≤ 2 * δ := fun y ↦ by
    simpa [dist_comm] using hΦ_move (Φ.symm y)
  let L₁ : Set ell2Space := splitFst N '' (Φ '' K₁)
  let L₂ : Set ell2Space := splitFst N '' (Φ '' K₂)
  have hL₁ : IsCompact L₁ := (hK₁.image Φ.continuous).image (lipschitzWith_splitFst N).continuous
  have hL₂ : IsCompact L₂ := (hK₂.image Φ.continuous).image (lipschitzWith_splitFst N).continuous
  have hinv₁ : ∀ y : ↥L₁, Φ.symm (embedFst N y.1) ∈ K₁ := fun y ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := y.2
    rw [← hy, hΦ_embed x (Or.inl hx), Φ.symm_apply_apply]; exact hx
  have hinv₂ : ∀ y : ↥L₂, Φ.symm (embedFst N y.1) ∈ K₂ := fun y ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := y.2
    rw [← hy, hΦ_embed x (Or.inr hx), Φ.symm_apply_apply]; exact hx
  let e₁ : ↥K₁ ≃ₜ ↥L₁ :=
    { toFun := fun x ↦ ⟨splitFst N (Φ x.1), ⟨Φ x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨Φ.symm (embedFst N y.1), hinv₁ y⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp; rw [hΦ_embed x.1 (Or.inl x.2), Φ.symm_apply_apply])
      right_inv := fun y ↦ Subtype.ext (by dsimp; rw [Φ.apply_symm_apply, splitFst_embedFst])
      continuous_toFun :=
        ((lipschitzWith_splitFst N).continuous.comp (Φ.continuous.comp continuous_subtype_val))
          |>.subtype_mk (fun x ↦ ⟨Φ x.1, ⟨x.1, x.2, rfl⟩, rfl⟩)
      continuous_invFun :=
        (Φ.symm.continuous.comp ((lipschitzWith_embedFst N).continuous.comp continuous_subtype_val))
          |>.subtype_mk hinv₁ }
  let e₂ : ↥K₂ ≃ₜ ↥L₂ :=
    { toFun := fun x ↦ ⟨splitFst N (Φ x.1), ⟨Φ x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨Φ.symm (embedFst N y.1), hinv₂ y⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp; rw [hΦ_embed x.1 (Or.inr x.2), Φ.symm_apply_apply])
      right_inv := fun y ↦ Subtype.ext (by dsimp; rw [Φ.apply_symm_apply, splitFst_embedFst])
      continuous_toFun :=
        ((lipschitzWith_splitFst N).continuous.comp (Φ.continuous.comp continuous_subtype_val))
          |>.subtype_mk (fun x ↦ ⟨Φ x.1, ⟨x.1, x.2, rfl⟩, rfl⟩)
      continuous_invFun :=
        (Φ.symm.continuous.comp ((lipschitzWith_embedFst N).continuous.comp continuous_subtype_val))
          |>.subtype_mk hinv₂ }
  let ht : ↥L₁ ≃ₜ ↥L₂ := (e₁.symm.trans h).trans e₂
  let η : ℝ := 5 / 4 * ε
  have hη : 0 < η := by positivity
  have hht_move : ∀ y : ↥L₁, ‖(ht y).1 - y.1‖ ≤ η := fun y ↦ by
    let x : ↥K₁ := e₁.symm y
    have hty : (ht y).1 = splitFst N (Φ (h x).1) := rfl
    have hy1 : y.1 = splitFst N (Φ x.1) := congrArg Subtype.val (e₁.apply_symm_apply y).symm
    rw [hty, hy1, ← splitFst_sub]
    calc ‖splitFst N (Φ (h x).1 - Φ x.1)‖
        ≤ ‖Φ (h x).1 - Φ x.1‖ := norm_splitFst_le N _
      _ = dist (Φ (h x).1) (Φ x.1) := (dist_eq_norm _ _).symm
      _ ≤ dist (Φ (h x).1) (h x).1 + dist (h x).1 (Φ x.1) := dist_triangle _ _ _
      _ ≤ dist (Φ (h x).1) (h x).1 + (dist (h x).1 x.1 + dist x.1 (Φ x.1)) := by
          linarith [dist_triangle (h x).1 x.1 (Φ x.1)]
      _ ≤ 2 * δ + (ε + 2 * δ) := by
          have h1 := hΦ_move (h x).1
          have h2 := (hmove x).le
          have h3 : dist x.1 (Φ x.1) ≤ 2 * δ := by rw [dist_comm]; exact hΦ_move x.1
          linarith
      _ = η := by dsimp [η, δ]; ring
  obtain ⟨Ψ, hΨ_uc, hΨs_uc, hΨ_ext, hΨ_move⟩ :=
    exists_klee_threeShear_extend N hL₁ hL₂ ht hη hht_move
  let H : ell2Space ≃ₜ ell2Space := (Φ.trans Ψ).trans Φ.symm
  refine ⟨H, hΦs_uc.comp (hΨ_uc.comp hΦ_uc), hΦs_uc.comp (hΨs_uc.comp hΦ_uc), ?_, ?_⟩
  · intro x
    let y : ↥L₁ := e₁ x
    have hΦx : Φ x.1 = embedFst N y.1 := (hΦ_embed x.1 (Or.inl x.2)).symm
    have hhty : embedFst N (ht y).1 = Φ (h x).1 := by
      have h1 : (ht y).1 = splitFst N (Φ (h x).1) := by
        change (e₂ (h (e₁.symm (e₁ x)))).1 = _
        rw [e₁.symm_apply_apply]; rfl
      rw [h1, hΦ_embed (h x).1 (Or.inr (h x).2)]
    change Φ.symm (Ψ (Φ x.1)) = (h x).1
    rw [hΦx, hΨ_ext y, hhty, Φ.symm_apply_apply]
  · intro x
    change dist (Φ.symm (Ψ (Φ x))) x ≤ 4 * ε
    have t1 := dist_triangle (Φ.symm (Ψ (Φ x))) (Ψ (Φ x)) x
    have t2 := dist_triangle (Ψ (Φ x)) (Φ x) x
    have h1 := hΦs_move (Ψ (Φ x))
    have h2 := hΨ_move (Φ x)
    have h3 := hΦ_move x
    dsimp [δ, η] at h1 h2 h3
    linarith

/-! ### 4. Bessaga–Pełczyński Uniqueness of Compact-Absorbing Sets -/

/-- A subset $A \subseteq \ell_2$ is *compact-absorbing* if it is $\sigma$-compact and for every
compact $K \subseteq \ell_2$, closed $B \subseteq K$ with $B \subseteq A$, and $\varepsilon > 0$,
there exists a continuous injection $e : K \to \ell_2$ into $A$ fixing $B$ pointwise within
$\varepsilon$ of the inclusion. -/
def IsCompactAbsorbingSet (A : Set ell2Space) : Prop :=
  IsSigmaCompact A ∧
    ∀ (K B : Set ell2Space), IsCompact K → IsClosed B → B ⊆ K → B ⊆ A →
      ∀ ε : ℝ, 0 < ε →
        ∃ e : ↥K → ell2Space,
          Continuous e ∧ Function.Injective e ∧ Set.range e ⊆ A ∧
            (∀ x : ↥K, x.1 ∈ B → e x = x.1) ∧
            (∀ x : ↥K, dist (e x) x.1 < ε)

/-- Definitional characterization of
`PaperLib.Topology.InfiniteDimensionalManifolds.IsCompactAbsorbingSet`. -/
lemma isCompactAbsorbingSet_iff (A : Set ell2Space) :
    IsCompactAbsorbingSet A ↔
      IsSigmaCompact A ∧
        ∀ (K B : Set ell2Space), IsCompact K → IsClosed B → B ⊆ K → B ⊆ A →
          ∀ ε : ℝ, 0 < ε →
            ∃ e : ↥K → ell2Space,
              Continuous e ∧ Function.Injective e ∧ Set.range e ⊆ A ∧
                (∀ x : ↥K, x.1 ∈ B → e x = x.1) ∧
                (∀ x : ↥K, dist (e x) x.1 < ε) := Iff.rfl

private structure BackForthState (A B : Set ell2Space) where
  H : ell2Space ≃ₜ ell2Space
  hH_uc : UniformContinuous H
  hHs_uc : UniformContinuous H.symm
  C : Set ell2Space
  D : Set ell2Space
  hC_comp : IsCompact C
  hD_comp : IsCompact D
  hCA : C ⊆ A
  hDB : D ⊆ B
  hCD : H '' C = D

private lemma backForth_halfStep {A B : Set ell2Space}
    (hB_cap : IsCompactAbsorbingSet B)
    (st : BackForthState A B) {K₀ : Set ell2Space} (hK₀_comp : IsCompact K₀) (hK₀A : K₀ ⊆ A)
    {η : ℝ} (hη : 0 < η) :
    ∃ st' : BackForthState A B,
      st.C ∪ K₀ ⊆ st'.C ∧ st.D ⊆ st'.D ∧
      (∀ x ∈ st.C, st'.H x = st.H x) ∧
      (∀ x, dist (st'.H x) (st.H x) < η) ∧
      (∀ y, dist (st'.H.symm y) (st.H.symm y) < η) := by
  let K₁ : Set ell2Space := st.H '' (st.C ∪ K₀)
  have hK₁ : IsCompact K₁ := (st.hC_comp.union hK₀_comp).image st.H.continuous
  have hD_closed : IsClosed st.D := st.hD_comp.isClosed
  have hD_sub : st.D ⊆ K₁ := by rw [← st.hCD]; exact image_mono subset_union_left
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.uniformContinuous_iff.mp st.hHs_uc η hη
  let δ : ℝ := min (δ₀ / 8) (η / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨e, he_cont, he_inj, he_range, he_fix, he_move⟩ :=
    hB_cap.2 K₁ st.D hK₁ hD_closed hD_sub st.hDB δ hδ
  let K₁' : Set ell2Space := Set.range e
  have : CompactSpace ↥K₁ := isCompact_iff_compactSpace.mp hK₁
  have hK₁' : IsCompact K₁' := isCompact_range he_cont
  let e_to : ↥K₁ → ↥K₁' := fun y ↦ ⟨e y, mem_range_self y⟩
  have he_bij : Function.Bijective e_to :=
    ⟨fun a b hab ↦ he_inj (congrArg Subtype.val hab), fun ⟨z, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  let h₁ : ↥K₁ ≃ₜ ↥K₁' :=
    (he_cont.subtype_mk _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective e_to he_bij)
  have hh₁_val : ∀ y : ↥K₁, (h₁ y).1 = e y := fun _ ↦ rfl
  obtain ⟨F, hF_uc, hFs_uc, hF_ext, hF_move⟩ :=
    exists_uniformHomeomorph_extend_of_isCompact hK₁ hK₁' h₁ hδ
      fun y ↦ by rw [hh₁_val]; exact he_move y
  have hFs_move : ∀ y, dist (F.symm y) y ≤ 4 * δ := fun y ↦ by
    simpa [dist_comm] using hF_move (F.symm y)
  let st' : BackForthState A B :=
    { H := st.H.trans F
      hH_uc := hF_uc.comp st.hH_uc
      hHs_uc := st.hHs_uc.comp hFs_uc
      C := st.C ∪ K₀
      D := K₁'
      hC_comp := st.hC_comp.union hK₀_comp
      hD_comp := hK₁'
      hCA := union_subset st.hCA hK₀A
      hDB := he_range
      hCD := by
        change (F ∘ st.H) '' (st.C ∪ K₀) = K₁'
        rw [image_comp]
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [hF_ext ⟨w, hw⟩]
          exact (h₁ ⟨w, hw⟩).2
        · rintro ⟨w, rfl⟩
          refine ⟨w.1, w.2, ?_⟩
          rw [hF_ext w, hh₁_val] }
  refine ⟨st', Subset.rfl, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h1 : y = e ⟨y, hD_sub hy⟩ := (he_fix ⟨y, hD_sub hy⟩ hy).symm
    rw [h1]; exact mem_range_self _
  · intro x hx
    have hmem : st.H x ∈ st.D := st.hCD ▸ ⟨x, hx, rfl⟩
    change F (st.H x) = st.H x
    rw [hF_ext ⟨st.H x, hD_sub hmem⟩, hh₁_val]
    exact he_fix ⟨st.H x, hD_sub hmem⟩ hmem
  · intro x
    calc dist (st'.H x) (st.H x)
        = dist (F (st.H x)) (st.H x) := rfl
      _ ≤ 4 * δ := hF_move (st.H x)
      _ ≤ 4 * (η / 8) := by linarith [min_le_right (δ₀ / 8) (η / 8)]
      _ < η := by linarith
  · intro y
    have hsmall : dist (F.symm y) y < δ₀ := calc
      dist (F.symm y) y ≤ 4 * δ := hFs_move y
      _ ≤ 4 * (δ₀ / 8) := by linarith [min_le_left (δ₀ / 8) (η / 8)]
      _ < δ₀ := by linarith
    exact hδ₀_prop hsmall

private noncomputable def BackForthState.symm {A B : Set ell2Space} (st : BackForthState A B) :
    BackForthState B A where
  H := st.H.symm
  hH_uc := st.hHs_uc
  hHs_uc := st.hH_uc
  C := st.D
  D := st.C
  hC_comp := st.hD_comp
  hD_comp := st.hC_comp
  hCA := st.hDB
  hDB := st.hCA
  hCD := by rw [← st.hCD, image_image]; simp

/-- **Bessaga–Pełczyński uniqueness of compact-absorbing sets**: any two compact-absorbing sets
$A, B \subseteq \ell_2$ are pair-homeomorphic inside $\ell_2$, i.e.
$(\ell_2, A) \cong (\ell_2, B)$. -/
theorem isPairHomeomorphic_of_isCompactAbsorbingSet {A B : Set ell2Space}
    (hA : IsCompactAbsorbingSet A) (hB : IsCompactAbsorbingSet B) :
    IsPairHomeomorphic ell2Space A ell2Space B := by
  obtain ⟨Af, hAf_comp, hAf_eq⟩ := hA.1
  obtain ⟨Bf, hBf_comp, hBf_eq⟩ := hB.1
  have hAf_sub : ∀ n, Af n ⊆ A := fun n ↦ hAf_eq ▸ subset_iUnion Af n
  have hBf_sub : ∀ n, Bf n ⊆ B := fun n ↦ hBf_eq ▸ subset_iUnion Bf n
  have hfullStep : ∀ (n : ℕ) (st : BackForthState A B),
      ∃ st' : BackForthState A B,
        st.C ∪ Af n ⊆ st'.C ∧ st.D ∪ Bf n ⊆ st'.D ∧
        (∀ x ∈ st.C, st'.H x = st.H x) ∧
        (∀ y ∈ st.D, st'.H.symm y = st.H.symm y) ∧
        (∀ x, dist (st'.H x) (st.H x) ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
        (∀ y, dist (st'.H.symm y) (st.H.symm y) ≤ (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n st
    have hη : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    obtain ⟨st1, hC1, hD1, hfix1, hmove1, hmoves1⟩ :=
      backForth_halfStep hB st (hAf_comp n) (hAf_sub n) hη
    obtain ⟨st2_sym, hD2, hC2, hfix2, hmove2, hmoves2⟩ :=
      backForth_halfStep hA st1.symm (hBf_comp n) (hBf_sub n) hη
    let st' : BackForthState A B := st2_sym.symm
    refine ⟨st', hC1.trans hC2, (union_subset_union_left _ hD1).trans hD2, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have h1 : st1.H x = st.H x := hfix1 x hx
      have hxD : st1.H x ∈ st1.D := st1.hCD ▸ ⟨x, hC1 (Or.inl hx), rfl⟩
      have h2 : st'.H.symm (st1.H x) = x := by
        simpa [st', BackForthState.symm] using hfix2 (st1.H x) hxD
      calc st'.H x = st'.H (st'.H.symm (st1.H x)) := by rw [h2]
        _ = st1.H x := st'.H.apply_symm_apply _
        _ = st.H x := h1
    · intro y hy
      have hy1 : y ∈ st1.D := hD1 hy
      have h2 : st'.H.symm y = st1.H.symm y := hfix2 y hy1
      obtain ⟨x, hxC, rfl⟩ := st.hCD ▸ hy
      rw [h2, ← hfix1 x hxC, st1.H.symm_apply_apply, hfix1 x hxC, st.H.symm_apply_apply]
    · intro x
      have hpow : (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by ring
      calc dist (st'.H x) (st.H x)
          ≤ dist (st'.H x) (st1.H x) + dist (st1.H x) (st.H x) := dist_triangle _ _ _
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) := add_le_add (hmoves2 x).le (hmove1 x).le
        _ = (1 / 2 : ℝ) ^ (n + 1) := hpow
    · intro y
      have hpow : (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by ring
      calc dist (st'.H.symm y) (st.H.symm y)
          ≤ dist (st'.H.symm y) (st1.H.symm y) + dist (st1.H.symm y) (st.H.symm y) :=
            dist_triangle _ _ _
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) := add_le_add (hmove2 y).le (hmoves1 y).le
        _ = (1 / 2 : ℝ) ^ (n + 1) := hpow
  let base : BackForthState A B :=
    { H := Homeomorph.refl ell2Space
      hH_uc := uniformContinuous_id
      hHs_uc := uniformContinuous_id
      C := ∅, D := ∅, hC_comp := isCompact_empty, hD_comp := isCompact_empty
      hCA := empty_subset A, hDB := empty_subset B, hCD := image_empty _ }
  let seq : ℕ → BackForthState A B :=
    Nat.rec base fun n prev ↦ (hfullStep n prev).choose
  have hseq : ∀ n,
      (seq n).C ∪ Af n ⊆ (seq (n + 1)).C ∧
      (seq n).D ∪ Bf n ⊆ (seq (n + 1)).D ∧
      (∀ x ∈ (seq n).C, (seq (n + 1)).H x = (seq n).H x) ∧
      (∀ y ∈ (seq n).D, (seq (n + 1)).H.symm y = (seq n).H.symm y) ∧
      (∀ x, dist ((seq (n + 1)).H x) ((seq n).H x) ≤ (1 / 2 : ℝ) ^ (n + 1) * 1) ∧
      (∀ y, dist ((seq (n + 1)).H.symm y) ((seq n).H.symm y) ≤ (1 / 2 : ℝ) ^ (n + 1) * 1) :=
    fun n ↦ by simpa [seq] using (hfullStep n (seq n)).choose_spec
  obtain ⟨Hfun, hH_unif, hH_pt, _⟩ :=
    exists_uniformLimit_of_geometric (f := fun n ↦ (seq n).H) zero_lt_one
      (fun n ↦ (hseq n).2.2.2.2.1)
  obtain ⟨Gfun, hG_unif, hG_pt, _⟩ :=
    exists_uniformLimit_of_geometric (f := fun n ↦ (seq n).H.symm) zero_lt_one
      (fun n ↦ (hseq n).2.2.2.2.2)
  have hH_cont : Continuous Hfun :=
    hH_unif.continuous (Filter.Eventually.of_forall fun n ↦ (seq n).H.continuous).frequently
  have hG_cont : Continuous Gfun :=
    hG_unif.continuous (Filter.Eventually.of_forall fun n ↦ (seq n).H.symm.continuous).frequently
  have hGH : ∀ x, Gfun (Hfun x) = x := fun x ↦ tendsto_nhds_unique
    ((hG_cont.tendsto (Hfun x)).comp (hH_pt x))
    (Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hG_unif ε hε)
      exact ⟨N, fun n hn ↦ by simpa [(seq n).H.symm_apply_apply] using hN n hn ((seq n).H x)⟩)
  have hHG : ∀ y, Hfun (Gfun y) = y := fun y ↦ tendsto_nhds_unique
    ((hH_cont.tendsto (Gfun y)).comp (hG_pt y))
    (Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hH_unif ε hε)
      exact ⟨N, fun n hn ↦ by simpa [(seq n).H.apply_symm_apply] using hN n hn ((seq n).H.symm y)⟩)
  let H : ell2Space ≃ₜ ell2Space :=
    { toFun := Hfun, invFun := Gfun, left_inv := hGH, right_inv := hHG
      continuous_toFun := hH_cont, continuous_invFun := hG_cont }
  have hC_mono : ∀ n m, n ≤ m → (seq n).C ⊆ (seq m).C := fun n m hnm ↦ by
    induction m, hnm using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ ih => exact ih.trans (subset_union_left.trans (hseq k).1)
  have hD_mono : ∀ n m, n ≤ m → (seq n).D ⊆ (seq m).D := fun n m hnm ↦ by
    induction m, hnm using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ ih => exact ih.trans (subset_union_left.trans (hseq k).2.1)
  have hH_const : ∀ n m x, n ≤ m → x ∈ (seq n).C → (seq m).H x = (seq n).H x :=
    fun n m x hnm hx ↦ by
      induction m, hnm using Nat.le_induction with
      | base => rfl
      | succ k hnk ih => rw [(hseq k).2.2.1 x (hC_mono n k hnk hx), ih]
  have hHs_const : ∀ n m y, n ≤ m → y ∈ (seq n).D → (seq m).H.symm y = (seq n).H.symm y :=
    fun n m y hnm hy ↦ by
      induction m, hnm using Nat.le_induction with
      | base => rfl
      | succ k hnk ih => rw [(hseq k).2.2.2.1 y (hD_mono n k hnk hy), ih]
  refine ⟨H, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, hxA, rfl⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hAf_eq ▸ hxA)
    have hxC : x ∈ (seq (n + 1)).C := (hseq n).1 (Or.inr hxn)
    have hHeq : H x = (seq (n + 1)).H x := tendsto_nhds_unique (hH_pt x)
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
        ⟨n + 1, fun m hm ↦ (hH_const (n + 1) m x hm hxC).symm⟩))
    rw [hHeq]; exact (seq (n + 1)).hDB ((seq (n + 1)).hCD ▸ ⟨x, hxC, rfl⟩)
  · intro hyB
    obtain ⟨n, hyn⟩ := mem_iUnion.mp (hBf_eq ▸ hyB)
    have hyD : y ∈ (seq (n + 1)).D := (hseq n).2.1 (Or.inr hyn)
    have hGeq : Gfun y = (seq (n + 1)).H.symm y := tendsto_nhds_unique (hG_pt y)
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
        ⟨n + 1, fun m hm ↦ (hHs_const (n + 1) m y hm hyD).symm⟩))
    refine ⟨Gfun y, ?_, hHG y⟩
    rw [hGeq]
    obtain ⟨x, hxC, hxy⟩ := (seq (n + 1)).hCD ▸ hyD
    rw [← hxy, (seq (n + 1)).H.symm_apply_apply]; exact (seq (n + 1)).hCA hxC

end PaperLib.Topology.InfiniteDimensionalManifolds
