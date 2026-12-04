module

public import PaperLib.Geometry.Metric.HyperbolicIsometry
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import PaperLib.Topology.MetricSpace.GromovBoundary.QuasiGeodesicRay

/-!
# Local-to-Global Estimates for Local Quasi-Geodesics in Hyperbolic Spaces

This file establishes local-to-global metric estimates for $L$-local $(1, \delta)$-quasi-geodesics
$c : \mathbb{R} \to X$ in a Gromov $\delta$-hyperbolic space at scales $L > 12\delta$:
- linear distance growth and Gromov product bounds
  $(c(s_1) \mid c(s_2))_{c(t)} \le \frac{11}{2}\delta$,
- Gromov convergence of forward and backward integer sequences along $c$,
- shift invariance of boundary limits along $c$, and
- the extended Gromov product bound
  $\langle c(-\infty), c(+\infty) \rangle_x \le
  \mathrm{ofReal}(\mathrm{dist}(x, c(t)) + \frac{7}{2}\delta)$.
All results are proved under standard Lean axioms.
-/

public section

namespace Metric

open scoped ENNReal

section LocalQuasiGeodesicEstimates

variable {X : Type*} [PseudoMetricSpace X]

/-- Every global $(\kappa, \ell)$-quasi-geodesic line is an $L$-local
$(\kappa, \ell)$-quasi-geodesic on $\mathbb{R}$ for every scale $L \in \mathbb{R}$. -/
theorem IsQuasiGeodesicLine.isLocalQuasiGeodesic {κ ℓ : ℝ} {c : ℝ → X}
    (hc : IsQuasiGeodesicLine κ ℓ c) (L : ℝ) :
    IsLocalQuasiGeodesic L κ ℓ Set.univ c := by
  refine fun a b _ _ _ ↦ ⟨hc.one_le, hc.nonneg, fun s t ↦ ?_⟩
  simpa only [Subtype.dist_eq, Real.dist_eq] using ⟨hc.le_dist s.1 t.1, hc.dist_le s.1 t.1⟩

private lemma isLocalQuasiGeodesic_shift {L κ ℓ : ℝ} {c : ℝ → X}
    (hc : IsLocalQuasiGeodesic L κ ℓ Set.univ c) (t₀ : ℝ) :
    IsLocalQuasiGeodesic L κ ℓ Set.univ (fun t ↦ c (t₀ + t)) := by
  intro a b hab hbL _
  obtain ⟨_, hκ, hℓ, hqi⟩ :=
    hc.isQuasiGeodesic (by linarith : t₀ + a ≤ t₀ + b) (by linarith) (Set.subset_univ _)
  refine ⟨hκ, hℓ, fun s t ↦ ?_⟩
  have hs : t₀ + s.1 ∈ Set.Icc (t₀ + a) (t₀ + b) := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have ht : t₀ + t.1 ∈ Set.Icc (t₀ + a) (t₀ + b) := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hst := hqi (t₀ + s.1) hs (t₀ + t.1) ht
  rw [show (t₀ + s.1) - (t₀ + t.1) = s.1 - t.1 by ring] at hst
  simpa only [Subtype.dist_eq, Real.dist_eq] using hst

private lemma isLocalQuasiGeodesic_neg {L κ ℓ : ℝ} {c : ℝ → X}
    (hc : IsLocalQuasiGeodesic L κ ℓ Set.univ c) :
    IsLocalQuasiGeodesic L κ ℓ Set.univ (fun t ↦ c (-t)) := by
  intro a b hab hbL _
  obtain ⟨_, hκ, hℓ, hqi⟩ :=
    hc.isQuasiGeodesic (by linarith : -b ≤ -a) (by linarith) (Set.subset_univ _)
  refine ⟨hκ, hℓ, fun s t ↦ ?_⟩
  have hs : -s.1 ∈ Set.Icc (-b) (-a) := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  have ht : -t.1 ∈ Set.Icc (-b) (-a) := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hst := hqi (-s.1) hs (-t.1) ht
  rw [show -s.1 - -t.1 = -(s.1 - t.1) by ring, abs_neg] at hst
  simpa only [Subtype.dist_eq, Real.dist_eq] using hst

private lemma localQG_grid_step_gp {δ L : ℝ} {c : ℝ → X}
    (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 0 ≤ L) (k : ℕ) :
    gromovProduct (c (((k + 1 : ℕ) : ℝ) * (L / 2))) (c ((k : ℝ) * (L / 2)))
      (c (((k + 2 : ℕ) : ℝ) * (L / 2))) ≤ (3 / 2) * δ := by
  let h : ℝ := L / 2
  have hh : 0 ≤ h := by positivity
  have hab : (k : ℝ) * h ≤ ((k + 2 : ℕ) : ℝ) * h := by push_cast; nlinarith
  have hbL : ((k + 2 : ℕ) : ℝ) * h - (k : ℝ) * h ≤ L := by push_cast; dsimp only [h]; linarith
  have hqg := hc.isQuasiGeodesic hab hbL (Set.subset_univ _)
  have hk0 : (k : ℝ) * h ∈ Set.Icc ((k : ℝ) * h) (((k + 2 : ℕ) : ℝ) * h) := ⟨le_rfl, hab⟩
  have hk1 : ((k + 1 : ℕ) : ℝ) * h ∈ Set.Icc ((k : ℝ) * h) (((k + 2 : ℕ) : ℝ) * h) :=
    ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  have hk2 : ((k + 2 : ℕ) : ℝ) * h ∈ Set.Icc ((k : ℝ) * h) (((k + 2 : ℕ) : ℝ) * h) := ⟨hab, le_rfl⟩
  have hd1 := (hqg.dist_le hk1 hk0).trans_eq (by
    rw [show ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h by push_cast; ring, abs_of_nonneg hh, one_mul])
  have hd2 := (hqg.dist_le hk1 hk2).trans_eq (by
    rw [show ((k + 1 : ℕ) : ℝ) * h - ((k + 2 : ℕ) : ℝ) * h = -h by push_cast; ring,
      abs_neg, abs_of_nonneg hh, one_mul])
  have hd3 := (hqg.le_dist hk0 hk2).trans' (by
    rw [inv_one, one_mul, show (k : ℝ) * h - ((k + 2 : ℕ) : ℝ) * h = -(2 * h) by push_cast; ring,
      abs_neg, abs_of_nonneg (by positivity)])
  rw [gromovProduct_eq]
  linarith

private lemma localQG_grid_ind {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) :
    ∀ k : ℕ, gromovProduct (c ((k : ℝ) * (L / 2))) (c 0)
      (c (((k + 1 : ℕ) : ℝ) * (L / 2))) ≤ (5 / 2) * δ := by
  let h : ℝ := L / 2
  have hh6 : 6 * δ < h := by dsimp only [h]; linarith
  have hL0 : 0 ≤ L := by linarith [hδ.nonneg]
  intro k
  induction k with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, gromovProduct_self_left]
    linarith [hδ.nonneg]
  | succ m ih =>
    change gromovProduct (c ((m : ℝ) * h)) (c 0) (c (((m + 1 : ℕ) : ℝ) * h)) ≤ (5 / 2) * δ at ih
    have hmL : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h ≤ L := by
      rw [show ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h by push_cast; ring]
      dsimp only [h]; linarith
    have hqg := hc.isQuasiGeodesic (by push_cast; nlinarith [hδ.nonneg]) hmL (Set.subset_univ _)
    have hd_lo : h - δ ≤ dist (c ((m : ℝ) * h)) (c (((m + 1 : ℕ) : ℝ) * h)) := by
      have h1 := hqg.le_dist ⟨le_rfl, by push_cast; nlinarith [hδ.nonneg]⟩
        ⟨by push_cast; nlinarith [hδ.nonneg], le_rfl⟩
      rw [inv_one, one_mul, show (m : ℝ) * h - ((m + 1 : ℕ) : ℝ) * h = -h by push_cast; ring,
        abs_neg, abs_of_nonneg (by linarith [hδ.nonneg])] at h1
      exact h1
    have hsum := gromovProduct_add_gromovProduct₁₂
      (c ((m : ℝ) * h)) (c (((m + 1 : ℕ) : ℝ) * h)) (c 0)
    rw [gromovProduct_comm (c ((m : ℝ) * h))] at hsum
    have hstep : gromovProduct (c (((m + 1 : ℕ) : ℝ) * h)) (c ((m : ℝ) * h))
        (c (((m + 2 : ℕ) : ℝ) * h)) ≤ (3 / 2) * δ :=
      localQG_grid_step_gp hc hL0 m
    have hhyp := hδ.le_gromovProduct (c (((m + 1 : ℕ) : ℝ) * h))
      (c ((m : ℝ) * h)) (c 0) (c (((m + 2 : ℕ) : ℝ) * h))
    rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
    · exfalso; linarith
    · exact hB.trans (by linarith)

private lemma localQG_grid_dist {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) :
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) * (L / 2 - 6 * δ) + 11 * δ ≤
      dist (c 0) (c ((k : ℝ) * (L / 2))) := by
  let h : ℝ := L / 2
  have hh6 : 6 * δ < h := by dsimp only [h]; linarith
  have hL0 : 0 ≤ L := by linarith [hδ.nonneg]
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with h2 | hgt2
    · obtain rfl : m = 1 := by omega
      have hqg := hc.isQuasiGeodesic hL0 (by linarith : L - 0 ≤ L) (Set.subset_univ _)
      have h1 := hqg.le_dist ⟨le_rfl, hL0⟩ ⟨hL0, le_rfl⟩
      rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg hL0,
        show L = ((1 + 1 : ℕ) : ℝ) * (L / 2) by push_cast; ring] at h1
      push_cast; linarith
    · have hm2 : 2 ≤ m := by omega
      have ihm := ih hm2
      have hmL : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h ≤ L := by
        rw [show ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h by push_cast; ring]
        dsimp only [h]; linarith
      have hqg := hc.isQuasiGeodesic (by push_cast; nlinarith [hδ.nonneg]) hmL (Set.subset_univ _)
      have hd_step : h - δ ≤ dist (c ((m : ℝ) * h)) (c (((m + 1 : ℕ) : ℝ) * h)) := by
        have h1 := hqg.le_dist ⟨le_rfl, by push_cast; nlinarith [hδ.nonneg]⟩
          ⟨by push_cast; nlinarith [hδ.nonneg], le_rfl⟩
        rw [inv_one, one_mul, show (m : ℝ) * h - ((m + 1 : ℕ) : ℝ) * h = -h by push_cast; ring,
          abs_neg, abs_of_nonneg (by linarith [hδ.nonneg])] at h1
        exact h1
      have hind := localQG_grid_ind hδ hc hL m
      change gromovProduct (c ((m : ℝ) * h)) (c 0) (c (((m + 1 : ℕ) : ℝ) * h)) ≤ (5 / 2) * δ
        at hind
      change (m : ℝ) * (h - 6 * δ) + 11 * δ ≤ dist (c 0) (c ((m : ℝ) * h)) at ihm
      change ((m + 1 : ℕ) : ℝ) * (h - 6 * δ) + 11 * δ ≤ dist (c 0) (c (((m + 1 : ℕ) : ℝ) * h))
      rw [gromovProduct_eq, dist_comm (c ((m : ℝ) * h)) (c 0)] at hind
      calc ((m + 1 : ℕ) : ℝ) * (h - 6 * δ) + 11 * δ
          = (m : ℝ) * (h - 6 * δ) + (h - 6 * δ) + 11 * δ := by push_cast; ring
        _ ≤ dist (c 0) (c (((m + 1 : ℕ) : ℝ) * h)) := by linarith

private lemma localQG_neg_half_pos_gp {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L)
    {b : ℝ} (hb : L / 2 ≤ b) :
    gromovProduct (c 0) (c (-(L / 2))) (c b) ≤ (5 / 2) * δ := by
  let h : ℝ := L / 2
  have hh6 : 6 * δ < h := by dsimp only [h]; linarith
  have hh0 : 0 < h := by linarith [hδ.nonneg]
  have hind : ∀ (k : ℕ) (c : ℝ → X), IsLocalQuasiGeodesic L 1 δ Set.univ c →
      ∀ b : ℝ, (k : ℝ) * h ≤ b → b < ((k + 1 : ℕ) : ℝ) * h → 1 ≤ k →
      gromovProduct (c 0) (c (-h)) (c b) ≤ (5 / 2) * δ := fun k ↦ by
    induction k with
    | zero => intro _ _ _ _ _ hk; omega
    | succ m ih =>
      intro c hc b hlo hhi _
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · have hkb_lo : h ≤ b := by simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hlo
        have hkb_hi : b < 2 * h := by
          simpa only [Nat.zero_add, Nat.reduceAdd, Nat.cast_ofNat] using hhi
        have hqg1 := hc.isQuasiGeodesic (by linarith : -h ≤ h)
          (by dsimp only [h]; linarith) (Set.subset_univ _)
        have hd_nh : dist (c 0) (c (-h)) ≤ h + δ := by
          have h1 := hqg1.dist_le ⟨by linarith, hh0.le⟩ ⟨le_rfl, by linarith⟩
          rw [sub_neg_eq_add, zero_add, abs_of_nonneg hh0.le, one_mul] at h1; exact h1
        have hd_ph : dist (c 0) (c h) ≤ h + δ := by
          have h1 := hqg1.dist_le ⟨by linarith, hh0.le⟩ ⟨by linarith, le_rfl⟩
          rw [zero_sub, abs_neg, abs_of_nonneg hh0.le, one_mul] at h1; exact h1
        have hd_2h : 2 * h - δ ≤ dist (c (-h)) (c h) := by
          have h1 := hqg1.le_dist ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          rw [inv_one, one_mul, show -h - h = -(2 * h) by ring, abs_neg,
            abs_of_nonneg (by positivity)] at h1
          exact h1
        have hgp_mid : gromovProduct (c 0) (c (-h)) (c h) ≤ (3 / 2) * δ := by
          rw [gromovProduct_eq]; linarith
        have hqg2 := hc.isQuasiGeodesic (by linarith : 0 ≤ b)
          (by dsimp only [h] at hkb_hi ⊢; linarith) (Set.subset_univ _)
        have hd_0h : h - δ ≤ dist (c 0) (c h) := by
          have h1 := hqg2.le_dist ⟨le_rfl, by linarith⟩ ⟨hh0.le, hkb_lo⟩
          rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg hh0.le] at h1; exact h1
        have hd_hb : dist (c h) (c b) ≤ (b - h) + δ := by
          have h1 := hqg2.dist_le ⟨hh0.le, hkb_lo⟩ ⟨by linarith, le_rfl⟩
          rw [show h - b = -(b - h) by ring, abs_neg,
            abs_of_nonneg (by linarith), one_mul] at h1
          exact h1
        have hd_0b : b - δ ≤ dist (c 0) (c b) := by
          have h1 := hqg2.le_dist ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at h1; exact h1
        have hgp_hb : (7 / 2) * δ < gromovProduct (c 0) (c b) (c h) := by
          rw [gromovProduct_eq, dist_comm (c b) (c h)]
          linarith [hδ.nonneg]
        have hhyp := hδ.le_gromovProduct (c 0) (c (-h)) (c b) (c h)
        rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
        · exact hA.trans (by linarith [hδ.nonneg])
        · exact False.elim (not_le_of_gt hgp_hb ((hB.trans (by linarith [hgp_mid])).trans
            (by linarith [hδ.nonneg])))
      · have hm1 : 1 ≤ m := hm_pos
        have hqg1 := hc.isQuasiGeodesic (by linarith : -h ≤ h)
          (by dsimp only [h]; linarith) (Set.subset_univ _)
        have hd_nh : dist (c 0) (c (-h)) ≤ h + δ := by
          have h1 := hqg1.dist_le ⟨by linarith, hh0.le⟩ ⟨le_rfl, by linarith⟩
          rw [sub_neg_eq_add, zero_add, abs_of_nonneg hh0.le, one_mul] at h1; exact h1
        have hd_ph : dist (c 0) (c h) ≤ h + δ := by
          have h1 := hqg1.dist_le ⟨by linarith, hh0.le⟩ ⟨by linarith, le_rfl⟩
          rw [zero_sub, abs_neg, abs_of_nonneg hh0.le, one_mul] at h1; exact h1
        have hd_2h : 2 * h - δ ≤ dist (c (-h)) (c h) := by
          have h1 := hqg1.le_dist ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          rw [inv_one, one_mul, show -h - h = -(2 * h) by ring, abs_neg,
            abs_of_nonneg (by positivity)] at h1
          exact h1
        have hgp_mid : gromovProduct (c 0) (c (-h)) (c h) ≤ (3 / 2) * δ := by
          rw [gromovProduct_eq]; linarith
        have hqg0 := hc.isQuasiGeodesic hh0.le (by dsimp only [h] at hh0 ⊢; linarith)
          (Set.subset_univ _)
        have hd_0h : h - δ ≤ dist (c 0) (c h) := by
          have h1 := hqg0.le_dist ⟨le_rfl, hh0.le⟩ ⟨hh0.le, le_rfl⟩
          rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg hh0.le] at h1; exact h1
        have hc' := isLocalQuasiGeodesic_shift hc h
        have hlo' : (m : ℝ) * h ≤ b - h := by
          have h1 : ((m + 1 : ℕ) : ℝ) * h ≤ b := hlo
          push_cast at h1
          linarith
        have hhi' : b - h < ((m + 1 : ℕ) : ℝ) * h := by
          have h1 : b < ((m + 1 + 1 : ℕ) : ℝ) * h := hhi
          push_cast at h1 ⊢
          linarith
        have hih := ih (fun t ↦ c (h + t)) hc' (b - h) hlo' hhi' hm1
        have hs0 : h + 0 = h := add_zero h
        have hs1 : h + -h = 0 := add_neg_cancel h
        have hs2 : h + (b - h) = b := add_sub_cancel h b
        rw [hs0, hs1, hs2] at hih
        have hgp_bh : (5 / 2) * δ < gromovProduct (c 0) (c b) (c h) := by
          have hsum := gromovProduct_add_gromovProduct₁₂ (c 0) (c h) (c b)
          rw [gromovProduct_comm (c 0) (c b) (c h)]
          linarith
        have hhyp := hδ.le_gromovProduct (c 0) (c (-h)) (c b) (c h)
        rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
        · exact hA.trans (by linarith)
        · exact False.elim (not_le_of_gt hgp_bh (hB.trans (by linarith [hgp_mid])))
  let k : ℕ := ⌊b / h⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor_iff (div_nonneg (hh0.le.trans hb) hh0.le) |>.mpr
    (by rw [Nat.cast_one, one_le_div hh0]; exact hb)
  have hfloor : (k : ℝ) ≤ b / h := Nat.floor_le (div_nonneg (hh0.le.trans hb) hh0.le)
  have hkb_lo : (k : ℝ) * h ≤ b := (le_div_iff₀ hh0).mp hfloor
  have hkb_hi : b < ((k + 1 : ℕ) : ℝ) * h := by
    push_cast
    exact (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one (b / h))
  exact hind k c hc b hkb_lo hkb_hi hk1

private lemma localQG_gp_two_h_gt {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L)
    {b : ℝ} (hb : L ≤ b) :
    (13 / 2) * δ < gromovProduct (c 0) (c b) (c L) := by
  let h : ℝ := L / 2
  have hh6 : 6 * δ < h := by dsimp only [h]; linarith
  have hh0 : 0 < h := by linarith [hδ.nonneg]
  let k : ℕ := ⌊b / h⌋₊
  have hk2 : 2 ≤ k := by
    rw [Nat.le_floor_iff (div_nonneg (by linarith [hδ.nonneg]) hh0.le), le_div_iff₀ hh0]
    push_cast; dsimp only [h]; linarith
  have hfloor : (k : ℝ) ≤ b / h := Nat.floor_le (div_nonneg (by linarith [hδ.nonneg]) hh0.le)
  have hkb_lo : (k : ℝ) * h ≤ b := (le_div_iff₀ hh0).mp hfloor
  have hkb_hi : b < ((k + 1 : ℕ) : ℝ) * h := by
    push_cast
    exact (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one (b / h))
  have hdist_k := localQG_grid_dist hδ hc hL k hk2
  change (k : ℝ) * (h - 6 * δ) + 11 * δ ≤ dist (c 0) (c ((k : ℝ) * h)) at hdist_k
  have hk_pred_L : b - ((k - 1 : ℕ) : ℝ) * h ≤ L := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    push_cast at hkb_hi; dsimp only [h] at hkb_hi ⊢; linarith
  have hk_pred_le : ((k - 1 : ℕ) : ℝ) * h ≤ b := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
  have hqg := hc.isQuasiGeodesic hk_pred_le hk_pred_L (Set.subset_univ _)
  have hmem_pred : ((k - 1 : ℕ) : ℝ) * h ∈ Set.Icc (((k - 1 : ℕ) : ℝ) * h) b :=
    ⟨le_rfl, hk_pred_le⟩
  have hmem_k : (k : ℝ) * h ∈ Set.Icc (((k - 1 : ℕ) : ℝ) * h) b := by
    refine ⟨?_, hkb_lo⟩; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
  have hmem_b : b ∈ Set.Icc (((k - 1 : ℕ) : ℝ) * h) b := ⟨hk_pred_le, le_rfl⟩
  have hd_kp_lo : h - δ ≤ dist (c ((k : ℝ) * h)) (c (((k - 1 : ℕ) : ℝ) * h)) := by
    have h1 := hqg.le_dist hmem_k hmem_pred
    rw [inv_one, one_mul] at h1
    rw [show (k : ℝ) * h - ((k - 1 : ℕ) : ℝ) * h = h by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring,
      abs_of_nonneg hh0.le] at h1
    exact h1
  have hd_kp : dist (c ((k : ℝ) * h)) (c (((k - 1 : ℕ) : ℝ) * h)) ≤ h + δ := by
    have h1 := hqg.dist_le hmem_k hmem_pred
    rw [show (k : ℝ) * h - ((k - 1 : ℕ) : ℝ) * h = h by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring,
      abs_of_nonneg hh0.le, one_mul] at h1
    exact h1
  have hd_kb : dist (c ((k : ℝ) * h)) (c b) ≤ (b - (k : ℝ) * h) + δ := by
    have h1 := hqg.dist_le hmem_k hmem_b
    rw [show (k : ℝ) * h - b = -(b - (k : ℝ) * h) by ring, abs_neg,
      abs_of_nonneg (by linarith), one_mul] at h1
    exact h1
  have hd_pb : (b - (k : ℝ) * h) + h - δ ≤ dist (c (((k - 1 : ℕ) : ℝ) * h)) (c b) := by
    have h1 := hqg.le_dist hmem_pred hmem_b
    rw [inv_one, one_mul] at h1
    rw [show ((k - 1 : ℕ) : ℝ) * h - b = -((b - (k : ℝ) * h) + h) by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring,
      abs_neg, abs_of_nonneg (by linarith)] at h1
    exact h1
  have hgp_kpb : gromovProduct (c ((k : ℝ) * h)) (c (((k - 1 : ℕ) : ℝ) * h)) (c b) ≤
      (3 / 2) * δ := by
    rw [gromovProduct_eq]; linarith
  have hind_k := localQG_grid_ind hδ hc hL (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hind_k
  change gromovProduct (c (((k - 1 : ℕ) : ℝ) * h)) (c 0) (c ((k : ℝ) * h)) ≤ (5 / 2) * δ
    at hind_k
  have hgp_kp0 : (5 / 2) * δ <
      gromovProduct (c ((k : ℝ) * h)) (c (((k - 1 : ℕ) : ℝ) * h)) (c 0) := by
    have hsum := gromovProduct_add_gromovProduct₁₂
      (c ((k : ℝ) * h)) (c (((k - 1 : ℕ) : ℝ) * h)) (c 0)
    rw [gromovProduct_comm (c (((k - 1 : ℕ) : ℝ) * h)) (c ((k : ℝ) * h)) (c 0)] at hsum
    linarith
  have hgp_k0b : gromovProduct (c ((k : ℝ) * h)) (c 0) (c b) ≤ (5 / 2) * δ := by
    have hhyp := hδ.le_gromovProduct (c ((k : ℝ) * h))
      (c (((k - 1 : ℕ) : ℝ) * h)) (c 0) (c b)
    rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
    · exact False.elim (not_le_of_gt hgp_kp0 (hA.trans (by linarith [hgp_kpb])))
    · exact hB.trans (by linarith [hgp_kpb])
  have hgp_0bk : (15 / 2) * δ < gromovProduct (c 0) (c b) (c ((k : ℝ) * h)) := by
    rw [gromovProduct_comm (c 0) (c b) (c ((k : ℝ) * h))]
    have hsum := gromovProduct_add_gromovProduct₁₂ (c 0) (c ((k : ℝ) * h)) (c b)
    have h2k : (2 : ℝ) * (h - 6 * δ) ≤ (k : ℝ) * (h - 6 * δ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) (by linarith)
    linarith
  have hgp_0kL : (15 / 2) * δ < gromovProduct (c 0) (c ((k : ℝ) * h)) (c L) := by
    rcases eq_or_lt_of_le hk2 with hkeq | hk3
    · rw [← hkeq, show ((2 : ℕ) : ℝ) * h = L by push_cast; dsimp only [h]; ring, gromovProduct_self]
      have hd2 := localQG_grid_dist hδ hc hL 2 le_rfl
      rw [show ((2 : ℕ) : ℝ) * h = L by push_cast; dsimp only [h]; ring] at hd2
      linarith
    · have hc2 := isLocalQuasiGeodesic_shift hc L
      have hb2 : h ≤ (k : ℝ) * h - L := by
        have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have h2L : L = 2 * h := by dsimp only [h]; ring
        calc h = (3 - 2) * h := by ring
          _ ≤ ((k : ℝ) - 2) * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
          _ = (k : ℝ) * h - L := by rw [h2L]; ring
      have h2 := localQG_neg_half_pos_gp hδ hc2 hL hb2
      have hL1 : L + 0 = L := add_zero L
      have hL2 : L + -(L / 2) = h := by dsimp only [h]; ring
      have hL3 : L + ((k : ℝ) * h - L) = (k : ℝ) * h := by ring
      rw [hL1, hL2, hL3] at h2
      have hd2 := localQG_grid_dist hδ hc hL 2 le_rfl
      rw [show ((2 : ℕ) : ℝ) * h = L by push_cast; dsimp only [h]; ring] at hd2
      have hqg0h := hc.isQuasiGeodesic hh0.le (by dsimp only [h]; linarith [hδ.nonneg])
        (Set.subset_univ _)
      have hd0h : dist (c 0) (c h) ≤ h + δ := by
        have hg := hqg0h.dist_le ⟨le_rfl, hh0.le⟩ ⟨hh0.le, le_rfl⟩
        rw [zero_sub, abs_neg, abs_of_nonneg hh0.le, one_mul] at hg
        exact hg
      have hqghL := hc.isQuasiGeodesic (by dsimp only [h]; linarith : h ≤ L)
        (by dsimp only [h]; linarith [hδ.nonneg]) (Set.subset_univ _)
      have hdhL : h - δ ≤ dist (c h) (c L) := by
        have hg := hqghL.le_dist ⟨le_rfl, by dsimp only [h]; linarith⟩
          ⟨by dsimp only [h]; linarith, le_rfl⟩
        rw [inv_one, one_mul, show h - L = -h by dsimp only [h]; ring, abs_neg,
          abs_of_nonneg hh0.le] at hg
        exact hg
      have hgp_L0h : (9 / 2) * δ < gromovProduct (c L) (c 0) (c h) := by
        rw [gromovProduct_eq, dist_comm (c L) (c 0), dist_comm (c L) (c h)]
        linarith
      have hgp_Lk0 : gromovProduct (c L) (c ((k : ℝ) * h)) (c 0) ≤ (7 / 2) * δ := by
        have hhyp := hδ.le_gromovProduct (c L) (c ((k : ℝ) * h)) (c 0) (c h)
        rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
        · exact hA.trans (by rw [gromovProduct_comm (c L) (c ((k : ℝ) * h)) (c h)]; linarith [h2])
        · exact False.elim (not_le_of_gt hgp_L0h (hB.trans (by
            rw [gromovProduct_comm (c L) (c ((k : ℝ) * h)) (c h)]; linarith [h2])))
      have hsum := gromovProduct_add_gromovProduct₁₂ (c 0) (c L) (c ((k : ℝ) * h))
      rw [gromovProduct_comm (c L) (c 0) (c ((k : ℝ) * h))] at hsum
      rw [gromovProduct_comm (c 0) (c ((k : ℝ) * h)) (c L)]
      linarith
  have hhyp := hδ.le_gromovProduct (c 0) (c b) (c ((k : ℝ) * h)) (c L)
  have hmin := lt_min hgp_0bk hgp_0kL
  have hmin' : (13 / 2) * δ <
      min (gromovProduct (c 0) (c b) (c ((k : ℝ) * h)))
        (gromovProduct (c 0) (c ((k : ℝ) * h)) (c L)) - δ := by
    linarith [hmin]
  exact hmin'.trans_le hhyp

private lemma gromovProduct_neg_pos_self_le {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) :
    gromovProduct (c 0) (c (-L)) (c L) ≤ (7 / 2) * δ := by
  let h : ℝ := L / 2
  have hh6 : 6 * δ < h := by dsimp only [h]; linarith
  have hL0 : 0 ≤ L := by linarith [hδ.nonneg]
  have h1' : gromovProduct (c 0) (c (-L)) (c h) ≤ (5 / 2) * δ := by
    have h1 := localQG_neg_half_pos_gp hδ (isLocalQuasiGeodesic_neg hc) hL
      (by dsimp only [h]; linarith [hδ.nonneg] : h ≤ L)
    rw [neg_zero, neg_neg, gromovProduct_comm] at h1
    exact h1
  have h2 : (9 / 2) * δ < gromovProduct (c 0) (c L) (c h) := by
    have hqg1 := hc.isQuasiGeodesic hL0 (by linarith : L - 0 ≤ L) (Set.subset_univ _)
    have hs0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL0⟩
    have hsh : h ∈ Set.Icc 0 L := ⟨by linarith [hδ.nonneg], by dsimp only [h]; linarith⟩
    have hsL : L ∈ Set.Icc 0 L := ⟨hL0, le_rfl⟩
    have hd0L : L - δ ≤ dist (c 0) (c L) := by
      have hg := hqg1.le_dist hs0 hsL
      rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg hL0] at hg
      exact hg
    have hd0h : h - δ ≤ dist (c 0) (c h) := by
      have hg := hqg1.le_dist hs0 hsh
      rw [inv_one, one_mul, zero_sub, abs_neg,
        abs_of_nonneg (by linarith [hδ.nonneg] : 0 ≤ h)] at hg
      exact hg
    have hdhL : dist (c h) (c L) ≤ h + δ := by
      have hg := hqg1.dist_le hsh hsL
      rw [show h - L = -h by dsimp only [h]; ring, abs_neg,
        abs_of_nonneg (by linarith [hδ.nonneg] : 0 ≤ h), one_mul] at hg
      exact hg
    rw [gromovProduct_eq, dist_comm (c L) (c h)]
    linarith [hδ.nonneg]
  have hhyp := hδ.le_gromovProduct (c 0) (c (-L)) (c L) (c h)
  rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
  · exact hA.trans (by linarith [hδ.nonneg])
  · have hB' : gromovProduct (c 0) (c L) (c h) ≤ (7 / 2) * δ := hB.trans (by linarith [h1'])
    exact False.elim (not_le_of_gt h2 (hB'.trans (by linarith [hδ.nonneg])))

/-- **Local-to-Global Gromov Product Bound**: along an $L$-local $(1, \delta)$-quasi-geodesic
$c : \mathbb{R} \to X$ with $L > 12\delta$, for all $s_1 \le t - L$ and $t + L \le s_2$, one has
$(c(s_1) \mid c(s_2))_{c(t)} \le \frac{11}{2}\delta$. -/
theorem gromovProduct_le_of_isLocalQuasiGeodesic {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L)
    {s₁ t s₂ : ℝ} (hs₁ : s₁ ≤ t - L) (hs₂ : t + L ≤ s₂) :
    gromovProduct (c t) (c s₁) (c s₂) ≤ (11 / 2) * δ := by
  let c' : ℝ → X := fun u ↦ c (t + u)
  have hc' := isLocalQuasiGeodesic_shift hc t
  have hnegL_posL : gromovProduct (c' 0) (c' (-L)) (c' L) ≤ (7 / 2) * δ :=
    gromovProduct_neg_pos_self_le hδ hc' hL
  have hnegL_b : gromovProduct (c' 0) (c' (-L)) (c' (s₂ - t)) ≤ (9 / 2) * δ := by
    have hb_gt := localQG_gp_two_h_gt hδ hc' hL (by linarith : L ≤ s₂ - t)
    have hhyp := hδ.le_gromovProduct (c' 0) (c' (-L)) (c' (s₂ - t)) (c' L)
    rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
    · exact hA.trans (by linarith [hnegL_posL, hδ.nonneg])
    · have hB' : gromovProduct (c' 0) (c' (s₂ - t)) (c' L) ≤ (9 / 2) * δ :=
        hB.trans (by linarith [hnegL_posL])
      exact False.elim (not_le_of_gt hb_gt (hB'.trans (by linarith [hδ.nonneg])))
  have ha_negL : (13 / 2) * δ < gromovProduct (c' 0) (c' (-L)) (c' (s₁ - t)) := by
    have ha_gt := localQG_gp_two_h_gt hδ (isLocalQuasiGeodesic_neg hc') hL
      (by linarith : L ≤ t - s₁)
    rw [gromovProduct_comm]
    simpa only [neg_zero, show -(t - s₁) = s₁ - t by ring] using ha_gt
  have hhyp := hδ.le_gromovProduct (c' 0) (c' (-L)) (c' (s₁ - t)) (c' (s₂ - t))
  have hfin : gromovProduct (c' 0) (c' (s₁ - t)) (c' (s₂ - t)) ≤ (11 / 2) * δ := by
    rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
    · have hA' : gromovProduct (c' 0) (c' (-L)) (c' (s₁ - t)) ≤ (11 / 2) * δ :=
        hA.trans (by linarith [hnegL_b])
      exact False.elim (not_le_of_gt ha_negL (hA'.trans (by linarith [hδ.nonneg])))
    · exact hB.trans (by linarith [hnegL_b, hδ.nonneg])
  simpa only [c', add_zero, add_sub_cancel] using hfin

private lemma gromovProduct_sub_basepoint_le' (o₁ o₂ x y : X) :
    gromovProduct o₁ x y - gromovProduct o₂ x y ≤ dist o₁ o₂ := by
  rw [gromovProduct_eq, gromovProduct_eq]
  have h1 : dist o₁ x ≤ dist o₁ o₂ + dist o₂ x := dist_triangle o₁ o₂ x
  have h2 : dist o₁ y ≤ dist o₁ o₂ + dist o₂ y := dist_triangle o₁ o₂ y
  linarith

private lemma gromovProduct_sub_right_le' (o x y z : X) :
    gromovProduct o x y - gromovProduct o x z ≤ dist y z := by
  rw [gromovProduct_eq, gromovProduct_eq]
  have h1 : dist o y ≤ dist o z + dist z y := dist_triangle o z y
  have h2 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  rw [dist_comm z y] at h1
  linarith

/-- Forward integer iterates along an $L$-local $(1, \delta)$-quasi-geodesic ($L > 12\delta$) form a
Gromov sequence for any basepoint $o \in X$. -/
theorem isGromovSeq_of_isLocalQuasiGeodesic {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) (o : X) :
    IsGromovSeq o (fun n : ℕ ↦ c (n : ℝ)) := by
  let h : ℝ := L / 2
  have hh6 : 6 * δ < h := by dsimp only [h]; linarith
  have hh0 : 0 < h := by linarith [hδ.nonneg]
  have hdist_lo : ∀ b : ℝ, L ≤ b → ((b / h - 1) * (h - 6 * δ) + 11 * δ - (h + δ)) ≤
      dist (c 0) (c b) := fun b hb ↦ by
    let k : ℕ := ⌊b / h⌋₊
    have hk2 : 2 ≤ k := by
      rw [Nat.le_floor_iff (div_nonneg (by linarith [hδ.nonneg]) hh0.le), le_div_iff₀ hh0]
      push_cast; dsimp only [h]; linarith
    have hk_dist := localQG_grid_dist hδ hc hL k hk2
    change (k : ℝ) * (h - 6 * δ) + 11 * δ ≤ dist (c 0) (c ((k : ℝ) * h)) at hk_dist
    have hfloor : (k : ℝ) ≤ b / h := Nat.floor_le (div_nonneg (by linarith [hδ.nonneg]) hh0.le)
    have hkb_lo : (k : ℝ) * h ≤ b := (le_div_iff₀ hh0).mp hfloor
    have hkb_hi : b - (k : ℝ) * h ≤ h := by
      have hlt : b / h < (k : ℝ) + 1 := Nat.lt_floor_add_one (b / h)
      have h1 : b < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh0).mp hlt
      linarith
    have hbL : b - (k : ℝ) * h ≤ L := by dsimp only [h] at hkb_hi ⊢; linarith [hδ.nonneg]
    have hqg := hc.isQuasiGeodesic hkb_lo hbL (Set.subset_univ _)
    have hd_kb : dist (c ((k : ℝ) * h)) (c b) ≤ h + δ := by
      have h1 := hqg.dist_le ⟨le_rfl, hkb_lo⟩ ⟨hkb_lo, le_rfl⟩
      rw [show (k : ℝ) * h - b = -(b - (k : ℝ) * h) by ring, abs_neg,
        abs_of_nonneg (by linarith)] at h1
      linarith
    have htri := dist_triangle (c 0) (c b) (c ((k : ℝ) * h))
    rw [dist_comm (c b) (c ((k : ℝ) * h))] at htri
    have hk_gt : b / h - 1 < (k : ℝ) := Nat.sub_one_lt_floor (b / h)
    have hmul : (b / h - 1) * (h - 6 * δ) ≤ (k : ℝ) * (h - 6 * δ) :=
      mul_le_mul_of_nonneg_right hk_gt.le (by linarith)
    linarith
  intro M
  let slope : ℝ := (h - 6 * δ) / h
  have hslope : 0 < slope := div_pos (by linarith) hh0
  let C₀ : ℝ := (h - 6 * δ) - 11 * δ + (h + δ) + max ((11 / 2) * δ) (L + δ) + dist o (c 0)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge L
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((M + C₀) / slope)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [gromovProduct_comm]; exact this n hn m hm (le_of_not_ge hmn)
  have hmL : L ≤ (m : ℝ) := hN₁.trans (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hm))
  have hd_m := hdist_lo (m : ℝ) hmL
  have hgp_cm : gromovProduct (c (m : ℝ)) (c 0) (c (n : ℝ)) ≤
      max ((11 / 2) * δ) (L + δ) := by
    rcases le_or_gt ((m : ℝ) + L) (n : ℝ) with hfar | hnear
    · exact (gromovProduct_le_of_isLocalQuasiGeodesic hδ hc hL
        (by linarith : (0 : ℝ) ≤ (m : ℝ) - L) hfar).trans (le_max_left _ _)
    · have hqg := hc.isQuasiGeodesic (Nat.cast_le.mpr hmn) (by linarith) (Set.subset_univ _)
      have hd_mn : dist (c (m : ℝ)) (c (n : ℝ)) ≤ L + δ := by
        have h1 := hqg.dist_le ⟨le_rfl, Nat.cast_le.mpr hmn⟩ ⟨Nat.cast_le.mpr hmn, le_rfl⟩
        rw [show (m : ℝ) - (n : ℝ) = -((n : ℝ) - (m : ℝ)) by ring, abs_neg,
          abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr hmn])] at h1
        linarith
      exact ((gromovProduct_le_dist_right (c (m : ℝ)) (c 0) (c (n : ℝ))).trans hd_mn).trans
        (le_max_right _ _)
  have hsum := gromovProduct_add_gromovProduct₁₂ (c 0) (c (m : ℝ)) (c (n : ℝ))
  have hbp := gromovProduct_sub_basepoint_le' (c 0) o (c (m : ℝ)) (c (n : ℝ))
  rw [dist_comm (c 0) o] at hbp
  have hm_ge2 : (M + C₀) / slope ≤ (m : ℝ) :=
    hN₂.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hm))
  have hmul_m : M + C₀ ≤ (m : ℝ) * slope := (div_le_iff₀ hslope).mp hm_ge2
  have hdiv_eq : (m : ℝ) * slope = (m : ℝ) / h * (h - 6 * δ) := by
    dsimp only [slope]; ring
  rw [hdiv_eq] at hmul_m
  dsimp only [C₀] at hmul_m
  linarith

/-- Backward integer iterates along an $L$-local $(1, \delta)$-quasi-geodesic ($L > 12\delta$) form
a Gromov sequence for any basepoint $o \in X$. -/
theorem isGromovSeq_neg_of_isLocalQuasiGeodesic {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) (o : X) :
    IsGromovSeq o (fun n : ℕ ↦ c (-(n : ℝ))) :=
  isGromovSeq_of_isLocalQuasiGeodesic hδ (isLocalQuasiGeodesic_neg hc) hL o

/-- Global upper distance bound along an $L$-local $(1, \delta)$-quasi-geodesic ($L > 0$,
$\delta \ge 0$). -/
theorem dist_le_of_isLocalQuasiGeodesic {δ L : ℝ} (hδ : 0 ≤ δ)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 0 < L) (s₁ s₂ : ℝ) :
    dist (c s₁) (c s₂) ≤ (⌈|s₂ - s₁| / L⌉₊ : ℝ) * (L + δ) := by
  have hind : ∀ (k : ℕ) (a b : ℝ), |b - a| ≤ (k : ℝ) * L →
      dist (c a) (c b) ≤ (k : ℝ) * (L + δ) := fun k ↦ by
    induction k with
    | zero =>
      intro a b hab
      rw [CharP.cast_eq_zero, zero_mul] at hab ⊢
      have heq : a = b := sub_eq_zero.mp (abs_nonpos_iff.mp hab) |>.symm
      rw [heq, dist_self]
    | succ m ih =>
      intro a b hab
      by_cases hle : |b - a| ≤ (m : ℝ) * L
      · exact (ih a b hle).trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.le_succ m)) (by linarith))
      · push Not at hle
        rcases le_total a b with hab_le | hba_le
        · have hab_pos : (m : ℝ) * L < b - a := by
            rwa [abs_of_nonneg (sub_nonneg.mpr hab_le)] at hle
          let mid : ℝ := a + (m : ℝ) * L
          have hmid1 : |mid - a| ≤ (m : ℝ) * L := by
            dsimp only [mid]; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
          have hmid2 : b - mid ≤ L := by
            dsimp only [mid]
            rw [abs_of_nonneg (sub_nonneg.mpr hab_le), Nat.cast_succ] at hab
            linarith
          have hqg := hc.isQuasiGeodesic (by dsimp only [mid]; linarith : mid ≤ b) hmid2
            (Set.subset_univ _)
          have hd2 : dist (c mid) (c b) ≤ L + δ := by
            have h1 := hqg.dist_le ⟨le_rfl, by dsimp only [mid]; linarith⟩
              ⟨by dsimp only [mid]; linarith, le_rfl⟩
            rw [show mid - b = -(b - mid) by ring, abs_neg,
              abs_of_nonneg (by dsimp only [mid]; linarith)] at h1
            linarith
          have htri := dist_triangle (c a) (c mid) (c b)
          have ihm := ih a mid hmid1
          push_cast; linarith
        · have hba_pos : (m : ℝ) * L < a - b := by
            rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba_le)] at hle
          let mid : ℝ := b + (m : ℝ) * L
          have hmid1 : |mid - b| ≤ (m : ℝ) * L := by
            dsimp only [mid]; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
          have hmid2 : a - mid ≤ L := by
            dsimp only [mid]
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba_le), Nat.cast_succ] at hab
            linarith
          have hqg := hc.isQuasiGeodesic (by dsimp only [mid]; linarith : mid ≤ a) hmid2
            (Set.subset_univ _)
          have hd2 : dist (c mid) (c a) ≤ L + δ := by
            have h1 := hqg.dist_le ⟨le_rfl, by dsimp only [mid]; linarith⟩
              ⟨by dsimp only [mid]; linarith, le_rfl⟩
            rw [show mid - a = -(a - mid) by ring, abs_neg,
              abs_of_nonneg (by dsimp only [mid]; linarith)] at h1
            linarith
          have htri := dist_triangle (c a) (c mid) (c b)
          rw [dist_comm (c a) (c mid)] at htri
          have ihm := ih b mid hmid1
          rw [dist_comm (c b) (c mid)] at ihm
          push_cast; linarith
  refine hind ⌈|s₂ - s₁| / L⌉₊ s₁ s₂ ?_
  rw [← div_le_iff₀ hL]
  exact Nat.le_ceil _

/-- Time-shifted forward sequences along an $L$-local $(1, \delta)$-quasi-geodesic ($L > 12\delta$)
are Gromov-equivalent. -/
theorem gromovSeqEquiv_shift_of_isLocalQuasiGeodesic {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) (o : X) (t : ℝ) :
    GromovSeqEquiv o (fun n : ℕ ↦ c (n : ℝ)) (fun n : ℕ ↦ c (t + (n : ℝ))) := by
  have hL0 : 0 < L := by linarith [hδ.nonneg]
  have hseq := isGromovSeq_of_isLocalQuasiGeodesic hδ hc hL o
  let D : ℝ := (⌈|t| / L⌉₊ : ℝ) * (L + δ)
  intro M
  obtain ⟨N, hN⟩ := hseq (M + D)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := hN m hm n hn
  have hdist : dist (c (n : ℝ)) (c (t + (n : ℝ))) ≤ D := by
    have hd := dist_le_of_isLocalQuasiGeodesic hδ.nonneg hc hL0 (n : ℝ) (t + (n : ℝ))
    rwa [add_sub_cancel_right] at hd
  have hdiff := gromovProduct_sub_right_le' o (c (m : ℝ)) (c (n : ℝ)) (c (t + (n : ℝ)))
  linarith

/-- Time-shifted backward sequences along an $L$-local $(1, \delta)$-quasi-geodesic
($L > 12\delta$) are Gromov-equivalent. -/
theorem gromovSeqEquiv_neg_shift_of_isLocalQuasiGeodesic {δ L : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c)
    (hL : 12 * δ < L) (o : X) (t : ℝ) :
    GromovSeqEquiv o (fun n : ℕ ↦ c (-(n : ℝ))) (fun n : ℕ ↦ c (t - (n : ℝ))) := by
  have h1 := gromovSeqEquiv_shift_of_isLocalQuasiGeodesic hδ (isLocalQuasiGeodesic_neg hc) hL o (-t)
  refine fun M ↦ let ⟨N, hN⟩ := h1 M; ⟨N, fun m hm n hn ↦ ?_⟩
  have heq : -(-t + (n : ℝ)) = t - (n : ℝ) := by ring
  simpa only [heq] using hN m hm n hn

private lemma gromovSeqEquiv_change_bp {o₁ o₂ : X} {u v : ℕ → X}
    (huv : GromovSeqEquiv o₁ u v) : GromovSeqEquiv o₂ u v := fun M ↦
  let ⟨N, hN⟩ := huv (M + dist o₁ o₂)
  ⟨N, fun m hm n hn ↦ by
    have h := gromovProduct_sub_basepoint_le' o₁ o₂ (u m) (v n)
    linarith [hN m hm n hn]⟩

private lemma gromovSeqEquiv_trans' {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {u v w : ℕ → X} (huv : GromovSeqEquiv o u v) (hvw : GromovSeqEquiv o v w) :
    GromovSeqEquiv o u w := fun M ↦ by
  obtain ⟨N₁, hN₁⟩ := huv (M + δ)
  obtain ⟨N₂, hN₂⟩ := hvw (M + δ)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have h1 := hN₁ m ((le_max_left N₁ N₂).trans hm) m ((le_max_left N₁ N₂).trans hm)
  have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
  have hgp := hδ.le_gromovProduct o (u m) (v m) (w n)
  linarith [le_min h1 h2]

private lemma localQG_gp_neg_half_pos_half_le {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) :
    gromovProduct (c 0) (c (-(L / 2))) (c (L / 2)) ≤ (3 / 2) * δ := by
  let h : ℝ := L / 2
  have hh0 : 0 ≤ h := by dsimp only [h]; linarith [hδ.nonneg]
  have hqg := hc.isQuasiGeodesic (by linarith : -h ≤ h)
    (by dsimp only [h]; linarith) (Set.subset_univ _)
  have hnh : -h ∈ Set.Icc (-h) h := ⟨le_rfl, by linarith⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith, hh0⟩
  have hph : h ∈ Set.Icc (-h) h := ⟨by linarith, le_rfl⟩
  have hd_nh := (hqg.dist_le h0 hnh).trans_eq (by
    rw [sub_neg_eq_add, zero_add, abs_of_nonneg hh0, one_mul])
  have hd_ph := (hqg.dist_le h0 hph).trans_eq (by
    rw [zero_sub, abs_neg, abs_of_nonneg hh0, one_mul])
  have hd_2h := (hqg.le_dist hnh hph).trans' (by
    rw [inv_one, one_mul, show -h - h = -(2 * h) by ring, abs_neg,
      abs_of_nonneg (by positivity)])
  rw [gromovProduct_eq]
  linarith

private lemma localQG_gp_L_half_gt {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) :
    (9 / 2) * δ < gromovProduct (c 0) (c L) (c (L / 2)) := by
  let h : ℝ := L / 2
  have hh6 : 6 * δ < h := by dsimp only [h]; linarith
  have hh0 : 0 ≤ h := by linarith [hδ.nonneg]
  have hL0 : 0 ≤ L := by linarith [hδ.nonneg]
  have hqg := hc.isQuasiGeodesic hL0 (by linarith : L - 0 ≤ L) (Set.subset_univ _)
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL0⟩
  have hsh : h ∈ Set.Icc 0 L := ⟨hh0, by dsimp only [h]; linarith⟩
  have hsL : L ∈ Set.Icc 0 L := ⟨hL0, le_rfl⟩
  have hd0L := (hqg.le_dist hs0 hsL).trans' (by
    rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg hL0])
  have hd0h := (hqg.le_dist hs0 hsh).trans' (by
    rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg hh0])
  have hdhL := (hqg.dist_le hsh hsL).trans_eq (by
    rw [show h - L = -h by dsimp only [h]; ring, abs_neg, abs_of_nonneg hh0, one_mul])
  rw [gromovProduct_eq, dist_comm (c L) (c h)]
  linarith [hδ.nonneg]

/-- **Extended Gromov Product Bound along Local Quasi-Geodesics**: for any point $c(t)$ on an
$L$-local $(1, \delta)$-quasi-geodesic $c : \mathbb{R} \to X$ with $L > 12\delta$, if $u, v$
represent $c(-\infty)$ and $c(+\infty)$ respectively, then for every $x \in X$,
$\langle [u], [v] \rangle_x \le \mathrm{ofReal}(\mathrm{dist}(x, c(t)) + \frac{7}{2}\delta)$. -/
theorem extGromovProduct_le_of_isLocalQuasiGeodesic [IsGromovHyperbolic X]
    {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L)
    (t : ℝ) (x : X) {u v : ℕ → X}
    (hu : IsGromovSeq x u) (hv : IsGromovSeq x v)
    (hu_eq : GromovSeqEquiv (c t) u (fun n : ℕ ↦ c (-(n : ℝ))))
    (hv_eq : GromovSeqEquiv (c t) v (fun n : ℕ ↦ c (n : ℝ))) :
    extGromovProduct x (GromovCompactification.inr x (GromovBoundary.mk u hu))
      (GromovCompactification.inr x (GromovBoundary.mk v hv)) ≤
      ENNReal.ofReal (dist x (c t) + (7 / 2) * δ) := by
  let c' : ℝ → X := fun s ↦ c (t + s)
  have hc' := isLocalQuasiGeodesic_shift hc t
  have hu_shift : GromovSeqEquiv (c t) u (fun n : ℕ ↦ c' (-(n : ℝ))) := by
    have hs := gromovSeqEquiv_neg_shift_of_isLocalQuasiGeodesic hδ hc hL (c t) t
    have heq : (fun n : ℕ ↦ c' (-(n : ℝ))) = (fun n : ℕ ↦ c (t - (n : ℝ))) := by
      ext n; simp [c', sub_eq_add_neg]
    rw [heq]
    exact gromovSeqEquiv_trans' hδ hu_eq hs
  have hv_shift : GromovSeqEquiv (c t) v (fun n : ℕ ↦ c' (n : ℝ)) :=
    gromovSeqEquiv_trans' hδ hv_eq (gromovSeqEquiv_shift_of_isLocalQuasiGeodesic hδ hc hL (c t) t)
  rw [extGromovProduct_inr_inr, boundaryGromovProduct_def]
  refine iSup₂_le fun u' hu' ↦ iSup_le fun hu'_eq ↦
    iSup₂_le fun v' hv' ↦ iSup_le fun hv'_eq ↦ ?_
  have hu'_ct : GromovSeqEquiv (c t) u' (fun n : ℕ ↦ c' (-(n : ℝ))) :=
    gromovSeqEquiv_trans' hδ
      (gromovSeqEquiv_change_bp ((GromovBoundary.mk_eq_mk_iff hu' hu).mp hu'_eq)) hu_shift
  have hv'_ct : GromovSeqEquiv (c t) v' (fun n : ℕ ↦ c' (n : ℝ)) :=
    gromovSeqEquiv_trans' hδ
      (gromovSeqEquiv_change_bp ((GromovBoundary.mk_eq_mk_iff hv' hv).mp hv'_eq)) hv_shift
  obtain ⟨N₁, hN₁⟩ := hu'_ct ((13 / 2) * δ + 1)
  obtain ⟨N₂, hN₂⟩ := hv'_ct ((13 / 2) * δ + 1)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max L (max (N₁ : ℝ) (N₂ : ℝ)))
  have hN₀_L : L ≤ (N₀ : ℝ) := (le_max_left _ _).trans hN₀
  have hN₀_1 : N₁ ≤ N₀ :=
    Nat.cast_le (α := ℝ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hN₀))
  have hN₀_2 : N₂ ≤ N₀ :=
    Nat.cast_le (α := ℝ).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hN₀))
  let h : ℝ := L / 2
  have hgp_half_mid : gromovProduct (c' 0) (c' (-h)) (c' h) ≤ (3 / 2) * δ :=
    localQG_gp_neg_half_pos_half_le hδ hc' hL
  have hgp_pos_Lh : (9 / 2) * δ < gromovProduct (c' 0) (c' L) (c' h) :=
    localQG_gp_L_half_gt hδ hc' hL
  have hgp_neg_Lh : (9 / 2) * δ < gromovProduct (c' 0) (c' (-L)) (c' (-h)) := by
    simpa only [neg_zero] using localQG_gp_L_half_gt hδ (isLocalQuasiGeodesic_neg hc') hL
  have hseq_ct : ∀ m ≥ N₁, ∀ n ≥ N₂,
      gromovProduct (c t) (u' m) (v' n) ≤ (7 / 2) * δ := fun m hm n hn ↦ by
    have h1 : (13 / 2) * δ < gromovProduct (c' 0) (u' m) (c' (-(N₀ : ℝ))) := by
      have h1' := hN₁ m hm N₀ hN₀_1
      have h1'' : (13 / 2) * δ < gromovProduct (c t) (u' m) (c (t + -(N₀ : ℝ))) := by
        simpa only using h1'.trans_lt' (by linarith)
      simpa only [c', add_zero] using h1''
    have h2 : (13 / 2) * δ < gromovProduct (c' 0) (v' n) (c' (N₀ : ℝ)) := by
      have h2' := hN₂ n hn N₀ hN₀_2
      have h2'' : (13 / 2) * δ < gromovProduct (c t) (v' n) (c (t + (N₀ : ℝ))) := by
        simpa only using h2'.trans_lt' (by linarith)
      simpa only [c', add_zero] using h2''
    have ha_negL : (13 / 2) * δ < gromovProduct (c' 0) (c' (-(N₀ : ℝ))) (c' (-L)) := by
      have ha_gt := localQG_gp_two_h_gt hδ (isLocalQuasiGeodesic_neg hc') hL hN₀_L
      simpa only [neg_zero] using ha_gt
    have hb_posL : (13 / 2) * δ < gromovProduct (c' 0) (c' (N₀ : ℝ)) (c' L) :=
      localQG_gp_two_h_gt hδ hc' hL hN₀_L
    have hu'_negL : (11 / 2) * δ < gromovProduct (c' 0) (u' m) (c' (-L)) := by
      have hhyp := hδ.le_gromovProduct (c' 0) (u' m) (c' (-(N₀ : ℝ))) (c' (-L))
      linarith [lt_min h1 ha_negL]
    have hv'_posL : (11 / 2) * δ < gromovProduct (c' 0) (v' n) (c' L) := by
      have hhyp := hδ.le_gromovProduct (c' 0) (v' n) (c' (N₀ : ℝ)) (c' L)
      linarith [lt_min h2 hb_posL]
    have hu'_negh : (7 / 2) * δ < gromovProduct (c' 0) (u' m) (c' (-h)) := by
      have hhyp := hδ.le_gromovProduct (c' 0) (u' m) (c' (-L)) (c' (-h))
      have hmin := lt_min
        (by linarith [hδ.nonneg] : (9 / 2) * δ < gromovProduct (c' 0) (u' m) (c' (-L)))
        hgp_neg_Lh
      linarith
    have hv'_posh : (7 / 2) * δ < gromovProduct (c' 0) (v' n) (c' h) := by
      have hhyp := hδ.le_gromovProduct (c' 0) (v' n) (c' L) (c' h)
      have hmin := lt_min
        (by linarith [hδ.nonneg] : (9 / 2) * δ < gromovProduct (c' 0) (v' n) (c' L))
        hgp_pos_Lh
      linarith
    have hu'_posh : gromovProduct (c' 0) (u' m) (c' h) ≤ (5 / 2) * δ := by
      have hhyp := hδ.le_gromovProduct (c' 0) (c' (-h)) (u' m) (c' h)
      rw [gromovProduct_comm (c' 0) (c' (-h)) (u' m)] at hhyp
      rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
      · exfalso; linarith [hδ.nonneg]
      · linarith
    have hhyp := hδ.le_gromovProduct (c' 0) (u' m) (v' n) (c' h)
    have hres : gromovProduct (c' 0) (u' m) (v' n) ≤ (7 / 2) * δ := by
      rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
      · linarith
      · exfalso; linarith
    simpa only [c', add_zero] using hres
  rw [seqPairLiminf_def]
  refine iSup_le fun N ↦ ?_
  let M₀ : ℕ := max N (max N₁ N₂)
  have hM₀_N : M₀ ≥ N := le_max_left N _
  have hM₀_1 : M₀ ≥ N₁ := (le_max_left N₁ N₂).trans (le_max_right N _)
  have hM₀_2 : M₀ ≥ N₂ := (le_max_right N₁ N₂).trans (le_max_right N _)
  refine (iInf_le_of_le M₀ (iInf_le _ hM₀_N)).trans
    ((iInf_le_of_le M₀ (iInf_le _ hM₀_N)).trans ?_)
  have hbp := gromovProduct_sub_basepoint_le' x (c t) (u' M₀) (v' M₀)
  have hct := hseq_ct M₀ hM₀_1 M₀ hM₀_2
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- On any point $p = c(t)$ of an $L$-local $(1, \delta)$-quasi-geodesic $c : \mathbb{R} \to X$
with $L > 12\delta$,
$\langle c(-\infty), c(+\infty) \rangle_{c(t)} \le \mathrm{ofReal}(\frac{7}{2}\delta)$. -/
theorem extGromovProduct_self_le_of_isLocalQuasiGeodesic [IsGromovHyperbolic X]
    {δ L : ℝ} (hδ : IsGromovHyperbolicWith δ X) {c : ℝ → X}
    (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) (t : ℝ)
    {u v : ℕ → X} (hu : IsGromovSeq (c t) u) (hv : IsGromovSeq (c t) v)
    (hu_eq : GromovSeqEquiv (c t) u (fun n : ℕ ↦ c (-(n : ℝ))))
    (hv_eq : GromovSeqEquiv (c t) v (fun n : ℕ ↦ c (n : ℝ))) :
    extGromovProduct (c t) (GromovCompactification.inr (c t) (GromovBoundary.mk u hu))
      (GromovCompactification.inr (c t) (GromovBoundary.mk v hv)) ≤
      ENNReal.ofReal ((7 / 2) * δ) := by
  simpa only [dist_self, zero_add] using
    extGromovProduct_le_of_isLocalQuasiGeodesic hδ hc hL t (c t) hu hv hu_eq hv_eq

end LocalQuasiGeodesicEstimates

end Metric

end
