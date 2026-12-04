module

public import PaperLib.KnotTheory.Khovanov.LittleBox

import PaperLib.KnotTheory.Khovanov.BoxCenterExtension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Cube-Boundary Lipschitz Extension for Little K-Box Families

This module establishes Lipschitz bounds for operadic composition of little `K`-box families and
proves `PaperLib.KhovanovHomotopy.exists_lipschitz_boxFamily_extension`, extending any
`src`-fiberwise disjoint, Lipschitz family of little `K`-boxes on the cube boundary `∂([0, 1]^r)`
to the full cube `[0, 1]^r` whenever `1 ≤ r < K`, together with a sharpness counterexample at
`r = 1, K = 1`, working under standard Lean axioms.

## Main definitions

None; this module builds on `PaperLib.KhovanovHomotopy.LittleBox`,
`PaperLib.KhovanovHomotopy.unitCubeSet`, and `PaperLib.KhovanovHomotopy.cubeBoundarySet`.

## Main results

* `PaperLib.KhovanovHomotopy.lipschitzOnWith_littleBox_compose`: Lipschitz bound `3 * L₁ + L₂`
  for the lower and upper endpoint maps of a pointwise operadic composite of two Lipschitz
  families of little `K`-boxes.
* `PaperLib.KhovanovHomotopy.exists_lipschitz_boxFamily_extension`: Lipschitz, `src`-fiberwise
  disjoint extension of little `K`-box families from `∂([0, 1]^r)` to `[0, 1]^r` when
  `1 ≤ r < K`.
* `PaperLib.KhovanovHomotopy.lipschitz_boxFamily_extension_sharpness_one`: counterexample showing
  failure of Lipschitz disjoint extension at `r = 1, K = 1`.

## References

* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
-/

public section

noncomputable section

open scoped NNReal

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Lipschitz Stability of Operadic Box Composition -/

private lemma lipschitzOnWith_littleBox_endpoint_compose {r K : ℕ} {s : Set (Fin r → ℝ)}
    {B₁ : (Fin r → ℝ) → LittleBox K} {v : (Fin r → ℝ) → Fin K → ℝ} {L₁ L₂ : ℝ≥0}
    (h1_lo : LipschitzOnWith L₁ (fun t ↦ (B₁ t).lo) s)
    (h1_hi : LipschitzOnWith L₁ (fun t ↦ (B₁ t).hi) s)
    (hv_lip : LipschitzOnWith L₂ v s) (hv_bd : ∀ t k, 0 ≤ v t k ∧ v t k ≤ 1) :
    LipschitzOnWith (3 * L₁ + L₂)
      (fun t k ↦ (B₁ t).lo k + ((B₁ t).hi k - (B₁ t).lo k) * v t k) s := by
  refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' ↦
    (dist_pi_le_iff (by positivity)).2 fun k ↦ ?_
  have hlo : |(B₁ t).lo k - (B₁ t').lo k| ≤ (L₁ : ℝ) * dist t t' := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (B₁ t).lo (B₁ t').lo k).trans (h1_lo.dist_le_mul t ht t' ht')
  have hhi : |(B₁ t).hi k - (B₁ t').hi k| ≤ (L₁ : ℝ) * dist t t' := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (B₁ t).hi (B₁ t').hi k).trans (h1_hi.dist_le_mul t ht t' ht')
  have hv : |v t k - v t' k| ≤ (L₂ : ℝ) * dist t t' := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (v t) (v t') k).trans (hv_lip.dist_le_mul t ht t' ht')
  have hv_abs : |v t k| ≤ 1 := abs_le.mpr ⟨by linarith [(hv_bd t k).1], (hv_bd t k).2⟩
  have hu_abs : |(B₁ t').hi k - (B₁ t').lo k| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(B₁ t').lo_lt_hi k],
      by linarith [(B₁ t').lo_pos k, (B₁ t').hi_lt_one k]⟩
  let dlo := (B₁ t).lo k - (B₁ t').lo k
  let dhi := (B₁ t).hi k - (B₁ t').hi k
  let dv := v t k - v t' k
  have hid : ((B₁ t).lo k + ((B₁ t).hi k - (B₁ t).lo k) * v t k) -
      ((B₁ t').lo k + ((B₁ t').hi k - (B₁ t').lo k) * v t' k) =
      dlo + (dhi - dlo) * v t k + ((B₁ t').hi k - (B₁ t').lo k) * dv := by
    dsimp [dlo, dhi, dv]; ring
  rw [Real.dist_eq, hid]
  have htri1 := abs_add_le (dlo + (dhi - dlo) * v t k) (((B₁ t').hi k - (B₁ t').lo k) * dv)
  have htri2 := abs_add_le dlo ((dhi - dlo) * v t k)
  have hsub : |dhi - dlo| ≤ |dhi| + |dlo| := by simpa using abs_sub_le dhi 0 dlo
  rw [abs_mul] at htri1; rw [abs_mul] at htri2
  have hm1 : |dhi - dlo| * |v t k| ≤ (|dhi| + |dlo|) * 1 :=
    mul_le_mul hsub hv_abs (abs_nonneg _) (by positivity)
  have hm2 : |(B₁ t').hi k - (B₁ t').lo k| * |dv| ≤ 1 * |dv| :=
    mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _)
  push_cast
  linarith [htri1, htri2, hm1, hm2, hlo, hhi, hv]

/-- Pointwise operadic composition of `L₁`- and `L₂`-Lipschitz families of little `K`-boxes is
`(3 * L₁ + L₂)`-Lipschitz on `s` in both endpoint maps. -/
theorem lipschitzOnWith_littleBox_compose {r K : ℕ} {s : Set (Fin r → ℝ)}
    {B₁ B₂ : (Fin r → ℝ) → LittleBox K} {L₁ L₂ : ℝ≥0}
    (h1_lo : LipschitzOnWith L₁ (fun t ↦ (B₁ t).lo) s)
    (h1_hi : LipschitzOnWith L₁ (fun t ↦ (B₁ t).hi) s)
    (h2_lo : LipschitzOnWith L₂ (fun t ↦ (B₂ t).lo) s)
    (h2_hi : LipschitzOnWith L₂ (fun t ↦ (B₂ t).hi) s) :
    LipschitzOnWith (3 * L₁ + L₂) (fun t ↦ ((B₁ t).compose (B₂ t)).lo) s ∧
    LipschitzOnWith (3 * L₁ + L₂) (fun t ↦ ((B₁ t).compose (B₂ t)).hi) s := by
  have hlo_eq : (fun t ↦ ((B₁ t).compose (B₂ t)).lo) =
      fun t k ↦ (B₁ t).lo k + ((B₁ t).hi k - (B₁ t).lo k) * (B₂ t).lo k := by
    ext t k; exact LittleBox.compose_lo (B₁ t) (B₂ t) k
  have hhi_eq : (fun t ↦ ((B₁ t).compose (B₂ t)).hi) =
      fun t k ↦ (B₁ t).lo k + ((B₁ t).hi k - (B₁ t).lo k) * (B₂ t).hi k := by
    ext t k; exact LittleBox.compose_hi (B₁ t) (B₂ t) k
  rw [hlo_eq, hhi_eq]
  exact ⟨lipschitzOnWith_littleBox_endpoint_compose h1_lo h1_hi h2_lo fun t k ↦
      ⟨((B₂ t).lo_pos k).le, (((B₂ t).lo_lt_hi k).trans ((B₂ t).hi_lt_one k)).le⟩,
    lipschitzOnWith_littleBox_endpoint_compose h1_lo h1_hi h2_hi fun t k ↦
      ⟨(((B₂ t).lo_pos k).trans ((B₂ t).lo_lt_hi k)).le, ((B₂ t).hi_lt_one k).le⟩⟩

/-! ### 2. Collar Box Extension from Cube Boundaries -/

private lemma lipschitzOnWith_add {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E]
    {Kf Kg : ℝ≥0} {f g : α → E} {s : Set α} (hf : LipschitzOnWith Kf f s)
    (hg : LipschitzOnWith Kg g s) : LipschitzOnWith (Kf + Kg) (fun x ↦ f x + g x) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    have := hf.dist_le_mul x hx y hy; have := hg.dist_le_mul x hx y hy
    rw [dist_eq_norm] at *; rw [add_sub_add_comm]; push_cast
    exact (norm_add_le _ _).trans (by linarith)

private lemma lipschitzOnWith_sub {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E]
    {Kf Kg : ℝ≥0} {f g : α → E} {s : Set α} (hf : LipschitzOnWith Kf f s)
    (hg : LipschitzOnWith Kg g s) : LipschitzOnWith (Kf + Kg) (fun x ↦ f x - g x) s := by
  simpa [sub_eq_add_neg] using lipschitzOnWith_add hf hg.neg

private lemma lipschitzOnWith_half_comb {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ≥0} {f g : α → E} {s : Set α}
    (hfg : LipschitzOnWith (K + K) (fun x ↦ f x + g x) s) :
    LipschitzOnWith K (fun x ↦ (1 / 2 : ℝ) • (f x + g x)) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    have h := hfg.dist_le_mul x hx y hy; rw [dist_eq_norm] at h; push_cast at h
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith

private lemma lipschitzOnWith_smul_of_bounded {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ka Kf Ma Mf : ℝ≥0} {a : α → ℝ} {f : α → E}
    {s : Set α} (ha : LipschitzOnWith Ka a s) (hf : LipschitzOnWith Kf f s)
    (hba : ∀ x ∈ s, |a x| ≤ Ma) (hbf : ∀ x ∈ s, ‖f x‖ ≤ Mf) :
    LipschitzOnWith (Ka * Mf + Ma * Kf) (fun x ↦ a x • f x) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [dist_eq_norm, show a x • f x - a y • f y = (a x - a y) • f x + a y • (f x - f y)
      from by rw [sub_smul, smul_sub]; abel]
    have h1 : ‖(a x - a y) • f x + a y • (f x - f y)‖ ≤
        |a x - a y| * ‖f x‖ + |a y| * ‖f x - f y‖ :=
      (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
    have h2 : |a x - a y| * ‖f x‖ + |a y| * ‖f x - f y‖ ≤
        ((Ka : ℝ) * dist x y) * (Mf : ℝ) + (Ma : ℝ) * ((Kf : ℝ) * dist x y) := by
      gcongr; exacts [by simpa [Real.dist_eq] using ha.dist_le_mul x hx y hy, hbf x hx,
        hba y hy, by simpa [dist_eq_norm] using hf.dist_le_mul x hx y hy]
    exact (h1.trans h2).trans_eq (by push_cast; ring)

private lemma exists_pos_min_finset {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsCompact s) (hne_s : s.Nonempty) (pairs : Finset ι) (f : ι → α → ℝ)
    (hfc : ∀ p ∈ pairs, ContinuousOn (f p) s) (hfp : ∀ p ∈ pairs, ∀ x ∈ s, 0 < f p x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ s, ∀ p ∈ pairs, m ≤ f p x := by
  by_cases hne : pairs.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hs.exists_isMinOn hne_s (ContinuousOn.finset_inf'_apply hne hfc)
    exact ⟨pairs.inf' hne (fun p ↦ f p x₀), (Finset.lt_inf'_iff hne).2 fun p hp ↦ hfp p hp x₀ hx₀,
      fun x hx p hp ↦ (hmin hx).trans (Finset.inf'_le (fun p ↦ f p x) hp)⟩
  · exact ⟨1, zero_lt_one, fun _ _ p hp ↦ False.elim (hne ⟨p, hp⟩)⟩

private lemma mul_lt_of_le_div_add_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc : c ≤ b / (a + 1)) : a * c < b :=
  (mul_le_mul_of_nonneg_left hc ha).trans_lt
    ((mul_lt_mul_of_pos_right (by linarith) (by positivity)).trans_eq
      (mul_div_cancel₀ b (by linarith)))

private def collarAlpha (r : ℕ) (ε : ℝ) (t : Fin r → ℝ) : ℝ :=
  max 0 (1 - (1 - ‖cubeToBall r t‖) / ε)

private lemma lipschitzWith_collarAlpha {r : ℕ} {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (2 / ε)) (collarAlpha r ε) := by
  refine LipschitzWith.of_le_add_mul' (2 / ε) fun t s ↦ max_le
    (add_nonneg (le_max_left _ _) (mul_nonneg (by positivity) dist_nonneg)) ?_
  have hnorm : ‖cubeToBall r t‖ - ‖cubeToBall r s‖ ≤ 2 * dist t s :=
    (le_abs_self _).trans <| (abs_norm_sub_norm_le _ _).trans
      (by rw [← dist_eq_norm]; exact (lipschitzWith_cubeToBall r).dist_le_mul t s)
  calc 1 - (1 - ‖cubeToBall r t‖) / ε
      = (1 - (1 - ‖cubeToBall r s‖) / ε) + (‖cubeToBall r t‖ - ‖cubeToBall r s‖) / ε := by
        field_simp [hε.ne']; ring
    _ ≤ collarAlpha r ε s + (2 / ε) * dist t s := by
        gcongr; exacts [le_max_right _ _,
          (div_le_div_of_nonneg_right hnorm hε.le).trans_eq (by ring)]

private lemma collarAlpha_mem {r : ℕ} {ε : ℝ} (hε : 0 < ε) {t : Fin r → ℝ}
    (ht : t ∈ unitCubeSet r) : 0 ≤ collarAlpha r ε t ∧ collarAlpha r ε t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by
    have hnorm : ‖cubeToBall r t‖ ≤ 1 := by
      simpa [dist_zero_right] using cubeToBall_mem_closedBall_iff.mpr ht
    linarith [div_nonneg (sub_nonneg.mpr hnorm) hε.le])⟩

private lemma collarAlpha_bd {r : ℕ} (hr : 1 ≤ r) (ε : ℝ) {t : Fin r → ℝ}
    (ht : t ∈ cubeBoundarySet r) : collarAlpha r ε t = 1 := by
  simp [collarAlpha, show ‖cubeToBall r t‖ = 1 from by
    simpa [dist_zero_right] using (cubeToBall_mem_sphere_iff hr).mpr ht]

private lemma collarAlpha_eq_zero {r : ℕ} {ε : ℝ} (hε : 0 < ε) {t : Fin r → ℝ}
    (h : ‖cubeToBall r t‖ ≤ 1 - ε) : collarAlpha r ε t = 0 := by
  simp only [collarAlpha, max_eq_left_iff]; rw [sub_nonpos, le_div_iff₀ hε, one_mul]; linarith

/-- Extension of a boundary box family `bdry : (Fin r → ℝ) → A → LittleBox K` that is
Lipschitz and `src`-fiberwise disjoint on `∂([0, 1]^r)` to a Lipschitz and `src`-fiberwise
disjoint box family on the full cube `[0, 1]^r`, whenever `1 ≤ r < K`. -/
theorem exists_lipschitz_boxFamily_extension {r K : ℕ} (hrK : r < K) (hr : 1 ≤ r)
    {A X : Type*} [Finite A] (src : A → X) (bdry : (Fin r → ℝ) → A → LittleBox K)
    (hbdry_disj : ∀ t ∈ cubeBoundarySet r, ∀ a₁ a₂,
      a₁ ≠ a₂ → src a₁ = src a₂ → (bdry t a₁).Disjoint (bdry t a₂))
    (hbdry_lip : ∃ L : ℝ≥0, ∀ a,
      LipschitzOnWith L (fun t ↦ (bdry t a).lo) (cubeBoundarySet r) ∧
      LipschitzOnWith L (fun t ↦ (bdry t a).hi) (cubeBoundarySet r)) :
    ∃ (ext : (Fin r → ℝ) → A → LittleBox K) (L' : ℝ≥0),
      (∀ t ∈ cubeBoundarySet r, ∀ a, ext t a = bdry t a) ∧
      (∀ t ∈ unitCubeSet r, ∀ a₁ a₂,
        a₁ ≠ a₂ → src a₁ = src a₂ → (ext t a₁).Disjoint (ext t a₂)) ∧
      (∀ a, LipschitzOnWith L' (fun t ↦ (ext t a).lo) (unitCubeSet r) ∧
        LipschitzOnWith L' (fun t ↦ (ext t a).hi) (unitCubeSet r)) := by
  classical
  by_cases hA : IsEmpty A
  · exact ⟨bdry, 0, fun _ _ a ↦ isEmptyElim a, fun _ _ a₁ ↦ isEmptyElim a₁,
      fun a ↦ isEmptyElim a⟩
  rw [not_isEmpty_iff] at hA; cases nonempty_fintype A
  have : Nonempty (Fin K) := ⟨⟨0, (zero_lt_one.trans_le hr).trans hrK⟩⟩
  let t₀ : Fin r → ℝ := fun _ ↦ 0
  have ht₀_bd : t₀ ∈ cubeBoundarySet r :=
    mem_cubeBoundarySet_iff.mpr
      ⟨mem_unitCubeSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, ⟨⟨0, hr⟩, Or.inl rfl⟩⟩
  rcases hbdry_lip with ⟨L, hL⟩
  let c_bdry a t : Fin K → ℝ := (1 / 2 : ℝ) • ((bdry t a).lo + (bdry t a).hi)
  let w_bdry a t : Fin K → ℝ := (1 / 2 : ℝ) • ((bdry t a).hi - (bdry t a).lo)
  have hcw (a t k) : c_bdry a t k - w_bdry a t k = (bdry t a).lo k ∧
      c_bdry a t k + w_bdry a t k = (bdry t a).hi k := by
    simp only [c_bdry, w_bdry, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    exact ⟨by ring, by ring⟩
  have hc_lip a := lipschitzOnWith_half_comb (lipschitzOnWith_add (hL a).1 (hL a).2)
  have hw_lip a : LipschitzOnWith L (w_bdry a) (cubeBoundarySet r) := by
    simpa [w_bdry, sub_eq_add_neg] using
      lipschitzOnWith_half_comb (lipschitzOnWith_add (hL a).2 (hL a).1.neg)
  have hlo_c a k := (continuous_apply k).comp_continuousOn (hL a).1.continuousOn
  have hhi_c a k := (continuous_apply k).comp_continuousOn (hL a).2.continuousOn
  obtain ⟨δ, hδ_pos, hδ_min⟩ :=
    exists_pos_min_finset (isCompact_cubeBoundarySet r) ⟨t₀, ht₀_bd⟩
      (Finset.univ : Finset (A × Fin K))
      (fun p u ↦ min ((bdry u p.1).lo p.2) (1 - (bdry u p.1).hi p.2))
      (fun p _ ↦ lipschitzWith_min.continuous.comp_continuousOn
        ((hlo_c p.1 p.2).prodMk (continuousOn_const.sub (hhi_c p.1 p.2))))
      fun p _ u _ ↦
        lt_min ((bdry u p.1).lo_pos p.2) (sub_pos.mpr ((bdry u p.1).hi_lt_one p.2))
  have hδ_le u (hu : u ∈ cubeBoundarySet r) a k :
      δ ≤ (bdry u a).lo k ∧ (bdry u a).hi k ≤ 1 - δ :=
    ⟨(hδ_min u hu (a, k) (Finset.mem_univ _)).trans (min_le_left _ _),
      by linarith only [(hδ_min u hu (a, k) (Finset.mem_univ _)).trans (min_le_right _ _)]⟩
  have hδ_half : δ < 1 / 2 := by
    obtain ⟨a₀⟩ := hA; obtain ⟨k₀⟩ := ‹Nonempty (Fin K)›
    linarith only [hδ_le t₀ ht₀_bd a₀ k₀, (bdry t₀ a₀).lo_lt_hi k₀]
  have hc_box t (ht : t ∈ cubeBoundarySet r) a k :
      δ ≤ c_bdry a t k ∧ c_bdry a t k ≤ 1 - δ := by
    obtain ⟨h1, h2⟩ := hδ_le t ht a k; have := (bdry t a).lo_lt_hi k
    simp only [c_bdry, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; exact ⟨by linarith, by linarith⟩
  have hc_ne t (ht : t ∈ cubeBoundarySet r) a₁ a₂ (hne : a₁ ≠ a₂) (hsrc : src a₁ = src a₂)
      (heq : c_bdry a₁ t = c_bdry a₂ t) : False := by
    rcases (LittleBox.disjoint_iff _ _).mp (hbdry_disj t ht a₁ a₂ hne hsrc) with ⟨k, h | h⟩ <;>
      · have hk := congrFun heq k
        simp only [c_bdry, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk
        linarith [(bdry t a₁).lo_lt_hi k, (bdry t a₂).lo_lt_hi k]
  obtain ⟨c, Lc, hc_bdry, hc_in_box, hc_lip', hc_disj⟩ :=
    exists_center_extension hrK hr src hδ_pos hδ_half c_bdry hc_lip hc_box hc_ne
  obtain ⟨w_min, hw_min_pos, hw_min_le⟩ :=
    exists_pos_min_finset (isCompact_cubeBoundarySet r) ⟨t₀, ht₀_bd⟩
      (Finset.univ : Finset (A × Fin K)) (fun p u ↦ w_bdry p.1 u p.2)
      (fun p _ ↦ continuousOn_const.mul ((hhi_c p.1 p.2).sub (hlo_c p.1 p.2))) fun p _ u _ ↦ by
        have := (bdry u p.1).width_pos p.2
        simp only [w_bdry, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith
  let pairs := Finset.univ.filter fun p : A × A ↦ p.1 ≠ p.2 ∧ src p.1 = src p.2
  obtain ⟨d_min, hd_min_pos, hd_min_le⟩ :=
    exists_pos_min_finset (isCompact_unitCubeSet r)
      ⟨t₀, cubeBoundarySet_subset_unitCubeSet r ht₀_bd⟩ pairs
      (fun p t ↦ dist (c p.1 t) (c p.2 t))
      (fun p _ t ht ↦ ((hc_lip' p.1).continuousOn t ht).dist ((hc_lip' p.2).continuousOn t ht))
      fun p hp t ht ↦ by
        rw [Finset.mem_filter] at hp; exact dist_pos.mpr (hc_disj t ht p.1 p.2 hp.2.1 hp.2.2)
  let sepK u (p : A × A) k :=
    max ((bdry u p.2).lo k - (bdry u p.1).hi k) ((bdry u p.1).lo k - (bdry u p.2).hi k)
  obtain ⟨gap_min, hgap_min_pos, hgap_min_le⟩ :=
    exists_pos_min_finset (isCompact_cubeBoundarySet r) ⟨t₀, ht₀_bd⟩ pairs
      (fun p u ↦ Finset.univ.sup' Finset.univ_nonempty (sepK u p))
      (fun p _ ↦ ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
        lipschitzWith_max.continuous.comp_continuousOn
          (((hlo_c p.2 k).sub (hhi_c p.1 k)).prodMk ((hlo_c p.1 k).sub (hhi_c p.2 k))))
      fun p hp u hu ↦ by
        rw [Finset.mem_filter] at hp
        rcases (LittleBox.disjoint_iff _ _).mp (hbdry_disj u hu p.1 p.2 hp.2.1 hp.2.2) with
          ⟨k, hlt | hlt⟩ <;>
          exact (by simp [sepK, sub_pos.mpr hlt] : 0 < sepK u p k).trans_le
            (Finset.le_sup' (sepK u p) (Finset.mem_univ k))
  choose W hW_lip hW_eq using fun a ↦ (hw_lip a).extend_pi
  let r₀ := min (min w_min (δ / 2)) (d_min / 4)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hw_min_pos (by linarith)) (by linarith)
  have hr₀_w : r₀ ≤ w_min := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_δ : r₀ < δ := by linarith [((min_le_left _ _).trans (min_le_right _ _) : r₀ ≤ δ / 2)]
  have hr₀_d : 2 * r₀ < d_min := by linarith [min_le_right (min w_min (δ / 2)) (d_min / 4)]
  let ε := min (1 / 2) (min (w_min / ((L : ℝ) + 1))
    (min (δ / ((Lc : ℝ) + L + 1)) (gap_min / ((Lc : ℝ) + L + 1))))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (lt_min (div_pos hw_min_pos (by positivity))
      (lt_min (div_pos hδ_pos (by positivity)) (div_pos hgap_min_pos (by positivity))))
  have hε_w : (L : ℝ) * (ε / 2) < w_min :=
    (mul_le_mul_of_nonneg_left (half_le_self hε_pos.le) L.coe_nonneg).trans_lt
      (mul_lt_of_le_div_add_one L.coe_nonneg hw_min_pos
        ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_δ : ((Lc : ℝ) + L) * (ε / 2) < δ :=
    (mul_le_mul_of_nonneg_left (half_le_self hε_pos.le) (by positivity)).trans_lt
      (mul_lt_of_le_div_add_one (by positivity) hδ_pos
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hε_gap : ((Lc : ℝ) + L) * ε < gap_min :=
    mul_lt_of_le_div_add_one (by positivity) hgap_min_pos
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let w a t k := r₀ + collarAlpha r ε t * (W a t k - r₀)
  have hw_eq_bd t (ht : t ∈ cubeBoundarySet r) a : w a t = w_bdry a t := by
    ext k; simp [w, collarAlpha_bd hr ε ht, hW_eq a ht]
  have hcollar_est t (ht : t ∈ unitCubeSet r) (hgt : 1 - ε < ‖cubeToBall r t‖) :
      ∃ t' ∈ cubeBoundarySet r, dist t t' < ε / 2 ∧
        (∀ a k, 0 < w a t k ∧ w a t k ≤ w_bdry a t' k + (L : ℝ) * (ε / 2)) ∧
        (∀ a k, |c a t k - c_bdry a t' k| ≤ (Lc : ℝ) * (ε / 2)) := by
    let x := cubeToBall r t; let t' := ballToCube r (‖x‖⁻¹ • x)
    have hx_le : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using cubeToBall_mem_closedBall_iff.mpr ht
    have hx_pos : 0 < ‖x‖ := by linarith only [hgt, (min_le_left _ _ : ε ≤ 1 / 2)]
    have hunit_sph : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, norm_smul] using inv_mul_cancel₀ hx_pos.ne'
    have ht'_bd : t' ∈ cubeBoundarySet r :=
      (cubeToBall_mem_sphere_iff hr).mp (by rw [cubeToBall_ballToCube]; exact hunit_sph)
    have hdist_tt' : dist t t' < ε / 2 := by
      have hxx' : dist x (‖x‖⁻¹ • x) < ε := by
        rw [dist_eq_norm, show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x from by simp [sub_smul],
          norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hx_pos).mpr hx_le)),
          show -(1 - ‖x‖⁻¹) * ‖x‖ = 1 - ‖x‖ from by field_simp [hx_pos.ne']; ring]
        linarith only [hgt]
      have h1 := (lipschitzWith_ballToCube r).dist_le_mul x (‖x‖⁻¹ • x)
      rw [ballToCube_cubeToBall] at h1; push_cast at h1; linarith
    have ha_mem := collarAlpha_mem hε_pos ht
    refine ⟨t', ht'_bd, hdist_tt', fun a k ↦ ?_, fun a k ↦ ?_⟩
    · have hW_near : |W a t k - w_bdry a t' k| ≤ (L : ℝ) * (ε / 2) := by
        have hc := (dist_le_pi_dist (W a t) (W a t') k).trans ((hW_lip a).dist_le_mul t t')
        rw [← congrFun (hW_eq a ht'_bd) k, Real.dist_eq] at hc
        exact hc.trans (mul_le_mul_of_nonneg_left hdist_tt'.le L.coe_nonneg)
      have hwmin := hw_min_le t' ht'_bd (a, k) (Finset.mem_univ _)
      have hWb := abs_sub_le_iff.1 hW_near
      rw [show w a t k = (1 - collarAlpha r ε t) * r₀ + collarAlpha r ε t * W a t k
        from by simp only [w]; ring]
      have hW_pos : 0 < W a t k := by linarith only [hWb.2, hwmin, hε_w]
      have hlo_w : min r₀ (W a t k) ≤
          (1 - collarAlpha r ε t) * r₀ + collarAlpha r ε t * W a t k := by
        nlinarith [min_le_left r₀ (W a t k), min_le_right r₀ (W a t k), ha_mem.1, ha_mem.2]
      refine ⟨(lt_min hr₀_pos hW_pos).trans_le hlo_w, ?_⟩
      nlinarith only [sub_nonneg.mpr ha_mem.2, ha_mem.1, hWb.1, hr₀_w.trans hwmin,
        mul_nonneg L.coe_nonneg (by positivity : 0 ≤ ε / 2)]
    · have hc := (dist_le_pi_dist (c a t) (c a t') k).trans
        ((hc_lip' a).dist_le_mul t ht t' (cubeBoundarySet_subset_unitCubeSet r ht'_bd))
      rw [congrFun (hc_bdry t' ht'_bd a) k, Real.dist_eq] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left hdist_tt'.le Lc.coe_nonneg)
  have hbox_valid t (ht : t ∈ unitCubeSet r) a k :
      0 < c a t k - w a t k ∧ c a t k - w a t k < c a t k + w a t k ∧ c a t k + w a t k < 1 := by
    by_cases hgt : 1 - ε < ‖cubeToBall r t‖
    · obtain ⟨t', ht'_bd, _, hw_est, hc_near⟩ := hcollar_est t ht hgt
      have hc_b := abs_sub_le_iff.1 (hc_near a k)
      exact ⟨by linarith only [hc_b.2, (hw_est a k).2, (hδ_le t' ht'_bd a k).1, (hcw a t' k).1,
          hε_δ], by linarith only [(hw_est a k).1],
        by linarith only [hc_b.1, (hw_est a k).2, (hδ_le t' ht'_bd a k).2, (hcw a t' k).2,
          hε_δ]⟩
    · push Not at hgt
      rw [show w a t k = r₀ by simp [w, collarAlpha_eq_zero hε_pos hgt]]
      obtain ⟨h1, h2⟩ := hc_in_box t ht a k
      exact ⟨by linarith only [h1, hr₀_δ], by linarith only [hr₀_pos],
        by linarith only [h2, hr₀_δ]⟩
  let ext : (Fin r → ℝ) → A → LittleBox K := fun t a ↦
    if ht : t ∈ unitCubeSet r then
      ⟨fun k ↦ c a t k - w a t k, fun k ↦ c a t k + w a t k,
        fun k ↦ (hbox_valid t ht a k).1, fun k ↦ (hbox_valid t ht a k).2.1,
        fun k ↦ (hbox_valid t ht a k).2.2⟩
    else bdry t₀ a
  have hlo_ext u (hu : u ∈ unitCubeSet r) a : (ext u a).lo = c a u - w a u := by
    dsimp only [ext]; split_ifs; rfl
  have hhi_ext u (hu : u ∈ unitCubeSet r) a : (ext u a).hi = c a u + w a u := by
    dsimp only [ext]; split_ifs; rfl
  let M0 : ℝ≥0 :=
    Finset.univ.sup' Finset.univ_nonempty fun a : A ↦ ‖W a t₀ - fun _ ↦ r₀‖₊
  let Lw : ℝ≥0 := Real.toNNReal (2 / ε) * (M0 + L) + L
  refine ⟨ext, Lc + Lw, ?_, ?_, ?_⟩
  · intro t ht_bd a; have ht_cube := cubeBoundarySet_subset_unitCubeSet r ht_bd; ext k
    · rw [congrFun (hlo_ext t ht_cube a) k, Pi.sub_apply,
        congrFun (hc_bdry t ht_bd a) k, congrFun (hw_eq_bd t ht_bd a) k, (hcw a t k).1]
    · rw [congrFun (hhi_ext t ht_cube a) k, Pi.add_apply,
        congrFun (hc_bdry t ht_bd a) k, congrFun (hw_eq_bd t ht_bd a) k, (hcw a t k).2]
  · intro t ht a₁ a₂ hne hsrc
    have hp_mem : (a₁, a₂) ∈ pairs := by simp [pairs, hne, hsrc]
    by_cases hgt : 1 - ε < ‖cubeToBall r t‖
    · obtain ⟨t', ht'_bd, _, hw_est, hc_est⟩ := hcollar_est t ht hgt
      obtain ⟨k, _, hk⟩ :=
        Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin K)) (sepK t' (a₁, a₂))
      have hmono (x y : A) (hxy : gap_min ≤ (bdry t' y).lo k - (bdry t' x).hi k) :
          (ext t x).hi k < (ext t y).lo k := by
        have hx := abs_sub_le_iff.1 (hc_est x k)
        have hy := abs_sub_le_iff.1 (hc_est y k)
        simp only [congrFun (hhi_ext t ht x) k, congrFun (hlo_ext t ht y) k, Pi.add_apply,
          Pi.sub_apply]
        linarith only [hxy, hx.1, hx.2, hy.1, hy.2, (hw_est x k).2, (hw_est y k).2, hε_gap,
          (hcw x t' k).2, (hcw y t' k).1]
      exact (le_max_iff.mp ((hgap_min_le t' ht'_bd (a₁, a₂) hp_mem).trans_eq hk)).elim
        (fun h ↦ (LittleBox.disjoint_iff _ _).mpr ⟨k, .inl (hmono a₁ a₂ h)⟩)
        (fun h ↦ (LittleBox.disjoint_iff _ _).mpr ⟨k, .inr (hmono a₂ a₁ h)⟩)
    · push Not at hgt
      have hw_eq : ∀ a k, w a t k = r₀ := fun a k ↦ by simp [w, collarAlpha_eq_zero hε_pos hgt]
      obtain ⟨k, _, hk⟩ :=
        Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin K))
          (fun k ↦ ‖c a₁ t k - c a₂ t k‖₊)
      have hsup : ‖c a₁ t - c a₂ t‖₊ = ‖c a₁ t k - c a₂ t k‖₊ := by
        rw [Pi.nnNorm_def, ← Finset.sup'_eq_sup]; exact hk
      have hcoord_ge : d_min ≤ |c a₁ t k - c a₂ t k| := by
        rw [← Real.norm_eq_abs, ← coe_nnNorm, ← hsup, coe_nnNorm, ← dist_eq_norm]
        exact hd_min_le t ht (a₁, a₂) hp_mem
      have hmono (x y : A) (hle : c x t k ≤ c y t k) (hd : d_min ≤ |c x t k - c y t k|) :
          (ext t x).hi k < (ext t y).lo k := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hd
        simp only [congrFun (hhi_ext t ht x) k, congrFun (hlo_ext t ht y) k, Pi.add_apply,
          Pi.sub_apply, hw_eq]; linarith only [hd, hr₀_d]
      rcases le_total (c a₁ t k) (c a₂ t k) with hle | hle
      · exact (LittleBox.disjoint_iff _ _).mpr ⟨k, .inl (hmono a₁ a₂ hle hcoord_ge)⟩
      · exact (LittleBox.disjoint_iff _ _).mpr
          ⟨k, .inr (hmono a₂ a₁ hle (abs_sub_comm (c a₁ t k) (c a₂ t k) ▸ hcoord_ge))⟩
  · intro a; let g t := W a t - fun _ ↦ r₀
    have hg_lip : LipschitzOnWith L g (unitCubeSet r) :=
      (add_zero L) ▸ lipschitzOnWith_sub (hW_lip a).lipschitzOnWith
        (LipschitzWith.const (fun _ : Fin K ↦ r₀)).lipschitzOnWith
    have hg_bd t (ht : t ∈ unitCubeSet r) : ‖g t‖ ≤ (M0 + L : ℝ≥0) := by
      have hd1 : dist t t₀ ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun j ↦ by
        have htj := mem_unitCubeSet_iff.mp ht j
        simpa [t₀, abs_of_nonneg htj.1] using htj.2
      have h0 : ‖g t₀‖ ≤ (M0 : ℝ) := by
        have hle := NNReal.coe_le_coe.mpr
          (Finset.le_sup' (fun b : A ↦ ‖W b t₀ - fun _ ↦ r₀‖₊) (Finset.mem_univ a))
        dsimp only [g]; rwa [coe_nnNorm] at hle
      have hdL := hg_lip.dist_le_mul t ht t₀ (cubeBoundarySet_subset_unitCubeSet r ht₀_bd)
      rw [dist_eq_norm] at hdL; push_cast
      nlinarith only [norm_le_norm_sub_add (g t) (g t₀), hdL, hd1, h0, L.coe_nonneg]
    have hsmul := lipschitzOnWith_smul_of_bounded (Ma := 1)
      (lipschitzWith_collarAlpha hε_pos).lipschitzOnWith hg_lip
      (fun t ht ↦ by
        rw [abs_of_nonneg (collarAlpha_mem hε_pos ht).1]
        simpa using (collarAlpha_mem hε_pos ht).2) hg_bd
    have hw_lip_a : LipschitzOnWith Lw (w a) (unitCubeSet r) := by
      have hadd := lipschitzOnWith_add
        (LipschitzWith.const (fun _ : Fin K ↦ r₀)).lipschitzOnWith hsmul
      rw [zero_add,
        show (fun t ↦ (fun _ : Fin K ↦ r₀) + collarAlpha r ε t • g t) = w a from by
          ext t k; simp [w, g]] at hadd
      simpa [Lw] using hadd
    refine ⟨LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_,
      LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_⟩
    · rw [hlo_ext t ht a, hlo_ext s hs a]
      exact (lipschitzOnWith_sub (hc_lip' a) hw_lip_a).dist_le_mul t ht s hs
    · rw [hhi_ext t ht a, hhi_ext s hs a]
      exact (lipschitzOnWith_add (hc_lip' a) hw_lip_a).dist_le_mul t ht s hs

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

private lemma boxFamily_lip_boundary1 {K : ℕ} (bdry : (Fin 1 → ℝ) → Fin 2 → LittleBox K)
    (hconst : ∀ t s : Fin 1 → ℝ, (t 0 = 0 ↔ s 0 = 0) → ∀ a, bdry t a = bdry s a) :
    ∃ L : ℝ≥0, ∀ a : Fin 2,
      LipschitzOnWith L (fun t ↦ (bdry t a).lo) (cubeBoundarySet 1) ∧
      LipschitzOnWith L (fun t ↦ (bdry t a).hi) (cubeBoundarySet 1) := by
  have h1 (f : LittleBox K → Fin K → ℝ) (hf : ∀ b k, 0 ≤ f b k ∧ f b k ≤ 1) (a : Fin 2) :
      LipschitzOnWith 1 (fun t ↦ f (bdry t a)) (cubeBoundarySet 1) :=
    LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ by
      rcases (mem_cubeBoundarySet_iff.mp ht).2 with ⟨i, hi⟩
      rcases (mem_cubeBoundarySet_iff.mp hs).2 with ⟨j, hj⟩
      have hi0 : t 0 = 0 ∨ t 0 = 1 := by fin_cases i; exact hi
      have hj0 : s 0 = 0 ∨ s 0 = 1 := by fin_cases j; exact hj
      by_cases heq : t 0 = s 0
      · rw [hconst t s (by simp [heq]) a]; simp [dist_nonneg]
      · have h0 : dist (t 0) (s 0) = 1 := by
          rcases hi0 with h | h <;> rcases hj0 with k | k <;> simp_all [Real.dist_eq]
        have hbd1 : dist (f (bdry t a)) (f (bdry s a)) ≤ 1 :=
          (dist_pi_le_iff zero_le_one).2 fun k ↦ by
            rw [Real.dist_eq, abs_le]
            exact ⟨by linarith [(hf (bdry t a) k).1, (hf (bdry s a) k).2],
              by linarith [(hf (bdry t a) k).2, (hf (bdry s a) k).1]⟩
        exact hbd1.trans (by simpa using (h0 ▸ dist_le_pi_dist t s 0 : (1 : ℝ) ≤ dist t s))
  exact ⟨1, fun a ↦
    ⟨h1 LittleBox.lo (fun b k ↦ ⟨(b.lo_pos k).le, ((b.lo_lt_hi k).trans (b.hi_lt_one k)).le⟩) a,
     h1 LittleBox.hi (fun b k ↦ ⟨((b.lo_pos k).trans (b.lo_lt_hi k)).le, (b.hi_lt_one k).le⟩) a⟩⟩

private theorem lipschitz_boxFamily_extension_witness :
    ∃ (ext : (Fin 1 → ℝ) → Fin 2 → LittleBox 2) (L' : ℝ≥0),
      (∀ t ∈ cubeBoundarySet 1, ∀ a,
        ext t a = (if t 0 = 0 then baseBoxFamily (K := 2) (by decide) a
          else baseBoxFamily (K := 2) (by decide) (1 - a))) ∧
      (∀ t ∈ unitCubeSet 1, ∀ a₁ a₂ : Fin 2, a₁ ≠ a₂ → (ext t a₁).Disjoint (ext t a₂)) ∧
      (∀ a, LipschitzOnWith L' (fun t ↦ (ext t a).lo) (unitCubeSet 1) ∧
        LipschitzOnWith L' (fun t ↦ (ext t a).hi) (unitCubeSet 1)) := by
  let bdry : (Fin 1 → ℝ) → Fin 2 → LittleBox 2 := fun t a ↦
    if t 0 = 0 then baseBoxFamily (K := 2) (by decide) a
    else baseBoxFamily (K := 2) (by decide) (1 - a)
  obtain ⟨ext, L', hext_bd, hext_disj, hext_lip⟩ :=
    exists_lipschitz_boxFamily_extension (r := 1) (K := 2) (by decide) (by decide)
      (fun _ : Fin 2 ↦ ()) bdry (fun t _ a₁ a₂ hne _ ↦ by
        dsimp [bdry]; split_ifs
        · exact baseBoxFamily_disjoint (K := 2) (by decide) hne
        · exact baseBoxFamily_disjoint (K := 2) (by decide)
            fun heq ↦ hne (by fin_cases a₁ <;> fin_cases a₂ <;> simp_all))
      (boxFamily_lip_boundary1 bdry
        fun t s h a ↦ by by_cases ht : t 0 = 0 <;> simp [bdry, ht, ← h])
  exact ⟨ext, L', hext_bd, fun t ht a₁ a₂ hne ↦ hext_disj t ht a₁ a₂ hne rfl, hext_lip⟩

/-- Sharpness witness for `hrK : r < K`: at `r = 1, K = 1`, swapping boundary boxes on
`cubeBoundarySet 1` admits no Lipschitz disjoint extension to `unitCubeSet 1`. -/
theorem lipschitz_boxFamily_extension_sharpness_one :
    ∃ bdry : (Fin 1 → ℝ) → Fin 2 → LittleBox 1,
      (∀ t ∈ cubeBoundarySet 1, ∀ a₁ a₂ : Fin 2,
        a₁ ≠ a₂ → (bdry t a₁).Disjoint (bdry t a₂)) ∧
      (∃ L : ℝ≥0, ∀ a : Fin 2,
        LipschitzOnWith L (fun t ↦ (bdry t a).lo) (cubeBoundarySet 1) ∧
        LipschitzOnWith L (fun t ↦ (bdry t a).hi) (cubeBoundarySet 1)) ∧
      ¬ ∃ (ext : (Fin 1 → ℝ) → Fin 2 → LittleBox 1) (L' : ℝ≥0),
        (∀ t ∈ cubeBoundarySet 1, ∀ a, ext t a = bdry t a) ∧
        (∀ t ∈ unitCubeSet 1, ∀ a₁ a₂ : Fin 2, a₁ ≠ a₂ → (ext t a₁).Disjoint (ext t a₂)) ∧
        (∀ a, LipschitzOnWith L' (fun t ↦ (ext t a).lo) (unitCubeSet 1) ∧
          LipschitzOnWith L' (fun t ↦ (ext t a).hi) (unitCubeSet 1)) := by
  let B₀ : LittleBox 1 := ⟨fun _ ↦ 1 / 8, fun _ ↦ 3 / 8, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  let B₁ : LittleBox 1 := ⟨fun _ ↦ 5 / 8, fun _ ↦ 7 / 8, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  let bdry : (Fin 1 → ℝ) → Fin 2 → LittleBox 1 := fun t a ↦
    if t 0 = 0 then (if a = 0 then B₀ else B₁) else (if a = 0 then B₁ else B₀)
  refine ⟨bdry, fun t _ a₁ a₂ hne ↦ ?_, boxFamily_lip_boundary1 bdry
      fun t s h a ↦ by by_cases ht : t 0 = 0 <;> simp [bdry, ht, ← h], ?_⟩
  · fin_cases a₁ <;> fin_cases a₂
    · exact absurd rfl hne
    · exact (LittleBox.disjoint_iff _ _).mpr
        ⟨0, by dsimp [bdry]; split_ifs <;> [left; right] <;> norm_num [B₀, B₁]⟩
    · exact (LittleBox.disjoint_iff _ _).mpr
        ⟨0, by dsimp [bdry]; split_ifs <;> [right; left] <;> norm_num [B₀, B₁]⟩
    · exact absurd rfl hne
  · rintro ⟨ext, _, hext_bd, hext_disj, hext_lip⟩
    let phi : ℝ → ℝ := fun s ↦ ((ext (fun _ ↦ s) 0).lo 0 + (ext (fun _ ↦ s) 0).hi 0) / 2 -
      ((ext (fun _ ↦ s) 1).lo 0 + (ext (fun _ ↦ s) 1).hi 0) / 2
    have hmaps : Set.MapsTo (fun s : ℝ ↦ (fun _ : Fin 1 ↦ s)) (Set.Icc 0 1) (unitCubeSet 1) :=
      fun _ hs ↦ mem_unitCubeSet_iff.mpr fun _ ↦ hs
    have hc : Continuous (fun s : ℝ ↦ (fun _ : Fin 1 ↦ s)) :=
      continuous_pi fun _ ↦ continuous_id
    have hcont (a : Fin 2) : ContinuousOn
        (fun s ↦ ((ext (fun _ ↦ s) a).lo 0 + (ext (fun _ ↦ s) a).hi 0) / 2) (Set.Icc 0 1) :=
      (((continuous_apply 0).comp_continuousOn ((hext_lip a).1.continuousOn.comp hc.continuousOn
        hmaps)).add ((continuous_apply 0).comp_continuousOn
        ((hext_lip a).2.continuousOn.comp hc.continuousOn hmaps))).div_const 2
    have hphi0 : phi 0 ≤ 0 := by
      have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ cubeBoundarySet 1 :=
        mem_cubeBoundarySet_iff.mpr
          ⟨mem_unitCubeSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, 0, .inl rfl⟩
      simp [phi, hext_bd _ h0, bdry, B₀, B₁]; norm_num
    have hphi1 : 0 ≤ phi 1 := by
      have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ cubeBoundarySet 1 :=
        mem_cubeBoundarySet_iff.mpr
          ⟨mem_unitCubeSet_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, 0, .inr rfl⟩
      simp [phi, hext_bd _ h1, bdry, B₀, B₁]; norm_num
    obtain ⟨s, hs, hphis⟩ := intermediate_value_Icc zero_le_one ((hcont 0).sub (hcont 1))
      ⟨hphi0, hphi1⟩
    rcases (LittleBox.disjoint_iff _ _).mp (hext_disj (fun _ ↦ s) (hmaps hs) 0 1 (by decide)) with
      ⟨r, hlt | hlt⟩ <;>
      · obtain rfl : r = 0 := Subsingleton.elim r 0
        have := (ext (fun _ ↦ s) 0).lo_lt_hi 0; have := (ext (fun _ ↦ s) 1).lo_lt_hi 0
        dsimp [phi] at hphis; linarith

end PaperLib.KhovanovHomotopy

end
