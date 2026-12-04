module

public import PaperLib.Dynamics.ConformalIFS.OneDimCIFS
public import PaperLib.Dynamics.IntervalMap.AffineCantorSet

/-!
# Interval-Attractor Dichotomy and Concrete 1D $C^{1+\alpha}$ CIFS Witnesses

The interval-attractor dichotomy for finite-alphabet one-dimensional $C^{1+\alpha}$ conformal
iterated function systems on compact intervals $[a, b] \subset \mathbb{R}$, together with concrete
affine Cantor, non-affine Cantor, non-affine full-interval, and negative overlapping witnesses.

## Main declarations

- `Dynamics.IsConformalIFS.cifsPressure_one_le_zero`: pressure at $t = 1$ is non-positive on
  $[a, b]$.
- `Dynamics.IsConformalIFS.dimH_limitSet_eq_one_iff_cifsPressure_one_eq_zero`:
  $\dim_H(F) = 1 \iff P(1) = 0$.
- `Dynamics.IsConformalIFS.limitSet_eq_Icc_iff_volume_pos`: $F = [a, b] \iff \mathrm{vol}(F) > 0$.
- `Dynamics.IsConformalIFS.limitSet_eq_Icc_iff_dimH_eq_one`:
  $F = [a, b] \iff \dim_H(F) = 1$.
- `Dynamics.IsConformalIFS.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero`:
  $F = [a, b] \iff P(1) = 0$.
- `Dynamics.IsConformalIFS.volume_limitSet_pos_iff_dimH_eq_one`,
  `Dynamics.IsConformalIFS.volume_limitSet_pos_iff_cifsPressure_one_eq_zero`,
  `Dynamics.IsConformalIFS.isConnected_limitSet_iff`: full 5-way equivalence including
  connectedness for nontrivial alphabets.
- `Dynamics.nonAffineCantorMap`, `Dynamics.isOneDimC1AlphaIFS_nonAffineCantor`,
  `Dynamics.nonAffineCantor_properties`: non-affine Cantor system on $[0, 1]$.
- `Dynamics.nonAffineFullMap`, `Dynamics.isOneDimC1AlphaIFS_nonAffineFull`,
  `Dynamics.nonAffineFull_properties`: non-affine full-interval system on $[0, 1]$.
- `Dynamics.isOneDimC1AlphaIFS_affineCantor`, `Dynamics.not_isOneDimC1AlphaIFS_overlapping`:
  affine middle-thirds Cantor witness and overlapping negative witness.
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 4: Interval-Attractor Dichotomy (`F = [a, b]`) -/

section IntervalDichotomy

variable {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}

private lemma isClosed_limitSet [Finite ι] (h : IsConformalIFS Φ (Icc a b) V) :
    IsClosed h.limitSet := by
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := ⟨rfl⟩
  have _ : CompactSpace (ℕ → ι) := Pi.compactSpace
  have heq : h.codingMap '' univ = h.limitSet := by
    ext y; simp [IsConformalIFS.limitSet_def]
  rw [← heq]
  exact (isCompact_univ.image h.continuous_codingMap).isClosed

private def wordLenEquivFinFun (ι : Type*) (n : ℕ) :
    (Fin n → ι) ≃ {w : Word ι // w.length = n} where
  toFun f := ⟨List.ofFn f, by simp⟩
  invFun w j := w.1[j.1]'(by rw [w.2]; exact j.2)
  left_inv f := by ext j; simp
  right_inv w := Subtype.ext (List.ext_getElem (by simp [w.2]) fun j hj _ ↦ by simp)

private lemma volume_wordMap_Ioo_eq [Fintype ι] (h : IsConformalIFS Φ (Icc a b) V)
    (n : ℕ) :
    ∑ f : Fin n → ι, volume (wordMap Φ (List.ofFn f) '' Ioo a b) =
      volume (⋃ f : Fin n → ι, wordMap Φ (List.ofFn f) '' Ioo a b) := by
  have hmeas : ∀ f : Fin n → ι, MeasurableSet (wordMap Φ (List.ofFn f) '' Ioo a b) :=
    fun f ↦ by rw [h.wordMap_image_Ioo_eq_Ioo (List.ofFn f)]; exact measurableSet_Ioo
  have hdisj : Pairwise fun f g : Fin n → ι ↦
      Disjoint (wordMap Φ (List.ofFn f) '' Ioo a b) (wordMap Φ (List.ofFn g) '' Ioo a b) := by
    intro f g hfg
    have hpre : ¬ List.ofFn f <+: List.ofFn g ∧ ¬ List.ofFn g <+: List.ofFn f :=
      ⟨fun ⟨t, ht⟩ ↦ hfg (List.ofFn_injective (by
        have ht0 : t = [] := List.length_eq_zero_iff.mp (by
          have hlen := congr_arg List.length ht
          simp only [List.length_append, List.length_ofFn] at hlen
          omega)
        simpa [ht0] using ht)),
       fun ⟨t, ht⟩ ↦ hfg.symm (List.ofFn_injective (by
        have ht0 : t = [] := List.length_eq_zero_iff.mp (by
          have hlen := congr_arg List.length ht
          simp only [List.length_append, List.length_ofFn] at hlen
          omega)
        simpa [ht0] using ht))⟩
    simpa [interior_Icc] using h.wordMap_osc_pairwise hpre
  rw [measure_iUnion hdisj hmeas, tsum_fintype]

private lemma isCompact_iUnion_wordMap_Icc [Finite ι] (h : IsConformalIFS Φ (Icc a b) V)
    (n : ℕ) :
    have _ := Fintype.ofFinite ι
    IsCompact (⋃ f : Fin n → ι, wordMap Φ (List.ofFn f) '' Icc a b) := by
  have _ := Fintype.ofFinite ι
  exact isCompact_iUnion fun f ↦ h.isCompact_wordMap_image_X (List.ofFn f)

private lemma seqRestrict_seqAppendWord_of_le {α : Type*} (m : ℕ) (u : Word α) (f : ℕ → α)
    (hm : m ≤ u.length) : seqRestrict (seqAppendWord u f) m = u.take m := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    cases u with
    | nil => simp at hm
    | cons a t =>
      rw [seqRestrict_succ, List.take_succ_cons]
      have h0 : seqAppendWord (a :: t) f 0 = a := rfl
      have hs : seqShift (seqAppendWord (a :: t) f) = seqAppendWord t f := rfl
      rw [h0, hs, ih t (Nat.le_of_succ_le_succ hm)]

private lemma exists_level_ball_disjoint_of_not_mem_limitSet [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hnot : x₀ ∉ h.limitSet) :
    ∃ (N : ℕ) (z₀ : ℝ) (r₁ : ℝ), 1 ≤ N ∧ 0 < r₁ ∧
      ball z₀ r₁ ⊆ Ioo a b ∧
      ∀ [Fintype ι],
        Disjoint (⋃ f : Fin N → ι, wordMap Φ (List.ofFn f) '' Icc a b) (ball z₀ r₁) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Nonempty ι := h.nonempty_index
  have hab := h.lt_of_Icc
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
    Metric.isOpen_iff.mp (isClosed_limitSet h).isOpen_compl x₀ hnot
  let l : ℝ := max a (x₀ - r₀ / 2)
  let u : ℝ := min b (x₀ + r₀ / 2)
  have hlu : l < u := by
    simp only [l, u, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  let z₀ : ℝ := (l + u) / 2
  have hlt_a : a < z₀ := by
    have h1 : a ≤ l := le_max_left _ _
    dsimp [z₀]; linarith
  have hlt_b : z₀ < b := by
    have h1 : u ≤ b := min_le_left _ _
    dsimp [z₀]; linarith
  have hz₀_Ioo : z₀ ∈ Ioo a b := ⟨hlt_a, hlt_b⟩
  have hz₀_ball : z₀ ∈ ball x₀ r₀ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hl_ge : x₀ - r₀ / 2 ≤ l := le_max_right _ _
    have hu_le : u ≤ x₀ + r₀ / 2 := min_le_right _ _
    have hzu : z₀ ≤ u := by dsimp [z₀]; linarith
    have hzl : l ≤ z₀ := by dsimp [z₀]; linarith
    exact ⟨by linarith, by linarith⟩
  have hz₀_not : z₀ ∉ h.limitSet := hr₀_ball hz₀_ball
  let K : ℕ → Set ℝ := fun n ↦ ⋃ f : Fin n → ι, wordMap Φ (List.ofFn f) '' Icc a b
  have hex_N : ∃ N : ℕ, 1 ≤ N ∧ z₀ ∉ K N := by
    by_contra hall; push Not at hall
    have hseq : ∀ n : ℕ, ∃ ω : ℕ → ι, z₀ ∈ wordMap Φ (seqRestrict ω n) '' Icc a b := fun n ↦ by
      obtain ⟨f, hf⟩ := mem_iUnion.mp (hall (max n 1) (le_max_right n 1))
      let i₀ := Classical.arbitrary ι
      let ω : ℕ → ι := seqAppendWord (List.ofFn f) (fun _ ↦ i₀)
      have htake : seqRestrict ω n = (List.ofFn f).take n :=
        seqRestrict_seqAppendWord_of_le n (List.ofFn f) _ (by simp)
      have hsub : wordMap Φ (List.ofFn f) '' Icc a b ⊆
          wordMap Φ (seqRestrict ω n) '' Icc a b := by
        have hsplit : List.ofFn f = (List.ofFn f).take n ++ (List.ofFn f).drop n :=
          (List.take_append_drop n (List.ofFn f)).symm
        conv_lhs => rw [hsplit, wordMap_append, image_comp]
        rw [htake]
        exact image_mono (h.wordMap_mapsTo_X _).image_subset
      exact ⟨ω, hsub hf⟩
    choose ω hω using hseq
    let _ : TopologicalSpace ι := ⊥
    let _ : DiscreteTopology ι := ⟨rfl⟩
    have _ : CompactSpace (ℕ → ι) := Pi.compactSpace
    obtain ⟨ω₀, _, hcl⟩ := isCompact_univ.exists_clusterPt (f := Filter.map ω atTop)
      (by simp : Filter.map ω atTop ≤ 𝓟 univ)
    have hz_eq : h.codingMap ω₀ = z₀ := by
      obtain ⟨C_d, _, ξ', hξ', hdiam'⟩ := h.exists_diam_wordMap_le_pow
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have htend : Tendsto (fun n : ℕ ↦ C_d * ξ' ^ n) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := C_d)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hξ'.1.le hξ'.2)
      obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
      have hcont_dist : Continuous (fun f : ℕ → ι ↦ dist (h.codingMap f) (h.codingMap ω₀)) :=
        h.continuous_codingMap.dist continuous_const
      have hmem1 : ∀ᶠ f in 𝓝 ω₀, dist (h.codingMap f) (h.codingMap ω₀) < ε / 2 :=
        (hcont_dist.continuousAt (x := ω₀)).tendsto.eventually
          (by simpa [dist_self] using gt_mem_nhds (half_pos hε))
      have hfreq : ∃ᶠ n in atTop,
          dist (h.codingMap (ω n)) (h.codingMap ω₀) < ε / 2 := by
        simpa [Filter.frequently_map] using hcl.frequently hmem1
      obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
      have hdist_n : dist (h.codingMap (ω n)) z₀ < ε / 2 := by
        have hmem_c : h.codingMap (ω n) ∈ wordMap Φ (seqRestrict (ω n) n) '' Icc a b :=
          h.codingMap_mem_wordMap_image (ω n) n
        have hdiam_le : diam (wordMap Φ (seqRestrict (ω n) n) '' Icc a b) ≤ C_d * ξ' ^ n := by
          simpa [length_seqRestrict] using hdiam' (seqRestrict (ω n) n)
        have hlt_pow : C_d * ξ' ^ n < ε / 2 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hξ'.1.le hξ'.2.le hn2)
            (by positivity)).trans_lt hN
        exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded hmem_c (hω n)).trans_lt
          (hdiam_le.trans_lt hlt_pow)
      exact le_trans (dist_triangle (h.codingMap ω₀) (h.codingMap (ω n)) z₀)
        (by rw [dist_comm (h.codingMap ω₀)]; linarith)
    exact hz₀_not ⟨ω₀, hz_eq⟩
  obtain ⟨N, hN1, hz₀_K⟩ := hex_N
  have hK_open : IsOpen (K N)ᶜ := (isCompact_iUnion_wordMap_Icc h N).isClosed.isOpen_compl
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
    Metric.isOpen_iff.mp (hK_open.inter isOpen_Ioo) z₀ ⟨hz₀_K, hz₀_Ioo⟩
  refine ⟨N, z₀, r₁, hN1, hr₁_pos, fun y hy ↦ (hr₁_ball hy).2, ?_⟩
  intro instF
  convert_to Disjoint (K N) (ball z₀ r₁)
  rw [disjoint_left]
  intro y hyK hyB
  exact (hr₁_ball hyB).1 hyK

private lemma image_Ioo_subinterval (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι)
    {l u : ℝ} (hlu : l < u) (hl : a ≤ l) (hu : u ≤ b) :
    wordMap Φ w '' Ioo l u =
      Ioo (min (wordMap Φ w l) (wordMap Φ w u)) (max (wordMap Φ w l) (wordMap Φ w u)) := by
  have hsub : Icc l u ⊆ Icc a b := fun y hy ↦ ⟨hl.trans hy.1, hy.2.trans hu⟩
  have hcont := (h.wordMap_continuousOn_X w).mono hsub
  rcases h.strictMonoOn_or_strictAntiOn_wordMap w with ⟨_, hmono⟩ | ⟨_, hanti⟩
  · have hm := hmono.mono hsub
    have hlt := hm (left_mem_Icc.mpr hlu.le) (right_mem_Icc.mpr hlu.le) hlu
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hm (left_mem_Icc.mpr hlu.le) (Ioo_subset_Icc_self hx) hx.1,
        hm (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hlu.le) hx.2⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hlu.le hcont (Ioo_subset_Icc_self hy)
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
      · intro hxa; subst hxa; exact hy.1.ne' rfl
      · intro hxb; subst hxb; exact hy.2.ne rfl
  · have ha := hanti.mono hsub
    have hlt := ha (left_mem_Icc.mpr hlu.le) (right_mem_Icc.mpr hlu.le) hlu
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ha (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hlu.le) hx.2,
        ha (left_mem_Icc.mpr hlu.le) (Ioo_subset_Icc_self hx) hx.1⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hlu.le hcont (Ioo_subset_Icc_self hy)
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
      · intro hxa; subst hxa; exact hy.2.ne rfl
      · intro hxb; subst hxb; exact hy.1.ne' rfl

private lemma cifsPressure_one_lt_zero_of_limitSet_ne_Icc [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) (hne : h.limitSet ≠ Icc a b) :
    cifsPressure Φ V 1 < 0 := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Nonempty ι := h.nonempty_index
  have hab := h.lt_of_Icc
  have hsub : h.limitSet ⊂ Icc a b := ssubset_iff_subset_ne.mpr ⟨h.limitSet_subset_X, hne⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_not⟩ := exists_of_ssubset hsub
  obtain ⟨N, z₀, r₁, hN1, hr₁_pos, hball_Ioo, hdisj_K'⟩ :=
    exists_level_ball_disjoint_of_not_mem_limitSet h hx₀_Icc hx₀_not
  have hdisj_K := hdisj_K'
  let K : ℕ → Set ℝ := fun n ↦ ⋃ f : Fin n → ι, wordMap Φ (List.ofFn f) '' Icc a b
  have hK_vol : ∀ n : ℕ,
      volume (K n) = ∑ f : Fin n → ι, volume (wordMap Φ (List.ofFn f) '' Icc a b) := by
    intro n
    refine le_antisymm ?_ ?_
    · exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
    · calc ∑ f : Fin n → ι, volume (wordMap Φ (List.ofFn f) '' Icc a b)
          = ∑ f : Fin n → ι, volume (wordMap Φ (List.ofFn f) '' Ioo a b) := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [h.wordMap_image_Icc_eq_Icc, h.wordMap_image_Ioo_eq_Ioo,
              Real.volume_Icc, Real.volume_Ioo]
        _ = volume (⋃ f : Fin n → ι, wordMap Φ (List.ofFn f) '' Ioo a b) :=
            volume_wordMap_Ioo_eq h n
        _ ≤ volume (K n) := measure_mono (iUnion_mono fun f ↦ image_mono Ioo_subset_Icc_self)
  obtain ⟨D_dist, hD_dist, hdist⟩ := h.exists_dist_bounds
  obtain ⟨D_diam, hD_diam, hdiam⟩ := h.exists_diam_image_X_bounds
  have hD_dist_pos : 0 < D_dist := zero_lt_one.trans_le hD_dist
  have hD_diam_pos : 0 < D_diam := zero_lt_one.trans_le hD_diam
  let p₁ : ℝ := z₀ - r₁ / 2
  let p₂ : ℝ := z₀ + r₁ / 2
  have hp₁_ball : p₁ ∈ ball z₀ r₁ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp [p₁]; constructor <;> linarith
  have hp₂_ball : p₂ ∈ ball z₀ r₁ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp [p₂]; constructor <;> linarith
  have hp₁_Icc : p₁ ∈ Icc a b := Ioo_subset_Icc_self (hball_Ioo hp₁_ball)
  have hp₂_Icc : p₂ ∈ Icc a b := Ioo_subset_Icc_self (hball_Ioo hp₂_ball)
  let η : ℝ := r₁ / (D_dist * D_diam)
  have hη_pos : 0 < η := div_pos hr₁_pos (mul_pos hD_dist_pos hD_diam_pos)
  have hball_sub_Ioo : ball z₀ r₁ = Ioo (z₀ - r₁) (z₀ + r₁) := Real.ball_eq_Ioo z₀ r₁
  have hgap_vol : ∀ w : Word ι,
      ENNReal.ofReal η * volume (wordMap Φ w '' Icc a b) ≤
        volume (wordMap Φ w '' ball z₀ r₁) := fun w ↦ by
    have hz0_Ioo : z₀ ∈ Ioo a b := hball_Ioo (mem_ball_self hr₁_pos)
    have hz1 : a ≤ z₀ - r₁ := by
      by_contra hlt; push Not at hlt
      let y' : ℝ := (a + (z₀ - r₁)) / 2
      have hnot_Ioo : ¬ y' ∈ Ioo a b := fun h ↦ by dsimp [y'] at h; linarith [h.1]
      have hy'_ball : y' ∈ ball z₀ r₁ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        dsimp [y']; constructor <;> linarith [hz0_Ioo.1]
      exact hnot_Ioo (hball_Ioo hy'_ball)
    have hz2 : z₀ + r₁ ≤ b := by
      by_contra hlt; push Not at hlt
      let y' : ℝ := (b + (z₀ + r₁)) / 2
      have hnot_Ioo : ¬ y' ∈ Ioo a b := fun h ↦ by dsimp [y'] at h; linarith [h.2]
      have hy'_ball : y' ∈ ball z₀ r₁ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        dsimp [y']; constructor <;> linarith [hz0_Ioo.2]
      exact hnot_Ioo (hball_Ioo hy'_ball)
    have himage_ball : wordMap Φ w '' ball z₀ r₁ =
        Ioo (min (wordMap Φ w (z₀ - r₁)) (wordMap Φ w (z₀ + r₁)))
          (max (wordMap Φ w (z₀ - r₁)) (wordMap Φ w (z₀ + r₁))) := by
      rw [hball_sub_Ioo]
      exact image_Ioo_subinterval h w (by linarith) hz1 hz2
    have hvol_ball :
        volume (wordMap Φ w '' ball z₀ r₁) =
          ENNReal.ofReal |wordMap Φ w (z₀ + r₁) - wordMap Φ w (z₀ - r₁)| := by
      rw [himage_ball, Real.volume_Ioo, max_sub_min_eq_abs, abs_sub_comm]
    have hdist_p : dist (wordMap Φ w p₂) (wordMap Φ w p₁) ≤
        |wordMap Φ w (z₀ + r₁) - wordMap Φ w (z₀ - r₁)| := by
      have hp1_mem : wordMap Φ w p₁ ∈ wordMap Φ w '' ball z₀ r₁ :=
        mem_image_of_mem _ hp₁_ball
      have hp2_mem : wordMap Φ w p₂ ∈ wordMap Φ w '' ball z₀ r₁ :=
        mem_image_of_mem _ hp₂_ball
      rw [himage_ball] at hp1_mem hp2_mem
      rw [Real.dist_eq, abs_le]
      have hdiff : max (wordMap Φ w (z₀ - r₁)) (wordMap Φ w (z₀ + r₁)) -
          min (wordMap Φ w (z₀ - r₁)) (wordMap Φ w (z₀ + r₁)) =
          |wordMap Φ w (z₀ + r₁) - wordMap Φ w (z₀ - r₁)| := by
        rw [max_sub_min_eq_abs, abs_sub_comm]
      exact ⟨by linarith [hp1_mem.1, hp1_mem.2, hp2_mem.1, hp2_mem.2],
        by linarith [hp1_mem.1, hp1_mem.2, hp2_mem.1, hp2_mem.2]⟩
    have hlow : D_dist⁻¹ * derivSupNorm Φ V w * r₁ ≤
        |wordMap Φ w (z₀ + r₁) - wordMap Φ w (z₀ - r₁)| := by
      have hdp : dist p₂ p₁ = r₁ := by
        rw [Real.dist_eq, show p₂ - p₁ = r₁ by dsimp [p₁, p₂]; ring, abs_of_pos hr₁_pos]
      calc D_dist⁻¹ * derivSupNorm Φ V w * r₁
          = D_dist⁻¹ * derivSupNorm Φ V w * dist p₂ p₁ := by rw [hdp]
        _ ≤ dist (wordMap Φ w p₂) (wordMap Φ w p₁) := (hdist w p₂ hp₂_Icc p₁ hp₁_Icc).1
        _ ≤ |wordMap Φ w (z₀ + r₁) - wordMap Φ w (z₀ - r₁)| := hdist_p
    have hdiam_le : η * diam (wordMap Φ w '' Icc a b) ≤
        |wordMap Φ w (z₀ + r₁) - wordMap Φ w (z₀ - r₁)| := by
      calc η * diam (wordMap Φ w '' Icc a b)
          ≤ η * (D_diam * derivSupNorm Φ V w) :=
            mul_le_mul_of_nonneg_left (hdiam w).2 hη_pos.le
        _ = D_dist⁻¹ * derivSupNorm Φ V w * r₁ := by
            dsimp [η]; field_simp [hD_dist_pos.ne', hD_diam_pos.ne']
        _ ≤ |wordMap Φ w (z₀ + r₁) - wordMap Φ w (z₀ - r₁)| := hlow
    have hvol_Icc :
        volume (wordMap Φ w '' Icc a b) = ENNReal.ofReal (diam (wordMap Φ w '' Icc a b)) := by
      rw [h.wordMap_image_Icc_eq_Icc w, Real.volume_Icc, Real.diam_Icc min_le_max]
    rw [hvol_Icc, ← ENNReal.ofReal_mul hη_pos.le, hvol_ball]
    exact ENNReal.ofReal_le_ofReal hdiam_le
  have hη_lt_1 : η < 1 := by
    have h_not_ge : ¬ 1 ≤ η := by
      intro h1
      have hK_Icc : K N ⊆ Icc a b :=
        iUnion_subset fun f ↦ (h.wordMap_mapsTo_X (List.ofFn f)).image_subset
      have hsum_le : volume (K N) + volume (ball z₀ r₁) ≤ volume (Icc a b) := by
        rw [← measure_union hdisj_K (isOpen_ball.measurableSet)]
        exact measure_mono (union_subset hK_Icc (hball_Ioo.trans Ioo_subset_Icc_self))
      have hKN_pos : 0 < volume (K N) := by
        rw [hK_vol N]
        let f₀ : Fin N → ι := fun _ ↦ Classical.arbitrary ι
        have hw_pos : 0 < volume (wordMap Φ (List.ofFn f₀) '' Icc a b) := by
          rw [h.wordMap_image_Icc_eq_Icc (List.ofFn f₀), Real.volume_Icc, ENNReal.ofReal_pos,
            sub_pos, min_lt_max]
          exact h.wordMap_endpoints_ne (List.ofFn f₀)
        exact hw_pos.trans_le
          (Finset.single_le_sum
            (f := fun f : Fin N → ι ↦ volume (wordMap Φ (List.ofFn f) '' Icc a b))
            (fun _ _ ↦ bot_le) (Finset.mem_univ f₀))
      have hball_vol : ENNReal.ofReal η * volume (Icc a b) ≤ volume (ball z₀ r₁) := by
        simpa [wordMap_nil, image_id] using hgap_vol []
      have h1_le : volume (Icc a b) ≤ ENNReal.ofReal η * volume (Icc a b) :=
        calc volume (Icc a b) = 1 * volume (Icc a b) := (one_mul _).symm
          _ ≤ ENNReal.ofReal η * volume (Icc a b) :=
            mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal h1) zero_le
      have hle' : volume (K N) + volume (Icc a b) ≤ volume (Icc a b) :=
        (add_le_add_right (h1_le.trans hball_vol) (volume (K N))).trans hsum_le
      have hIcc_fin : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hKN_fin : volume (K N) ≠ ⊤ :=
        ((measure_mono hK_Icc).trans_lt hIcc_fin.lt_top).ne
      have htr := ENNReal.toReal_mono hIcc_fin hle'
      rw [ENNReal.toReal_add hKN_fin hIcc_fin] at htr
      linarith [ENNReal.toReal_pos hKN_pos.ne' hKN_fin]
    exact lt_of_not_ge h_not_ge
  have hstep : ∀ n : ℕ,
      volume (K (n + N)) ≤ ENNReal.ofReal (1 - η) * volume (K n) := fun n ↦ by
    have hK_split : K (n + N) ⊆ ⋃ f : Fin n → ι, wordMap Φ (List.ofFn f) '' K N := by
      intro y hy
      rcases mem_iUnion.mp hy with ⟨f, x, hx, rfl⟩
      let w : Word ι := List.ofFn f
      have hw_len : w.length = n + N := by simp [w]
      let f₁ : Fin n → ι := fun j ↦ w[j.1]'(by rw [hw_len]; omega)
      let f₂ : Fin N → ι := fun j ↦ w[n + j.1]'(by rw [hw_len]; omega)
      have hconcat : List.ofFn f₁ ++ List.ofFn f₂ = w := by
        refine List.ext_getElem (by simp [hw_len]) fun j hj1 hj2 ↦ ?_
        rw [List.getElem_append]
        split_ifs with hj
        · simp [f₁]
        · simp only [List.length_ofFn] at hj hj1
          have hjn : j - n < N := by omega
          have hsub_add : n + (j - n) = j := by omega
          simp [f₂, hsub_add]
      refine mem_iUnion.mpr ⟨f₁, wordMap Φ (List.ofFn f₂) x,
        mem_iUnion.mpr ⟨f₂, x, hx, rfl⟩, ?_⟩
      rw [← Function.comp_apply (f := wordMap Φ (List.ofFn f₁)) (g := wordMap Φ (List.ofFn f₂)),
        ← wordMap_append, hconcat]
    have hword_KN : ∀ w : Word ι,
        volume (wordMap Φ w '' K N) ≤ ENNReal.ofReal (1 - η) * volume (wordMap Φ w '' Icc a b) := by
      intro w
      have hdisj_w : Disjoint (wordMap Φ w '' K N) (wordMap Φ w '' ball z₀ r₁) := by
        rw [disjoint_left]
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
        have hx₁_V : x₁ ∈ V := h.X_subset_V (by
          rcases mem_iUnion.mp hx₁ with ⟨f, hx⟩
          exact (h.wordMap_mapsTo_X (List.ofFn f)).image_subset hx)
        have hx₂_V : x₂ ∈ V := h.X_subset_V (Ioo_subset_Icc_self (hball_Ioo hx₂))
        have heqx := h.wordMap_injOn_V w hx₂_V hx₁_V heq
        exact disjoint_left.mp hdisj_K hx₁ (heqx ▸ hx₂)
      have hsum_w : volume (wordMap Φ w '' K N) + volume (wordMap Φ w '' ball z₀ r₁) ≤
          volume (wordMap Φ w '' Icc a b) := by
        rw [← measure_union hdisj_w
          (h.wordMap_isOpen_image_of_subset_V w isOpen_ball
            (hball_Ioo.trans (Ioo_subset_Icc_self.trans h.X_subset_V))).measurableSet]
        exact measure_mono (union_subset
          (image_mono (iUnion_subset fun f ↦ (h.wordMap_mapsTo_X (List.ofFn f)).image_subset))
          (image_mono (hball_Ioo.trans Ioo_subset_Icc_self)))
      have hfin_w : volume (wordMap Φ w '' Icc a b) ≠ ⊤ := by
        rw [h.wordMap_image_Icc_eq_Icc w, Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      have hfin_ball : volume (wordMap Φ w '' ball z₀ r₁) ≠ ⊤ :=
        (measure_mono (image_mono (hball_Ioo.trans Ioo_subset_Icc_self)) |>.trans_lt
          hfin_w.lt_top).ne
      have hsub_le : volume (wordMap Φ w '' K N) ≤
          volume (wordMap Φ w '' Icc a b) - volume (wordMap Φ w '' ball z₀ r₁) :=
        ENNReal.le_sub_of_add_le_right hfin_ball hsum_w
      refine hsub_le.trans ((tsub_le_tsub_left (hgap_vol w) _).trans_eq ?_)
      have h1_sub : ENNReal.ofReal (1 - η) = 1 - ENNReal.ofReal η := by
        rw [ENNReal.ofReal_sub 1 hη_pos.le, ENNReal.ofReal_one]
      rw [h1_sub, ENNReal.sub_mul (fun _ _ ↦ hfin_w), one_mul]
    calc volume (K (n + N))
        ≤ volume (⋃ f : Fin n → ι, wordMap Φ (List.ofFn f) '' K N) :=
          measure_mono hK_split
      _ ≤ ∑ f : Fin n → ι, volume (wordMap Φ (List.ofFn f) '' K N) :=
          (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ f : Fin n → ι,
            ENNReal.ofReal (1 - η) * volume (wordMap Φ (List.ofFn f) '' Icc a b) :=
          Finset.sum_le_sum fun f _ ↦ hword_KN (List.ofFn f)
      _ = ENNReal.ofReal (1 - η) * volume (K n) := by
          rw [← Finset.mul_sum, hK_vol n]
  have hpow : ∀ k : ℕ,
      volume (K (k * N)) ≤ ENNReal.ofReal ((1 - η) ^ k * (b - a)) := fun k ↦ by
    induction k with
    | zero =>
      simp only [zero_mul, pow_zero, one_mul]
      have hK0 : K 0 = Icc a b := by
        ext y; simp only [K, mem_iUnion, mem_image]
        refine ⟨fun ⟨f, x, hx, hfx⟩ ↦ ?_, fun hy ↦ ⟨Fin.elim0, y, hy, rfl⟩⟩
        rw [List.ofFn_zero, wordMap_nil, id_eq] at hfx
        exact hfx ▸ hx
      rw [hK0, Real.volume_Icc]
    | succ k ih =>
      rw [Nat.succ_mul]
      refine (hstep (k * N)).trans ?_
      refine (mul_le_mul_of_nonneg_left ih zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hη_lt_1.le), pow_succ']
      congr 1; ring
  have hcifs_le_vol : ∀ n : ℕ,
      cifsPressureSum Φ V n 1 ≤ ENNReal.ofReal D_diam * volume (K n) := fun n ↦ by
    rw [cifsPressureSum_def, ← (wordLenEquivFinFun ι n).tsum_eq, tsum_fintype, hK_vol n,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    dsimp [wordLenEquivFinFun]
    rw [h.wordMap_image_Icc_eq_Icc (List.ofFn f), Real.volume_Icc,
      ← ENNReal.ofReal_mul hD_diam_pos.le, Real.rpow_one]
    have hdiam_eq : max (wordMap Φ (List.ofFn f) a) (wordMap Φ (List.ofFn f) b) -
        min (wordMap Φ (List.ofFn f) a) (wordMap Φ (List.ofFn f) b) =
        diam (wordMap Φ (List.ofFn f) '' Icc a b) := by
      rw [h.wordMap_image_Icc_eq_Icc (List.ofFn f), Real.diam_Icc min_le_max]
    rw [hdiam_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc derivSupNorm Φ V (List.ofFn f)
        = D_diam * (D_diam⁻¹ * derivSupNorm Φ V (List.ofFn f)) := by
            field_simp [hD_diam_pos.ne']
      _ ≤ D_diam * diam (wordMap Φ (List.ofFn f) '' Icc a b) :=
          mul_le_mul_of_nonneg_left (hdiam (List.ofFn f)).1 hD_diam_pos.le
  have h1_lt_top : cifsPressureSum Φ V 1 1 < ⊤ := by
    rw [cifsPressureSum_one, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have htend0 : Tendsto (fun k : ℕ ↦ D_diam * ((1 - η) ^ k * (b - a))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := D_diam)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_pos.mpr hη_lt_1).le
        (by linarith)).mul_const (b - a))
  obtain ⟨k, hk_lt, hk1⟩ :=
    ((htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_ge_atTop 1)).exists
  have hsum_k : cifsPressureSum Φ V (k * N) 1 ≤ ENNReal.ofReal (1 / 2) := by
    refine (hcifs_le_vol (k * N)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hpow k) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul hD_diam_pos.le]
    exact ENNReal.ofReal_le_ofReal hk_lt.le
  have hkN_pos : 1 ≤ k * N := Nat.mul_pos hk1 hN1
  have htr_le : (cifsPressureSum Φ V (k * N) 1).toReal ≤ 1 / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_k
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have htr_pos : 0 < (cifsPressureSum Φ V (k * N) 1).toReal :=
    ENNReal.toReal_pos (h.cifsPressureSum_pos (k * N) 1).ne'
      (h.cifsPressureSum_lt_top_of_one_lt_top h1_lt_top (k * N)).ne
  have hlog_sum_neg : Real.log (cifsPressureSum Φ V (k * N) 1).toReal < 0 :=
    (Real.log_le_log htr_pos htr_le).trans_lt (Real.log_neg (by norm_num) (by norm_num))
  refine (h.cifsPressure_le_div zero_le_one h1_lt_top hkN_pos).trans_lt ?_
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact div_neg_of_neg_of_pos hlog_sum_neg (Nat.cast_pos.mpr hkN_pos)

/-- For any 1D conformal IFS on `[a, b]`, `cifsPressure Φ V 1 ≤ 0`. -/
theorem IsConformalIFS.cifsPressure_one_le_zero (h : IsConformalIFS Φ (Icc a b) V) :
    cifsPressure Φ V 1 ≤ 0 := by
  have hdim_le : dimH h.limitSet ≤ 1 := dimH_le_one h.limitSet
  have hdim_toReal : (dimH h.limitSet).toReal ≤ 1 := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hdim_le
  exact (h.cifsPressure_antitone hdim_toReal).trans h.cifsPressure_dimH_le_zero

/-- For any finite-alphabet conformal IFS, the finiteness parameter `cifsFinitenessParam` is `0`. -/
private lemma cifsFinitenessParam_eq_zero_of_finite [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) : cifsFinitenessParam Φ V = 0 := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have h1 : cifsPressureSum Φ V 1 (0 : ℝ≥0) < ⊤ := by
    rw [cifsPressureSum_one, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hP0 : cifsPressure Φ V (0 : ℝ≥0) < ⊤ :=
    (h.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top 0).mpr h1
  exact nonpos_iff_eq_zero.mp (cifsFinitenessParam_le_of_pressure_lt_top Φ V hP0)

/-- **Interval-Attractor Dichotomy (Full-Dimension / Zero-Pressure)**: for a finite-alphabet 1D
CIFS on `[a, b]`, `dimH h.limitSet = 1` if and only if `cifsPressure Φ V 1 = 0`. -/
theorem IsConformalIFS.dimH_limitSet_eq_one_iff_cifsPressure_one_eq_zero [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) :
    dimH h.limitSet = 1 ↔ cifsPressure Φ V 1 = 0 := by
  constructor
  · intro hdim
    have hlt : cifsFinitenessParam Φ V < dimH h.limitSet := by
      rw [cifsFinitenessParam_eq_zero_of_finite h, hdim]; exact zero_lt_one
    have hP := h.cifsPressure_eq_zero_of_lt_dimH hlt
    rwa [hdim, ENNReal.toReal_one] at hP
  · intro hP1
    have hne : h.limitSet = Icc a b := by
      by_contra hne
      exact (cifsPressure_one_lt_zero_of_limitSet_ne_Icc h hne).ne hP1
    refine dimH_eq_one_of_volume_ne_zero ?_
    rw [hne, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h.lt_of_Icc)).ne'

/-- **Interval-Attractor Dichotomy**: for a finite-alphabet 1D CIFS on `[a, b]`,
`h.limitSet = Icc a b ↔ 0 < volume h.limitSet`. -/
theorem IsConformalIFS.limitSet_eq_Icc_iff_volume_pos [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) :
    h.limitSet = Icc a b ↔ 0 < volume h.limitSet := by
  constructor
  · intro heq
    rw [heq, Real.volume_Icc, ENNReal.ofReal_pos]
    exact sub_pos.mpr h.lt_of_Icc
  · intro hpos
    have hdim1 : dimH h.limitSet = 1 := dimH_eq_one_of_volume_ne_zero hpos.ne'
    have hP1 : cifsPressure Φ V 1 = 0 :=
      (h.dimH_limitSet_eq_one_iff_cifsPressure_one_eq_zero).mp hdim1
    by_contra hne
    exact (cifsPressure_one_lt_zero_of_limitSet_ne_Icc h hne).ne hP1

/-- **Interval-Attractor Dichotomy (`F = [a, b]` iff `dimH F = 1`)**: for a finite-alphabet
1D CIFS on `[a, b]`, `h.limitSet = Icc a b` if and only if `dimH h.limitSet = 1`. -/
theorem IsConformalIFS.limitSet_eq_Icc_iff_dimH_eq_one [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) :
    h.limitSet = Icc a b ↔ dimH h.limitSet = 1 := by
  constructor
  · intro heq
    exact dimH_eq_one_of_volume_ne_zero ((h.limitSet_eq_Icc_iff_volume_pos).mp heq).ne'
  · intro hdim
    by_contra hne
    have hP1 := (h.dimH_limitSet_eq_one_iff_cifsPressure_one_eq_zero).mp hdim
    exact (cifsPressure_one_lt_zero_of_limitSet_ne_Icc h hne).ne hP1

/-- **Interval-Attractor Dichotomy (`F = [a, b]` iff `P(1) = 0`)**. -/
theorem IsConformalIFS.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) :
    h.limitSet = Icc a b ↔ cifsPressure Φ V 1 = 0 :=
  h.limitSet_eq_Icc_iff_dimH_eq_one.trans h.dimH_limitSet_eq_one_iff_cifsPressure_one_eq_zero

/-- **Interval-Attractor Dichotomy (`0 < volume F` iff `dimH F = 1`)**. -/
theorem IsConformalIFS.volume_limitSet_pos_iff_dimH_eq_one [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) :
    0 < volume h.limitSet ↔ dimH h.limitSet = 1 :=
  h.limitSet_eq_Icc_iff_volume_pos.symm.trans h.limitSet_eq_Icc_iff_dimH_eq_one

/-- **Interval-Attractor Dichotomy (`0 < volume F` iff `P(1) = 0`)**. -/
theorem IsConformalIFS.volume_limitSet_pos_iff_cifsPressure_one_eq_zero [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) :
    0 < volume h.limitSet ↔ cifsPressure Φ V 1 = 0 :=
  h.limitSet_eq_Icc_iff_volume_pos.symm.trans h.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero

/-- **Interval-Attractor Dichotomy (Connectedness)**: for a finite nontrivial-alphabet 1D CIFS on
`[a, b]`, `IsConnected h.limitSet ↔ h.limitSet = Icc a b`. -/
theorem IsConformalIFS.isConnected_limitSet_iff [Finite ι] [Nontrivial ι]
    (h : IsConformalIFS Φ (Icc a b) V) :
    IsConnected h.limitSet ↔ h.limitSet = Icc a b := by
  constructor
  · intro hconn
    let c : ℝ := sInf h.limitSet
    let d : ℝ := sSup h.limitSet
    have hne : h.limitSet.Nonempty := h.limitSet_nonempty
    have hbdd_below : BddBelow h.limitSet := h.isBounded_limitSet.bddBelow
    have hbdd_above : BddAbove h.limitSet := h.isBounded_limitSet.bddAbove
    have hc_mem : c ∈ h.limitSet := (isClosed_limitSet h).csInf_mem hne hbdd_below
    have hd_mem : d ∈ h.limitSet := (isClosed_limitSet h).csSup_mem hne hbdd_above
    have hcd : c ≤ d := le_csSup hbdd_above hc_mem
    have hF_eq : h.limitSet = Icc c d := by
      refine Subset.antisymm (fun x hx ↦ ⟨csInf_le hbdd_below hx, le_csSup hbdd_above hx⟩)
        (hconn.isPreconnected.Icc_subset hc_mem hd_mem)
    have hcd_lt : c < d := by
      rcases eq_or_lt_of_le hcd with hceq | hlt
      · exfalso
        have hF_sing : h.limitSet = {c} := by rw [hF_eq, hceq, Icc_self]
        have hfix : ∀ i : ι, Φ i c = c := fun i ↦ by
          have him : Φ i c ∈ h.limitSet := by
            rw [h.limitSet_eq_iUnion]
            exact mem_iUnion.mpr ⟨i, c, hc_mem, rfl⟩
          rwa [hF_sing, mem_singleton_iff] at him
        obtain ⟨i, j, hij⟩ := exists_pair_ne ι
        have hcIcc : c ∈ Icc a b := h.limitSet_subset_X hc_mem
        rcases eq_or_lt_of_le hcIcc.1 with hca_eq | hca
        · have hca' : Φ i a = a := by rw [hca_eq]; exact hfix i
          have hcj' : Φ j a = a := by rw [hca_eq]; exact hfix j
          have hmono_k : ∀ k : ι, Φ k a = a → StrictMonoOn (Φ k) (Icc a b) := fun k hk ↦ by
            rcases h.strictMonoOn_or_strictAntiOn_wordMap [k] with ⟨_, hm⟩ | ⟨_, ha⟩
            · simpa [wordMap_singleton] using hm
            · exfalso
              have hlt : wordMap Φ [k] b < wordMap Φ [k] a :=
                ha (left_mem_Icc.mpr h.lt_of_Icc.le) (right_mem_Icc.mpr h.lt_of_Icc.le)
                  h.lt_of_Icc
              rw [wordMap_singleton, hk] at hlt
              linarith [(h.mapsTo_X k (right_mem_Icc.mpr h.lt_of_Icc.le)).1]
          have hmi := hmono_k i hca'
          have hmj := hmono_k j hcj'
          have hbi : a < Φ i b := by
            simpa [hca'] using hmi (left_mem_Icc.mpr h.lt_of_Icc.le)
              (right_mem_Icc.mpr h.lt_of_Icc.le) h.lt_of_Icc
          have hbj : a < Φ j b := by
            simpa [hcj'] using hmj (left_mem_Icc.mpr h.lt_of_Icc.le)
              (right_mem_Icc.mpr h.lt_of_Icc.le) h.lt_of_Icc
          have himg_i : Φ i '' Ioo a b = Ioo a (Φ i b) := by
            have h1 := h.wordMap_image_Ioo_eq_Ioo [i]
            simp only [wordMap_singleton] at h1
            rwa [hca', min_eq_left hbi.le, max_eq_right hbi.le] at h1
          have himg_j : Φ j '' Ioo a b = Ioo a (Φ j b) := by
            have h1 := h.wordMap_image_Ioo_eq_Ioo [j]
            simp only [wordMap_singleton] at h1
            rwa [hcj', min_eq_left hbj.le, max_eq_right hbj.le] at h1
          let w : ℝ := (a + min (Φ i b) (Φ j b)) / 2
          have hw_i : w ∈ Φ i '' interior (Icc a b) := by
            rw [interior_Icc, himg_i]
            dsimp [w]
            exact ⟨by linarith [lt_min hbi hbj],
              by linarith [lt_min hbi hbj, min_le_left (Φ i b) (Φ j b)]⟩
          have hw_j : w ∈ Φ j '' interior (Icc a b) := by
            rw [interior_Icc, himg_j]
            dsimp [w]
            exact ⟨by linarith [lt_min hbi hbj],
              by linarith [lt_min hbi hbj, min_le_right (Φ i b) (Φ j b)]⟩
          exact disjoint_left.mp (h.osc_pairwise hij) hw_i hw_j
        · rcases eq_or_lt_of_le hcIcc.2 with hcb_eq | hcb
          · have hci' : Φ i b = b := by rw [← hcb_eq]; exact hfix i
            have hcj' : Φ j b = b := by rw [← hcb_eq]; exact hfix j
            have hmono_k : ∀ k : ι, Φ k b = b → StrictMonoOn (Φ k) (Icc a b) := fun k hk ↦ by
              rcases h.strictMonoOn_or_strictAntiOn_wordMap [k] with ⟨_, hm⟩ | ⟨_, ha⟩
              · simpa [wordMap_singleton] using hm
              · exfalso
                have hlt : wordMap Φ [k] b < wordMap Φ [k] a :=
                  ha (left_mem_Icc.mpr h.lt_of_Icc.le) (right_mem_Icc.mpr h.lt_of_Icc.le)
                    h.lt_of_Icc
                rw [wordMap_singleton, hk] at hlt
                linarith [(h.mapsTo_X k (left_mem_Icc.mpr h.lt_of_Icc.le)).2]
            have hmi := hmono_k i hci'
            have hmj := hmono_k j hcj'
            have hai : Φ i a < b := by
              simpa [hci'] using hmi (left_mem_Icc.mpr h.lt_of_Icc.le)
                (right_mem_Icc.mpr h.lt_of_Icc.le) h.lt_of_Icc
            have haj : Φ j a < b := by
              simpa [hcj'] using hmj (left_mem_Icc.mpr h.lt_of_Icc.le)
                (right_mem_Icc.mpr h.lt_of_Icc.le) h.lt_of_Icc
            have himg_i : Φ i '' Ioo a b = Ioo (Φ i a) b := by
              have h1 := h.wordMap_image_Ioo_eq_Ioo [i]
              simp only [wordMap_singleton] at h1
              rwa [hci', min_eq_left hai.le, max_eq_right hai.le] at h1
            have himg_j : Φ j '' Ioo a b = Ioo (Φ j a) b := by
              have h1 := h.wordMap_image_Ioo_eq_Ioo [j]
              simp only [wordMap_singleton] at h1
              rwa [hcj', min_eq_left haj.le, max_eq_right haj.le] at h1
            let w : ℝ := (max (Φ i a) (Φ j a) + b) / 2
            have hw_i : w ∈ Φ i '' interior (Icc a b) := by
              rw [interior_Icc, himg_i]
              dsimp [w]
              exact ⟨by linarith [max_lt hai haj, le_max_left (Φ i a) (Φ j a)],
                by linarith [max_lt hai haj]⟩
            have hw_j : w ∈ Φ j '' interior (Icc a b) := by
              rw [interior_Icc, himg_j]
              dsimp [w]
              exact ⟨by linarith [max_lt hai haj, le_max_right (Φ i a) (Φ j a)],
                by linarith [max_lt hai haj]⟩
            exact disjoint_left.mp (h.osc_pairwise hij) hw_i hw_j
          · have hc_int : c ∈ interior (Icc a b) := by rw [interior_Icc]; exact ⟨hca, hcb⟩
            exact disjoint_left.mp (h.osc_pairwise hij) ⟨c, hc_int, hfix i⟩ ⟨c, hc_int, hfix j⟩
      · exact hlt
    have hvol_pos : 0 < volume h.limitSet := by
      rw [hF_eq, Real.volume_Icc, ENNReal.ofReal_pos]
      exact sub_pos.mpr hcd_lt
    exact (h.limitSet_eq_Icc_iff_volume_pos).mpr hvol_pos
  · intro heq
    rw [heq]
    exact isConnected_Icc h.lt_of_Icc.le

end IntervalDichotomy

/-! ### Section 5: Concrete Witnesses (Affine, Non-Affine Cantor, Non-Affine Full, Negative) -/

section Witnesses

/-- Non-affine Cantor branch maps on `[0, 1]`: `Φ₀(x) = x/3 + x^2/12` and
`Φ₁(x) = 2/3 + x/3 - x^2/12`. -/
noncomputable def nonAffineCantorMap (b : Bool) (x : ℝ) : ℝ :=
  if b then 2 / 3 + x / 3 - x ^ 2 / 12 else x / 3 + x ^ 2 / 12

lemma nonAffineCantorMap_false (x : ℝ) :
    nonAffineCantorMap false x = x / 3 + x ^ 2 / 12 := rfl

lemma nonAffineCantorMap_true (x : ℝ) :
    nonAffineCantorMap true x = 2 / 3 + x / 3 - x ^ 2 / 12 := rfl

private lemma hasDerivAt_nonAffineCantorMap_false (x : ℝ) :
    HasDerivAt (nonAffineCantorMap false) (1 / 3 + x / 6) x := by
  have ha := (hasDerivAt_id x).div_const (3 : ℝ)
  have hb := (hasDerivAt_pow 2 x).div_const (12 : ℝ)
  have hc := ha.add hb
  convert hc using 1
  · ext y; simp [nonAffineCantorMap_false]
  · ring

private lemma hasDerivAt_nonAffineCantorMap_true (x : ℝ) :
    HasDerivAt (nonAffineCantorMap true) (1 / 3 - x / 6) x := by
  have ha := (hasDerivAt_const x (2 / 3 : ℝ)).add ((hasDerivAt_id x).div_const (3 : ℝ))
  have hb := (hasDerivAt_pow 2 x).div_const (12 : ℝ)
  have hc := ha.sub hb
  convert hc using 1
  · ext y; simp [nonAffineCantorMap_true]
  · ring

/-- The non-affine Cantor system `nonAffineCantorMap` satisfies `IsOneDimC1AlphaIFS` on `[0, 1]`. -/
theorem isOneDimC1AlphaIFS_nonAffineCantor :
    IsOneDimC1AlphaIFS nonAffineCantorMap 0 1 := by
  refine ⟨zero_lt_one, ?_, ?_, 1 / 2, by norm_num, 1, zero_lt_one, ?_, ?_, ?_⟩
  · intro b x hx
    cases b with
    | false =>
      rw [nonAffineCantorMap_false]
      constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
    | true =>
      rw [nonAffineCantorMap_true]
      constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      rw [nonAffineCantorMap_false] at heq
      rw [nonAffineCantorMap_true] at heq
      nlinarith [hx.1, hx.2, hy.1, hy.2, sq_nonneg x, sq_nonneg y]
    · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      rw [nonAffineCantorMap_true] at heq
      rw [nonAffineCantorMap_false] at heq
      nlinarith [hx.1, hx.2, hy.1, hy.2, sq_nonneg x, sq_nonneg y]
    · exact (hij rfl).elim
  · intro b; cases b with
    | false =>
      exact fun x _ ↦
        (hasDerivAt_nonAffineCantorMap_false x).differentiableAt.differentiableWithinAt
    | true =>
      exact fun x _ ↦
        (hasDerivAt_nonAffineCantorMap_true x).differentiableAt.differentiableWithinAt
  · intro b; refine ⟨1 / 6, fun x _ y _ ↦ ?_⟩
    rw [Real.coe_toNNReal 1 zero_le_one, ENNReal.rpow_one, edist_dist, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    cases b with
    | false =>
      rw [(hasDerivAt_nonAffineCantorMap_false x).deriv,
        (hasDerivAt_nonAffineCantorMap_false y).deriv, Real.dist_eq, Real.dist_eq]
      rw [show (1 / 3 + x / 6) - (1 / 3 + y / 6) = (1 / 6) * (x - y) by ring, abs_mul,
        abs_of_nonneg (by norm_num)]
      rfl
    | true =>
      rw [(hasDerivAt_nonAffineCantorMap_true x).deriv,
        (hasDerivAt_nonAffineCantorMap_true y).deriv, Real.dist_eq, Real.dist_eq]
      rw [show (1 / 3 - x / 6) - (1 / 3 - y / 6) = -(1 / 6) * (x - y) by ring, abs_mul,
        abs_neg, abs_of_nonneg (by norm_num)]
      rfl
  · intro b x hx; cases b with
    | false =>
      rw [(hasDerivAt_nonAffineCantorMap_false x).deriv, abs_of_pos (by linarith [hx.1])]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    | true =>
      rw [(hasDerivAt_nonAffineCantorMap_true x).deriv, abs_of_pos (by linarith [hx.2])]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The non-affine Cantor system has genuinely non-constant geometric potential and disconnected
measure-zero limit set of Hausdorff dimension `< 1`. -/
theorem nonAffineCantor_properties :
    ∃ δ' > 0, ∃ h : IsConformalIFS nonAffineCantorMap (Icc 0 1) (Ioo (0 - δ') (1 + δ')),
      (∃ ω₁ ω₂, oneDimGeometricPotential h ω₁ ≠ oneDimGeometricPotential h ω₂) ∧
      ¬ IsConnected h.limitSet ∧
      volume h.limitSet = 0 ∧
      dimH h.limitSet < 1 ∧
      cifsPressure nonAffineCantorMap (Ioo (0 - δ') (1 + δ')) 1 < 0 := by
  obtain ⟨δ', hδ', h⟩ := isOneDimC1AlphaIFS_nonAffineCantor.exists_isConformalIFS
  have hne : h.limitSet ≠ Icc 0 1 := fun heq ↦ by
    have hmem : (1 / 2 : ℝ) ∈ h.limitSet := by rw [heq]; norm_num
    rw [h.limitSet_eq_iUnion] at hmem
    rcases mem_iUnion.mp hmem with ⟨b, x, hx, hbx⟩
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := h.limitSet_subset_X hx
    cases b with
    | false => rw [nonAffineCantorMap_false] at hbx; nlinarith [hxIcc.1, hxIcc.2]
    | true => rw [nonAffineCantorMap_true] at hbx; nlinarith [hxIcc.1, hxIcc.2]
  refine ⟨δ', hδ', h, ?_, fun hc ↦ hne ((h.isConnected_limitSet_iff).mp hc), ?_,
    lt_of_le_of_ne (dimH_le_one h.limitSet) fun h1 ↦
      hne ((h.limitSet_eq_Icc_iff_dimH_eq_one).mpr h1),
    cifsPressure_one_lt_zero_of_limitSet_ne_Icc h hne⟩
  · let ω₁ : OneSidedMarkovSpace (FullRel Bool) := ⟨fun _ ↦ false, fun _ ↦ trivial⟩
    let ω₂ : OneSidedMarkovSpace (FullRel Bool) := ⟨fun _ ↦ true, fun _ ↦ trivial⟩
    have h0_fix : h.codingMap ω₁.1 = 0 := by
      have hfix : h.codingMap ω₁.1 = nonAffineCantorMap false (h.codingMap ω₁.1) := by
        conv_lhs => rw [← seqPrepend_zero_seqShift ω₁.1]
        exact h.codingMap_seqPrepend false _
      rw [nonAffineCantorMap_false] at hfix
      have hmem := h.codingMap_mem_X ω₁.1
      nlinarith [hmem.1, hmem.2]
    have h1_pos : 0 < h.codingMap ω₂.1 := by
      have hfix : h.codingMap ω₂.1 = nonAffineCantorMap true (h.codingMap ω₂.1) := by
        conv_lhs => rw [← seqPrepend_zero_seqShift ω₂.1]
        exact h.codingMap_seqPrepend true _
      rw [nonAffineCantorMap_true] at hfix
      have hmem := h.codingMap_mem_X ω₂.1
      by_contra hle0
      have h0 : h.codingMap ω₂.1 = 0 := le_antisymm (not_lt.mp hle0) hmem.1
      rw [h0] at hfix; norm_num at hfix
    have h1_le : h.codingMap ω₂.1 ≤ 1 := (h.codingMap_mem_X ω₂.1).2
    refine ⟨ω₁, ω₂, fun heq ↦ ?_⟩
    have hshift1 : (oneSidedMarkovShift (FullRel Bool) ω₁).1 = ω₁.1 := rfl
    have hshift2 : (oneSidedMarkovShift (FullRel Bool) ω₂).1 = ω₂.1 := rfl
    rw [oneDimGeometricPotential_apply, oneDimGeometricPotential_apply, hshift1, hshift2,
      h0_fix] at heq
    have hω1_0 : ω₁.1 0 = false := rfl
    have hω2_0 : ω₂.1 0 = true := rfl
    rw [hω1_0, hω2_0, (hasDerivAt_nonAffineCantorMap_false 0).deriv,
      (hasDerivAt_nonAffineCantorMap_true (h.codingMap ω₂.1)).deriv,
      abs_of_pos (by norm_num), abs_of_pos (by linarith)] at heq
    have heq' : Real.log (1 / 3 : ℝ) = Real.log (1 / 3 - h.codingMap ω₂.1 / 6) := by
      simpa using heq
    have heq_val : (1 / 3 : ℝ) = 1 / 3 - h.codingMap ω₂.1 / 6 :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) heq'
    linarith
  · by_contra hne0
    exact hne ((h.limitSet_eq_Icc_iff_volume_pos).mpr (pos_iff_ne_zero.mpr hne0))

/-- Non-affine full-interval branch maps on `[0, 1]`:
`Φ₀(x) = (x + x^2) / 4` (maps `[0, 1] → [0, 1/2]`) and
`Φ₁(x) = 1/2 + (3x - x^2) / 4` (maps `[0, 1] → [1/2, 1]`). -/
noncomputable def nonAffineFullMap (b : Bool) (x : ℝ) : ℝ :=
  if b then 1 / 2 + (3 * x - x ^ 2) / 4 else (x + x ^ 2) / 4

private lemma hasDerivAt_nonAffineFullMap_false (x : ℝ) :
    HasDerivAt (nonAffineFullMap false) ((1 + 2 * x) / 4) x := by
  have hc := ((hasDerivAt_id x).add (hasDerivAt_pow 2 x)).div_const (4 : ℝ)
  convert hc using 1
  · ext y; simp [nonAffineFullMap]
  · simp

private lemma hasDerivAt_nonAffineFullMap_true (x : ℝ) :
    HasDerivAt (nonAffineFullMap true) ((3 - 2 * x) / 4) x := by
  have ha := (((hasDerivAt_id x).const_mul (3 : ℝ)).sub (hasDerivAt_pow 2 x)).div_const (4 : ℝ)
  have hc := (hasDerivAt_const x (1 / 2 : ℝ)).add ha
  convert hc using 1
  · ext y; simp [nonAffineFullMap]
  · ring

/-- The non-affine full-interval system `nonAffineFullMap` satisfies `IsOneDimC1AlphaIFS` on
`[0, 1]`. -/
theorem isOneDimC1AlphaIFS_nonAffineFull :
    IsOneDimC1AlphaIFS nonAffineFullMap 0 1 := by
  refine ⟨zero_lt_one, ?_, ?_, 1 / 4, by norm_num, 1, zero_lt_one, ?_, ?_, ?_⟩
  · intro b x hx
    cases b with
    | false =>
      change (x + x ^ 2) / 4 ∈ Icc 0 1
      constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
    | true =>
      change 1 / 2 + (3 * x - x ^ 2) / 4 ∈ Icc 0 1
      constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      have h1 : 1 / 2 + (3 * y - y ^ 2) / 4 = (x + x ^ 2) / 4 := heq
      nlinarith [hx.1, hx.2, hy.1, hy.2, sq_nonneg x, sq_nonneg y]
    · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      have h1 : (y + y ^ 2) / 4 = 1 / 2 + (3 * x - x ^ 2) / 4 := heq
      nlinarith [hx.1, hx.2, hy.1, hy.2, sq_nonneg x, sq_nonneg y]
    · exact (hij rfl).elim
  · intro b; cases b with
    | false =>
      exact fun x _ ↦
        (hasDerivAt_nonAffineFullMap_false x).differentiableAt.differentiableWithinAt
    | true =>
      exact fun x _ ↦
        (hasDerivAt_nonAffineFullMap_true x).differentiableAt.differentiableWithinAt
  · intro b; refine ⟨1 / 2, fun x _ y _ ↦ ?_⟩
    rw [Real.coe_toNNReal 1 zero_le_one, ENNReal.rpow_one, edist_dist, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    cases b with
    | false =>
      rw [(hasDerivAt_nonAffineFullMap_false x).deriv,
        (hasDerivAt_nonAffineFullMap_false y).deriv, Real.dist_eq, Real.dist_eq]
      rw [show (1 + 2 * x) / 4 - (1 + 2 * y) / 4 = (1 / 2) * (x - y) by ring, abs_mul,
        abs_of_nonneg (by norm_num)]
      rfl
    | true =>
      rw [(hasDerivAt_nonAffineFullMap_true x).deriv,
        (hasDerivAt_nonAffineFullMap_true y).deriv, Real.dist_eq, Real.dist_eq]
      rw [show (3 - 2 * x) / 4 - (3 - 2 * y) / 4 = -(1 / 2) * (x - y) by ring, abs_mul,
        abs_neg, abs_of_nonneg (by norm_num)]
      rfl
  · intro b x hx; cases b with
    | false =>
      rw [(hasDerivAt_nonAffineFullMap_false x).deriv, abs_of_pos (by linarith [hx.1])]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    | true =>
      rw [(hasDerivAt_nonAffineFullMap_true x).deriv, abs_of_pos (by linarith [hx.2])]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The non-affine full-interval system fills `[0, 1]`, has positive Lebesgue measure `1`,
Hausdorff dimension `1`, connected limit set, and zero pressure at `t = 1`. -/
theorem nonAffineFull_properties :
    ∃ δ' > 0, ∃ h : IsConformalIFS nonAffineFullMap (Icc 0 1) (Ioo (0 - δ') (1 + δ')),
      h.limitSet = Icc 0 1 ∧
      0 < volume h.limitSet ∧
      dimH h.limitSet = 1 ∧
      cifsPressure nonAffineFullMap (Ioo (0 - δ') (1 + δ')) 1 = 0 ∧
      IsConnected h.limitSet := by
  obtain ⟨δ', hδ', h⟩ := isOneDimC1AlphaIFS_nonAffineFull.exists_isConformalIFS
  have heq : h.limitSet = Icc 0 1 := by
    have h01 : nonAffineFullMap false 1 = 1 / 2 := by
      change (1 + 1 ^ 2 : ℝ) / 4 = 1 / 2; norm_num
    have h10 : nonAffineFullMap true 0 = 1 / 2 := by
      change (1 / 2 + (3 * 0 - 0 ^ 2) / 4 : ℝ) = 1 / 2; norm_num
    have hstep : Icc (0 : ℝ) 1 ⊆
        nonAffineFullMap false '' Icc 0 1 ∪ nonAffineFullMap true '' Icc 0 1 := by
      intro y hy
      rcases le_or_gt y (1 / 2) with hy1 | hy2
      · left
        have him : nonAffineFullMap false '' Icc 0 1 = Icc 0 (1 / 2) := by
          have h1 := h.wordMap_image_Icc_eq_Icc [false]
          rw [wordMap_singleton] at h1
          have hf0 : nonAffineFullMap false 0 = 0 := by
            change (0 + 0 ^ 2 : ℝ) / 4 = 0; norm_num
          rw [h1, hf0, h01, min_eq_left (by norm_num), max_eq_right (by norm_num)]
        rw [him]; exact ⟨hy.1, hy1⟩
      · right
        have him : nonAffineFullMap true '' Icc 0 1 = Icc (1 / 2) 1 := by
          have h1 := h.wordMap_image_Icc_eq_Icc [true]
          rw [wordMap_singleton] at h1
          have ht1 : nonAffineFullMap true 1 = 1 := by
            change (1 / 2 + (3 * 1 - 1 ^ 2) / 4 : ℝ) = 1; norm_num
          rw [h1, h10, ht1, min_eq_left (by norm_num), max_eq_right (by norm_num)]
        rw [him]; exact ⟨hy2.le, hy.2⟩
    have hcov : ∀ n : ℕ, Icc (0 : ℝ) 1 ⊆
        ⋃ f : Fin n → Bool, wordMap nonAffineFullMap (List.ofFn f) '' Icc 0 1 := by
      intro n; induction n with
      | zero => intro x hx; exact mem_iUnion.mpr ⟨Fin.elim0, x, hx, rfl⟩
      | succ k ih =>
        intro x hx
        rcases hstep hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
        · rcases mem_iUnion.mp (ih hz) with ⟨f, y, hy, rfl⟩
          exact mem_iUnion.mpr ⟨Fin.cons false f, y, hy, by simp [List.ofFn_succ, wordMap_cons]⟩
        · rcases mem_iUnion.mp (ih hz) with ⟨f, y, hy, rfl⟩
          exact mem_iUnion.mpr ⟨Fin.cons true f, y, hy, by simp [List.ofFn_succ, wordMap_cons]⟩
    obtain ⟨D, hD, hdiam⟩ := h.exists_diam_image_X_bounds
    have hDpos : 0 < D := zero_lt_one.trans_le hD
    have h1_lt_top : cifsPressureSum nonAffineFullMap (Ioo (0 - δ') (1 + δ')) 1 1 < ⊤ := by
      rw [cifsPressureSum_one, tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
    have hlog_ge : ∀ n : ℕ, 1 ≤ n →
        ((Real.log (D⁻¹) / (n : ℝ) : ℝ) : EReal) ≤
          ((Real.log (cifsPressureSum nonAffineFullMap
            (Ioo (0 - δ') (1 + δ')) n 1).toReal / (n : ℝ) : ℝ) : EReal) := by
      intro n hn
      have hvol_1 : (1 : ℝ≥0∞) ≤
          ∑ f : Fin n → Bool, volume (wordMap nonAffineFullMap (List.ofFn f) '' Icc 0 1) :=
        calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp
          _ ≤ volume (⋃ f : Fin n → Bool,
                wordMap nonAffineFullMap (List.ofFn f) '' Icc 0 1) := measure_mono (hcov n)
          _ ≤ ∑ f : Fin n → Bool,
                volume (wordMap nonAffineFullMap (List.ofFn f) '' Icc 0 1) :=
              (measure_iUnion_le _).trans_eq (tsum_fintype _)
      have hsum_le : ∑ f : Fin n → Bool,
            volume (wordMap nonAffineFullMap (List.ofFn f) '' Icc 0 1) ≤
          ENNReal.ofReal D * cifsPressureSum nonAffineFullMap (Ioo (0 - δ') (1 + δ')) n 1 := by
        rw [cifsPressureSum_def, ← (wordLenEquivFinFun Bool n).tsum_eq, tsum_fintype,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ ↦ ?_
        dsimp [wordLenEquivFinFun]
        rw [h.wordMap_image_Icc_eq_Icc (List.ofFn f), Real.volume_Icc,
          ← ENNReal.ofReal_mul hDpos.le, Real.rpow_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.diam_Icc min_le_max, ← h.wordMap_image_Icc_eq_Icc (List.ofFn f)]
        exact (hdiam (List.ofFn f)).2
      have hfin := (h.cifsPressureSum_lt_top_of_one_lt_top h1_lt_top n).ne
      have htr_le : 1 ≤ D * (cifsPressureSum nonAffineFullMap
          (Ioo (0 - δ') (1 + δ')) n 1).toReal := by
        have h1' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
          (hvol_1.trans hsum_le)
        rwa [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hDpos.le] at h1'
      have hdinv : D⁻¹ ≤ (cifsPressureSum nonAffineFullMap
          (Ioo (0 - δ') (1 + δ')) n 1).toReal := by
        rw [inv_le_iff_one_le_mul₀ hDpos]; linarith
      rw [EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (inv_pos.mpr hDpos) hdinv) (Nat.cast_nonneg n)
    have hP_ge : 0 ≤ cifsPressure nonAffineFullMap (Ioo (0 - δ') (1 + δ')) 1 := by
      have htend_lhs : Tendsto (fun n : ℕ ↦ ((Real.log (D⁻¹) / (n : ℝ) : ℝ) : EReal))
          atTop (𝓝 (0 : EReal)) := by
        have h0 : Tendsto (fun n : ℕ ↦ Real.log (D⁻¹) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ ↦ ((Real.log (D⁻¹) / (n : ℝ) : ℝ) : EReal))
            atTop (𝓝 (0 : EReal)) :=
          (continuous_coe_real_ereal.continuousAt.tendsto.comp h0)
        simpa using h1
      refine le_of_tendsto_of_tendsto htend_lhs (h.tendsto_cifsPressure 1) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [(h.cifsPressureSum_lt_top_of_one_lt_top h1_lt_top n).ne,
        (h.cifsPressureSum_pos n 1).ne', ↓reduceIte]
      exact hlog_ge n hn
    have hP1 : cifsPressure nonAffineFullMap (Ioo (0 - δ') (1 + δ')) 1 = 0 :=
      le_antisymm h.cifsPressure_one_le_zero hP_ge
    exact (h.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero).mpr hP1
  refine ⟨δ', hδ', h, heq, (h.limitSet_eq_Icc_iff_volume_pos).mp heq,
    (h.limitSet_eq_Icc_iff_dimH_eq_one).mp heq,
    (h.limitSet_eq_Icc_iff_cifsPressure_one_eq_zero).mp heq,
    (h.isConnected_limitSet_iff).mpr heq⟩

/-- Affine middle-thirds Cantor branch maps on `[0, 1]` satisfy `IsOneDimC1AlphaIFS`. -/
theorem isOneDimC1AlphaIFS_affineCantor :
    IsOneDimC1AlphaIFS (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3) 0 1 := by
  refine ⟨zero_lt_one, ?_, ?_, 1 / 2, by norm_num, 1, zero_lt_one, ?_, ?_, ?_⟩
  · intro b x hx; cases b <;> dsimp <;> constructor <;> linarith [hx.1, hx.2]
  · intro i j hij; cases i <;> cases j
    · exact (hij rfl).elim
    · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩; dsimp at heq; linarith [hx.2, hy.1]
    · rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩; dsimp at heq; linarith [hx.1, hy.2]
    · exact (hij rfl).elim
  · intro b x _
    have hd : HasDerivAt (fun y : ℝ ↦ if b then y / 3 + 2 / 3 else y / 3) (1 / 3) x := by
      cases b
      · simpa using (hasDerivAt_id x).div_const 3
      · simpa using ((hasDerivAt_id x).div_const 3).add_const (2 / 3 : ℝ)
    exact hd.differentiableAt.differentiableWithinAt
  · intro b; refine ⟨0, fun x _ y _ ↦ ?_⟩
    have hd : ∀ z : ℝ, deriv (fun u : ℝ ↦ if b then u / 3 + 2 / 3 else u / 3) z = 1 / 3 := by
      intro z; cases b
      · simp
      · simp
    simp [hd x, hd y]
  · intro b x _
    have hd : deriv (fun u : ℝ ↦ if b then u / 3 + 2 / 3 else u / 3) x = 1 / 3 := by
      cases b
      · simp
      · simp
    rw [hd]; norm_num

/-- Negative witness: overlapping contraction maps (`x ↦ x / 2` and `x ↦ x / 2 + 1 / 4` on
`[0, 1]`) violate the Open Set Condition and therefore fail `IsOneDimC1AlphaIFS`. -/
theorem not_isOneDimC1AlphaIFS_overlapping :
    ¬ IsOneDimC1AlphaIFS (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 2 + 1 / 4 else x / 2) 0 1 := by
  intro ⟨_, _, hdisj, _⟩
  have h1 : (3 / 8 : ℝ) ∈ (fun x : ℝ ↦ if false then x / 2 + 1 / 4 else x / 2) '' Ioo 0 1 :=
    ⟨3 / 4, by norm_num, by norm_num⟩
  have h2 : (3 / 8 : ℝ) ∈ (fun x : ℝ ↦ if true then x / 2 + 1 / 4 else x / 2) '' Ioo 0 1 :=
    ⟨1 / 4, by norm_num, by norm_num⟩
  exact disjoint_left.mp (hdisj Bool.false_ne_true) h1 h2

end Witnesses

end Dynamics
