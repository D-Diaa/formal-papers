module

public import PaperLib.Dynamics.ConformalIFS.Basic
public import PaperLib.Dynamics.ConformalIFS.HausdorffDim
public import PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Dynamics.BirkhoffSum.Basic

/-!
# One-Dimensional $C^{1+\alpha}$ Conformal Iterated Function Systems

One-dimensional $C^{1+\alpha}$ iterated function systems on compact intervals $[a, b] \subset
\mathbb{R}$, realization as conformal iterated function systems (`IsConformalIFS`) on a shrunk open
collar $(a - \delta', b + \delta')$, strict monotonicity and cylinder interval structure,
left-to-right ordering of cylinders, the one-dimensional geometric potential on the full shift,
and Birkhoff-sum comparability of cylinder diameters.

## Main declarations

- `Dynamics.IsOneDimC1AlphaIFS`, `Dynamics.IsOneDimC1AlphaIFS.exists_isConformalIFS`: 1D
  $C^{1+\alpha}$ IFS predicate on `[a, b]` and realization as `IsConformalIFS` on an open collar
  `(a - δ', b + δ')`.
- `Dynamics.IsConformalIFS.lt_of_Icc`,
  `Dynamics.IsConformalIFS.strictMonoOn_or_strictAntiOn_wordMap`,
  `Dynamics.IsConformalIFS.wordMap_image_Icc_eq_Icc`,
  `Dynamics.IsConformalIFS.wordMap_image_Ioo_eq_Ioo`,
  `Dynamics.IsConformalIFS.sSup_le_sInf_wordMap_of_ordered`: strict monotonicity/antitonicity,
  interval cylinder images, and left-to-right cylinder ordering.
- `Dynamics.oneDimGeometricPotential`, `Dynamics.oneDimGeometricPotential_neg`,
  `Dynamics.isOneSidedHolder_oneDimGeometricPotential`, `Dynamics.periodicOneSidedSeq`,
  `Dynamics.exists_diam_wordMap_Icc_birkhoffSum_bounds`: 1D geometric potential, negativity,
  one-sided symbolic Hölder regularity, and Birkhoff-sum comparability of cylinder diameters.
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

section CalculusHelpers

private lemma norm_fderiv_real_eq_abs_deriv (f : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ f x‖ = |deriv f x| := by
  have hL : ∀ L : ℝ →L[ℝ] ℝ, ‖L‖ = |L 1| := fun L ↦ by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) fun v ↦ ?_) ?_
    · rw [show L v = v * L 1 by
        simpa [smul_eq_mul] using (L.map_smul v (1 : ℝ)).trans (by simp),
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    · simpa [Real.norm_eq_abs] using L.le_opNorm (1 : ℝ)
  exact (hL (fderiv ℝ f x)).trans rfl

private lemma fderiv_real_eq_smul_id (f : ℝ → ℝ) (x : ℝ) :
    fderiv ℝ f x = deriv f x • ContinuousLinearMap.id ℝ ℝ := by
  ext; simp

private lemma norm_smul_id_real (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ ℝ‖ = |c| := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

private lemma edist_fderiv_real_eq (f : ℝ → ℝ) (x y : ℝ) :
    edist (fderiv ℝ f x) (fderiv ℝ f y) = edist (deriv f x) (deriv f y) := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, fderiv_real_eq_smul_id f x,
    fderiv_real_eq_smul_id f y, ← sub_smul, norm_smul_id_real, Real.norm_eq_abs]

private lemma convex_of_isConnected_real {V : Set ℝ} (hV : IsConnected V) : Convex ℝ V :=
  hV.isPreconnected.ordConnected.convex

private lemma deriv_sign_const_of_connected {V : Set ℝ} (hV : IsConnected V) {f : ℝ → ℝ}
    (hcont : ContinuousOn (deriv f) V) (hne : ∀ x ∈ V, deriv f x ≠ 0) {a : ℝ} (ha : a ∈ V) :
    (0 < deriv f a ∧ ∀ x ∈ V, 0 < deriv f x) ∨
      (deriv f a < 0 ∧ ∀ x ∈ V, deriv f x < 0) := by
  have himg : IsConnected (deriv f '' V) := hV.image (deriv f) hcont
  have hzero : (0 : ℝ) ∉ deriv f '' V := fun ⟨x, hx, hx0⟩ ↦ hne x hx hx0
  rcases (hne a ha).lt_or_gt with hneg | hpos
  · right; refine ⟨hneg, fun x hx ↦ ?_⟩
    by_contra hge; push Not at hge
    exact hzero (himg.isPreconnected.Icc_subset ⟨a, ha, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hge⟩)
  · left; refine ⟨hpos, fun x hx ↦ ?_⟩
    by_contra hle; push Not at hle
    exact hzero (himg.isPreconnected.Icc_subset ⟨x, hx, rfl⟩ ⟨a, ha, rfl⟩ ⟨hle, hpos.le⟩)

private lemma image_Icc_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    f '' Icc a b = Icc (f a) (f b) := by
  ext y; refine ⟨?_, fun hy ↦ intermediate_value_Icc hab hcont hy⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hab) hx hx.1,
    hmono.monotoneOn hx (right_mem_Icc.mpr hab) hx.2⟩

private lemma image_Icc_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b)) :
    f '' Icc a b = Icc (f b) (f a) := by
  ext y; refine ⟨?_, fun hy ↦ intermediate_value_Icc' hab hcont hy⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨hanti.antitoneOn hx (right_mem_Icc.mpr hab) hx.2,
    hanti.antitoneOn (left_mem_Icc.mpr hab) hx hx.1⟩

private lemma image_Ioo_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    f '' Ioo a b = Ioo (f a) (f b) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1,
      hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab.le hcont (Ioo_subset_Icc_self hy)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
    · intro hxa; subst hxa; exact hy.1.ne' rfl
    · intro hxb; subst hxb; exact hy.2.ne rfl

private lemma image_Ioo_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b)) :
    f '' Ioo a b = Ioo (f b) (f a) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hanti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2,
      hanti (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hab.le hcont (Ioo_subset_Icc_self hy)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
    · intro hxa; subst hxa; exact hy.2.ne rfl
    · intro hxb; subst hxb; exact hy.1.ne' rfl

private lemma abs_log_sub_log_le_of_ge {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log y - Real.log x| ≤ m⁻¹ * |y - x| := by
  have hlog : ∀ u v : ℝ, m ≤ u → u ≤ v → Real.log v - Real.log u ≤ m⁻¹ * (v - u) := by
    intro u v hu huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hcont : ContinuousOn Real.log (Icc u v) :=
        Real.continuousOn_log.mono fun z hz ↦ (lt_of_lt_of_le hm (hu.trans hz.1)).ne'
      have hdiff : ∀ z ∈ Ioo u v, HasDerivAt Real.log z⁻¹ z := fun z hz ↦
        Real.hasDerivAt_log (lt_of_lt_of_le hm (hu.trans hz.1.le)).ne'
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun z ↦ z⁻¹) hlt hcont hdiff
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      rw [← hslope]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hm (hu.trans hc.1.le)) (sub_nonneg.mpr huv)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hm.trans_le hx) hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hlog x y hx hxy
  · rw [abs_sub_comm (Real.log y), abs_sub_comm y x,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hm.trans_le hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hlog y x hy hyx

end CalculusHelpers

/-! ### Section 1: 1D $C^{1+\alpha}$ IFS Predicate and Realization as `IsConformalIFS` -/

section OneDimC1Alpha

/-- One-dimensional $C^{1+\alpha}$ iterated function system on a compact interval $[a, b]$:
contraction maps preserving $[a, b]$, Open Set Condition on $(a, b)$, and $C^{1+\alpha}$
regularity with nonvanishing derivative strictly bounded below $1$ on $[a, b]$ over an ambient
open collar $(a - \delta, b + \delta)$. -/
def IsOneDimC1AlphaIFS {ι : Type*} (Φ : ι → ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧
  (∀ i : ι, MapsTo (Φ i) (Icc a b) (Icc a b)) ∧
  (Pairwise fun i j : ι ↦ Disjoint (Φ i '' Ioo a b) (Φ j '' Ioo a b)) ∧
  (∃ δ > 0, ∃ α > 0,
    (∀ i : ι, DifferentiableOn ℝ (Φ i) (Ioo (a - δ) (b + δ))) ∧
    (∀ i : ι, ∃ C : ℝ≥0,
      HolderOnWith C (Real.toNNReal α) (deriv (Φ i)) (Ioo (a - δ) (b + δ))) ∧
    (∀ i : ι, ∀ x ∈ Icc a b, 0 < |deriv (Φ i) x| ∧ |deriv (Φ i) x| < 1))

lemma isOneDimC1AlphaIFS_def {ι : Type*} (Φ : ι → ℝ → ℝ) (a b : ℝ) :
    IsOneDimC1AlphaIFS Φ a b = (a < b ∧
      (∀ i : ι, MapsTo (Φ i) (Icc a b) (Icc a b)) ∧
      (Pairwise fun i j : ι ↦ Disjoint (Φ i '' Ioo a b) (Φ j '' Ioo a b)) ∧
      (∃ δ > 0, ∃ α > 0,
        (∀ i : ι, DifferentiableOn ℝ (Φ i) (Ioo (a - δ) (b + δ))) ∧
        (∀ i : ι, ∃ C : ℝ≥0,
          HolderOnWith C (Real.toNNReal α) (deriv (Φ i)) (Ioo (a - δ) (b + δ))) ∧
        (∀ i : ι, ∀ x ∈ Icc a b, 0 < |deriv (Φ i) x| ∧ |deriv (Φ i) x| < 1))) := rfl

@[simp, grind =] lemma isOneDimC1AlphaIFS_iff {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} :
    IsOneDimC1AlphaIFS Φ a b ↔ a < b ∧
      (∀ i : ι, MapsTo (Φ i) (Icc a b) (Icc a b)) ∧
      (Pairwise fun i j : ι ↦ Disjoint (Φ i '' Ioo a b) (Φ j '' Ioo a b)) ∧
      (∃ δ > 0, ∃ α > 0,
        (∀ i : ι, DifferentiableOn ℝ (Φ i) (Ioo (a - δ) (b + δ))) ∧
        (∀ i : ι, ∃ C : ℝ≥0,
          HolderOnWith C (Real.toNNReal α) (deriv (Φ i)) (Ioo (a - δ) (b + δ))) ∧
        (∀ i : ι, ∀ x ∈ Icc a b, 0 < |deriv (Φ i) x| ∧ |deriv (Φ i) x| < 1)) := Iff.rfl

lemma IsOneDimC1AlphaIFS.lt {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ}
    (h : IsOneDimC1AlphaIFS Φ a b) : a < b := h.1

lemma IsOneDimC1AlphaIFS.mapsTo_Icc {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ}
    (h : IsOneDimC1AlphaIFS Φ a b) (i : ι) :
    MapsTo (Φ i) (Icc a b) (Icc a b) := h.2.1 i

lemma IsOneDimC1AlphaIFS.osc_pairwise {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ}
    (h : IsOneDimC1AlphaIFS Φ a b) :
    Pairwise fun i j : ι ↦ Disjoint (Φ i '' Ioo a b) (Φ j '' Ioo a b) := h.2.2.1

/-- Every 1D $C^{1+\alpha}$ IFS on $[a, b]$ realizes a countable conformal IFS (`IsConformalIFS`)
on a sufficiently small open collar $(a - \delta', b + \delta')$ around $[a, b]$. -/
theorem IsOneDimC1AlphaIFS.exists_isConformalIFS {ι : Type*} [Finite ι] [Nontrivial ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} (h : IsOneDimC1AlphaIFS Φ a b) :
    ∃ δ' > 0, IsConformalIFS Φ (Icc a b) (Ioo (a - δ') (b + δ')) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rcases h with ⟨hab, hmaps, hdisj, δ, hδ, α, hα, hdiff, hhold, hderiv_Icc⟩
  choose C hC using hhold
  have hcont_deriv : ∀ i, ContinuousOn (deriv (Φ i)) (Ioo (a - δ) (b + δ)) := fun i ↦
    (hC i).continuousOn (Real.toNNReal_pos.mpr hα)
  have hIcc_sub : Icc a b ⊆ Ioo (a - δ) (b + δ) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hne_Icc : (Icc a b).Nonempty := nonempty_Icc.mpr hab.le
  have hmin : ∀ i : ι, ∃ m_i : ℝ, 0 < m_i ∧ ∀ x ∈ Icc a b, m_i ≤ |deriv (Φ i) x| := fun i ↦ by
    obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
      ((hcont_deriv i).mono hIcc_sub).abs
    exact ⟨|deriv (Φ i) x₀|, (hderiv_Icc i x₀ hx₀).1, fun x hx ↦ hx₀_min hx⟩
  have hmax : ∀ i : ι, ∃ M_i : ℝ, M_i < 1 ∧ ∀ x ∈ Icc a b, |deriv (Φ i) x| ≤ M_i := fun i ↦ by
    obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc
      ((hcont_deriv i).mono hIcc_sub).abs
    exact ⟨|deriv (Φ i) x₀|, (hderiv_Icc i x₀ hx₀).2, fun x hx ↦ hx₀_max hx⟩
  choose mi hmi_pos hmi_le using hmin
  choose Mi hMi_lt hMi_ge using hmax
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty mi
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty Mi
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hmi_pos i
  have hM_lt : M < 1 := (Finset.sup'_lt_iff _).mpr fun i _ ↦ hMi_lt i
  have hm_le_M : m ≤ M := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
      (((hmi_le i₀ a (left_mem_Icc.mpr hab.le)).trans
        (hMi_ge i₀ a (left_mem_Icc.mpr hab.le))).trans (Finset.le_sup' _ (Finset.mem_univ i₀)))
  let m₀ : ℝ := m / 2
  let ξ : ℝ := (M + 1) / 2
  have hm₀_pos : 0 < m₀ := half_pos hm_pos
  have hξ_pos : 0 < ξ := by dsimp [ξ]; linarith
  have hξ_lt : ξ < 1 := by dsimp [ξ]; linarith
  have hm₀_lt_ξ : m₀ < ξ := by dsimp [m₀, ξ]; linarith
  let U : Set ℝ := ⋂ i : ι, (Ioo (a - δ) (b + δ) ∩
    (fun y ↦ |deriv (Φ i) y|) ⁻¹' Ioo m₀ ξ)
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    (hcont_deriv i).abs.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
  have hIcc_U : Icc a b ⊆ U := fun x hx ↦ mem_iInter.mpr fun i ↦ ⟨hIcc_sub hx,
    lt_of_lt_of_le (by dsimp [m₀]; linarith) ((Finset.inf'_le _ (Finset.mem_univ i)).trans
      (hmi_le i x hx)),
    lt_of_le_of_lt ((hMi_ge i x hx).trans (Finset.le_sup' _ (Finset.mem_univ i)))
      (by dsimp [ξ]; linarith)⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := isCompact_Icc.exists_cthickening_subset_open hU_open hIcc_U
  let δ' : ℝ := min δ (δ₁ / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (half_pos hδ₁_pos)
  let V : Set ℝ := Ioo (a - δ') (b + δ')
  let Vc : Set ℝ := Icc (a - δ') (b + δ')
  have hVc_U : Vc ⊆ U := fun y hy ↦ hδ₁_sub (by
    rw [Metric.mem_cthickening_iff]
    have hle : ∀ p ∈ Icc a b, dist y p ≤ δ' → infEDist y (Icc a b) ≤ ENNReal.ofReal δ₁ :=
      fun p hp hdp ↦ (Metric.infEDist_le_edist_of_mem hp).trans <| by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal
          (hdp.trans ((min_le_right _ _).trans (half_lt_self hδ₁_pos).le))
    by_cases hya : y < a
    · exact hle a (left_mem_Icc.mpr hab.le)
        (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hya)]; linarith [hy.1])
    · by_cases hyb : y ≤ b
      · exact hle y ⟨not_lt.mp hya, hyb⟩ (by simp [hδ'_pos.le])
      · exact hle b (right_mem_Icc.mpr hab.le)
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hyb))]; linarith [hy.2]))
  have hV_Vc : V ⊆ Vc := Ioo_subset_Icc_self
  have hVc_sub : Vc ⊆ Ioo (a - δ) (b + δ) := fun y hy ↦
    (mem_iInter.mp (hVc_U hy) (Classical.arbitrary ι)).1
  have hV_sub : V ⊆ Ioo (a - δ) (b + δ) := hV_Vc.trans hVc_sub
  have hbounds : ∀ i : ι, ∀ y ∈ Vc, m₀ < |deriv (Φ i) y| ∧ |deriv (Φ i) y| < ξ :=
    fun i y hy ↦ (mem_iInter.mp (hVc_U hy) i).2
  have hsign : ∀ i : ι, (∀ y ∈ Vc, 0 < deriv (Φ i) y) ∨ (∀ y ∈ Vc, deriv (Φ i) y < 0) :=
    fun i ↦ by
      have haV : a ∈ Vc := ⟨by linarith, by linarith⟩
      rcases deriv_sign_const_of_connected (isConnected_Icc (by linarith))
        ((hcont_deriv i).mono hVc_sub) (fun y hy ↦ abs_pos.mp ((hbounds i y hy).1.trans' hm₀_pos))
        haV with hpos | hneg
      · exact Or.inl hpos.2
      · exact Or.inr hneg.2
  have hmono_anti : ∀ i : ι, StrictMonoOn (Φ i) Vc ∨ StrictAntiOn (Φ i) Vc := fun i ↦ by
    have hdiff_Vc : DifferentiableOn ℝ (Φ i) Vc := (hdiff i).mono hVc_sub
    rcases hsign i with hpos | hneg
    · left; exact strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff_Vc.continuousOn
        fun x hx ↦ hpos x (interior_subset hx)
    · right; exact strictAntiOn_of_deriv_neg (convex_Icc _ _) hdiff_Vc.continuousOn
        fun x hx ↦ hneg x (interior_subset hx)
  have hmvt_V : ∀ i : ι, ∀ x ∈ Vc, ∀ y ∈ Vc, dist (Φ i x) (Φ i y) ≤ ξ * dist x y :=
    fun i x hx y hy ↦ by
      have hconv : Convex ℝ Vc := convex_Icc _ _
      have hbound : ∀ z ∈ Vc, ‖fderiv ℝ (Φ i) z‖ ≤ ξ := fun z hz ↦ by
        rw [norm_fderiv_real_eq_abs_deriv]; exact (hbounds i z hz).2.le
      simpa [Real.dist_eq] using hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hdiff i).differentiableAt (isOpen_Ioo.mem_nhds (hVc_sub hz))))
        hbound hy hx
  have hC_max : ∃ Cmax : ℝ≥0, ∀ i : ι, C i ≤ Cmax :=
    ⟨Finset.univ.sup C, fun i ↦ Finset.le_sup (Finset.mem_univ i)⟩
  obtain ⟨Cmax, hCmax⟩ := hC_max
  have hm₀_le_norm : ∀ i : ι, ∀ x ∈ V, m₀ ≤ ‖fderiv ℝ (Φ i) x‖ := fun i x hx ↦ by
    rw [norm_fderiv_real_eq_abs_deriv]; exact (hbounds i x (hV_Vc hx)).1.le
  have hmaps_V : ∀ i : ι, MapsTo (Φ i) V V := fun i x hx ↦ by
    have hxVc : x ∈ Vc := hV_Vc hx
    rcases lt_or_ge x a with hxa | hax
    · have hd := hmvt_V i x hxVc a ⟨by linarith, by linarith⟩
      rw [Real.dist_eq, Real.dist_eq, abs_le] at hd
      have ha_mem := hmaps i (left_mem_Icc.mpr hab.le)
      have hxa' : |x - a| < δ' := by rw [abs_of_neg (sub_neg.mpr hxa)]; linarith [hx.1]
      have hlt : ξ * |x - a| < δ' := by nlinarith [abs_nonneg (x - a)]
      exact ⟨by linarith [hd.1, ha_mem.1], by linarith [hd.2, ha_mem.2]⟩
    · rcases le_or_gt x b with hxb | hbx
      · have hfx := hmaps i ⟨hax, hxb⟩; exact ⟨by linarith [hfx.1], by linarith [hfx.2]⟩
      · have hd := hmvt_V i x hxVc b ⟨by linarith, by linarith⟩
        rw [Real.dist_eq, Real.dist_eq, abs_le] at hd
        have hb_mem := hmaps i (right_mem_Icc.mpr hab.le)
        have hxb' : |x - b| < δ' := by rw [abs_of_pos (sub_pos.mpr hbx)]; linarith [hx.2]
        have hlt : ξ * |x - b| < δ' := by nlinarith [abs_nonneg (x - b)]
        exact ⟨by linarith [hd.1, hb_mem.1], by linarith [hd.2, hb_mem.2]⟩
  have hmaps_Ioo : ∀ i : ι, MapsTo (Φ i) (Ioo a b) (Ioo a b) := fun i x hx ↦ by
    have haIcc : a ∈ Vc := ⟨by linarith, by linarith⟩
    have hbIcc : b ∈ Vc := ⟨by linarith, by linarith⟩
    rcases hmono_anti i with hmono | hanti
    · exact ⟨lt_of_le_of_lt (hmaps i (left_mem_Icc.mpr hab.le)).1
          (hmono haIcc (hV_Vc ⟨by linarith [hx.1], by linarith [hx.2]⟩) hx.1),
        lt_of_lt_of_le (hmono (hV_Vc ⟨by linarith [hx.1], by linarith [hx.2]⟩) hbIcc hx.2)
          (hmaps i (right_mem_Icc.mpr hab.le)).2⟩
    · exact ⟨lt_of_le_of_lt (hmaps i (right_mem_Icc.mpr hab.le)).1
          (hanti (hV_Vc ⟨by linarith [hx.1], by linarith [hx.2]⟩) hbIcc hx.2),
        lt_of_lt_of_le (hanti haIcc (hV_Vc ⟨by linarith [hx.1], by linarith [hx.2]⟩) hx.1)
          (hmaps i (left_mem_Icc.mpr hab.le)).2⟩
  have hword_maps_V : ∀ w : Word ι, MapsTo (wordMap Φ w) V V := fun w ↦ by
    induction w with
    | nil => exact mapsTo_id V
    | cons i u ih => intro x hx; rw [wordMap_cons]; exact hmaps_V i (ih hx)
  have hword_diff_V : ∀ w : Word ι, DifferentiableOn ℝ (wordMap Φ w) V := fun w ↦ by
    induction w with
    | nil => exact differentiableOn_id
    | cons i u ih =>
      intro x hx; rw [wordMap_cons]
      exact (((hdiff i).mono hV_sub).comp ih (hword_maps_V u)) x hx
  have hword_norm_le : ∀ w : Word ι, ∀ x ∈ V, ‖fderiv ℝ (wordMap Φ w) x‖ ≤ ξ ^ w.length := by
    intro w; induction w with
    | nil => intro x _; simp
    | cons i u ih =>
      intro x hx
      have h1 : HasFDerivAt (wordMap Φ u) (fderiv ℝ (wordMap Φ u) x) x :=
        ((hword_diff_V u).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasFDerivAt
      have h2 : HasFDerivAt (Φ i) (fderiv ℝ (Φ i) (wordMap Φ u x)) (wordMap Φ u x) :=
        (((hdiff i).mono hV_sub).differentiableAt
          (isOpen_Ioo.mem_nhds (hword_maps_V u hx))).hasFDerivAt
      rw [wordMap_cons, (h2.comp x h1).fderiv, List.length_cons, pow_succ']
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ?_ (ih x hx) (norm_nonneg _) hξ_pos.le)
      rw [norm_fderiv_real_eq_abs_deriv]
      exact (hbounds i _ (hV_Vc (hword_maps_V u hx))).2.le
  have hword_dist_le : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      dist (wordMap Φ w x) (wordMap Φ w y) ≤ ξ ^ w.length * ((b - a) + 2 * δ') := by
    intro w x hx y hy
    have hconv : Convex ℝ V := convex_Ioo _ _
    have hbound := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hword_diff_V w).differentiableAt (isOpen_Ioo.mem_nhds hz))
      (hword_norm_le w) hy hx
    simp only [Real.dist_eq, Real.norm_eq_abs] at hbound ⊢
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hξ_pos.le _))
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  let D₀ : ℝ := m₀⁻¹ * (Cmax : ℝ) * ((b - a) + 2 * δ') ^ α
  have hD₀_nn : 0 ≤ D₀ := mul_nonneg (mul_nonneg (inv_nonneg.mpr hm₀_pos.le) Cmax.coe_nonneg)
    (Real.rpow_nonneg (by linarith) α)
  have hξα_pos : 0 < ξ ^ α := Real.rpow_pos_of_pos hξ_pos α
  have hξα_lt : ξ ^ α < 1 := Real.rpow_lt_one hξ_pos.le hξ_lt hα
  have hbdp_log : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      0 < |deriv (wordMap Φ w) x| ∧
      abs (Real.log |deriv (wordMap Φ w) y| - Real.log |deriv (wordMap Φ w) x|) ≤
        D₀ * ∑ k ∈ Finset.range w.length, (ξ ^ α) ^ k := by
    intro w; induction w with
    | nil => intro x _ y _; simp [wordMap_nil]
    | cons i u ih =>
      intro x hx y hy
      have hu_x := hword_maps_V u hx
      have hu_y := hword_maps_V u hy
      have hdx : DifferentiableAt ℝ (wordMap Φ u) x :=
        (hword_diff_V u).differentiableAt (isOpen_Ioo.mem_nhds hx)
      have hdy : DifferentiableAt ℝ (wordMap Φ u) y :=
        (hword_diff_V u).differentiableAt (isOpen_Ioo.mem_nhds hy)
      have hdi_x : DifferentiableAt ℝ (Φ i) (wordMap Φ u x) :=
        ((hdiff i).mono hV_sub).differentiableAt (isOpen_Ioo.mem_nhds hu_x)
      have hdi_y : DifferentiableAt ℝ (Φ i) (wordMap Φ u y) :=
        ((hdiff i).mono hV_sub).differentiableAt (isOpen_Ioo.mem_nhds hu_y)
      have hchain_x : deriv (wordMap Φ (i :: u)) x =
          deriv (Φ i) (wordMap Φ u x) * deriv (wordMap Φ u) x := by
        rw [wordMap_cons]; exact deriv_comp x hdi_x hdx
      have hchain_y : deriv (wordMap Φ (i :: u)) y =
          deriv (Φ i) (wordMap Φ u y) * deriv (wordMap Φ u) y := by
        rw [wordMap_cons]; exact deriv_comp y hdi_y hdy
      obtain ⟨hpos_ux, hlog_u⟩ := ih x hx y hy
      have hm_ux : m₀ ≤ |deriv (Φ i) (wordMap Φ u x)| :=
        (hbounds i _ (hV_Vc hu_x)).1.le
      have hm_uy : m₀ ≤ |deriv (Φ i) (wordMap Φ u y)| :=
        (hbounds i _ (hV_Vc hu_y)).1.le
      have hpos_ix : 0 < |deriv (Φ i) (wordMap Φ u x)| := hm₀_pos.trans_le hm_ux
      have hpos_iy : 0 < |deriv (Φ i) (wordMap Φ u y)| := hm₀_pos.trans_le hm_uy
      obtain ⟨hpos_uy, _⟩ := ih y hy x hx
      refine ⟨?_, ?_⟩
      · rw [hchain_x, abs_mul]; exact mul_pos hpos_ix hpos_ux
      · rw [hchain_x, hchain_y, abs_mul, abs_mul,
          Real.log_mul hpos_iy.ne' hpos_uy.ne', Real.log_mul hpos_ix.ne' hpos_ux.ne',
          show Real.log |deriv (Φ i) (wordMap Φ u y)| + Real.log |deriv (wordMap Φ u) y| -
            (Real.log |deriv (Φ i) (wordMap Φ u x)| + Real.log |deriv (wordMap Φ u) x|) =
            (Real.log |deriv (Φ i) (wordMap Φ u y)| - Real.log |deriv (Φ i) (wordMap Φ u x)|) +
              (Real.log |deriv (wordMap Φ u) y| - Real.log |deriv (wordMap Φ u) x|) by ring]
        refine (abs_add_le _ _).trans ?_
        have hstep1 : abs (Real.log |deriv (Φ i) (wordMap Φ u y)| -
            Real.log |deriv (Φ i) (wordMap Φ u x)|) ≤ D₀ * (ξ ^ α) ^ u.length := by
          refine (abs_log_sub_log_le_of_ge hm₀_pos hm_ux hm_uy).trans ?_
          have hhold_i : |deriv (Φ i) (wordMap Φ u y) - deriv (Φ i) (wordMap Φ u x)| ≤
              (C i : ℝ) * dist (wordMap Φ u y) (wordMap Φ u x) ^ α := by
            have hed := (hC i) (wordMap Φ u y) (hV_sub hu_y) (wordMap Φ u x) (hV_sub hu_x)
            rw [edist_dist, edist_dist, Real.dist_eq, Real.coe_toNNReal α hα.le,
              ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
              ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (C i).coe_nonneg] at hed
            exact (ENNReal.ofReal_le_ofReal_iff
              (mul_nonneg (C i).coe_nonneg (Real.rpow_nonneg dist_nonneg α))).mp hed
          have hstep_abs : abs (|deriv (Φ i) (wordMap Φ u y)| - |deriv (Φ i) (wordMap Φ u x)|) ≤
              (Cmax : ℝ) * (ξ ^ u.length * ((b - a) + 2 * δ')) ^ α :=
            (abs_abs_sub_abs_le_abs_sub _ _).trans <| hhold_i.trans <| mul_le_mul
              (NNReal.coe_le_coe.mpr (hCmax i))
              (Real.rpow_le_rpow dist_nonneg (hword_dist_le u y hy x hx) hα.le)
              (Real.rpow_nonneg dist_nonneg α) (Cmax).coe_nonneg
          refine (mul_le_mul_of_nonneg_left hstep_abs (inv_nonneg.mpr hm₀_pos.le)).trans_eq ?_
          rw [Real.mul_rpow (pow_nonneg hξ_pos.le _) (by linarith),
            ← Real.rpow_natCast, ← Real.rpow_mul hξ_pos.le, mul_comm (u.length : ℝ) α,
            Real.rpow_mul hξ_pos.le, Real.rpow_natCast]
          dsimp [D₀]; ring
        rw [List.length_cons, Finset.sum_range_succ, mul_add, add_comm (D₀ * ∑ k ∈ _, _)]
        exact add_le_add hstep1 hlog_u
  let K : ℝ := Real.exp (D₀ / (1 - ξ ^ α))
  refine ⟨δ', hδ'_pos, inferInstance, inferInstance, isCompact_Icc, isConnected_Icc hab.le,
    ⟨(a + b) / 2, by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩⟩,
    hmaps, fun i x hx ↦ by rw [interior_Icc] at hx ⊢; exact hmaps_Ioo i hx,
    fun i j hij ↦ by rw [interior_Icc]; exact hdisj hij,
    ⟨min (1 / 2) ((b - a) / 2), lt_min (by norm_num) (by linarith), fun x hx r hr ↦ by
      rw [Module.finrank_self, pow_one, interior_Icc]
      let l : ℝ := min (r / 2) ((b - a) / 2)
      have hl_pos : 0 < l := lt_min (half_pos hr.1) (by linarith)
      have hmin_le : min (1 / 2) ((b - a) / 2) * r ≤ l := by
        simp only [l, le_min_iff]; constructor
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.1.le).trans_eq (by ring)
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.1.le).trans
            (mul_le_of_le_one_right (by linarith) hr.2.le)
      have hvol : ∀ p q : ℝ, Ioo p q ⊆ ball x r ∩ Ioo a b → q - p = l →
          min (1 / 2) ((b - a) / 2) * r ≤ (volume (ball x r ∩ Ioo a b)).toReal :=
        fun p q hsub hqp ↦ by
          have htr : (volume (Ioo p q)).toReal ≤ (volume (ball x r ∩ Ioo a b)).toReal :=
            ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
              (measure_mono inter_subset_left)) (measure_mono hsub)
          rw [Real.volume_Ioo, hqp, ENNReal.toReal_ofReal hl_pos.le] at htr
          exact hmin_le.trans htr
      rcases le_or_gt x ((a + b) / 2) with hxle | hxgt
      · refine hvol x (x + l) (fun y hy ↦ ⟨?_, ?_⟩) (by ring)
        · rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1, hr.1], by linarith [hy.2, min_le_left (r / 2) ((b - a) / 2)]⟩
        · exact ⟨by linarith [hx.1, hy.1],
            by linarith [hy.2, min_le_right (r / 2) ((b - a) / 2)]⟩
      · refine hvol (x - l) x (fun y hy ↦ ⟨?_, ?_⟩) (by ring)
        · rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1, min_le_left (r / 2) ((b - a) / 2)], by linarith [hy.2, hr.1]⟩
        · exact ⟨by linarith [hy.1, min_le_right (r / 2) ((b - a) / 2)],
            by linarith [hx.2, hy.2]⟩⟩,
    isOpen_Ioo, isBounded_Ioo _ _, isConnected_Ioo (by linarith),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, hmaps_V,
    fun i ↦ by
      have hcont_Vc : ContinuousOn (Φ i) Vc := ((hdiff i).mono hVc_sub).continuousOn
      rcases hmono_anti i with hmono | hanti
      · rw [image_Ioo_strictMonoOn (by linarith : a - δ' < b + δ') hcont_Vc hmono]
        exact isOpen_Ioo
      · rw [image_Ioo_strictAntiOn (by linarith : a - δ' < b + δ') hcont_Vc hanti]
        exact isOpen_Ioo,
    fun i ↦ by
      rcases hmono_anti i with hmono | hanti
      · exact hmono.injOn.mono hV_Vc
      · exact hanti.injOn.mono hV_Vc,
    fun i ↦ (contDiffOn_succ_iff_fderivWithin (n := 0) (𝕜 := ℝ) (isOpen_Ioo.uniqueDiffOn)).mpr
      ⟨(hdiff i).mono hV_sub, by simp, contDiffOn_zero.mpr <| ContinuousOn.congr
        (((hcont_deriv i).mono hV_sub).smul
          (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ))) fun x hx ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioo hx, fderiv_real_eq_smul_id]; rfl⟩,
    ⟨α, hα, fun i ↦ ⟨C i, fun x hx y hy ↦ by
      rw [edist_fderiv_real_eq]; exact (hC i) x (hV_sub hx) y (hV_sub hy)⟩⟩,
    fun i x hx ↦ by
      refine ⟨deriv (Φ i) x • ContinuousLinearMap.id ℝ ℝ, ?_,
        deriv (Φ i) x, abs_pos.mp ((hbounds i x (hV_Vc hx)).1.trans' hm₀_pos),
        LinearIsometry.id, rfl⟩
      convert ((hdiff i).differentiableAt (isOpen_Ioo.mem_nhds (hV_sub hx))).hasDerivAt.hasFDerivAt
        using 1
      ext; simp,
    ⟨ξ, ⟨hξ_pos, hξ_lt⟩, fun i x hx ↦ by
      rw [norm_fderiv_real_eq_abs_deriv]; exact (hbounds i x (hV_Vc hx)).2⟩,
    ⟨K, Real.one_le_exp (div_nonneg hD₀_nn (sub_pos.mpr hξα_lt).le), fun w x hx y hy ↦ by
      obtain ⟨hpos_x, hlog_le⟩ := hbdp_log w x hx y hy
      obtain ⟨hpos_y, _⟩ := hbdp_log w y hy x hx
      have hsum_le : ∑ k ∈ Finset.range w.length, (ξ ^ α) ^ k ≤ (1 - ξ ^ α)⁻¹ := by
        rw [geom_sum_eq hξα_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hξα_lt).le)
          (sub_le_self 1 (pow_nonneg hξα_pos.le _))
      have hdiff_log : Real.log |deriv (wordMap Φ w) y| - Real.log |deriv (wordMap Φ w) x| ≤
          D₀ / (1 - ξ ^ α) :=
        (le_abs_self _).trans <| hlog_le.trans <|
          (mul_le_mul_of_nonneg_left hsum_le hD₀_nn).trans_eq (div_eq_mul_inv _ _).symm
      rw [norm_fderiv_real_eq_abs_deriv, norm_fderiv_real_eq_abs_deriv,
        ← Real.exp_log hpos_y, ← Real.exp_log hpos_x, mul_comm K,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)⟩⟩

end OneDimC1Alpha

/-! ### Section 2: 1D Monotonicity, Cylinder Intervals, and Left-to-Right Ordering -/

section CylindersAndOrder

variable {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}

/-- If `IsConformalIFS Φ (Icc a b) V` holds, then `a < b`. -/
theorem IsConformalIFS.lt_of_Icc (h : IsConformalIFS Φ (Icc a b) V) : a < b := by
  obtain ⟨x, hx⟩ := h.nonempty_interior_X
  rw [interior_Icc] at hx
  exact hx.1.trans hx.2

/-- Every word map of a 1D CIFS on `[a, b]` has continuous nonvanishing derivative on `V`, hence
constant derivative sign on `[a, b]`, and is either strictly monotone or strictly antitone on
`[a, b]`. -/
theorem IsConformalIFS.strictMonoOn_or_strictAntiOn_wordMap
    (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    (0 < deriv (wordMap Φ w) a ∧ StrictMonoOn (wordMap Φ w) (Icc a b)) ∨
      (deriv (wordMap Φ w) a < 0 ∧ StrictAntiOn (wordMap Φ w) (Icc a b)) := by
  have hab : a < b := h.lt_of_Icc
  have hIcc_V : Icc a b ⊆ V := h.X_subset_V
  have hcont_fderiv : ContinuousOn (fderiv ℝ (wordMap Φ w)) V :=
    (h.wordMap_contDiffOn_V w).continuousOn_fderivWithin
      (h.isOpen_V.uniqueDiffOn) le_rfl |>.congr fun x hx ↦
        (fderivWithin_of_isOpen h.isOpen_V hx).symm
  have hcont_deriv : ContinuousOn (deriv (wordMap Φ w)) (Icc a b) := by
    have h1 : ContinuousOn (fun x ↦ fderiv ℝ (wordMap Φ w) x 1) V :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hcont_fderiv
    exact (h1.mono hIcc_V).congr fun x _ ↦ rfl
  have hne : ∀ x ∈ Icc a b, deriv (wordMap Φ w) x ≠ 0 := fun x hx h0 ↦ by
    have hnorm0 : ‖fderiv ℝ (wordMap Φ w) x‖ = 0 := by
      rw [norm_fderiv_real_eq_abs_deriv, h0, abs_zero]
    exact (norm_pos_iff.mpr (conformalAt_iff_isConformalMap_fderiv.mp
      (h.wordMap_conformalAt_V w (hIcc_V hx))).ne_zero).ne' hnorm0
  have hdiff_Icc : DifferentiableOn ℝ (wordMap Φ w) (Icc a b) :=
    fun x hx ↦ ((h.wordMap_conformalAt_V w (hIcc_V hx)).differentiableAt).differentiableWithinAt
  rcases deriv_sign_const_of_connected (isConnected_Icc hab.le) hcont_deriv hne
      (left_mem_Icc.mpr hab.le) with ⟨ha_pos, hpos⟩ | ⟨ha_neg, hneg⟩
  · left; exact ⟨ha_pos, strictMonoOn_of_deriv_pos (convex_Icc a b) hdiff_Icc.continuousOn
      fun x hx ↦ hpos x (interior_subset hx)⟩
  · right; exact ⟨ha_neg, strictAntiOn_of_deriv_neg (convex_Icc a b) hdiff_Icc.continuousOn
      fun x hx ↦ hneg x (interior_subset hx)⟩

/-- Every finite-word cylinder `wordMap Φ w '' Icc a b` is a nondegenerate closed interval
`[min (Φ_w a) (Φ_w b), max (Φ_w a) (Φ_w b)]`. -/
theorem IsConformalIFS.wordMap_image_Icc_eq_Icc
    (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    wordMap Φ w '' Icc a b =
      Icc (min (wordMap Φ w a) (wordMap Φ w b)) (max (wordMap Φ w a) (wordMap Φ w b)) := by
  have hab := h.lt_of_Icc
  have hcont := h.wordMap_continuousOn_X w
  rcases h.strictMonoOn_or_strictAntiOn_wordMap w with ⟨_, hmono⟩ | ⟨_, hanti⟩
  · have hlt : wordMap Φ w a < wordMap Φ w b :=
      hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact image_Icc_strictMonoOn hab.le hcont hmono
  · have hlt : wordMap Φ w b < wordMap Φ w a :=
      hanti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    exact image_Icc_strictAntiOn hab.le hcont hanti

/-- Every open finite-word cylinder `wordMap Φ w '' Ioo a b` is the open interval
`(min (Φ_w a) (Φ_w b), max (Φ_w a) (Φ_w b))`. -/
theorem IsConformalIFS.wordMap_image_Ioo_eq_Ioo
    (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    wordMap Φ w '' Ioo a b =
      Ioo (min (wordMap Φ w a) (wordMap Φ w b)) (max (wordMap Φ w a) (wordMap Φ w b)) := by
  have hab := h.lt_of_Icc
  have hcont := h.wordMap_continuousOn_X w
  rcases h.strictMonoOn_or_strictAntiOn_wordMap w with ⟨_, hmono⟩ | ⟨_, hanti⟩
  · have hlt : wordMap Φ w a < wordMap Φ w b :=
      hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact image_Ioo_strictMonoOn hab hcont hmono
  · have hlt : wordMap Φ w b < wordMap Φ w a :=
      hanti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    exact image_Ioo_strictAntiOn hab hcont hanti

/-- The endpoints of `wordMap Φ w '' Icc a b` are distinct: `Φ_w a ≠ Φ_w b`. -/
lemma IsConformalIFS.wordMap_endpoints_ne (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    wordMap Φ w a ≠ wordMap Φ w b := by
  have hab := h.lt_of_Icc
  exact fun heq ↦ hab.ne (h.wordMap_injOn_V w (h.X_subset_V (left_mem_Icc.mpr hab.le))
    (h.X_subset_V (right_mem_Icc.mpr hab.le)) heq)

/-- Exact diameter formula for 1D cylinder intervals:
`diam (wordMap Φ w '' Icc a b) = |wordMap Φ w b - wordMap Φ w a|`. -/
theorem IsConformalIFS.diam_wordMap_image_Icc_eq
    (h : IsConformalIFS Φ (Icc a b) V) (w : Word ι) :
    diam (wordMap Φ w '' Icc a b) = |wordMap Φ w b - wordMap Φ w a| := by
  rw [h.wordMap_image_Icc_eq_Icc w, Real.diam_Icc]
  · rw [max_sub_min_eq_abs, abs_sub_comm]
  · exact min_le_max

/-- Left-to-right ordering of adjacent closed cylinders: if `Φ_i([a, b])` lies to the left of
`Φ_j([a, b])` whenever `i < j`, then `sSup (Φ i '' Icc a b) ≤ sInf (Φ j '' Icc a b)` for all
`i < j` (with strict inequality whenever `i.1 + 1 < j.1` and `Icc a b` is nondegenerate). -/
theorem IsConformalIFS.sSup_le_sInf_wordMap_of_ordered {N : ℕ} {Φ : Fin N → ℝ → ℝ}
    (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {i j : Fin N} (hij : i < j) :
    sSup (Φ i '' Icc a b) ≤ sInf (Φ j '' Icc a b) := by
  have hstep : ∀ k : ℕ, ∀ (hk : i.1 + 1 + k < N),
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1 + k, hk⟩ '' Icc a b) := by
    intro k; induction k with
    | zero => intro hk; exact hord i hk
    | succ k ih =>
      intro hk
      let m : Fin N := ⟨i.1 + 1 + k, by omega⟩
      have hm_lt : sInf (Φ m '' Icc a b) < sSup (Φ m '' Icc a b) := by
        rw [← wordMap_singleton Φ m, h.wordMap_image_Icc_eq_Icc [m],
          csInf_Icc min_le_max, csSup_Icc min_le_max]
        exact min_lt_max.mpr (h.wordMap_endpoints_ne [m])
      exact (ih (by omega)).trans (hm_lt.le.trans (hord m hk))
  have hjk : i.1 + 1 + (j.1 - i.1 - 1) = j.1 := by omega
  have heq : (⟨i.1 + 1 + (j.1 - i.1 - 1), by omega⟩ : Fin N) = j := Fin.ext hjk
  simpa [heq] using hstep (j.1 - i.1 - 1) (by omega)

/-- Strict left-to-right separation for non-adjacent ordered branches `i.1 + 1 < j.1`. -/
theorem IsConformalIFS.sSup_lt_sInf_wordMap_of_ordered {N : ℕ} {Φ : Fin N → ℝ → ℝ}
    (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {i j : Fin N} (hij : i.1 + 1 < j.1) :
    sSup (Φ i '' Icc a b) < sInf (Φ j '' Icc a b) := by
  let m : Fin N := ⟨i.1 + 1, by omega⟩
  have hm_lt : sInf (Φ m '' Icc a b) < sSup (Φ m '' Icc a b) := by
    rw [← wordMap_singleton Φ m, h.wordMap_image_Icc_eq_Icc [m],
      csInf_Icc min_le_max, csSup_Icc min_le_max]
    exact min_lt_max.mpr (h.wordMap_endpoints_ne [m])
  exact ((hord i (by omega)).trans_lt hm_lt).trans_le
    (h.sSup_le_sInf_wordMap_of_ordered hord (show m < j by exact hij))

end CylindersAndOrder

/-! ### Section 3: 1D Geometric Potential, Hölder Regularity, and Birkhoff-Sum Comparability -/

section GeometricPotential

variable {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}

/-- The one-dimensional geometric potential
`φ(ω) = log |Φ'_{ω_0}(π(σ(ω)))|` on the full one-sided shift `OneSidedMarkovSpace (FullRel ι)`. -/
noncomputable def oneDimGeometricPotential (h : IsConformalIFS Φ (Icc a b) V)
    (ω : OneSidedMarkovSpace (FullRel ι)) : ℝ :=
  Real.log |deriv (Φ (ω.1 0)) (h.codingMap (oneSidedMarkovShift (FullRel ι) ω).1)|

lemma oneDimGeometricPotential_def (h : IsConformalIFS Φ (Icc a b) V)
    (ω : OneSidedMarkovSpace (FullRel ι)) :
    oneDimGeometricPotential h ω =
      Real.log |deriv (Φ (ω.1 0)) (h.codingMap (oneSidedMarkovShift (FullRel ι) ω).1)| := rfl

@[simp, grind =] lemma oneDimGeometricPotential_apply (h : IsConformalIFS Φ (Icc a b) V)
    (ω : OneSidedMarkovSpace (FullRel ι)) :
    oneDimGeometricPotential h ω =
      Real.log |deriv (Φ (ω.1 0)) (h.codingMap (oneSidedMarkovShift (FullRel ι) ω).1)| := rfl

/-- Strict negativity and uniform upper bound of `oneDimGeometricPotential h` below `log ξ < 0`. -/
theorem oneDimGeometricPotential_neg (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, ∀ ω : OneSidedMarkovSpace (FullRel ι),
      oneDimGeometricPotential h ω < Real.log ξ ∧ oneDimGeometricPotential h ω < 0 := by
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  refine ⟨ξ, hξ, fun ω ↦ ?_⟩
  let y : ℝ := h.codingMap (oneSidedMarkovShift (FullRel ι) ω).1
  have hyV : y ∈ V := h.X_subset_V (h.codingMap_mem_X _)
  have hpos : 0 < |deriv (Φ (ω.1 0)) y| := by
    rw [← norm_fderiv_real_eq_abs_deriv]
    exact norm_pos_iff.mpr
      (conformalAt_iff_isConformalMap_fderiv.mp (h.conformalAt_V (ω.1 0) y hyV)).ne_zero
  have hlt : |deriv (Φ (ω.1 0)) y| < ξ := by
    rw [← norm_fderiv_real_eq_abs_deriv]; exact hξ_lt (ω.1 0) y hyV
  have hlog : Real.log |deriv (Φ (ω.1 0)) y| < Real.log ξ := Real.log_lt_log hpos hlt
  exact ⟨hlog, hlog.trans (Real.log_neg hξ.1 hξ.2)⟩

/-- Uniform lower and upper bounds on `|deriv (Φ i) x|` over `x ∈ Icc a b` for any 1D CIFS with
finite alphabet `ι`. -/
private lemma exists_deriv_bounds_Icc [Finite ι] (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ m₀ > 0, ∀ i : ι, ∀ x ∈ Icc a b, m₀ ≤ |deriv (Φ i) x| := by
  have _ := Fintype.ofFinite ι
  have hab := h.lt_of_Icc
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab.le
  have _ : Nonempty ι := h.nonempty_index
  have hcont : ∀ i : ι, ContinuousOn (deriv (Φ i)) (Icc a b) := fun i ↦ by
    have hc := ((h.contDiffOn_V i).continuousOn_fderivWithin h.isOpen_V.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (fderivWithin_of_isOpen h.isOpen_V hx).symm
    exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hc).mono
      h.X_subset_V).congr fun x _ ↦ rfl
  have hmin : ∀ i : ι, ∃ m_i > 0, ∀ x ∈ Icc a b, m_i ≤ |deriv (Φ i) x| := fun i ↦ by
    obtain ⟨x₀, hx₀, hxmin⟩ := isCompact_Icc.exists_isMinOn hne (hcont i).abs
    refine ⟨|deriv (Φ i) x₀|, ?_, fun x hx ↦ hxmin hx⟩
    rw [← norm_fderiv_real_eq_abs_deriv]
    exact norm_pos_iff.mpr
      (conformalAt_iff_isConformalMap_fderiv.mp
        (h.conformalAt_V i x₀ (h.X_subset_V hx₀))).ne_zero
  choose mi hmi_pos hmi_le using hmin
  refine ⟨Finset.univ.inf' Finset.univ_nonempty mi,
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hmi_pos i, fun i x hx ↦
      (Finset.inf'_le _ (Finset.mem_univ i)).trans (hmi_le i x hx)⟩

/-- For a finite-alphabet 1D CIFS, `oneDimGeometricPotential h` belongs to the one-sided symbolic
Hölder space `IsOneSidedHolder ρ` for `ρ = ξ ^ α ∈ (0, 1)`. -/
theorem isOneSidedHolder_oneDimGeometricPotential [Finite ι]
    (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, IsOneSidedHolder ρ (oneDimGeometricPotential h) := by
  classical
  have _ := Fintype.ofFinite ι
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  obtain ⟨α, hα, hhold⟩ := h.holder_fderiv_V
  choose C hC using hhold
  obtain ⟨m₀, hm₀_pos, hm₀_le⟩ := exists_deriv_bounds_Icc h
  obtain ⟨C_d, hC_d_nn, ξ', hξ', hdiam'⟩ := h.exists_diam_wordMap_le_pow
  let ρ : ℝ := ξ' ^ α
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hξ'.1 α
  have hρ_lt : ρ < 1 := Real.rpow_lt_one hξ'.1.le hξ'.2 hα
  let Cmax : ℝ := (Finset.univ.sup C : ℝ≥0)
  have hC_le : ∀ i : ι, (C i : ℝ) ≤ Cmax := fun i ↦
    NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))
  let B : ℝ := max (|Real.log m₀|) (|Real.log ξ|) + 1
  have hsup_bound : ∀ ω : OneSidedMarkovSpace (FullRel ι),
      |oneDimGeometricPotential h ω| ≤ max (|Real.log m₀|) (|Real.log 1|) := fun ω ↦ by
    let y : ℝ := h.codingMap (oneSidedMarkovShift (FullRel ι) ω).1
    have hyIcc : y ∈ Icc a b := h.codingMap_mem_X _
    have hlo : m₀ ≤ |deriv (Φ (ω.1 0)) y| := hm₀_le (ω.1 0) y hyIcc
    have hhi : |deriv (Φ (ω.1 0)) y| ≤ 1 := by
      rw [← norm_fderiv_real_eq_abs_deriv]
      exact (hξ_lt (ω.1 0) y (h.X_subset_V hyIcc)).le.trans hξ.2.le
    rw [oneDimGeometricPotential_apply, abs_le]
    have h1 : Real.log m₀ ≤ Real.log |deriv (Φ (ω.1 0)) y| := Real.log_le_log hm₀_pos hlo
    have h2 : Real.log |deriv (Φ (ω.1 0)) y| ≤ Real.log 1 :=
      Real.log_le_log (hm₀_pos.trans_le hlo) hhi
    constructor
    · linarith [neg_abs_le (Real.log m₀), le_max_left |Real.log m₀| |Real.log 1|]
    · linarith [le_abs_self (Real.log 1), le_max_right |Real.log m₀| |Real.log 1|]
  have hbdd_sup : BddAbove (range fun ω ↦ |oneDimGeometricPotential h ω|) :=
    ⟨max (|Real.log m₀|) (|Real.log 1|), by rintro _ ⟨ω, rfl⟩; exact hsup_bound ω⟩
  let H : ℝ := max (2 * B) (m₀⁻¹ * Cmax * (C_d / ξ') ^ α)
  have hH_nn : 0 ≤ H := le_trans (mul_nonneg (mul_nonneg (inv_nonneg.mpr hm₀_pos.le)
    (Finset.univ.sup C).coe_nonneg) (Real.rpow_nonneg (div_nonneg hC_d_nn hξ'.1.le) α))
    (le_max_right _ _)
  have hvar : ∀ n : ℕ, oneSidedVar n (oneDimGeometricPotential h) / ρ ^ n ≤ H := fun n ↦ by
    rw [div_le_iff₀ (pow_pos hρ_pos n)]
    refine Real.sSup_le ?_ (mul_nonneg hH_nn (pow_nonneg hρ_pos.le n))
    rintro _ ⟨x, y, hxy, rfl⟩
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]
      have hx_le : |oneDimGeometricPotential h x| ≤ max |Real.log m₀| |Real.log 1| := hsup_bound x
      have hy_le : |oneDimGeometricPotential h y| ≤ max |Real.log m₀| |Real.log 1| := hsup_bound y
      have hsub := (abs_sub (oneDimGeometricPotential h x) (oneDimGeometricPotential h y)).trans
        (add_le_add hx_le hy_le)
      refine hsub.trans (le_trans ?_ (le_max_left _ _))
      dsimp [B]; linarith [max_le_max (le_refl |Real.log m₀|)
        (show |Real.log 1| ≤ |Real.log ξ| by simp [Real.log_one])]
    | succ m =>
      have h0 : x.1 0 = y.1 0 := hxy 0 (Nat.zero_lt_succ m)
      let i : ι := x.1 0
      let px : ℝ := h.codingMap (oneSidedMarkovShift (FullRel ι) x).1
      let py : ℝ := h.codingMap (oneSidedMarkovShift (FullRel ι) y).1
      have hpx_X : px ∈ Icc a b := h.codingMap_mem_X _
      have hpy_X : py ∈ Icc a b := h.codingMap_mem_X _
      have hagr_shift : seqRestrict (oneSidedMarkovShift (FullRel ι) x).1 m =
          seqRestrict (oneSidedMarkovShift (FullRel ι) y).1 m := by
        have haux : ∀ k (f g : ℕ → ι), (∀ j < k, f j = g j) → seqRestrict f k = seqRestrict g k :=
          fun k ↦ Nat.rec (fun _ _ _ ↦ rfl) (fun k ih f g hfg ↦ by
            rw [seqRestrict_succ, seqRestrict_succ, hfg 0 k.zero_lt_succ]
            exact congr_arg _ (ih _ _ fun j hj ↦ hfg (j + 1) (Nat.succ_lt_succ hj))) k
        exact haux m _ _ fun j hj ↦ hxy (j + 1) (Nat.succ_lt_succ hj)
      have hdist_px_py : dist px py ≤ (C_d / ξ') * ξ' ^ (m + 1) := by
        have hmem_x := h.codingMap_mem_wordMap_image (oneSidedMarkovShift (FullRel ι) x).1 m
        have hmem_y := h.codingMap_mem_wordMap_image (oneSidedMarkovShift (FullRel ι) y).1 m
        rw [← hagr_shift] at hmem_y
        have hd := (dist_le_diam_of_mem
          (h.isCompact_wordMap_image_X _).isBounded hmem_x hmem_y).trans
          (by simpa [length_seqRestrict] using
            hdiam' (seqRestrict (oneSidedMarkovShift (FullRel ι) x).1 m))
        refine hd.trans_eq ?_
        rw [pow_succ]; field_simp [hξ'.1.ne']
      have hhold_i : |deriv (Φ i) px - deriv (Φ i) py| ≤ (C i : ℝ) * dist px py ^ α := by
        have hed := hC i px (h.X_subset_V hpx_X) py (h.X_subset_V hpy_X)
        dsimp only at hed
        rw [edist_fderiv_real_eq, edist_dist, edist_dist, Real.dist_eq,
          Real.coe_toNNReal α hα.le, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (C i).coe_nonneg] at hed
        exact (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (C i).coe_nonneg (Real.rpow_nonneg dist_nonneg α))).mp hed
      rw [oneDimGeometricPotential_apply, oneDimGeometricPotential_apply, ← h0]
      refine (abs_log_sub_log_le_of_ge hm₀_pos (hm₀_le i py hpy_X) (hm₀_le i px hpx_X)).trans ?_
      have h1 : abs (|deriv (Φ i) px| - |deriv (Φ i) py|) ≤
          Cmax * ((C_d / ξ') * ξ' ^ (m + 1)) ^ α :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans <| hhold_i.trans <| mul_le_mul (hC_le i)
          (Real.rpow_le_rpow dist_nonneg hdist_px_py hα.le) (Real.rpow_nonneg dist_nonneg α)
          (Finset.univ.sup C).coe_nonneg
      refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm₀_pos.le)).trans ?_
      rw [Real.mul_rpow (div_nonneg hC_d_nn hξ'.1.le) (pow_nonneg hξ'.1.le _),
        ← Real.rpow_natCast, ← Real.rpow_mul hξ'.1.le, mul_comm ((m + 1 : ℕ) : ℝ) α,
        Real.rpow_mul hξ'.1.le, Real.rpow_natCast]
      calc m₀⁻¹ * (Cmax * ((C_d / ξ') ^ α * ρ ^ (m + 1)))
          = m₀⁻¹ * Cmax * (C_d / ξ') ^ α * ρ ^ (m + 1) := by ring
        _ ≤ H * ρ ^ (m + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg hρ_pos.le _)
  refine ⟨ρ, ⟨hρ_pos, hρ_lt⟩, hρ_pos, hbdd_sup, ⟨H, ?_⟩⟩
  rintro _ ⟨n, rfl⟩; exact hvar n

/-- Convert a finite word `w : Word ι` into a finite tuple `Fin w.length → ι`. -/
def wordToFin (w : Word ι) : Fin w.length → ι := fun j ↦ w[j.1]

lemma wordToFin_def (w : Word ι) : wordToFin w = fun j : Fin w.length ↦ w[j.1] := rfl

@[simp, grind =] lemma wordToFin_apply (w : Word ι) (j : Fin w.length) :
    wordToFin w j = w[j.1] := rfl

/-- The periodic sequence `w^∞` in `OneSidedMarkovSpace (FullRel ι)` generated by a nonempty
word `w : Word ι`. -/
def periodicOneSidedSeq {w : Word ι} (hw : 0 < w.length) : OneSidedMarkovSpace (FullRel ι) :=
  ⟨fun n ↦ w[n % w.length]'(Nat.mod_lt n hw), fun _ ↦ trivial⟩

lemma periodicOneSidedSeq_def {w : Word ι} (hw : 0 < w.length) :
    periodicOneSidedSeq hw = ⟨fun n ↦ w[n % w.length]'(Nat.mod_lt n hw), fun _ ↦ trivial⟩ := rfl

@[simp, grind =] lemma periodicOneSidedSeq_val_apply {w : Word ι} (hw : 0 < w.length) (n : ℕ) :
    (periodicOneSidedSeq hw).1 n = w[n % w.length]'(Nat.mod_lt n hw) := rfl

/-- Any periodic sequence `periodicOneSidedSeq hw` lies in the cylinder `wordToFin w`. -/
lemma periodicOneSidedSeq_mem_oneSidedCylinder {w : Word ι} (hw : 0 < w.length) :
    periodicOneSidedSeq hw ∈ oneSidedCylinder (FullRel ι) (wordToFin w) := fun j ↦ by
  simp [Nat.mod_eq_of_lt j.2]

/-- `periodicOneSidedSeq hw` is a `w.length`-periodic point of `oneSidedMarkovShift (FullRel ι)`. -/
lemma isPeriodicPt_periodicOneSidedSeq {w : Word ι} (hw : 0 < w.length) :
    Function.IsPeriodicPt (oneSidedMarkovShift (FullRel ι)) w.length (periodicOneSidedSeq hw) := by
  change (oneSidedMarkovShift (FullRel ι))^[w.length] (periodicOneSidedSeq hw) =
    periodicOneSidedSeq hw
  ext n; simp [Nat.add_mod_right]

/-- Any `ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w)` has `w` as its length-`w.length` prefix
and `seqAppendWord w ((oneSidedMarkovShift (FullRel ι))^[w.length] ω).1 = ω.1`. -/
private lemma seqAppendWord_shift_of_mem_cylinder {w : Word ι}
    {ω : OneSidedMarkovSpace (FullRel ι)} (hω : ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w)) :
    seqAppendWord w ((oneSidedMarkovShift (FullRel ι))^[w.length] ω).1 = ω.1 := by
  induction w generalizing ω with
  | nil => rfl
  | cons i u ih =>
    ext n; cases n with
    | zero => simpa using (hω ⟨0, by simp⟩).symm
    | succ k =>
      have hshift : oneSidedMarkovShift (FullRel ι) ω ∈
          oneSidedCylinder (FullRel ι) (wordToFin u) := fun j ↦ by
        simpa using hω ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      have ih_val := congr_fun (ih hshift) k
      simpa [Function.iterate_succ_apply] using ih_val

/-- Exact chain-rule Birkhoff sum identity for `oneDimGeometricPotential h`: for every word `w`
and every `ω` in the cylinder `oneSidedCylinder (FullRel ι) (wordToFin w)`,
`birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) w.length ω =
  Real.log |deriv (wordMap Φ w) (h.codingMap (σ^[w.length] ω).1)|`. -/
theorem birkhoffSum_oneDimGeometricPotential_eq (h : IsConformalIFS Φ (Icc a b) V)
    {w : Word ι} {ω : OneSidedMarkovSpace (FullRel ι)}
    (hω : ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w)) :
    birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) w.length ω =
      Real.log |deriv (wordMap Φ w)
        (h.codingMap ((oneSidedMarkovShift (FullRel ι))^[w.length] ω).1)| := by
  induction w generalizing ω with
  | nil => simp [wordMap_nil]
  | cons i u ih =>
    let σ := oneSidedMarkovShift (FullRel ι)
    have hω_shift : σ ω ∈ oneSidedCylinder (FullRel ι) (wordToFin u) := fun j ↦ by
      simpa [σ] using hω ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have h0 : ω.1 0 = i := by simpa using hω ⟨0, by simp⟩
    let z : ℝ := h.codingMap (σ^[u.length] (σ ω)).1
    have hzV : z ∈ V := h.X_subset_V (h.codingMap_mem_X _)
    have hσ_eq : (σ ω).1 = seqAppendWord u (σ^[u.length] (σ ω)).1 :=
      (seqAppendWord_shift_of_mem_cylinder hω_shift).symm
    have hπ_eq : h.codingMap (σ ω).1 = wordMap Φ u z := by
      rw [hσ_eq, h.codingMap_seqAppendWord]
    have hdiff_u : DifferentiableAt ℝ (wordMap Φ u) z :=
      (h.wordMap_conformalAt_V u hzV).differentiableAt
    have hdiff_i : DifferentiableAt ℝ (Φ i) (wordMap Φ u z) :=
      (h.conformalAt_V i _ (h.wordMap_mapsTo_V u hzV)).differentiableAt
    have hpos_u : 0 < |deriv (wordMap Φ u) z| := by
      rw [← norm_fderiv_real_eq_abs_deriv]
      exact norm_pos_iff.mpr
        (conformalAt_iff_isConformalMap_fderiv.mp (h.wordMap_conformalAt_V u hzV)).ne_zero
    have hpos_i : 0 < |deriv (Φ i) (wordMap Φ u z)| := by
      rw [← norm_fderiv_real_eq_abs_deriv]
      exact norm_pos_iff.mpr
        (conformalAt_iff_isConformalMap_fderiv.mp
          (h.conformalAt_V i _ (h.wordMap_mapsTo_V u hzV))).ne_zero
    rw [List.length_cons, birkhoffSum_succ_apply', ih hω_shift, oneDimGeometricPotential_apply, h0,
      hπ_eq, wordMap_cons]
    change Real.log |deriv (Φ i) (wordMap Φ u z)| + Real.log |deriv (wordMap Φ u) z| =
      Real.log |deriv (Φ i ∘ wordMap Φ u) (h.codingMap (σ^[u.length] (σ ω)).1)|
    rw [deriv_comp z hdiff_i hdiff_u, abs_mul, Real.log_mul hpos_i.ne' hpos_u.ne']

/-- **Birkhoff-Sum Comparability of Cylinder Diameters**: there exists a distortion constant `C ≥ 1`
such that for every finite word `w : Word ι` and every sequence `ω` in the cylinder
`oneSidedCylinder (FullRel ι) (wordToFin w)`,
`C⁻¹ * exp(S_{|w|} φ(ω)) ≤ diam (wordMap Φ w '' Icc a b) ≤ C * exp(S_{|w|} φ(ω))`. -/
theorem exists_diam_wordMap_Icc_birkhoffSum_bounds (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : Word ι) (ω : OneSidedMarkovSpace (FullRel ι)),
      ω ∈ oneSidedCylinder (FullRel ι) (wordToFin w) →
        C⁻¹ * Real.exp
            (birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
              w.length ω) ≤
          diam (wordMap Φ w '' Icc a b) ∧
        diam (wordMap Φ w '' Icc a b) ≤
          C * Real.exp
            (birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
              w.length ω) := by
  obtain ⟨D, hD_ge1, hdiam⟩ := h.exists_diam_image_X_bounds
  obtain ⟨K, hK_ge1, hbdp⟩ := h.bdp
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  let C : ℝ := D * K
  refine ⟨C, one_le_mul_of_one_le_of_one_le hD_ge1 hK_ge1, fun w ω hω ↦ ?_⟩
  let z : ℝ := h.codingMap ((oneSidedMarkovShift (FullRel ι))^[w.length] ω).1
  have hzV : z ∈ V := h.X_subset_V (h.codingMap_mem_X _)
  have hexp_eq : Real.exp
      (birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h) w.length ω) =
      ‖fderiv ℝ (wordMap Φ w) z‖ := by
    rw [birkhoffSum_oneDimGeometricPotential_eq h hω, norm_fderiv_real_eq_abs_deriv]
    refine Real.exp_log ?_
    rw [← norm_fderiv_real_eq_abs_deriv]
    exact norm_pos_iff.mpr
      (conformalAt_iff_isConformalMap_fderiv.mp (h.wordMap_conformalAt_V w hzV)).ne_zero
  rw [hexp_eq]
  have hbdp_lo : K⁻¹ * derivSupNorm Φ V w ≤ ‖fderiv ℝ (wordMap Φ w) z‖ :=
    h.derivSupNorm_bdp_lower hK_pos hbdp w hzV
  have hbdp_hi : ‖fderiv ℝ (wordMap Φ w) z‖ ≤ derivSupNorm Φ V w := h.le_derivSupNorm w hzV
  have hlo : C⁻¹ * ‖fderiv ℝ (wordMap Φ w) z‖ ≤ diam (wordMap Φ w '' Icc a b) := by
    have h1 : C⁻¹ * ‖fderiv ℝ (wordMap Φ w) z‖ ≤ D⁻¹ * derivSupNorm Φ V w := by
      dsimp [C]; rw [mul_inv, mul_comm D⁻¹ K⁻¹, mul_assoc]
      calc K⁻¹ * (D⁻¹ * ‖fderiv ℝ (wordMap Φ w) z‖)
          ≤ 1 * (D⁻¹ * derivSupNorm Φ V w) :=
            mul_le_mul (inv_le_one_of_one_le₀ hK_ge1)
              (mul_le_mul_of_nonneg_left hbdp_hi (inv_nonneg.mpr hD_pos.le))
              (mul_nonneg (inv_nonneg.mpr hD_pos.le) (norm_nonneg _)) zero_le_one
        _ = D⁻¹ * derivSupNorm Φ V w := one_mul _
    exact h1.trans (hdiam w).1
  have hhi : diam (wordMap Φ w '' Icc a b) ≤ C * ‖fderiv ℝ (wordMap Φ w) z‖ := by
    have h1 : D * derivSupNorm Φ V w ≤ C * ‖fderiv ℝ (wordMap Φ w) z‖ := by
      dsimp [C]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by rw [← inv_mul_le_iff₀ hK_pos]; exact hbdp_lo) hD_pos.le
    exact (hdiam w).2.trans h1
  exact ⟨hlo, hhi⟩

/-- Specialized Birkhoff-sum comparability at the periodic coding sequence `periodicOneSidedSeq hw`
for any nonempty word `w : Word ι`. -/
theorem exists_diam_wordMap_Icc_periodic_birkhoffSum_bounds (h : IsConformalIFS Φ (Icc a b) V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : Word ι) (hw : 0 < w.length),
      C⁻¹ * Real.exp
          (birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
            w.length (periodicOneSidedSeq hw)) ≤
        diam (wordMap Φ w '' Icc a b) ∧
      diam (wordMap Φ w '' Icc a b) ≤
        C * Real.exp
          (birkhoffSum (oneSidedMarkovShift (FullRel ι)) (oneDimGeometricPotential h)
            w.length (periodicOneSidedSeq hw)) := by
  obtain ⟨C, hC, hbds⟩ := exists_diam_wordMap_Icc_birkhoffSum_bounds h
  exact ⟨C, hC, fun w hw ↦
    hbds w (periodicOneSidedSeq hw) (periodicOneSidedSeq_mem_oneSidedCylinder hw)⟩

end GeometricPotential

end Dynamics
