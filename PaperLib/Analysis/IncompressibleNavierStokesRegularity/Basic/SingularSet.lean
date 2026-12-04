module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Gluing

/-!
# Singular Set, 1D Parabolic Hausdorff Outer Measure, and the Clay Global Smoothness Conjecture

Canonical singular set `singularSetOn`, one-dimensional parabolic Hausdorff outer measure
`parabolicHausdorffMeasureOne` ($\mathcal{P}^1$) with basic vanishing and positivity properties,
and the open Clay Millennium `Prop` predicate `NavierStokesGlobalSmoothnessConjecture` with its
(under standard Lean axioms) conditional eliminators.

## Main declarations
* `IncompressibleNavierStokes.singularSetOn`, `IncompressibleNavierStokes.singularSetOn_def`,
  `IncompressibleNavierStokes.mem_singularSetOn_iff`,
  `IncompressibleNavierStokes.singularSetOn_mono`
* `IncompressibleNavierStokes.parabolicHausdorffMeasureOne`,
  `IncompressibleNavierStokes.parabolicHausdorffMeasureOne_empty`,
  `IncompressibleNavierStokes.parabolicHausdorffMeasureOne_mono`,
  `IncompressibleNavierStokes.parabolicHausdorffMeasureOne_singleton`,
  `IncompressibleNavierStokes.volume_eq_zero_of_parabolicHausdorffMeasureOne_eq_zero`,
  `IncompressibleNavierStokes.volume_image_snd_eq_zero_of_parabolicHausdorffMeasureOne_eq_zero`,
  `IncompressibleNavierStokes.parabolicHausdorffMeasureOne_pos_of_spatial_segment`
* `IncompressibleNavierStokes.NavierStokesGlobalSmoothnessConjecture`,
  `IncompressibleNavierStokes.navierStokesGlobalSmoothnessConjecture_def`,
  `IncompressibleNavierStokes.navierStokesGlobalSmoothnessConjecture_iff`,
  `IncompressibleNavierStokes.NavierStokesGlobalSmoothnessConjecture.exists_smooth_solution`,
  `IncompressibleNavierStokes.NavierStokesGlobalSmoothnessConjecture.exists_spatialSmoothRep`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- The singular set
$\Sigma(u; \Omega, t_1, t_2) = \{z \in \Omega \times (t_1, t_2) \mid z \text{ is not regular}\}$. -/
def singularSetOn (u : Spacetime3 → Vec3) (Ω : Set Vec3) (t₁ t₂ : ℝ) : Set Spacetime3 :=
  {z ∈ Ω ×ˢ Ioo t₁ t₂ | ¬ IsRegularPointAt u z}

/-- Defining equation for `singularSetOn`. -/
lemma singularSetOn_def (u : Spacetime3 → Vec3) (Ω : Set Vec3) (t₁ t₂ : ℝ) :
    singularSetOn u Ω t₁ t₂ = {z ∈ Ω ×ˢ Ioo t₁ t₂ | ¬ IsRegularPointAt u z} := rfl

/-- Membership characterization for `singularSetOn`. -/
@[simp, grind =] lemma mem_singularSetOn_iff {u : Spacetime3 → Vec3} {Ω : Set Vec3}
    {t₁ t₂ : ℝ} {z : Spacetime3} :
    z ∈ singularSetOn u Ω t₁ t₂ ↔ z.1 ∈ Ω ∧ t₁ < z.2 ∧ z.2 < t₂ ∧ ¬ IsRegularPointAt u z := by
  rw [singularSetOn_def]; simp [and_assoc]

/-- Domain monotonicity of the singular set `singularSetOn`. -/
theorem singularSetOn_mono {u : Spacetime3 → Vec3} {Ω₁ Ω₂ : Set Vec3} {s₁ s₂ t₁ t₂ : ℝ}
    (hΩ : Ω₁ ⊆ Ω₂) (ht₁ : t₁ ≤ s₁) (ht₂ : s₂ ≤ t₂) :
    singularSetOn u Ω₁ s₁ s₂ ⊆ singularSetOn u Ω₂ t₁ t₂ := fun _ hz ↦ by
  rw [mem_singularSetOn_iff] at hz ⊢
  exact ⟨hΩ hz.1, ht₁.trans_lt hz.2.1, hz.2.2.1.trans_le ht₂, hz.2.2.2⟩

/-- Canonical one-dimensional parabolic Hausdorff outer measure $\mathcal{P}^1$ on
$\mathbb{R}^3 \times \mathbb{R}$, constructed via Carathéodory coverings by backward parabolic
cylinders $Q(z, r)$ weighted by their parabolic radius $r$. -/
def parabolicHausdorffMeasureOne : OuterMeasure Spacetime3 :=
  ⨆ (δ : ℝ) (hδ : 0 < δ),
    OuterMeasure.ofFunction
      (fun s : Set Spacetime3 ↦
        ⨅ (z : Spacetime3) (r : ℝ) (_ : 0 < r) (_ : r < δ) (_ : s ⊆ parabolicCyl z r),
          ENNReal.ofReal r)
      (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
        let r : ℝ := min ((ε : ℝ) / 2) (δ / 2)
        have hr_pos : 0 < r := lt_min (half_pos (NNReal.coe_pos.mpr hε)) (half_pos hδ)
        have hr_lt : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
        refine (iInf_le_of_le (0 : Spacetime3) <| iInf_le_of_le r <| iInf_le_of_le hr_pos <|
          iInf_le_of_le hr_lt <| iInf_le_of_le (empty_subset _) le_rfl).trans ?_
        rw [zero_add]
        exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
          (half_le_self (NNReal.coe_nonneg ε)))).trans_eq ENNReal.ofReal_coe_nnreal) zero_le)

/-- Vanishing of $\mathcal{P}^1$ on the empty set. -/
theorem parabolicHausdorffMeasureOne_empty : parabolicHausdorffMeasureOne ∅ = 0 :=
  OuterMeasure.empty _

/-- Monotonicity of the parabolic Hausdorff outer measure $\mathcal{P}^1$. -/
theorem parabolicHausdorffMeasureOne_mono {S₁ S₂ : Set Spacetime3} (h : S₁ ⊆ S₂) :
    parabolicHausdorffMeasureOne S₁ ≤ parabolicHausdorffMeasureOne S₂ :=
  OuterMeasure.mono _ h

/-- Every singleton has one-dimensional parabolic Hausdorff outer measure zero. -/
@[simp] theorem parabolicHausdorffMeasureOne_singleton (z₀ : Spacetime3) :
    parabolicHausdorffMeasureOne {z₀} = 0 := by
  rw [parabolicHausdorffMeasureOne, OuterMeasure.iSup_apply]
  refine le_antisymm (iSup_le fun δ ↦ ?_) zero_le
  rw [OuterMeasure.iSup_apply]
  refine iSup_le fun hδ ↦ (OuterMeasure.ofFunction_le {z₀}).trans <|
    ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let r : ℝ := min ((ε : ℝ) / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos (NNReal.coe_pos.mpr hε)) (half_pos hδ)
  have hr_lt : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hsub : ({z₀} : Set Spacetime3) ⊆ parabolicCyl (z₀.1, z₀.2 + r ^ 2 / 2) r := fun w hw ↦ by
    rw [mem_singleton_iff.mp hw, mem_parabolicCyl_iff]
    exact ⟨by rw [dist_self]; exact hr_pos, by linarith [sq_pos_of_pos hr_pos],
      by linarith [sq_pos_of_pos hr_pos]⟩
  refine (iInf_le_of_le (z₀.1, z₀.2 + r ^ 2 / 2) <| iInf_le_of_le r <| iInf_le_of_le hr_pos <|
    iInf_le_of_le hr_lt <| iInf_le_of_le hsub le_rfl).trans ?_
  rw [zero_add]
  exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (half_le_self (NNReal.coe_nonneg ε))))
    |>.trans_eq ENNReal.ofReal_coe_nnreal

private lemma measure_image_le_const_mul_parabolicHausdorffMeasureOne
    {β : Type*} [MeasurableSpace β] (ν : Measure β) (f : Spacetime3 → β) (C : ℝ≥0∞)
    (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hbound : ∀ (z : Spacetime3) (r : ℝ), 0 < r → r < 1 →
      ν (f '' parabolicCyl z r) ≤ C * ENNReal.ofReal r)
    (S : Set Spacetime3) :
    ν (f '' S) ≤ C * parabolicHausdorffMeasureOne S := by
  let m₁ : Set Spacetime3 → ℝ≥0∞ := fun s ↦
    ⨅ (z : Spacetime3) (r : ℝ) (_ : 0 < r) (_ : r < (1 : ℝ)) (_ : s ⊆ parabolicCyl z r),
      ENNReal.ofReal r
  have hm₁_empty : m₁ ∅ = 0 := le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
    let r : ℝ := min ((ε : ℝ) / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos (NNReal.coe_pos.mpr hε)) (by norm_num)
    have hr_lt : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine (iInf_le_of_le (0 : Spacetime3) <| iInf_le_of_le r <| iInf_le_of_le hr_pos <|
      iInf_le_of_le hr_lt <| iInf_le_of_le (empty_subset _) le_rfl).trans ?_
    rw [zero_add]
    exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
      (half_le_self (NNReal.coe_nonneg ε)))).trans_eq ENNReal.ofReal_coe_nnreal) zero_le
  have hm_le : ∀ s : Set Spacetime3, ν (f '' s) ≤ C * m₁ s := fun s ↦ by
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCtop)]
    refine le_iInf fun z ↦ le_iInf fun r ↦ le_iInf fun hr0 ↦ le_iInf fun hr1 ↦ le_iInf fun hsub ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCtop), mul_comm]
    exact (measure_mono (image_mono hsub)).trans (hbound z r hr0 hr1)
  have h1_le : OuterMeasure.ofFunction m₁ hm₁_empty S ≤ parabolicHausdorffMeasureOne S := by
    rw [parabolicHausdorffMeasureOne, OuterMeasure.iSup_apply]
    refine le_iSup_of_le (1 : ℝ) ?_
    rw [OuterMeasure.iSup_apply]; exact le_iSup_of_le zero_lt_one le_rfl
  refine le_trans (b := C * OuterMeasure.ofFunction m₁ hm₁_empty S) ?_ (by gcongr)
  rw [OuterMeasure.ofFunction_apply, mul_comm,
    ← ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCtop)]
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCtop), mul_comm, ← ENNReal.tsum_mul_left]
  calc ν (f '' S) ≤ ν (⋃ n, f '' t n) := measure_mono (by rw [← image_iUnion]; exact image_mono ht)
    _ ≤ ∑' n, ν (f '' t n) := measure_iUnion_le _
    _ ≤ ∑' n, C * m₁ (t n) := tsum_le_tsum fun n ↦ hm_le (t n)

/-- Any set of zero one-dimensional parabolic Hausdorff outer measure has four-dimensional
space-time Lebesgue measure zero. -/
theorem volume_eq_zero_of_parabolicHausdorffMeasureOne_eq_zero {S : Set Spacetime3}
    (hS : parabolicHausdorffMeasureOne S = 0) : volume S = 0 := by
  let C : ℝ≥0∞ := volume (ball (0 : Vec3) 1)
  have hle := measure_image_le_const_mul_parabolicHausdorffMeasureOne
    (volume : Measure Spacetime3) id C (measure_ball_pos volume (0 : Vec3) zero_lt_one).ne'
    measure_ball_lt_top.ne (fun z r hr0 hr1 ↦ by
      rw [image_id, parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_prod,
        Measure.addHaar_ball volume z.1 hr0.le, finrank_euclideanSpace_fin,
        Real.volume_Ioo, sub_sub_cancel]
      have hr5 : ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le 3)]
        exact ENNReal.ofReal_le_ofReal (by
          have hr2 : r ^ 2 ≤ 1 := by nlinarith
          have hr4 : r ^ 4 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg r])
      calc ENNReal.ofReal (r ^ 3) * C * ENNReal.ofReal (r ^ 2)
          = C * (ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (r ^ 2)) := by ring
        _ ≤ C * ENNReal.ofReal r := by gcongr) S
  rw [image_id, hS, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- Any set of zero one-dimensional parabolic Hausdorff outer measure projects to a set of
one-dimensional temporal Lebesgue measure zero. -/
theorem volume_image_snd_eq_zero_of_parabolicHausdorffMeasureOne_eq_zero {S : Set Spacetime3}
    (hS : parabolicHausdorffMeasureOne S = 0) : volume (Prod.snd '' S) = 0 := by
  have hle := measure_image_le_const_mul_parabolicHausdorffMeasureOne
    (volume : Measure ℝ) Prod.snd 1 one_ne_zero ENNReal.one_ne_top (fun z r hr0 hr1 ↦ by
      rw [one_mul]
      refine (measure_mono (show Prod.snd '' parabolicCyl z r ⊆ Ioo (z.2 - r ^ 2) z.2 by
        rintro _ ⟨w, hw, rfl⟩; exact (mem_parabolicCyl_iff.mp hw).2)).trans ?_
      rw [Real.volume_Ioo, sub_sub_cancel]; exact ENNReal.ofReal_le_ofReal (by nlinarith)) S
  rw [hS, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- Every non-degenerate spatial line segment at fixed time has strictly positive one-dimensional
parabolic Hausdorff outer measure. -/
theorem parabolicHausdorffMeasureOne_pos_of_spatial_segment {x₀ : Vec3} {t₀ a b : ℝ}
    (hab : a < b) (i : Fin 3) :
    0 < parabolicHausdorffMeasureOne ((fun s : ℝ ↦ (x₀ + single i s, t₀)) '' Icc a b) := by
  let f : Spacetime3 → ℝ := fun z ↦ z.1 i - x₀ i
  have hle := measure_image_le_const_mul_parabolicHausdorffMeasureOne
    (volume : Measure ℝ) f 2 (by norm_num) (by norm_num) (fun z r _ _ ↦ by
      have hsub : f '' parabolicCyl z r ⊆ ball (z.1 i - x₀ i) r := by
        rintro _ ⟨w, hw, rfl⟩
        rw [mem_ball, Real.dist_eq, show f w - (z.1 i - x₀ i) = w.1 i - z.1 i by dsimp [f]; ring]
        have hcoord : |w.1 i - z.1 i| ≤ ‖w.1 - z.1‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w.1 - z.1) i
        exact hcoord.trans_lt (dist_eq_norm w.1 z.1 ▸ (mem_parabolicCyl_iff.mp hw).1)
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_ball, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])
    ((fun s : ℝ ↦ (x₀ + single i s, t₀)) '' Icc a b)
  have himg : f '' ((fun s : ℝ ↦ (x₀ + single i s, t₀)) '' Icc a b) = Icc a b := by
    ext y; simp only [mem_image, f]
    exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; simpa using hs,
      fun hy ↦ ⟨(x₀ + single i y, t₀), ⟨y, hy, rfl⟩, by simp⟩⟩
  rw [himg, Real.volume_Icc] at hle
  by_contra h0
  rw [le_antisymm (not_lt.mp h0) zero_le, mul_zero] at hle
  exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))

/-- **Open Clay Millennium Prize Problem (3D Navier–Stokes Global Existence and Smoothness).**
Every smooth, compactly supported, divergence-free initial velocity
$u_0 \in C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$ admits, on every finite time horizon $T > 0$, a
Leray–Hopf weak solution $u$ on $\mathbb{R}^3 \times (0, T)$ that is jointly space-time smooth on
$\mathbb{R}^3 \times (0, T]$. Formulated strictly as a (under standard Lean axioms) `Prop` predicate
(open conjecture,
never a `megatheorem`). -/
def NavierStokesGlobalSmoothnessConjecture : Prop :=
  ∀ (u₀ : Vec3 → Vec3), ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ →
    IsDistributionalDivFreeOn univ u₀ → ∀ (T : ℝ), 0 < T →
      ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u ∧ IsSmoothOnSlab u T

/-- Defining equation for `NavierStokesGlobalSmoothnessConjecture`. -/
lemma navierStokesGlobalSmoothnessConjecture_def :
    NavierStokesGlobalSmoothnessConjecture =
      (∀ (u₀ : Vec3 → Vec3), ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ →
        IsDistributionalDivFreeOn univ u₀ → ∀ (T : ℝ), 0 < T →
          ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u ∧ IsSmoothOnSlab u T) := rfl

/-- Equivalence characterization for `NavierStokesGlobalSmoothnessConjecture`. -/
@[simp, grind =] lemma navierStokesGlobalSmoothnessConjecture_iff :
    NavierStokesGlobalSmoothnessConjecture ↔
      ∀ (u₀ : Vec3 → Vec3), ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ →
        IsDistributionalDivFreeOn univ u₀ → ∀ (T : ℝ), 0 < T →
          ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u ∧ IsSmoothOnSlab u T := Iff.rfl

/-- Conditional extraction of a jointly smooth Leray–Hopf weak solution from
`NavierStokesGlobalSmoothnessConjecture`. -/
theorem NavierStokesGlobalSmoothnessConjecture.exists_smooth_solution
    (h : NavierStokesGlobalSmoothnessConjecture) {u₀ : Vec3 → Vec3}
    (hu₀_cd : ContDiff ℝ ∞ u₀) (hu₀_cs : HasCompactSupport u₀)
    (hu₀_div : IsDistributionalDivFreeOn univ u₀) {T : ℝ} (hT : 0 < T) :
    ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u ∧ IsSmoothOnSlab u T :=
  (navierStokesGlobalSmoothnessConjecture_iff.mp h) u₀ hu₀_cd hu₀_cs hu₀_div T hT

/-- Conditional extraction of a Leray–Hopf weak solution with a global spatial-$C^\infty$ slab
representative from `NavierStokesGlobalSmoothnessConjecture`. -/
theorem NavierStokesGlobalSmoothnessConjecture.exists_spatialSmoothRep
    (h : NavierStokesGlobalSmoothnessConjecture) {u₀ : Vec3 → Vec3}
    (hu₀_cd : ContDiff ℝ ∞ u₀) (hu₀_cs : HasCompactSupport u₀)
    (hu₀_div : IsDistributionalDivFreeOn univ u₀) {T : ℝ} (hT : 0 < T) :
    ∃ u : Spacetime3 → Vec3, IsLerayHopfWeakSolution T u₀ u ∧ HasSpatialSmoothRepOnSlab u T :=
  let ⟨u, hu_lh, hu_sm⟩ := h.exists_smooth_solution hu₀_cd hu₀_cs hu₀_div hT
  ⟨u, hu_lh, hu_sm.hasSpatialSmoothRepOnSlab⟩

end IncompressibleNavierStokes

end
