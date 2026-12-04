module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.VerticalFlowAverages
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Ergodicity of the Vertical Flow for Geodesically Recurrent Translation Surfaces

Pure-proof under standard Lean axioms of the first half of Masur's criterion: if a translation
structure `α₁` on a compact
connected translation surface `(S₀, p₀, κ)` is forward Teichmüller-geodesically recurrent to a
continuous family `β` at a parameter `t₀` (`Dynamics.IsGeodesicRecurrentTo α₁ β t₀`), then its
normalized flat area measure `Dynamics.normAreaMeasure α₁` is ergodic for the vertical flow
`Dynamics.verticalFlowTotal α₁`.

1. **Flat-chart slicing and oscillation contradiction**
   (`Dynamics.false_of_disjoint_verticalAvg_concentration`): any two locally vertical-flow-invariant
   probability measures whose pushforwards along a recurrence subsequence share a regular limit
   support point cannot separate vertical averages of bounded continuous observables.
2. **Ergodicity of normalized flat area** (`Dynamics.ergodic_normAreaMeasure_verticalFlowTotal`).
-/

@[expose] public section

noncomputable section

open scoped Manifold Topology ENNReal
open Filter MeasureTheory Topology

namespace Dynamics

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### 2. Flat-chart vertical slicing and horizontal contraction -/

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Measurability of a half-open vertical slice inside a flat chart covering `closedBall 0 r`. -/
private lemma measurableSet_flatChart_slice [MeasurableSpace S₀] [BorelSpace S₀]
    {Φ : OpenPartialHomeomorph S₀ ℂ} {r y₁ y₂ : ℝ}
    (htgt : Metric.closedBall (0 : ℂ) r ⊆ Φ.target)
    (hy₁ : -(r / 4) ≤ y₁) (hy₂ : y₂ ≤ r / 4) :
    MeasurableSet (Φ.symm '' {z : ℂ | |z.re| < r / 4 ∧ y₁ ≤ z.im ∧ z.im < y₂}) := by
  let a : ℝ := r / 4
  have ha_def : a = r / 4 := rfl
  let R : Set ℂ := {z : ℂ | |z.re| < a ∧ y₁ ≤ z.im ∧ z.im < y₂}
  have hR_tgt : R ⊆ Φ.target := fun z hz ↦ htgt (by
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha_pos : 0 < a := (abs_nonneg _).trans_lt hz.1
    have habs_im : |z.im| ≤ a := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ a + a := add_le_add hz.1.le habs_im
      _ ≤ r := by linarith)
  have himg : Φ.symm '' R = Φ.source ∩ Φ ⁻¹' R := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Φ.map_target (hR_tgt hz), by rw [Set.mem_preimage, Φ.right_inv (hR_tgt hz)]; exact hz⟩
    · rintro ⟨hx, hΦx⟩
      exact ⟨Φ x, hΦx, Φ.left_inv hx⟩
  have hopen1 : IsOpen {z : ℂ | |z.re| < a ∧ z.im < y₂} :=
    ((continuous_abs.comp Complex.continuous_re).isOpen_preimage _ isOpen_Iio).inter
      (Complex.continuous_im.isOpen_preimage _ isOpen_Iio)
  have hopen2 : IsOpen {z : ℂ | z.im < y₁} :=
    Complex.continuous_im.isOpen_preimage _ isOpen_Iio
  have heq : Φ.source ∩ Φ ⁻¹' R =
      (Φ.source ∩ Φ ⁻¹' {z : ℂ | |z.re| < a ∧ z.im < y₂}) \
      (Φ.source ∩ Φ ⁻¹' {z : ℂ | z.im < y₁}) := by
    ext x; simp only [R, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff,
      not_and, not_lt]
    constructor
    · rintro ⟨hx, hre, hlo, hhi⟩; exact ⟨⟨hx, hre, hhi⟩, fun _ ↦ hlo⟩
    · rintro ⟨⟨hx, hre, hhi⟩, hnot⟩; exact ⟨hx, hre, hnot hx, hhi⟩
  rw [himg, heq]
  exact (Φ.continuousOn.isOpen_inter_preimage Φ.open_source hopen1).measurableSet.diff
    (Φ.continuousOn.isOpen_inter_preimage Φ.open_source hopen2).measurableSet

/-- Partitioning a flat rectangle `Q₀` into `K` equal vertical translates `verticalFlow α (j * h)`
of its bottom slice `Q_slice` gives `(K : ℝ≥0∞) * σ Q_slice = σ Q₀` for any locally vertical-flow-
invariant measure `σ`. -/
private lemma kSlice_measure_eq [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {Φ : OpenPartialHomeomorph S₀ ℂ}
    (hreg : Φ.source ⊆ (Set.range p₀)ᶜ) {r : ℝ} (hr : 0 < r)
    (htgt : Metric.closedBall (0 : ℂ) r ⊆ Φ.target)
    (hcd_to : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ Φ.source)
    (hcd_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm Φ.target)
    (hderiv : ∀ y ∈ Φ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y v = α.complexCovector y v)
    {K : ℕ} (hK : 1 ≤ K) {σ : Measure S₀} (hσ : IsLocalVerticalFlowInvariant α σ) :
    let a : ℝ := r / 4
    let Q₀ : Set S₀ := Φ.symm '' {z : ℂ | |z.re| < a ∧ -a ≤ z.im ∧ z.im < a}
    let Q_slice : Set S₀ :=
      Φ.symm '' {z : ℂ | |z.re| < a ∧ -a ≤ z.im ∧ z.im < -a + (2 * a) / (K : ℝ)}
    (K : ℝ≥0∞) * σ Q_slice = σ Q₀ := by
  intro a Q₀ Q_slice
  have ha_def : a = r / 4 := rfl
  have ha : 0 < a := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let h : ℝ := (2 * a) / (K : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hK_pos
  have hh_le : h ≤ 2 * a := div_le_self (by linarith) h1K
  have hR_sub : ∀ {y₁ y₂ : ℝ}, -a ≤ y₁ → y₂ ≤ a →
      {z : ℂ | |z.re| < a ∧ y₁ ≤ z.im ∧ z.im < y₂} ⊆ Metric.closedBall (0 : ℂ) r := by
    intro y₁ y₂ hy₁ hy₂ z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have habs_im : |z.im| ≤ a := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ a + a := add_le_add hz.1.le habs_im
      _ ≤ r := by linarith
  have hQ_slice_meas : MeasurableSet Q_slice :=
    measurableSet_flatChart_slice htgt le_rfl (by linarith)
  let S : Fin K → Set S₀ := fun j ↦ verticalFlow α ((j : ℝ) * h) '' Q_slice
  have hj_bound : ∀ j : Fin K, (j : ℝ) * h + h ≤ 2 * a := fun j ↦ by
    have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt
    have hmul : ((j : ℝ) + 1) * h ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_right hj1 hh_pos.le
    have hKh : (K : ℝ) * h = 2 * a := mul_div_cancel₀ (2 * a) hK_pos.ne'
    linarith
  have hS_desc : ∀ j : Fin K,
      (∀ x ∈ Q_slice, ((j : ℝ) * h, x) ∈ verticalFlowDomain α ∧
        verticalFlow α ((j : ℝ) * h) x = Φ.symm (Φ x + (((j : ℝ) * h : ℝ) : ℂ) * Complex.I)) := by
    intro j x hx
    rcases hx with ⟨z, hz, rfl⟩
    have hz_tgt : z ∈ Φ.target := htgt (hR_sub le_rfl (by linarith) hz)
    have hx_src : Φ.symm z ∈ Φ.source := Φ.map_target hz_tgt
    have hΦx : Φ (Φ.symm z) = z := Φ.right_inv hz_tgt
    have hj_nn : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
    have hseg : ∀ u ∈ Set.Ioo (-a) ((j : ℝ) * h + a),
        Φ (Φ.symm z) + (u : ℂ) * Complex.I ∈ Φ.target := by
      intro u hu
      refine htgt ?_
      rw [hΦx, Metric.mem_closedBall, dist_zero_right]
      have hre : (z + (u : ℂ) * Complex.I).re = z.re := by simp
      have him : (z + (u : ℂ) * Complex.I).im = z.im + u := by simp
      have habs_im : |z.im + u| ≤ 2 * a := abs_le.mpr ⟨by linarith [hz.2.1, hu.1],
        by linarith [hz.2.2, hu.2, hj_bound j]⟩
      calc ‖z + (u : ℂ) * Complex.I‖
          ≤ |(z + (u : ℂ) * Complex.I).re| + |(z + (u : ℂ) * Complex.I).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ a + 2 * a := by rw [hre, him]; exact add_le_add hz.1.le habs_im
        _ ≤ r := by linarith
    exact verticalFlow_in_flatChart α Φ hreg hcd_to hcd_inv hderiv hx_src
      ⟨by linarith, by linarith⟩ hseg ((j : ℝ) * h) ⟨by linarith, by linarith⟩
  have hS_eq_rect : ∀ j : Fin K, S j = Φ.symm ''
      {z : ℂ | |z.re| < a ∧ -a + (j : ℝ) * h ≤ z.im ∧ z.im < -a + ((j : ℝ) + 1) * h} := by
    intro j
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [(hS_desc j x hx).2]
      rcases hx with ⟨z, hz, rfl⟩
      have hz_tgt : z ∈ Φ.target := htgt (hR_sub le_rfl (by linarith) hz)
      refine ⟨z + (((j : ℝ) * h : ℝ) : ℂ) * Complex.I, ?_, by rw [Φ.right_inv hz_tgt]⟩
      refine ⟨by simpa using hz.1, ?_, ?_⟩
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        linarith [hz.2.1]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        linarith [hz.2.2]
    · rintro ⟨w, hw, rfl⟩
      let z : ℂ := w - (((j : ℝ) * h : ℝ) : ℂ) * Complex.I
      have hz_mem : z ∈ {z : ℂ | |z.re| < a ∧ -a ≤ z.im ∧ z.im < -a + h} := by
        refine ⟨by simpa [z] using hw.1, ?_, ?_⟩
        · simp only [z, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
            Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
          linarith [hw.2.1]
        · simp only [z, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
            Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
          linarith [hw.2.2]
      have hz_tgt : z ∈ Φ.target := htgt (hR_sub le_rfl (by linarith) hz_mem)
      refine ⟨Φ.symm z, ⟨z, hz_mem, rfl⟩, ?_⟩
      rw [(hS_desc j (Φ.symm z) ⟨z, hz_mem, rfl⟩).2, Φ.right_inv hz_tgt]
      simp [z]
  have hS_meas : ∀ j : Fin K, MeasurableSet (S j) := fun j ↦
    measurableSet_image_verticalFlow α ((j : ℝ) * h) hQ_slice_meas
      (fun x hx ↦ (hS_desc j x hx).1)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro j₁ j₂ hne
    change Disjoint (S j₁) (S j₂)
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [hS_eq_rect j₁] at hy₁
    rw [hS_eq_rect j₂] at hy₂
    rcases hy₁ with ⟨z₁, hz₁, rfl⟩
    rcases hy₂ with ⟨z₂, hz₂, hzeq⟩
    have hz₁_tgt : z₁ ∈ Φ.target :=
      htgt (hR_sub (by nlinarith [Nat.cast_nonneg (α := ℝ) j₁]) (by linarith [hj_bound j₁]) hz₁)
    have hz₂_tgt : z₂ ∈ Φ.target :=
      htgt (hR_sub (by nlinarith [Nat.cast_nonneg (α := ℝ) j₂]) (by linarith [hj_bound j₂]) hz₂)
    have hz_eq : z₁ = z₂ := by
      have := congrArg Φ hzeq
      rw [Φ.right_inv hz₁_tgt, Φ.right_inv hz₂_tgt] at this
      exact this.symm
    subst hz_eq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hz₁.2.2, hz₂.2.1]
    · have hle : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hz₂.2.2, hz₁.2.1]
  have hS_union : (⋃ j : Fin K, S j) = Q₀ := by
    ext y; simp only [Set.mem_iUnion, hS_eq_rect]; constructor
    · rintro ⟨j, z, hz, rfl⟩
      exact ⟨z, ⟨hz.1, by nlinarith [Nat.cast_nonneg (α := ℝ) j, hz.2.1],
        by linarith [hz.2.2, hj_bound j]⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      let q : ℝ := (z.im + a) / h
      have hq_nn : 0 ≤ q := div_nonneg (by linarith [hz.2.1]) hh_pos.le
      have hq_lt : q < (K : ℝ) := by
        rw [div_lt_iff₀ hh_pos]
        have hKh : (K : ℝ) * h = 2 * a := mul_div_cancel₀ (2 * a) hK_pos.ne'
        linarith [hz.2.2]
      let n : ℕ := Nat.floor q
      have hn_lt : n < K := by
        have h1 : (n : ℝ) < (K : ℝ) := (Nat.floor_le hq_nn).trans_lt hq_lt
        exact_mod_cast h1
      have hqh : q * h = z.im + a := div_mul_cancel₀ _ hh_pos.ne'
      refine ⟨⟨n, hn_lt⟩, z, ⟨hz.1, ?_, ?_⟩, rfl⟩
      · have h1 : (n : ℝ) * h ≤ q * h := mul_le_mul_of_nonneg_right (Nat.floor_le hq_nn) hh_pos.le
        linarith
      · have h1 : q * h < ((n : ℝ) + 1) * h :=
          mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) hh_pos
        linarith
  have hS_inv : ∀ j : Fin K, σ (S j) = σ Q_slice := fun j ↦
    hσ ((j : ℝ) * h) hQ_slice_meas (fun x hx ↦ (hS_desc j x hx).1)
  calc (K : ℝ≥0∞) * σ Q_slice
      = ∑ _j : Fin K, σ Q_slice := by simp
    _ = ∑ j : Fin K, σ (S j) := Finset.sum_congr rfl fun j _ ↦ (hS_inv j).symm
    _ = σ (⋃ j : Fin K, S j) := by rw [measure_iUnion hS_disj hS_meas, tsum_fintype]
    _ = σ Q₀ := by rw [hS_union]

/-- Horizontal `C^1` segment length bound in a flat chart `Φ` of `α₂`, pulled back to `α₁` via
`f` and `sl2Geodesic t`. -/
private lemma horizontal_segment_osc_bound
    {α₁ α_def α₂ : TranslationStructure S₀ p₀ κ} {t : ℝ}
    (hdef : α₁.IsLinearlyDeformedBy (sl2Geodesic t).1 α_def)
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α_def.realCovector x v)
    {Φ : OpenPartialHomeomorph S₀ ℂ} {r : ℝ} (hr : 0 < r)
    (htgt : Metric.closedBall (0 : ℂ) r ⊆ Φ.target)
    (hcd_to : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ Φ.source)
    (hcd_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm Φ.target)
    (hderiv : ∀ y ∈ Φ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y v = α₂.complexCovector y v)
    {g : S₀ → ℝ} {ε δ_osc : ℝ}
    (hosc : ∀ (γ : ℝ → S₀), ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ →
      ∀ {a b : ℝ}, a ≤ b →
      (∫ u in a..b,
        ‖α₁.complexCovector (γ u) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ u)‖) < δ_osc →
      |g (γ b) - g (γ a)| < ε / 4)
    {x₁_re x₂_re y₀ : ℝ} (hx₁ : |x₁_re| < r / 4) (hx₂ : |x₂_re| < r / 4) (hy₀ : |y₀| ≤ r / 2)
    (hexp : Real.exp (-t) * (r / 2) < δ_osc) :
    |g (f.symm (Φ.symm ((x₂_re : ℂ) + (y₀ : ℂ) * Complex.I))) -
      g (f.symm (Φ.symm ((x₁_re : ℂ) + (y₀ : ℂ) * Complex.I)))| < ε / 4 := by
  let η : ℝ → ℝ := fun θ ↦ (Real.sin (Real.pi * θ - Real.pi / 2) + 1) / 2
  let w : ℝ → ℂ := fun θ ↦ (((1 - η θ) * x₁_re + η θ * x₂_re : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  let γ : ℝ → S₀ := fun θ ↦ f.symm (Φ.symm (w θ))
  have hη_mem : ∀ θ : ℝ, η θ ∈ Set.Icc (0 : ℝ) 1 := fun θ ↦ by
    have h1 := Real.neg_one_le_sin (Real.pi * θ - Real.pi / 2)
    have h2 := Real.sin_le_one (Real.pi * θ - Real.pi / 2)
    constructor <;> dsimp only [η] <;> linarith
  have hw_ball : ∀ θ : ℝ, w θ ∈ Metric.ball (0 : ℂ) r := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hre : (w θ).re = (1 - η θ) * x₁_re + η θ * x₂_re := by simp [w]
    have him : (w θ).im = y₀ := by simp [w]
    have hη0 := (hη_mem θ).1
    have hη1 := (hη_mem θ).2
    have habs_re : |(1 - η θ) * x₁_re + η θ * x₂_re| < r / 4 := by
      have h1 : |(1 - η θ) * x₁_re + η θ * x₂_re| ≤ (1 - η θ) * |x₁_re| + η θ * |x₂_re| := by
        calc |(1 - η θ) * x₁_re + η θ * x₂_re|
            ≤ |(1 - η θ) * x₁_re| + |η θ * x₂_re| := abs_add_le _ _
          _ = (1 - η θ) * |x₁_re| + η θ * |x₂_re| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hη0]
      have hlt : (1 - η θ) * |x₁_re| + η θ * |x₂_re| < r / 4 := by
        by_cases h0 : η θ = 0
        · rw [h0]; linarith
        · have hη_pos : 0 < η θ := lt_of_le_of_ne hη0 (Ne.symm h0)
          nlinarith
      exact h1.trans_lt hlt
    calc ‖w θ‖ ≤ |(w θ).re| + |(w θ).im| := Complex.norm_le_abs_re_add_abs_im (w θ)
      _ < r / 4 + r / 2 := by rw [hre, him]; linarith
      _ < r := by linarith
  have hw_tgt : ∀ θ : ℝ, w θ ∈ Φ.target := fun θ ↦
    htgt (Metric.ball_subset_closedBall (hw_ball θ))
  have hη_deriv : ∀ θ : ℝ,
      HasDerivAt η (Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2)) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.pi * u - Real.pi / 2) Real.pi θ := by
      simpa using ((hasDerivAt_id θ).const_mul Real.pi).sub_const (Real.pi / 2)
    have h3 := (h1.sin.add_const 1).div_const 2
    convert h3 using 1; ring
  have hw_deriv : ∀ θ : ℝ, HasDerivAt w
      (((Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2) * (x₂_re - x₁_re) : ℝ) : ℂ)) θ := by
    intro θ
    have hre : HasDerivAt (fun u : ℝ ↦ (1 - η u) * x₁_re + η u * x₂_re)
        (Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2) * (x₂_re - x₁_re)) θ := by
      have heq : (fun u : ℝ ↦ (1 - η u) * x₁_re + η u * x₂_re) =
          fun u ↦ x₁_re + η u * (x₂_re - x₁_re) := by ext u; ring
      rw [heq]
      exact ((hη_deriv θ).mul_const (x₂_re - x₁_re)).const_add x₁_re
    exact hre.ofReal_comp.add_const ((y₀ : ℂ) * Complex.I)
  have hη_cd : ContDiff ℝ 1 η :=
    (((Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
      contDiff_const).div_const 2).of_le le_top
  have hw_cd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 w := by
    have h1 : ContDiff ℝ 1 (fun u : ℝ ↦ (1 - η u) * x₁_re + η u * x₂_re) :=
      ((contDiff_const.sub hη_cd).mul contDiff_const).add (hη_cd.mul contDiff_const)
    exact (((Complex.ofRealCLM.contDiff.of_le le_top).comp h1).add contDiff_const).contMDiff
  have hγ_cd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := by
    have hΦw : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun θ ↦ Φ.symm (w θ)) := fun θ ↦
      (hcd_inv.contMDiffAt (Φ.open_target.mem_nhds (hw_tgt θ))).comp θ (hw_cd θ)
    exact f.symm.contMDiff.comp hΦw
  have hcov_rel : ∀ (y : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      (α_def.complexCovector y v).re = Real.exp t * (α₁.complexCovector y v).re ∧
      (α_def.complexCovector y v).im = Real.exp (-t) * (α₁.complexCovector y v).im := fun y v ↦ by
    have h0 := congrFun (hdef y v) 0
    have h1 := congrFun (hdef y v) 1
    simp only [TranslationStructure.realCovector_zero, TranslationStructure.realCovector_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, sl2Geodesic_apply, Fin.isValue, true_and,
      zero_ne_one, one_ne_zero, false_and, ↓reduceIte, zero_mul, add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  have hnorm_vel : ∀ θ : ℝ,
      ‖α₁.complexCovector (γ θ) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ θ)‖ =
        Real.exp (-t) * |Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2)| * |x₂_re - x₁_re| := by
    intro θ
    let v := TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ θ
    have hα_def_eq : α_def.complexCovector (γ θ) v =
        (((Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2) * (x₂_re - x₁_re) : ℝ) : ℂ)) := by
      have hf_eq : α_def.complexCovector (γ θ) v =
          α₂.complexCovector (f (γ θ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ θ) v) := by
        have h0 := congrFun (hfω (γ θ) v) 0
        have h1 := congrFun (hfω (γ θ) v) 1
        simp only [TranslationStructure.realCovector_zero,
          TranslationStructure.realCovector_one] at h0 h1
        exact Complex.ext h0.symm h1.symm
      rw [hf_eq]
      have hsrc : f (γ θ) ∈ Φ.source := by
        simp only [γ, f.apply_symm_apply]
        exact Φ.map_target (hw_tgt θ)
      rw [← hderiv (f (γ θ)) hsrc]
      have hcomp_eq : Φ ∘ f ∘ γ = w := by
        ext u
        simp only [Function.comp_apply, γ, f.apply_symm_apply, Φ.right_inv (hw_tgt u)]
      have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (f (γ θ)) :=
        (hcd_to.contMDiffAt (Φ.open_source.mem_nhds hsrc)).mdifferentiableAt one_ne_zero
      have hf_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ θ) :=
        (f.contMDiff (γ θ)).mdifferentiableAt one_ne_zero
      have hγ_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ θ :=
        (hγ_cd θ).mdifferentiableAt one_ne_zero
      have hfγ_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (f ∘ γ) θ := hf_md.comp θ hγ_md
      have hch1 := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) θ hΦ_md hfγ_md
      have hch2 := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) θ hf_md hγ_md
      have hcomp_deriv :
          mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (Φ ∘ f ∘ γ) θ =
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (f (γ θ))).comp
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ θ)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ θ)) := by
        rw [hch1, hch2]; rfl
      have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (f (γ θ))) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ θ)) v) =
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) w θ) (1 : TangentSpace 𝓘(ℝ) θ) := by
        have h1' := congrArg
          (fun L : TangentSpace 𝓘(ℝ) θ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (Φ (f (γ θ))) ↦
            L (1 : TangentSpace 𝓘(ℝ) θ)) hcomp_deriv
        simp only [ContinuousLinearMap.comp_apply] at h1'
        have hv : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ θ) (1 : TangentSpace 𝓘(ℝ) θ) = v :=
          TauCeti.Manifold.curveVelocity_apply.symm
        rw [hv] at h1'
        exact h1'.symm.trans (congrArg (fun F : ℝ → ℂ ↦
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) F θ) (1 : TangentSpace 𝓘(ℝ) θ)) hcomp_eq)
      have hmf_w : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) w θ) (1 : TangentSpace 𝓘(ℝ) θ) =
          (((Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2) * (x₂_re - x₁_re) : ℝ) : ℂ)) := by
        rw [mfderiv_eq_fderiv]
        change (fderiv ℝ w θ) 1 = _
        rw [fderiv_apply_one_eq_deriv, (hw_deriv θ).deriv]
      exact h1.trans hmf_w
    have hre1 : (α₁.complexCovector (γ θ) v).re =
        Real.exp (-t) * (Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2) * (x₂_re - x₁_re)) := by
      have hrel := (hcov_rel (γ θ) v).1
      rw [hα_def_eq, Complex.ofReal_re] at hrel
      calc (α₁.complexCovector (γ θ) v).re
          = Real.exp (-t) * (Real.exp t * (α₁.complexCovector (γ θ) v).re) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-t) *
              (Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2) * (x₂_re - x₁_re)) := by
            rw [← hrel]
    have him1 : (α₁.complexCovector (γ θ) v).im = 0 := by
      have hrel := (hcov_rel (γ θ) v).2
      rw [hα_def_eq, Complex.ofReal_im] at hrel
      exact mul_left_cancel₀ (Real.exp_pos (-t)).ne' (hrel.symm.trans (mul_zero _).symm)
    have hval1 : α₁.complexCovector (γ θ) v =
        (((Real.exp (-t) * (Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2) *
          (x₂_re - x₁_re)) : ℝ) : ℂ)) :=
      Complex.ext (by rw [hre1, Complex.ofReal_re]) (by rw [him1, Complex.ofReal_im])
    rw [hval1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos (-t)), mul_assoc]
  have hlen : (∫ θ in (0 : ℝ)..1,
      ‖α₁.complexCovector (γ θ) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ θ)‖) < δ_osc := by
    simp_rw [hnorm_vel]
    have hcongr : Set.EqOn
        (fun θ : ℝ ↦ Real.exp (-t) * |Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2)| *
          |x₂_re - x₁_re|)
        (fun θ : ℝ ↦ (Real.exp (-t) * |x₂_re - x₁_re|) *
          (Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2)))
        (Set.uIcc 0 1) := by
      intro θ hθ
      rw [Set.uIcc_of_le zero_le_one] at hθ
      have hcos : 0 ≤ Real.cos (Real.pi * θ - Real.pi / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hθ.1],
          by nlinarith [Real.pi_pos, hθ.2]⟩
      have hnn : 0 ≤ Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2) :=
        mul_nonneg (by linarith [Real.pi_pos]) hcos
      dsimp only
      rw [abs_of_nonneg hnn]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hη_int : (∫ θ in (0 : ℝ)..1, Real.pi / 2 * Real.cos (Real.pi * θ - Real.pi / 2)) =
        η 1 - η 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hη_deriv θ) ?_
      exact (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable 0 1
    have hη1 : η 1 = 1 := by
      simp only [η, mul_one]
      have : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]; norm_num
    have hη0 : η 0 = 0 := by
      simp only [η, mul_zero, zero_sub, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    rw [hη_int, hη1, hη0, sub_zero, mul_one]
    have hxdiff : |x₂_re - x₁_re| < r / 2 := by
      calc |x₂_re - x₁_re| ≤ |x₂_re| + |x₁_re| := abs_sub _ _
        _ < r / 4 + r / 4 := add_lt_add hx₂ hx₁
        _ = r / 2 := by ring
    exact (mul_lt_mul_of_pos_left hxdiff (Real.exp_pos (-t))).trans hexp
  have hη1 : η 1 = 1 := by
    simp only [η, mul_one]
    have : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]; norm_num
  have hη0 : η 0 = 0 := by
    simp only [η, mul_zero, zero_sub, Real.sin_neg, Real.sin_pi_div_two]; norm_num
  have hγ1 : γ 1 = f.symm (Φ.symm ((x₂_re : ℂ) + (y₀ : ℂ) * Complex.I)) := by
    simp [γ, w, hη1]
  have hγ0 : γ 0 = f.symm (Φ.symm ((x₁_re : ℂ) + (y₀ : ℂ) * Complex.I)) := by
    simp [γ, w, hη0]
  rw [← hγ1, ← hγ0]
  exact hosc γ hγ_cd zero_le_one hlen

/-- Horizontal contraction bound inside a thin flat-chart slice under geodesic recurrence:
if two trajectories in `verticalGoodSet α₁` land in the same `K`-slice of a flat chart `Φ` of
`α₂` (after geodesic deformation by `t` and marked diffeomorphism `f`), then their vertical
averages over `L = (r / 8) * exp t` differ by less than `ε`. -/
private lemma verticalAvg_close_in_flatChart_slice [MeasurableSpace S₀] [BorelSpace S₀]
    {α₁ α_def α₂ : TranslationStructure S₀ p₀ κ} {t : ℝ}
    (hdef : α₁.IsLinearlyDeformedBy (sl2Geodesic t).1 α_def)
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfp : ∀ i : Fin m, f (p₀ i) = p₀ i)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α_def.realCovector x v)
    {Φ : OpenPartialHomeomorph S₀ ℂ}
    (hreg : Φ.source ⊆ (Set.range p₀)ᶜ) {r : ℝ} (hr : 0 < r)
    (htgt : Metric.closedBall (0 : ℂ) r ⊆ Φ.target)
    (hcd_to : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ Φ.source)
    (hcd_inv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm Φ.target)
    (hderiv : ∀ y ∈ Φ.source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y v = α₂.complexCovector y v)
    {K : ℕ} (hK : 1 ≤ K) {g : S₀ → ℝ} (hg : Continuous g) {M ε δ_osc : ℝ}
    (hM : ∀ x, |g x| ≤ M) (hε : 0 < ε)
    (hosc : ∀ (γ : ℝ → S₀), ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ →
      ∀ {a b : ℝ}, a ≤ b →
      (∫ u in a..b,
        ‖α₁.complexCovector (γ u) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ u)‖) < δ_osc →
      |g (γ b) - g (γ a)| < ε / 4)
    (hKM : (8 / (K : ℝ)) * M < ε / 2)
    (hexp : Real.exp (-t) * (r / 2) < δ_osc)
    {x₁ x₂ : S₀} (hx₁_good : x₁ ∈ verticalGoodSet α₁) (hx₂_good : x₂ ∈ verticalGoodSet α₁)
    (hx₁_slice : f x₁ ∈ Φ.symm ''
      {z : ℂ | |z.re| < r / 4 ∧ -(r / 4) ≤ z.im ∧ z.im < -(r / 4) + (2 * (r / 4)) / (K : ℝ)})
    (hx₂_slice : f x₂ ∈ Φ.symm ''
      {z : ℂ | |z.re| < r / 4 ∧ -(r / 4) ≤ z.im ∧ z.im < -(r / 4) + (2 * (r / 4)) / (K : ℝ)}) :
    |verticalAvg α₁ ((r / 8) * Real.exp t) g x₁ -
      verticalAvg α₁ ((r / 8) * Real.exp t) g x₂| < ε := by
  let a : ℝ := r / 4
  have ha_def : a = r / 4 := rfl
  let L : ℝ := (r / 8) * Real.exp t
  have ha : 0 < a := by positivity
  have hL : 0 < L := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  rcases hx₁_slice with ⟨z₁, hz₁, hfx₁⟩
  rcases hx₂_slice with ⟨z₂, hz₂, hfx₂⟩
  have hball_of : ∀ {z : ℂ}, |z.re| < a → |z.im| ≤ 2 * a → z ∈ Φ.target := fun {z} hre him ↦
    htgt (by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ a + 2 * a := add_le_add hre.le him
        _ ≤ r := by linarith)
  have hz₁_im_le : z₁.im < a := by
    have : (2 * a) / (K : ℝ) ≤ 2 * a := div_le_self (by linarith) h1K
    linarith [hz₁.2.2]
  have hz₂_im_le : z₂.im < a := by
    have : (2 * a) / (K : ℝ) ≤ 2 * a := div_le_self (by linarith) h1K
    linarith [hz₂.2.2]
  have hz₁_tgt : z₁ ∈ Φ.target :=
    hball_of hz₁.1 (abs_le.mpr ⟨by linarith [hz₁.2.1], by linarith⟩)
  have hz₂_tgt : z₂ ∈ Φ.target :=
    hball_of hz₂.1 (abs_le.mpr ⟨by linarith [hz₂.2.1], by linarith⟩)
  let Δy : ℝ := z₁.im - z₂.im
  have hΔy_abs : |Δy| ≤ (2 * a) / (K : ℝ) := abs_le.mpr ⟨by linarith [hz₁.2.1, hz₂.2.2],
    by linarith [hz₁.2.2, hz₂.2.1]⟩
  let x₂' : S₀ := verticalFlowTotal α₁ (Real.exp t * Δy) x₂
  have hx₂'_good : x₂' ∈ verticalGoodSet α₁ := by
    rw [show x₂' = verticalFlow α₁ (Real.exp t * Δy) x₂ from
      verticalFlowTotal_of_mem α₁ (Real.exp t * Δy) hx₂_good]
    exact verticalFlow_mem_verticalGoodSet α₁ hx₂_good _
  have hshift_bound : |verticalAvg α₁ L g x₂' - verticalAvg α₁ L g x₂| < ε / 2 := by
    have h1 := abs_verticalAvg_shift_sub_le α₁ hL hg hM (Real.exp t * Δy) x₂
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₁)
    have hcoef : 2 * |Real.exp t * Δy| / L ≤ 8 / (K : ℝ) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos t)]
      have hL_eq : L = (a / 2) * Real.exp t := by simp only [L, a]; ring
      rw [hL_eq]
      have hsimp : 2 * (Real.exp t * |Δy|) / ((a / 2) * Real.exp t) = 4 * |Δy| / a := by
        field_simp [(Real.exp_pos t).ne', ha.ne']; ring
      rw [hsimp]
      calc 4 * |Δy| / a ≤ 4 * ((2 * a) / (K : ℝ)) / a := by gcongr
        _ = 8 / (K : ℝ) := by field_simp [ha.ne', hK_pos.ne']; ring
    exact (h1.trans (mul_le_mul_of_nonneg_right hcoef hM0)).trans_lt hKM
  have hflow_transport : ∀ (x : S₀) (s : ℝ),
      f (verticalFlow α₁ (Real.exp t * s) x) = verticalFlow α₂ s (f x) := fun x s ↦ by
    rw [← (verticalFlow_linearDeform_diag hdef s x).2,
      ← (verticalFlow_diffeo_equivariant f hfp hfω s x).2]
  let z₂' : ℂ := ((z₂.re : ℂ) + (z₁.im : ℂ) * Complex.I)
  have hfx₂'_eq : f x₂' = Φ.symm z₂' := by
    have hx₂_src : f x₂ ∈ Φ.source := hfx₂ ▸ Φ.map_target hz₂_tgt
    have hΦfx₂ : Φ (f x₂) = z₂ := by rw [← hfx₂, Φ.right_inv hz₂_tgt]
    have hlo : min 0 Δy - a / 2 < 0 := by linarith [min_le_left (0 : ℝ) Δy]
    have hhi : 0 < max 0 Δy + a / 2 := by linarith [le_max_left (0 : ℝ) Δy]
    have hΔlo : min 0 Δy - a / 2 < Δy := by linarith [min_le_right (0 : ℝ) Δy]
    have hΔhi : Δy < max 0 Δy + a / 2 := by linarith [le_max_right (0 : ℝ) Δy]
    have hseg : ∀ u ∈ Set.Ioo (min 0 Δy - a / 2) (max 0 Δy + a / 2),
        Φ (f x₂) + (u : ℂ) * Complex.I ∈ Φ.target := fun u hu ↦ by
      rw [hΦfx₂]
      refine hball_of (by simpa using hz₂.1) ?_
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      have hmin_ge : -a ≤ z₂.im + min 0 Δy := by
        rcases min_cases (0 : ℝ) Δy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, Δy] <;>
          linarith [hz₁.2.1, hz₂.2.1]
      have hmax_le : z₂.im + max 0 Δy ≤ a := by
        rcases max_cases (0 : ℝ) Δy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h, Δy] <;>
          linarith [hz₁_im_le, hz₂_im_le]
      exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hvf := (verticalFlow_in_flatChart α₂ Φ hreg hcd_to hcd_inv hderiv hx₂_src
      ⟨hlo, hhi⟩ hseg Δy ⟨hΔlo, hΔhi⟩).2
    have hzeq : z₂ + (Δy : ℂ) * Complex.I = z₂' := by
      apply Complex.ext <;> simp [z₂', Δy]
    rw [show x₂' = verticalFlow α₁ (Real.exp t * Δy) x₂ from
        verticalFlowTotal_of_mem α₁ (Real.exp t * Δy) hx₂_good,
      hflow_transport x₂ Δy, hvf, hΦfx₂, hzeq]
  have hz₂'_tgt : z₂' ∈ Φ.target :=
    hball_of (by simpa [z₂'] using hz₂.1)
      (by simpa [z₂'] using abs_le.mpr ⟨by linarith [hz₁.2.1], by linarith [hz₁_im_le]⟩)
  have hpointwise : ∀ s ∈ Set.Icc (0 : ℝ) L,
      |g (verticalFlowTotal α₁ s x₁) - g (verticalFlowTotal α₁ s x₂')| < ε / 4 := by
    intro s hs
    let u : ℝ := Real.exp (-t) * s
    have hu_nn : 0 ≤ u := mul_nonneg (Real.exp_pos (-t)).le hs.1
    have hu_le : u ≤ a / 2 := by
      have h1 : Real.exp (-t) * L = a / 2 := by
        simp only [L, a]
        calc Real.exp (-t) * (r / 8 * Real.exp t)
            = (Real.exp (-t) * Real.exp t) * (r / 8) := by ring
          _ = 1 * (r / 8) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ = r / 4 / 2 := by ring
      calc u = Real.exp (-t) * s := rfl
        _ ≤ Real.exp (-t) * L := mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos (-t)).le
        _ = a / 2 := h1
    have hs_eq : s = Real.exp t * u := by
      simp only [u, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hpos_in_chart : ∀ {x : S₀} {z : ℂ}, x ∈ verticalGoodSet α₁ → f x = Φ.symm z →
        |z.re| < a → -a ≤ z.im → z.im ≤ a →
        verticalFlowTotal α₁ s x =
          f.symm (Φ.symm ((z.re : ℂ) + ((z.im + u : ℝ) : ℂ) * Complex.I)) := by
      intro x z hx_good hfx hre hlo hhi
      have hz_t : z ∈ Φ.target := hball_of hre (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hx_src : f x ∈ Φ.source := hfx ▸ Φ.map_target hz_t
      have hΦfx : Φ (f x) = z := by rw [hfx, Φ.right_inv hz_t]
      have hseg : ∀ v ∈ Set.Ioo (-a / 2) (a / 2 + a / 2),
          Φ (f x) + (v : ℂ) * Complex.I ∈ Φ.target := fun v hv ↦ by
        rw [hΦfx]
        refine hball_of (by simpa using hre) ?_
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hvf := (verticalFlow_in_flatChart α₂ Φ hreg hcd_to hcd_inv hderiv hx_src
        ⟨by linarith, by linarith⟩ hseg u ⟨by linarith, by linarith⟩).2
      have hzeq : z + (u : ℂ) * Complex.I = (z.re : ℂ) + ((z.im + u : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      have hfx_s : f (verticalFlowTotal α₁ s x) =
          Φ.symm ((z.re : ℂ) + ((z.im + u : ℝ) : ℂ) * Complex.I) := by
        rw [verticalFlowTotal_of_mem α₁ s hx_good, hs_eq, hflow_transport x u, hvf, hΦfx, hzeq]
      rw [← hfx_s, f.symm_apply_apply]
    have hpt1 := hpos_in_chart hx₁_good hfx₁.symm hz₁.1 hz₁.2.1 hz₁_im_le.le
    have hpt2 := hpos_in_chart hx₂'_good hfx₂'_eq
      (by simpa [z₂'] using hz₂.1) (by simpa [z₂'] using hz₁.2.1)
      (by simpa [z₂'] using hz₁_im_le.le)
    simp only [z₂', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hpt2
    rw [hpt1, hpt2, abs_sub_comm]
    have hy₀_abs : |z₁.im + u| ≤ r / 2 := abs_le.mpr ⟨by linarith [hz₁.2.1],
      by linarith [hz₁_im_le]⟩
    exact horizontal_segment_osc_bound hdef f hfω hr htgt hcd_to hcd_inv hderiv hosc
      hz₁.1 hz₂.1 hy₀_abs hexp
  have hhoriz_bound : |verticalAvg α₁ L g x₁ - verticalAvg α₁ L g x₂'| ≤ ε / 4 := by
    have hsub : verticalAvg α₁ L g x₁ - verticalAvg α₁ L g x₂' =
        (1 / L) * ∫ s in (0 : ℝ)..L,
          (g (verticalFlowTotal α₁ s x₁) - g (verticalFlowTotal α₁ s x₂')) := by
      rw [verticalAvg_def, verticalAvg_def, ← mul_sub,
        ← intervalIntegral.integral_sub (intervalIntegrable_verticalFlowTotal α₁ hg x₁ 0 L)
          (intervalIntegrable_verticalFlowTotal α₁ hg x₂' 0 L)]
    rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
    have hint : |∫ s in (0 : ℝ)..L,
        (g (verticalFlowTotal α₁ s x₁) - g (verticalFlowTotal α₁ s x₂'))| ≤ (ε / 4) * |L - 0| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := L)
        (f := fun s ↦ g (verticalFlowTotal α₁ s x₁) - g (verticalFlowTotal α₁ s x₂'))
        fun s hs ↦ by
          rw [Set.uIoc_of_le hL.le] at hs
          exact (hpointwise s ⟨hs.1.le, hs.2⟩).le
    rw [sub_zero, abs_of_pos hL] at hint
    calc (1 / L) * |∫ s in (0 : ℝ)..L,
            (g (verticalFlowTotal α₁ s x₁) - g (verticalFlowTotal α₁ s x₂'))|
        ≤ (1 / L) * ((ε / 4) * L) := mul_le_mul_of_nonneg_left hint (one_div_pos.mpr hL).le
      _ = ε / 4 := by field_simp [hL.ne']
  calc |verticalAvg α₁ L g x₁ - verticalAvg α₁ L g x₂|
      ≤ |verticalAvg α₁ L g x₁ - verticalAvg α₁ L g x₂'| +
          |verticalAvg α₁ L g x₂' - verticalAvg α₁ L g x₂| := abs_sub_le _ _ _
    _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hhoriz_bound hshift_bound
    _ < ε := by linarith

/-- Pushforward of a Borel probability measure along a `C¹` diffeomorphism, packaged as a
`ProbabilityMeasure S₀`. -/
def mapProbMeasure [MeasurableSpace S₀] [BorelSpace S₀] (σ : Measure S₀) [IsProbabilityMeasure σ]
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀) : ProbabilityMeasure S₀ :=
  ⟨σ.map f, ⟨by rw [Measure.map_apply f.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩⟩

/-- **Shared Oscillation Contradiction Core**: if two locally vertical-flow-invariant probability
measures `σ₁, σ₂` of `α₁` (with `σ_j (Set.range p₀) = 0`) have pushforwards along a geodesic
recurrence subsequence converging to `μLim₁, μLim₂` whose supports share a regular point `x₀`, then
bounded continuous observables cannot asymptotically separate `σ₁` and `σ₂` via `verticalAvg`. -/
theorem false_of_disjoint_verticalAvg_concentration [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {α₁ : TranslationStructure S₀ p₀ κ} {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {t₀ : T}
    (hno : NoVerticalSaddleConnection α₁)
    {t : ℕ → ℝ} {τ : ℕ → T} {α_def : ℕ → TranslationStructure S₀ p₀ κ}
    (f : ℕ → (S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀))
    (ht : Tendsto t atTop atTop) (hτ : Tendsto τ atTop (𝓝 t₀))
    (hdef : ∀ k, α₁.IsLinearlyDeformedBy (sl2Geodesic (t k)).1 (α_def k))
    (hfp : ∀ k (i : Fin m), f k (p₀ i) = p₀ i)
    (hfω : ∀ k (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      (β (τ k)).realCovector (f k x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f k) x v) =
        (α_def k).realCovector x v)
    {σ₁ σ₂ : Measure S₀} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
    (hσ₁_inv : IsLocalVerticalFlowInvariant α₁ σ₁)
    (hσ₂_inv : IsLocalVerticalFlowInvariant α₁ σ₂)
    (hσ₁_sing : σ₁ (Set.range p₀) = 0) (hσ₂_sing : σ₂ (Set.range p₀) = 0)
    {μLim₁ μLim₂ : ProbabilityMeasure S₀}
    (hlim₁ : Tendsto (fun k ↦ mapProbMeasure σ₁ (f k)) atTop (𝓝 μLim₁))
    (hlim₂ : Tendsto (fun k ↦ mapProbMeasure σ₂ (f k)) atTop (𝓝 μLim₂))
    {x₀ : S₀} (hx₀ : x₀ ∉ Set.range p₀)
    (hx₀_supp₁ : x₀ ∈ (μLim₁ : Measure S₀).support)
    (hx₀_supp₂ : x₀ ∈ (μLim₂ : Measure S₀).support)
    {c₁ c₂ M : ℝ} (hc : c₂ < c₁)
    (happrox : ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ g : S₀ → ℝ, Continuous g ∧ (∀ x, |g x| ≤ M) ∧
        ∀ᶠ L in atTop,
          σ₁ {x | verticalAvg α₁ L g x ≤ c₁ - (c₁ - c₂) / 4} < δ ∧
          σ₂ {x | c₂ + (c₁ - c₂) / 4 ≤ verticalAvg α₁ L g x} < δ) :
    False := by
  have : TopologicalSpace.PseudoMetrizableSpace S₀ := pseudoMetrizable_surface (S₀ := S₀)
  obtain ⟨U, hU_open, hx₀U, hU_reg, U_T, hU_T, ht₀U, r, hr, Φ, hΦ_cont, _, hΦ_props⟩ :=
    exists_uniform_flatChart_of_continuousFamily hβ t₀ hx₀
  let a : ℝ := r / 4
  have ha : 0 < a := by positivity
  let B_rect : Set ℂ := {z : ℂ | |z.re| < a ∧ |z.im| < a}
  have hB_open : IsOpen B_rect :=
    ((continuous_abs.comp Complex.continuous_re).isOpen_preimage _ isOpen_Iio).inter
      ((continuous_abs.comp Complex.continuous_im).isOpen_preimage _ isOpen_Iio)
  have hG_open : IsOpen ((U_T ×ˢ U) ∩ (fun p : T × S₀ ↦ Φ p.1 p.2) ⁻¹' B_rect) :=
    hΦ_cont.isOpen_inter_preimage (hU_T.prod hU_open) hB_open
  have hG_mem : (t₀, x₀) ∈ (U_T ×ˢ U) ∩ (fun p : T × S₀ ↦ Φ p.1 p.2) ⁻¹' B_rect := by
    refine ⟨⟨ht₀U, hx₀U⟩, ?_⟩
    change Φ t₀ x₀ ∈ B_rect
    rw [(hΦ_props t₀ ht₀U).2.1]
    simp [B_rect, ha]
  obtain ⟨U_T', W_open, hU_T'_open, hW_open, ht₀U', hx₀W, hUW_sub⟩ :=
    isOpen_prod_iff.mp hG_open t₀ x₀ hG_mem
  have hW_pos₁ : 0 < (μLim₁ : Measure S₀) W_open :=
    (Measure.mem_support_iff_forall x₀).mp hx₀_supp₁ W_open (hW_open.mem_nhds hx₀W)
  have hW_pos₂ : 0 < (μLim₂ : Measure S₀) W_open :=
    (Measure.mem_support_iff_forall x₀).mp hx₀_supp₂ W_open (hW_open.mem_nhds hx₀W)
  let c_mass : ℝ≥0∞ := min ((μLim₁ : Measure S₀) W_open) ((μLim₂ : Measure S₀) W_open)
  have hc_pos : 0 < c_mass := lt_min hW_pos₁ hW_pos₂
  have hc_lt_top : c_mass < ⊤ := (min_le_left _ _).trans_lt (measure_lt_top _ _)
  let Δ : ℝ := c₁ - c₂
  have hΔ : 0 < Δ := sub_pos.mpr hc
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (32 * M / Δ)
  let K : ℕ := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left 1 K₀
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hKM : (8 / (K : ℝ)) * M < (Δ / 2) / 2 := by
    have hKgt : 32 * M / Δ < (K : ℝ) := hK₀.trans_le (by exact_mod_cast le_max_right 1 K₀)
    have h1 : 32 * M < (K : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hKgt
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK_pos]
    linarith
  let c_slice : ℝ≥0∞ := (c_mass / 2) / (K : ℝ≥0∞)
  have hc_slice_pos : 0 < c_slice := by
    have h2 : (c_mass / 2) ≠ 0 :=
      (ENNReal.div_pos_iff.mpr ⟨hc_pos.ne', ENNReal.ofNat_ne_top⟩).ne'
    exact ENNReal.div_pos_iff.mpr ⟨h2, ENNReal.natCast_ne_top K⟩
  obtain ⟨g, hg_cont, hg_M, hbad_ev⟩ := happrox c_slice hc_slice_pos
  obtain ⟨δ_osc, hδ_osc, hosc⟩ :=
    exists_small_oscillation_of_length_lt hp₀ α₁ hg_cont (by positivity : 0 < (Δ / 2) / 4)
  have hev_τ : ∀ᶠ k in atTop, τ k ∈ U_T' := hτ (hU_T'_open.mem_nhds ht₀U')
  have hev_mass₁ : ∀ᶠ k in atTop, c_mass / 2 < (σ₁.map (f k)) W_open := by
    have hli := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim₁ hW_open
    have hlt : c_mass / 2 < atTop.liminf fun k ↦ (σ₁.map (f k)) W_open :=
      (ENNReal.half_lt_self hc_pos.ne' hc_lt_top.ne).trans_le ((min_le_left _ _).trans hli)
    exact Filter.eventually_lt_of_lt_liminf hlt
  have hev_mass₂ : ∀ᶠ k in atTop, c_mass / 2 < (σ₂.map (f k)) W_open := by
    have hli := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim₂ hW_open
    have hlt : c_mass / 2 < atTop.liminf fun k ↦ (σ₂.map (f k)) W_open :=
      (ENNReal.half_lt_self hc_pos.ne' hc_lt_top.ne).trans_le ((min_le_right _ _).trans hli)
    exact Filter.eventually_lt_of_lt_liminf hlt
  have hL_tend : Tendsto (fun k ↦ (r / 8) * Real.exp (t k)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp ht)
  have hev_bad : ∀ᶠ k in atTop,
      σ₁ {x | verticalAvg α₁ ((r / 8) * Real.exp (t k)) g x ≤ c₁ - Δ / 4} < c_slice ∧
      σ₂ {x | c₂ + Δ / 4 ≤ verticalAvg α₁ ((r / 8) * Real.exp (t k)) g x} < c_slice :=
    hL_tend hbad_ev
  have hev_exp : ∀ᶠ k in atTop, Real.exp (-(t k)) * (r / 2) < δ_osc := by
    have h0 : Tendsto (fun k ↦ Real.exp (-(t k)) * (r / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ Real.exp (-(t k))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
      simpa using h1.mul_const (r / 2)
    exact h0 (isOpen_Iio.mem_nhds hδ_osc)
  obtain ⟨k, hk_τ, hk_m1, hk_m2, hk_bad, hk_exp⟩ :=
    (hev_τ.and (hev_mass₁.and (hev_mass₂.and (hev_bad.and hev_exp)))).exists
  have hk_UT : τ k ∈ U_T := (hUW_sub (⟨hk_τ, hx₀W⟩ : (τ k, x₀) ∈ U_T' ×ˢ W_open)).1.1
  obtain ⟨hsrc_eq, _, htgt, hcd_to, hcd_inv, hderiv, _⟩ := hΦ_props (τ k) hk_UT
  have hreg_k : (Φ (τ k)).source ⊆ (Set.range p₀)ᶜ := hsrc_eq ▸ hU_reg
  let Q₀ : Set S₀ := (Φ (τ k)).symm '' {z : ℂ | |z.re| < a ∧ -a ≤ z.im ∧ z.im < a}
  let Q_slice : Set S₀ :=
    (Φ (τ k)).symm '' {z : ℂ | |z.re| < a ∧ -a ≤ z.im ∧ z.im < -a + (2 * a) / (K : ℝ)}
  have hW_sub_Q₀ : W_open ⊆ Q₀ := by
    intro y hyW
    have hmem := hUW_sub (⟨hk_τ, hyW⟩ : (τ k, y) ∈ U_T' ×ˢ W_open)
    have hy_src : y ∈ (Φ (τ k)).source := hsrc_eq.symm ▸ hmem.1.2
    have hΦy : Φ (τ k) y ∈ B_rect := hmem.2
    refine ⟨Φ (τ k) y, ⟨hΦy.1, (abs_lt.mp hΦy.2).1.le, (abs_lt.mp hΦy.2).2⟩,
      (Φ (τ k)).left_inv hy_src⟩
  have hν_inv : ∀ {σ : Measure S₀}, IsLocalVerticalFlowInvariant α₁ σ →
      IsLocalVerticalFlowInvariant (β (τ k)) (σ.map (f k)) := fun {σ} hσ ↦
    isLocalVerticalFlowInvariant_map_diffeo (f k) (hfp k) (hfω k)
      (isLocalVerticalFlowInvariant_linearDeform_diag (hdef k) hσ)
  have hK_ne0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one hK1).ne'
  have hK_neTop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have hslice_gt : ∀ {σ : Measure S₀}, IsLocalVerticalFlowInvariant α₁ σ →
      c_mass / 2 < (σ.map (f k)) W_open →
      c_slice < σ ((f k) ⁻¹' Q_slice) := by
    intro σ hσ hm
    have hks := kSlice_measure_eq (β (τ k)) hreg_k hr htgt (hsrc_eq ▸ hcd_to) hcd_inv
      (hsrc_eq ▸ hderiv) hK1 (hν_inv hσ)
    have hQ₀_gt : c_mass / 2 < (σ.map (f k)) Q₀ := hm.trans_le (measure_mono hW_sub_Q₀)
    have hQ_slice_meas : MeasurableSet Q_slice := by
      have ha_def : a = r / 4 := rfl
      have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hdiv : (2 * a) / (K : ℝ) ≤ 2 * a := div_le_self (by linarith) h1K
      exact measurableSet_flatChart_slice htgt le_rfl (by linarith)
    have hmap_eq : (σ.map (f k)) Q_slice = σ ((f k) ⁻¹' Q_slice) :=
      Measure.map_apply (f k).continuous.measurable hQ_slice_meas
    rw [← hmap_eq]
    rw [show c_slice = (c_mass / 2) / (K : ℝ≥0∞) from rfl, ENNReal.div_lt_iff (Or.inl hK_ne0)
      (Or.inl hK_neTop), mul_comm]
    exact hQ₀_gt.trans_eq hks.symm
  let L : ℝ := (r / 8) * Real.exp (t k)
  have hgood₁ : σ₁ (verticalGoodSet α₁)ᶜ = 0 :=
    measure_compl_verticalGoodSet_eq_zero_of_noSaddle hno hσ₁_inv hσ₁_sing
  have hgood₂ : σ₂ (verticalGoodSet α₁)ᶜ = 0 :=
    measure_compl_verticalGoodSet_eq_zero_of_noSaddle hno hσ₂_inv hσ₂_sing
  have hex₁ : ∃ x₁ ∈ verticalGoodSet α₁,
      f k x₁ ∈ Q_slice ∧ c₁ - Δ / 4 < verticalAvg α₁ L g x₁ := by
    by_contra hnot
    push Not at hnot
    have hsub : (f k) ⁻¹' Q_slice ⊆
        (verticalGoodSet α₁)ᶜ ∪ {x | verticalAvg α₁ L g x ≤ c₁ - Δ / 4} := by
      intro x hx
      by_cases hg : x ∈ verticalGoodSet α₁
      · exact Or.inr (hnot x hg hx)
      · exact Or.inl hg
    have hle : σ₁ ((f k) ⁻¹' Q_slice) ≤ c_slice := by
      calc σ₁ ((f k) ⁻¹' Q_slice)
          ≤ σ₁ (verticalGoodSet α₁)ᶜ + σ₁ {x | verticalAvg α₁ L g x ≤ c₁ - Δ / 4} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ c_slice := by rw [hgood₁, zero_add]; exact hk_bad.1.le
    exact not_lt_of_ge hle (hslice_gt hσ₁_inv hk_m1)
  have hex₂ : ∃ x₂ ∈ verticalGoodSet α₁,
      f k x₂ ∈ Q_slice ∧ verticalAvg α₁ L g x₂ < c₂ + Δ / 4 := by
    by_contra hnot
    push Not at hnot
    have hsub : (f k) ⁻¹' Q_slice ⊆
        (verticalGoodSet α₁)ᶜ ∪ {x | c₂ + Δ / 4 ≤ verticalAvg α₁ L g x} := by
      intro x hx
      by_cases hg : x ∈ verticalGoodSet α₁
      · exact Or.inr (hnot x hg hx)
      · exact Or.inl hg
    have hle : σ₂ ((f k) ⁻¹' Q_slice) ≤ c_slice := by
      calc σ₂ ((f k) ⁻¹' Q_slice)
          ≤ σ₂ (verticalGoodSet α₁)ᶜ + σ₂ {x | c₂ + Δ / 4 ≤ verticalAvg α₁ L g x} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ c_slice := by rw [hgood₂, zero_add]; exact hk_bad.2.le
    exact not_lt_of_ge hle (hslice_gt hσ₂_inv hk_m2)
  obtain ⟨x₁, hx₁_g, hx₁_s, hx₁_val⟩ := hex₁
  obtain ⟨x₂, hx₂_g, hx₂_s, hx₂_val⟩ := hex₂
  have hclose := verticalAvg_close_in_flatChart_slice (hdef k) (f k) (hfp k) (hfω k) hreg_k hr
    htgt (hsrc_eq ▸ hcd_to) hcd_inv (hsrc_eq ▸ hderiv) hK1 hg_cont hg_M (half_pos hΔ) hosc hKM
    hk_exp hx₁_g hx₂_g hx₁_s hx₂_s
  have hgap : Δ / 2 < verticalAvg α₁ L g x₁ - verticalAvg α₁ L g x₂ := by
    dsimp only [Δ] at *; linarith
  linarith [(le_abs_self _).trans_lt hclose]

/-! ### 3. Ergodicity of normalized flat area for the vertical flow -/

/-- **Masur–Veech Ergodicity of Flat Area**: if `α₁` is forward Teichmüller-geodesically recurrent
to a continuous family `β` at `t₀`, then every measurable set `A ⊆ S₀` that is a.e. invariant under
`verticalFlowTotal α₁` has `normAreaMeasure α₁`-measure `0` or full measure (`Aᶜ` has measure `0`).
-/
theorem ergodic_normAreaMeasure_verticalFlowTotal [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {α₁ : TranslationStructure S₀ p₀ κ} {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {t₀ : T}
    (hrec : IsGeodesicRecurrentTo α₁ β t₀)
    {A : Set S₀} (hA_meas : MeasurableSet A)
    (hA_inv : ∀ s : ℝ, (verticalFlowTotal α₁ s ⁻¹' A : Set S₀) =ᵐ[normAreaMeasure α₁] A) :
    normAreaMeasure α₁ A = 0 ∨ normAreaMeasure α₁ Aᶜ = 0 := by
  have : TopologicalSpace.PseudoMetrizableSpace S₀ := pseudoMetrizable_surface (S₀ := S₀)
  let μ₁ : Measure S₀ := normAreaMeasure α₁
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_normAreaMeasure α₁
  have : μ₁.WeaklyRegular := weaklyRegular_of_isFiniteMeasure μ₁
  by_contra hboth
  push Not at hboth
  obtain ⟨hA_ne0, hAc_ne0⟩ := hboth
  have hno : NoVerticalSaddleConnection α₁ :=
    no_vertical_saddle_connection_of_geodesic_recurrent hp₀ hβ hrec
  have hA_lt_top : μ₁ A ≠ ⊤ := measure_ne_top μ₁ A
  have hAc_lt_top : μ₁ Aᶜ ≠ ⊤ := measure_ne_top μ₁ Aᶜ
  let σ₁ : Measure S₀ := (μ₁ A)⁻¹ • μ₁.restrict A
  let σ₂ : Measure S₀ := (μ₁ Aᶜ)⁻¹ • μ₁.restrict Aᶜ
  have hσ₁_prob : IsProbabilityMeasure σ₁ := ⟨by
    simp only [σ₁, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hA_ne0 hA_lt_top⟩
  have hσ₂_prob : IsProbabilityMeasure σ₂ := ⟨by
    simp only [σ₂, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hAc_ne0 hAc_lt_top⟩
  have hσ₁_inv : IsLocalVerticalFlowInvariant α₁ σ₁ :=
    isLocalVerticalFlowInvariant_smul
      (isLocalVerticalFlowInvariant_restrict_ae_inv α₁ hno
        (isLocalVerticalFlowInvariant_normAreaMeasure α₁) (normAreaMeasure_range_eq_zero α₁)
        hA_meas hA_inv) _
  have hAc_inv : ∀ s : ℝ, (verticalFlowTotal α₁ s ⁻¹' Aᶜ : Set S₀) =ᵐ[μ₁] Aᶜ := fun s ↦ by
    simpa [Set.preimage_compl] using (hA_inv s).compl
  have hσ₂_inv : IsLocalVerticalFlowInvariant α₁ σ₂ :=
    isLocalVerticalFlowInvariant_smul
      (isLocalVerticalFlowInvariant_restrict_ae_inv α₁ hno
        (isLocalVerticalFlowInvariant_normAreaMeasure α₁) (normAreaMeasure_range_eq_zero α₁)
        hA_meas.compl hAc_inv) _
  have hσ₁_sing : σ₁ (Set.range p₀) = 0 := by
    simp only [σ₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : (μ₁.restrict A) (Set.range p₀) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (normAreaMeasure_range_eq_zero α₁)) bot_le
    rw [h0, mul_zero]
  have hσ₂_sing : σ₂ (Set.range p₀) = 0 := by
    simp only [σ₂, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : (μ₁.restrict Aᶜ) (Set.range p₀) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (normAreaMeasure_range_eq_zero α₁)) bot_le
    rw [h0, mul_zero]
  have hcombo : μ₁ A • σ₁ + μ₁ Aᶜ • σ₂ = μ₁ := by
    have h1 : μ₁ A • σ₁ = μ₁.restrict A := by
      rw [smul_smul, ENNReal.mul_inv_cancel hA_ne0 hA_lt_top, one_smul]
    have h2 : μ₁ Aᶜ • σ₂ = μ₁.restrict Aᶜ := by
      rw [smul_smul, ENNReal.mul_inv_cancel hAc_ne0 hAc_lt_top, one_smul]
    rw [h1, h2, Measure.restrict_add_restrict_compl hA_meas]
  rcases hrec with ⟨t, τ, α_def, ht, hτ, hstep⟩
  choose f hfp hfω using fun k ↦ (hstep k).2
  let ν₁ : ℕ → ProbabilityMeasure S₀ := fun k ↦ mapProbMeasure σ₁ (f k)
  let ν₂ : ℕ → ProbabilityMeasure S₀ := fun k ↦ mapProbMeasure σ₂ (f k)
  obtain ⟨μLim₁, μLim₂, φ, hφ_mono, hlim₁, hlim₂⟩ := seqCompact_probMeasure_pair ν₁ ν₂
  have hτφ : Tendsto (τ ∘ φ) atTop (𝓝 t₀) := hτ.comp hφ_mono.tendsto_atTop
  have htφ : Tendsto (t ∘ φ) atTop atTop := ht.comp hφ_mono.tendsto_atTop
  have hmap_sing : ∀ (σ : Measure S₀) (k : ℕ), σ (Set.range p₀) = 0 →
      (σ.map (f k)) (Set.range p₀) = 0 := fun σ k hsing ↦ by
    have hrange_meas : MeasurableSet (Set.range p₀) := (Set.finite_range p₀).measurableSet
    rw [Measure.map_apply (f k).continuous.measurable hrange_meas]
    have hpre : (f k) ⁻¹' Set.range p₀ = Set.range p₀ := by
      ext x; constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, (f k).injective ((hfp k i).trans hi)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, (hfp k i).symm⟩
    rw [hpre]; exact hsing
  have hμLim₁_sing : (μLim₁ : Measure S₀) (Set.range p₀) = 0 :=
    limit_range_eq_zero_of_continuousFamily hp₀ hβ hτφ hlim₁
      (fun k ↦ isLocalVerticalFlowInvariant_map_diffeo (f (φ k)) (hfp (φ k)) (hfω (φ k))
        (isLocalVerticalFlowInvariant_linearDeform_diag (hstep (φ k)).1 hσ₁_inv))
      (fun k ↦ hmap_sing σ₁ (φ k) hσ₁_sing)
  have hμLim₂_sing : (μLim₂ : Measure S₀) (Set.range p₀) = 0 :=
    limit_range_eq_zero_of_continuousFamily hp₀ hβ hτφ hlim₂
      (fun k ↦ isLocalVerticalFlowInvariant_map_diffeo (f (φ k)) (hfp (φ k)) (hfω (φ k))
        (isLocalVerticalFlowInvariant_linearDeform_diag (hstep (φ k)).1 hσ₂_inv))
      (fun k ↦ hmap_sing σ₂ (φ k) hσ₂_sing)
  have hμLim_sum : μ₁ A • (μLim₁ : Measure S₀) + μ₁ Aᶜ • (μLim₂ : Measure S₀) =
      normAreaMeasure (β t₀) := by
    have harea_k : ∀ k : ℕ, μ₁ A • (ν₁ (φ k) : Measure S₀) + μ₁ Aᶜ • (ν₂ (φ k) : Measure S₀) =
        normAreaMeasure (β (τ (φ k))) := fun k ↦ by
      have hfm : (μ₁ A • σ₁ + μ₁ Aᶜ • σ₂).map (f (φ k)) =
          μ₁ A • (σ₁.map (f (φ k))) + μ₁ Aᶜ • (σ₂.map (f (φ k))) := by
        rw [Measure.map_add _ _ (f (φ k)).continuous.measurable,
          Measure.map_smul (μ := σ₁) (hf := (f (φ k)).continuous.measurable.aemeasurable),
          Measure.map_smul (μ := σ₂) (hf := (f (φ k)).continuous.measurable.aemeasurable)]
      change μ₁ A • (σ₁.map (f (φ k))) + μ₁ Aᶜ • (σ₂.map (f (φ k))) = normAreaMeasure (β (τ (φ k)))
      rw [← hfm, hcombo]
      have hdet : (sl2Geodesic (t (φ k))).1.det = 1 := (sl2Geodesic (t (φ k))).2
      dsimp only [μ₁]
      rw [← normAreaMeasure_of_linearDeform hdet (hstep (φ k)).1]
      exact normAreaMeasure_map_diffeo (f (φ k)) (hfω (φ k))
    have : IsProbabilityMeasure (normAreaMeasure (β t₀)) :=
      isProbabilityMeasure_normAreaMeasure (β t₀)
    have hfin_lhs : IsFiniteMeasure (μ₁ A • (μLim₁ : Measure S₀) + μ₁ Aᶜ • (μLim₂ : Measure S₀)) :=
      ⟨by
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ,
          mul_one]
        exact ENNReal.add_lt_top.mpr ⟨hA_lt_top.lt_top, hAc_lt_top.lt_top⟩⟩
    have hfin_eq : (⟨μ₁ A • (μLim₁ : Measure S₀) + μ₁ Aᶜ • (μLim₂ : Measure S₀), hfin_lhs⟩ :
        FiniteMeasure S₀) =
        ⟨normAreaMeasure (β t₀), inferInstance⟩ := by
      refine FiniteMeasure.ext_of_forall_integral_eq fun h ↦ ?_
      have hlim_lhs : Tendsto (fun k ↦
          (μ₁ A).toReal * ∫ x, h x ∂(ν₁ (φ k) : Measure S₀) +
          (μ₁ Aᶜ).toReal * ∫ x, h x ∂(ν₂ (φ k) : Measure S₀)) atTop
          (𝓝 ((μ₁ A).toReal * ∫ x, h x ∂(μLim₁ : Measure S₀) +
            (μ₁ Aᶜ).toReal * ∫ x, h x ∂(μLim₂ : Measure S₀))) :=
        (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim₁ h).const_mul _).add
          ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim₂ h).const_mul _))
      have hlim_rhs : Tendsto (fun k ↦ ∫ x, h x ∂(normAreaMeasure (β (τ (φ k))))) atTop
          (𝓝 (∫ x, h x ∂(normAreaMeasure (β t₀)))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          (tendsto_normAreaMeasure_of_continuousFamily hβ hτφ) h
      have heq_k : ∀ k, (μ₁ A).toReal * ∫ x, h x ∂(ν₁ (φ k) : Measure S₀) +
          (μ₁ Aᶜ).toReal * ∫ x, h x ∂(ν₂ (φ k) : Measure S₀) =
          ∫ x, h x ∂(normAreaMeasure (β (τ (φ k)))) := fun k ↦ by
        rw [← harea_k k, integral_add_measure
          ((h.integrable _).smul_measure hA_lt_top) ((h.integrable _).smul_measure hAc_lt_top),
          integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
      have hlim_eq := tendsto_nhds_unique (hlim_lhs.congr heq_k) hlim_rhs
      change (∫ x, h x ∂(μ₁ A • (μLim₁ : Measure S₀) + μ₁ Aᶜ • (μLim₂ : Measure S₀))) =
        ∫ x, h x ∂normAreaMeasure (β t₀)
      rw [integral_add_measure
        ((h.integrable _).smul_measure hA_lt_top) ((h.integrable _).smul_measure hAc_lt_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
      exact hlim_eq
    exact congrArg FiniteMeasure.toMeasure hfin_eq
  have hsupp_cover : (μLim₁ : Measure S₀).support ∪ (μLim₂ : Measure S₀).support = Set.univ := by
    have : (normAreaMeasure (β t₀)).IsOpenPosMeasure :=
      isOpenPosMeasure_normAreaMeasure (β t₀)
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    obtain ⟨U₁, hU₁_nhds, hU₁_zero⟩ := Measure.notMem_support_iff_exists.mp h1
    obtain ⟨U₂, hU₂_nhds, hU₂_zero⟩ := Measure.notMem_support_iff_exists.mp h2
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hU₂_nhds)
    have hV1 : (μLim₁ : Measure S₀) V = 0 :=
      measure_mono_null (hV_sub.trans Set.inter_subset_left) hU₁_zero
    have hV2 : (μLim₂ : Measure S₀) V = 0 :=
      measure_mono_null (hV_sub.trans Set.inter_subset_right) hU₂_zero
    have hV0 : normAreaMeasure (β t₀) V = 0 := by
      rw [← hμLim_sum, add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, hV1, hV2, mul_zero, mul_zero, add_zero]
    exact hV_open.measure_ne_zero (normAreaMeasure (β t₀)) ⟨x, hxV⟩ hV0
  obtain ⟨x₁_reg, hx₁_reg, hx₁_s⟩ :=
    exists_mem_support_compl_range (p₀ := p₀) (μLim₁ : Measure S₀) hμLim₁_sing
  obtain ⟨x₂_reg, hx₂_reg, hx₂_s⟩ :=
    exists_mem_support_compl_range (p₀ := p₀) (μLim₂ : Measure S₀) hμLim₂_sing
  have hconn : IsPreconnected (Set.range p₀)ᶜ := (isConnected_compl_range (p₀ := p₀)).isPreconnected
  have hinter : ((Set.range p₀)ᶜ ∩ ((μLim₁ : Measure S₀).support ∩
      (μLim₂ : Measure S₀).support)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : (Set.range p₀)ᶜ ⊆ (μLim₁ : Measure S₀).support ∨
        (Set.range p₀)ᶜ ⊆ (μLim₂ : Measure S₀).support :=
      isPreconnected_iff_subset_of_disjoint_closed.mp hconn
        (μLim₁ : Measure S₀).support (μLim₂ : Measure S₀).support
        Measure.isClosed_support Measure.isClosed_support
        (by rw [hsupp_cover]; exact Set.subset_univ _)
        (by rw [hempty])
    rcases hdisj with hsub₁ | hsub₂
    · exact absurd ⟨x₂_reg, hx₂_reg, hsub₁ hx₂_reg, hx₂_s⟩
        (Set.not_nonempty_iff_eq_empty.mpr hempty)
    · exact absurd ⟨x₁_reg, hx₁_reg, hx₁_s, hsub₂ hx₁_reg⟩
        (Set.not_nonempty_iff_eq_empty.mpr hempty)
  obtain ⟨x₀, hx₀_reg, hx₀_supp₁, hx₀_supp₂⟩ := hinter
  refine false_of_disjoint_verticalAvg_concentration hp₀ hβ hno (fun k ↦ f (φ k))
    htφ hτφ (fun k ↦ (hstep (φ k)).1) (fun k ↦ hfp (φ k)) (fun k ↦ hfω (φ k))
    hσ₁_inv hσ₂_inv hσ₁_sing hσ₂_sing hlim₁ hlim₂ hx₀_reg hx₀_supp₁ hx₀_supp₂
    (c₁ := 1) (c₂ := 0) (M := 1) zero_lt_one fun δ hδ ↦ ?_
  have hA_rpos : 0 < (μ₁ A).toReal := ENNReal.toReal_pos hA_ne0 hA_lt_top
  have hAc_rpos : 0 < (μ₁ Aᶜ).toReal := ENNReal.toReal_pos hAc_ne0 hAc_lt_top
  let m_min : ℝ := min (μ₁ A).toReal (μ₁ Aᶜ).toReal
  have hm_pos : 0 < m_min := lt_min hA_rpos hAc_rpos
  obtain ⟨η, hη_pos, hη_lt⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < δ := by
    by_cases htop : δ = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
      refine ⟨δ.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (δ.toReal / 2)
          < ENNReal.ofReal δ.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        _ = δ := ENNReal.ofReal_toReal htop
  let ε_g : ℝ := (η * m_min) / 8
  have hε_g : 0 < ε_g := by positivity
  have hind_int : Integrable (A.indicator fun _ : S₀ ↦ (1 : ℝ)) μ₁ :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  obtain ⟨g₀, hg₀_err, _⟩ := hind_int.exists_boundedContinuous_integral_sub_le hε_g
  let g : S₀ → ℝ := fun x ↦ max 0 (min 1 (g₀ x))
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.min g₀.continuous)
  have hg_mem : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_M : ∀ x, |g x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hg_mem x).1], (hg_mem x).2⟩
  have hg_closer : ∀ x, |A.indicator (fun _ ↦ (1 : ℝ)) x - g x| ≤
      |A.indicator (fun _ ↦ (1 : ℝ)) x - g₀ x| := by
    intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      rw [abs_of_nonneg (by linarith [(hg_mem x).2])]
      dsimp only [g]
      rcases le_total (g₀ x) 0 with h0 | h0
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
        rw [abs_of_nonneg (by linarith)]; linarith
      · rcases le_total (g₀ x) 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_right h0, abs_of_nonneg (by linarith)]
        · rw [min_eq_left h1, max_eq_right zero_le_one, sub_self]; exact abs_nonneg _
    · simp only [Set.indicator_of_notMem hx, zero_sub, abs_neg]
      rw [abs_of_nonneg (hg_mem x).1]
      dsimp only [g]
      rcases le_total (g₀ x) 0 with h0 | h0
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]; exact abs_nonneg _
      · rcases le_total (g₀ x) 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_right h0, abs_of_nonneg h0]
        · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg h0]; exact h1
  have hg_err : (∫ x, |A.indicator (fun _ ↦ (1 : ℝ)) x - g x| ∂μ₁) ≤ ε_g := by
    have hmono : (∫ x, |A.indicator (fun _ ↦ (1 : ℝ)) x - g x| ∂μ₁) ≤
        ∫ x, ‖A.indicator (fun _ ↦ (1 : ℝ)) x - g₀ x‖ ∂μ₁ :=
      integral_mono
        (hind_int.sub (hg_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace g))).norm
        (hind_int.sub (g₀.integrable μ₁)).norm
        (fun x ↦ by simpa only [Real.norm_eq_abs] using hg_closer x)
    exact hmono.trans hg₀_err
  refine ⟨g, hg_cont, hg_M, Filter.eventually_atTop.mpr ⟨1, fun L hL1 ↦ ?_⟩⟩
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hmp₁ : ∀ s : ℝ, MeasurePreserving (verticalFlowTotal α₁ s) σ₁ σ₁ := fun s ↦
    measurePreserving_verticalFlowTotal_of_localFlowInvariant hσ₁_inv
      (measure_compl_verticalGoodSet_eq_zero_of_noSaddle hno hσ₁_inv hσ₁_sing) s
  have hmp₂ : ∀ s : ℝ, MeasurePreserving (verticalFlowTotal α₁ s) σ₂ σ₂ := fun s ↦
    measurePreserving_verticalFlowTotal_of_localFlowInvariant hσ₂_inv
      (measure_compl_verticalGoodSet_eq_zero_of_noSaddle hno hσ₂_inv hσ₂_sing) s
  have hbound₁ : (∫ x, |verticalAvg α₁ L g x - 1| ∂σ₁) ≤ ε_g / (μ₁ A).toReal := by
    have h1 := integral_abs_verticalAvg_sub_le α₁ hmp₁ hL hg_cont (integrable_const (1 : ℝ))
      (fun _ ↦ Filter.EventuallyEq.rfl)
    have h2 : (∫ x, |g x - 1| ∂σ₁) = (μ₁ A).toReal⁻¹ * ∫ x in A, |g x - 1| ∂μ₁ := by
      simp only [σ₁, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    have h3 : (∫ x in A, |g x - 1| ∂μ₁) ≤ ∫ x, |A.indicator (fun _ ↦ (1 : ℝ)) x - g x| ∂μ₁ := by
      have heq_A : (∫ x in A, |g x - 1| ∂μ₁) =
          ∫ x in A, |A.indicator (fun _ ↦ (1 : ℝ)) x - g x| ∂μ₁ :=
        setIntegral_congr_fun hA_meas fun x hx ↦ by
          simp [Set.indicator_of_mem hx, abs_sub_comm]
      rw [heq_A]
      exact setIntegral_le_integral
        (hind_int.sub (hg_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace g))).norm
        (ae_of_all _ fun _ ↦ abs_nonneg _)
    calc (∫ x, |verticalAvg α₁ L g x - 1| ∂σ₁)
        ≤ ∫ x, |g x - 1| ∂σ₁ := h1
      _ = (μ₁ A).toReal⁻¹ * ∫ x in A, |g x - 1| ∂μ₁ := h2
      _ ≤ (μ₁ A).toReal⁻¹ * ε_g :=
          mul_le_mul_of_nonneg_left (h3.trans hg_err) (inv_nonneg.mpr hA_rpos.le)
      _ = ε_g / (μ₁ A).toReal := by rw [div_eq_inv_mul]
  have hbound₂ : (∫ x, |verticalAvg α₁ L g x - 0| ∂σ₂) ≤ ε_g / (μ₁ Aᶜ).toReal := by
    have h1 := integral_abs_verticalAvg_sub_le α₁ hmp₂ hL hg_cont (integrable_const (0 : ℝ))
      (fun _ ↦ Filter.EventuallyEq.rfl)
    have h2 : (∫ x, |g x - 0| ∂σ₂) = (μ₁ Aᶜ).toReal⁻¹ * ∫ x in Aᶜ, |g x - 0| ∂μ₁ := by
      simp only [σ₂, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    have h3 : (∫ x in Aᶜ, |g x - 0| ∂μ₁) ≤ ∫ x, |A.indicator (fun _ ↦ (1 : ℝ)) x - g x| ∂μ₁ := by
      have heq_Ac : (∫ x in Aᶜ, |g x - 0| ∂μ₁) =
          ∫ x in Aᶜ, |A.indicator (fun _ ↦ (1 : ℝ)) x - g x| ∂μ₁ :=
        setIntegral_congr_fun hA_meas.compl fun x hx ↦ by
          simp [Set.indicator_of_notMem hx]
      rw [heq_Ac]
      exact setIntegral_le_integral
        (hind_int.sub (hg_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace g))).norm
        (ae_of_all _ fun _ ↦ abs_nonneg _)
    calc (∫ x, |verticalAvg α₁ L g x - 0| ∂σ₂)
        ≤ ∫ x, |g x - 0| ∂σ₂ := h1
      _ = (μ₁ Aᶜ).toReal⁻¹ * ∫ x in Aᶜ, |g x - 0| ∂μ₁ := h2
      _ ≤ (μ₁ Aᶜ).toReal⁻¹ * ε_g :=
          mul_le_mul_of_nonneg_left (h3.trans hg_err) (inv_nonneg.mpr hAc_rpos.le)
      _ = ε_g / (μ₁ Aᶜ).toReal := by rw [div_eq_inv_mul]
  have hmarkov : ∀ {σ : Measure S₀} [IsProbabilityMeasure σ] {c : ℝ},
      (∫ x, |verticalAvg α₁ L g x - c| ∂σ) ≤ η / 8 →
      σ {x | (1 : ℝ) / 4 ≤ |verticalAvg α₁ L g x - c|} < δ := by
    intro σ _ c hint_le
    have hint_f : Integrable (fun x ↦ |verticalAvg α₁ L g x - c|) σ := by
      refine (integrable_const (1 + |c|)).mono'
        ((measurable_verticalAvg α₁ L hg_cont).sub measurable_const).norm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      simp only [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (abs_verticalAvg_le α₁ hL hg_M x) le_rfl)
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all σ fun x ↦ abs_nonneg (verticalAvg α₁ L g x - c)) hint_f ((1 : ℝ) / 4)
    rw [Measure.real] at hm
    have hreal_le : (σ {x | (1 : ℝ) / 4 ≤ |verticalAvg α₁ L g x - c|}).toReal ≤ η / 2 := by
      linarith
    have hne_top : σ {x | (1 : ℝ) / 4 ≤ |verticalAvg α₁ L g x - c|} ≠ ⊤ := measure_ne_top _ _
    calc σ {x | (1 : ℝ) / 4 ≤ |verticalAvg α₁ L g x - c|}
        = ENNReal.ofReal (σ {x | (1 : ℝ) / 4 ≤ |verticalAvg α₁ L g x - c|}).toReal :=
          (ENNReal.ofReal_toReal hne_top).symm
      _ ≤ ENNReal.ofReal (η / 2) := ENNReal.ofReal_le_ofReal hreal_le
      _ < ENNReal.ofReal η := ENNReal.ofReal_lt_ofReal_iff hη_pos |>.mpr (half_lt_self hη_pos)
      _ < δ := hη_lt
  have hε1 : ε_g / (μ₁ A).toReal ≤ η / 8 := by
    calc ε_g / (μ₁ A).toReal
        ≤ ε_g / m_min := div_le_div_of_nonneg_left hε_g.le hm_pos (min_le_left _ _)
      _ = η / 8 := by simp only [ε_g]; field_simp [hm_pos.ne']
  have hε2 : ε_g / (μ₁ Aᶜ).toReal ≤ η / 8 := by
    calc ε_g / (μ₁ Aᶜ).toReal
        ≤ ε_g / m_min := div_le_div_of_nonneg_left hε_g.le hm_pos (min_le_right _ _)
      _ = η / 8 := by simp only [ε_g]; field_simp [hm_pos.ne']
  constructor
  · refine (measure_mono ?_).trans_lt (hmarkov (σ := σ₁) (c := 1) (hbound₁.trans hε1))
    intro x hx
    change (1 : ℝ) / 4 ≤ |verticalAvg α₁ L g x - 1|
    have hx' : verticalAvg α₁ L g x ≤ 1 - (1 - 0) / 4 := hx
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · refine (measure_mono ?_).trans_lt (hmarkov (σ := σ₂) (c := 0) (hbound₂.trans hε2))
    intro x hx
    change (1 : ℝ) / 4 ≤ |verticalAvg α₁ L g x - 0|
    have hx' : 0 + (1 - 0) / 4 ≤ verticalAvg α₁ L g x := hx
    rw [sub_zero]
    exact le_trans (by linarith) (le_abs_self _)

end Dynamics

end

