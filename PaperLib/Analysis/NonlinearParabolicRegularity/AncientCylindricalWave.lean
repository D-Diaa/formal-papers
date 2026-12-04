module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates

import PaperLib.Analysis.NonlinearParabolicRegularity.BhmHopf
import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalNonlinearIBVP
import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalSchauder
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Existence of Ancient Cylindrical Bistable Traveling Waves

This module proves the Berestycki–Hamel–Matano ancient cylindrical traveling-wave existence theorem
by constructing canonical `[0, 1]`-valued nonlinear cylindrical Neumann IBVP solutions `U_m` on
`[-m - 2, m + 2]` starting from shifted waves `φ(x₁ + c(-m - 2))`, trapping them uniformly with the
ancient Fife–McLeod barriers, applying universal interior-in-time parabolic Schauder smoothing,
extracting a global `C^{2,1}` diagonal limit via Arzelà–Ascoli, and enforcing strict confinement to
`(0, 1)` via the strong parabolic positivity and Hopf principle.

## Main declarations

* `TauCeti.PDE.bhm_ancientCylindricalWave_exists_proved`: proved under standard Lean axioms,
  existence of a strictly
  `(0, 1)`-valued entire classical cylindrical Neumann solution radiating from `(φ, c)` as
  `t → -∞`.
-/

public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped NNReal ContDiff BoundedContinuousFunction Laplacian

namespace TauCeti.PDE

/-! ### Arzelà–Ascoli diagonal jet compactness for uniformly bounded parabolic slabs -/

section AncientCompactness

private lemma restrictHolderL_valueHolderL {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : α ≤ 1) {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    {hab : a < b} (hab' : a' < b') (w : ParabolicC2HolderSpace α E F hab) :
    restrictHolderL ha hb (valueHolderL hα w) = valueHolderL hα (restrictL ha hb hab' w) := by
  ext p
  rw [restrictHolderL_apply, valueHolderL_apply, valueHolderL_apply, restrictL_apply]

/-- Quantitative Arzelà–Ascoli extraction on a compact space from uniform boundedness and a
shared `1/2`-Hölder modulus composed with a continuous map `ι`. -/
private lemma exists_subseq_tendsto_of_bounded_holder {α β X : Type*}
    [TopologicalSpace α] [CompactSpace α] [MetricSpace β] [ProperSpace β] [PseudoMetricSpace X]
    {ι : α → X} (hι : Continuous ι) (F : ℕ → α →ᵇ β) (y₀ : β) {C : ℝ}
    (hbdd : ∀ k x, dist (F k x) y₀ ≤ C)
    (hhol : ∀ k x y, dist (F k x) (F k y) ≤ C * Real.sqrt (dist (ι x) (ι y))) :
    ∃ (G : α →ᵇ β) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ F (φ k)) atTop (𝓝 G) := by
  have heq : Equicontinuous (fun (f : (range F : Set (α →ᵇ β))) (x : α) ↦ f.1 x) := by
    intro x₀
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun x ↦ C * Real.sqrt (dist (ι x₀) (ι x))) ?_ _ ?_
    · have hdist : Tendsto (fun x ↦ dist (ι x₀) (ι x)) (𝓝 x₀) (𝓝 0) := by
        have h := ((continuous_const (y := ι x₀)).dist hι).continuousAt (x := x₀)
        simpa [dist_self] using h.tendsto
      have hsqrt : Tendsto (fun x ↦ Real.sqrt (dist (ι x₀) (ι x))) (𝓝 x₀) (𝓝 0) := by
        have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hdist
        simpa [Function.comp_def, Real.sqrt_zero] using h
      simpa [mul_zero] using tendsto_const_nhds.mul hsqrt
    · refine Eventually.of_forall fun x ⟨f, k, hk⟩ ↦ ?_
      change dist (f x₀) (f x) ≤ C * Real.sqrt (dist (ι x₀) (ι x))
      rw [← hk]
      exact hhol k x₀ x
  have hcomp : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall y₀ C) (isCompact_closedBall y₀ C)
      (range F) (fun f x ⟨k, hk⟩ ↦ by subst hk; exact hbdd k x) heq
  obtain ⟨G, -, φ, hφ, hlim⟩ :=
    hcomp.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨G, φ, hφ, hlim⟩

/-- Abstract Cantor diagonal extraction for a countable family of sequences in metric spaces
whenever every subsequence admits a further convergent subsequence at each level `N`. -/
private lemma exists_diagonal_subseq {X : ℕ → Type*} [∀ N, MetricSpace (X N)]
    (F : ∀ N : ℕ, ℕ → X N)
    (hstep : ∀ N (s : ℕ → ℕ), StrictMono s →
      ∃ (g : X N) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ Tendsto (fun k ↦ F N (s (ψ k))) atTop (𝓝 g)) :
    ∃ (diag : ℕ → ℕ) (G : ∀ N, X N),
      StrictMono diag ∧ ∀ N, Tendsto (fun k ↦ F N (diag k)) atTop (𝓝 (G N)) := by
  let recState : ∀ N : ℕ,
      { s : (ℕ → ℕ) × X N //
          StrictMono s.1 ∧ Tendsto (fun k ↦ F N (s.1 k)) atTop (𝓝 s.2) } :=
    Nat.rec
      (let h0 := hstep 0 id strictMono_id
       ⟨(h0.choose_spec.choose, h0.choose), h0.choose_spec.choose_spec⟩)
      (fun N prev ↦
        let hN := hstep (N + 1) prev.1.1 prev.2.1
        ⟨(prev.1.1 ∘ hN.choose_spec.choose, hN.choose),
          prev.2.1.comp hN.choose_spec.choose_spec.1, hN.choose_spec.choose_spec.2⟩)
  let σ : ℕ → ℕ → ℕ := fun N ↦ (recState N).1.1
  let G : ∀ N, X N := fun N ↦ (recState N).1.2
  have hσ_mono : ∀ N, StrictMono (σ N) := fun N ↦ (recState N).2.1
  have hG_lim : ∀ N, Tendsto (fun k ↦ F N (σ N k)) atTop (𝓝 (G N)) :=
    fun N ↦ (recState N).2.2
  have hσ_succ : ∀ N, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ σ (N + 1) = σ N ∘ ψ := fun N ↦ by
    let hN := hstep (N + 1) (recState N).1.1 (recState N).2.1
    exact ⟨hN.choose_spec.choose, hN.choose_spec.choose_spec.1, rfl⟩
  have hσ_sub : ∀ {N M : ℕ}, N ≤ M →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ σ M = σ N ∘ τ := by
    intro N M hNM
    induction M, hNM using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ M _ ih =>
      obtain ⟨τ, hτ, hEq⟩ := ih
      obtain ⟨ψ, hψ, hS⟩ := hσ_succ M
      exact ⟨τ ∘ ψ, hτ.comp hψ, by rw [hS, hEq]; rfl⟩
  let diag : ℕ → ℕ := fun k ↦ σ k k
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨ψ, hψ, hS⟩ := hσ_succ k
    change σ k k < σ (k + 1) (k + 1)
    rw [hS, Function.comp_apply]
    exact hσ_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) (hψ.id_le (k + 1)))
  refine ⟨diag, G, hdiag_mono, fun N ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (hG_lim N) ε hε
  refine ⟨max N K₀, fun k hk ↦ ?_⟩
  obtain ⟨τ, hτ, hEq⟩ := hσ_sub (le_trans (le_max_left N K₀) hk)
  have hjk : K₀ ≤ τ k := le_trans (le_max_right N K₀) (hk.trans (hτ.id_le k))
  have hdk : diag k = σ N (τ k) := congrFun hEq k
  rw [hdk]
  exact hK₀ (τ k) hjk

/-- Finite-dimensional jet space `(u, D_x u, D_x² u, ∂_t u)` on `ℝⁿ`. -/
private abbrev JetSpace (n : ℕ) :=
  (ℝ × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ×
  ((EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) × ℝ)

private def aBox (N : ℕ) : ℝ := -((N : ℝ) + 2)

private def bBox (N : ℕ) : ℝ := (N : ℝ) + 2

private abbrev tLBox (N : ℕ) : ℝ := aBox N + 1

private lemma habBox (N : ℕ) : aBox N < bBox N := by
  dsimp only [aBox, bBox]; linarith

private lemma htLBox_lt (N : ℕ) : tLBox N < bBox N := by
  dsimp only [tLBox, aBox, bBox]; linarith

private lemma aBox_anti {N m : ℕ} (h : N ≤ m) : aBox m ≤ aBox N := by
  dsimp only [aBox]
  have h' : (N : ℝ) ≤ m := Nat.cast_le.mpr h
  linarith

private lemma bBox_mono {N m : ℕ} (h : N ≤ m) : bBox N ≤ bBox m := by
  dsimp only [bBox]
  have h' : (N : ℝ) ≤ m := Nat.cast_le.mpr h
  linarith

private def boxSet (n N : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Icc (tLBox N) (bBox N) ×ˢ Metric.closedBall 0 ((N : ℝ) + 1)

private lemma isCompact_boxSet (n N : ℕ) : IsCompact (boxSet n N) :=
  isCompact_Icc.prod (isCompact_closedBall 0 _)

private lemma mem_boxSet_of_abs_le {n N : ℕ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (ht : |t| ≤ (N : ℝ) + 1) (hx : ‖x‖ ≤ (N : ℝ) + 1) : (t, x) ∈ boxSet n N := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [tLBox, aBox]; linarith [(abs_le.mp ht).1]
  · dsimp only [bBox]; linarith [(abs_le.mp ht).2]
  · rwa [Metric.mem_closedBall, dist_zero_right]

private lemma mem_boxSet_of_ball {n : ℕ} (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let N : ℕ := Nat.ceil (max |t₀| ‖x₀‖) + 1
    Metric.ball t₀ 1 ×ˢ Metric.ball x₀ 1 ⊆ boxSet n N := by
  intro N ⟨t, x⟩ ⟨ht, hx⟩
  have hceil : max |t₀| ‖x₀‖ ≤ (Nat.ceil (max |t₀| ‖x₀‖) : ℝ) := Nat.le_ceil _
  have ht' : |t| ≤ (N : ℝ) + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have h2 : |t₀| ≤ (Nat.ceil (max |t₀| ‖x₀‖) : ℝ) := (le_max_left _ _).trans hceil
    dsimp only [N]; push_cast; linarith
  have hx' : ‖x‖ ≤ (N : ℝ) + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 : ‖x‖ ≤ ‖x₀‖ + 1 := by linarith [norm_sub_norm_le x x₀]
    have h2 : ‖x₀‖ ≤ (Nat.ceil (max |t₀| ‖x₀‖) : ℝ) :=
      (le_max_right _ _).trans hceil
    dsimp only [N]; push_cast; linarith
  exact mem_boxSet_of_abs_le ht' hx'

private lemma aBox_lt_of_mem_boxSet {n N m : ℕ} (hm : N ≤ m)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ boxSet n N) : aBox m < p.1 := by
  have h1 := hp.1.1
  dsimp only [tLBox] at h1
  linarith [aBox_anti hm]

private lemma le_bBox_of_mem_boxSet {n N m : ℕ} (hm : N ≤ m)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ boxSet n N) : p.1 ≤ bBox m :=
  hp.1.2.trans (bBox_mono hm)

private def jetAt {n : ℕ}
    (U : ∀ m : ℕ,
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox m))
    (m : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ht : t ∈ Icc (aBox m) (bBox m)) : JetSpace n :=
  let q : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m) := slabMk x ⟨t, ht⟩
  ((U m q, spatialFDerivL (U m) q),
   (spatialSecondFDerivL (U m) q, timeDerivL (U m) q))

private lemma jetAt_congr {n : ℕ}
    (U : ∀ m : ℕ,
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox m))
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ht₁ : t ∈ Icc (aBox m₁) (bBox m₁)) (ht₂ : t ∈ Icc (aBox m₂) (bBox m₂)) :
    jetAt U m₁ t x ht₁ = jetAt U m₂ t x ht₂ := by
  subst hm; rfl

private lemma holderSpace_dist_le_sqrt {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : HolderSpace (1 / 2 : ℝ≥0) X Y) (p q : X) :
    dist (f p) (f q) ≤ ‖f‖ * Real.sqrt (dist p q) := by
  have h := (f.holderWith_nnnorm).dist_le p q
  rw [coe_nnNorm] at h
  rw [Real.sqrt_eq_rpow]
  simpa using h

private lemma stationaryDriftOp_eq_of_jet {n : ℕ}
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {vx : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {vxx : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hvx : ∀ y, HasFDerivAt v (vx y) y) (hvxx : ∀ y, HasFDerivAt vx (vxx y) y)
    (x : EuclideanSpace ℝ (Fin n)) :
    stationaryDriftOp k v x =
      -(∑ i : Fin n, vxx x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        vx x (k x) := by
  have hlap : Δ v x =
      ∑ i : Fin n, vxx x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.iteratedFDeriv_two_apply,
      show fderiv ℝ v = vx from funext fun y ↦ (hvx y).fderiv,
      (hvxx x).fderiv, EuclideanSpace.basisFun_apply]
    simp
  have hgrad : inner ℝ (k x) (gradient v x) = vx x (k x) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, (hvx x).fderiv]
  rw [stationaryDriftOp_def]
  dsimp only
  rw [hlap, hgrad]

private lemma contDiff_two_of_jet {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {vx : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {vxx : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hvx : ∀ y, HasFDerivAt v (vx y) y) (hvxx : ∀ y, HasFDerivAt vx (vxx y) y)
    (hvxx_cont : Continuous vxx) : ContDiff ℝ 2 v := by
  refine (contDiff_succ_iff_hasFDerivAt (n := 1)).2 ⟨vx, ?_, hvx⟩
  exact (contDiff_succ_iff_hasFDerivAt (n := 0)).2 ⟨vxx, contDiff_zero.2 hvxx_cont, hvxx⟩

/-- Continuous embedding of a compact box `boxSet n N` into the parabolic slab
`[tLBox N, bBox N]`. -/
private def boxSlabMap (n N : ℕ) (p : boxSet n N) :
    slab (E := EuclideanSpace ℝ (Fin n)) (tLBox N) (bBox N) :=
  slabMk p.1.2 ⟨p.1.1, p.2.1⟩

private lemma continuous_boxSlabMap (n N : ℕ) : Continuous (boxSlabMap n N) :=
  continuous_slabMk.comp ((continuous_snd.comp continuous_subtype_val).prodMk
    ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.1))

private lemma norm_jet_components_le {n N : ℕ} {C_univ : ℝ} (hC_pos : 0 < C_univ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (htLBox_lt N))
    (hw : ‖w‖ ≤ C_univ) :
    ‖valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) w‖ ≤ 24 * C_univ ∧
    ‖spatialFDerivHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) w‖ ≤ 24 * C_univ ∧
    ‖spatialSecondFDerivL w‖ ≤ 24 * C_univ ∧
    ‖timeDerivL w‖ ≤ 24 * C_univ := by
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have h12 := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα w
  have hv_nn : 0 ≤ ‖valueHolderL hα w‖ := norm_nonneg _
  have hvx_nn : 0 ≤ ‖spatialFDerivHolderL hα w‖ := norm_nonneg _
  have h3 := norm_spatialSecondFDerivL_le w
  have h4 := norm_timeDerivL_le w
  exact ⟨by linarith only [h12, hvx_nn, hw], by linarith only [h12, hv_nn, hw],
    by linarith only [h3, hw, hC_pos], by linarith only [h4, hw, hC_pos]⟩

/-- Package the `C^{2,1}` jet of a slab function `w` on `[tLBox N, bBox N]` as a bounded
continuous function on the compact box `boxSet n N`. -/
private def jetBCFOfSlab {n N : ℕ} {C_univ : ℝ} (hC_pos : 0 < C_univ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (htLBox_lt N))
    (hw : ‖w‖ ≤ C_univ) : boxSet n N →ᵇ JetSpace n :=
  let hcomp := norm_jet_components_le hC_pos w hw
  let hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ ((valueL w (boxSlabMap n N p), spatialFDerivL w (boxSlabMap n N p)),
      (spatialSecondFDerivL w (boxSlabMap n N p), timeDerivL w (boxSlabMap n N p))))
    ((((valueL w).continuous.comp (continuous_boxSlabMap n N)).prodMk
      ((spatialFDerivL w).continuous.comp (continuous_boxSlabMap n N))).prodMk
      (((spatialSecondFDerivL w).continuous.comp (continuous_boxSlabMap n N)).prodMk
        ((timeDerivL w).continuous.comp (continuous_boxSlabMap n N))))
    (24 * C_univ)
    (fun p ↦ max_le
      (max_le
        (by simpa only [valueL_apply, valueHolderL_apply] using
          ((valueHolderL hα w).norm_apply_le (boxSlabMap n N p)).trans hcomp.1)
        (by simpa only [spatialFDerivHolderL_apply] using
          ((spatialFDerivHolderL hα w).norm_apply_le (boxSlabMap n N p)).trans hcomp.2.1))
      (max_le
        (((spatialSecondFDerivL w).norm_apply_le (boxSlabMap n N p)).trans hcomp.2.2.1)
        (((timeDerivL w).norm_apply_le (boxSlabMap n N p)).trans hcomp.2.2.2)))

private lemma jetBCFOfSlab_apply {n N : ℕ} {C_univ : ℝ} (hC_pos : 0 < C_univ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (htLBox_lt N))
    (hw : ‖w‖ ≤ C_univ) (p : boxSet n N) :
    jetBCFOfSlab hC_pos w hw p =
      ((w (boxSlabMap n N p), spatialFDerivL w (boxSlabMap n N p)),
       (spatialSecondFDerivL w (boxSlabMap n N p), timeDerivL w (boxSlabMap n N p))) := by
  change ((valueL w (boxSlabMap n N p), spatialFDerivL w (boxSlabMap n N p)),
    (spatialSecondFDerivL w (boxSlabMap n N p), timeDerivL w (boxSlabMap n N p))) = _
  rw [valueL_apply]

private lemma dist_jetBCFOfSlab_zero_le {n N : ℕ} {C_univ : ℝ} (hC_pos : 0 < C_univ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (htLBox_lt N))
    (hw : ‖w‖ ≤ C_univ) (p : boxSet n N) :
    dist (jetBCFOfSlab hC_pos w hw p) 0 ≤ 24 * C_univ := by
  have hcomp := norm_jet_components_le hC_pos w hw
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  rw [dist_zero_right, jetBCFOfSlab_apply]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · simpa only [valueHolderL_apply] using
      ((valueHolderL hα w).norm_apply_le (boxSlabMap n N p)).trans hcomp.1
  · simpa only [spatialFDerivHolderL_apply] using
      ((spatialFDerivHolderL hα w).norm_apply_le (boxSlabMap n N p)).trans hcomp.2.1
  · exact ((spatialSecondFDerivL w).norm_apply_le (boxSlabMap n N p)).trans hcomp.2.2.1
  · exact ((timeDerivL w).norm_apply_le (boxSlabMap n N p)).trans hcomp.2.2.2

private lemma dist_jetBCFOfSlab_le_sqrt {n N : ℕ} {C_univ : ℝ} (hC_pos : 0 < C_univ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (htLBox_lt N))
    (hw : ‖w‖ ≤ C_univ) (p q : boxSet n N) :
    dist (jetBCFOfSlab hC_pos w hw p) (jetBCFOfSlab hC_pos w hw q) ≤
      24 * C_univ * Real.sqrt (dist (boxSlabMap n N p) (boxSlabMap n N q)) := by
  have hcomp := norm_jet_components_le hC_pos w hw
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hsq : 0 ≤ Real.sqrt (dist (boxSlabMap n N p) (boxSlabMap n N q)) := Real.sqrt_nonneg _
  rw [jetBCFOfSlab_apply, jetBCFOfSlab_apply]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · simpa only [valueHolderL_apply] using
      (holderSpace_dist_le_sqrt (valueHolderL hα w) (boxSlabMap n N p) (boxSlabMap n N q)).trans
        (mul_le_mul_of_nonneg_right hcomp.1 hsq)
  · simpa only [spatialFDerivHolderL_apply] using
      (holderSpace_dist_le_sqrt (spatialFDerivHolderL hα w)
        (boxSlabMap n N p) (boxSlabMap n N q)).trans
        (mul_le_mul_of_nonneg_right hcomp.2.1 hsq)
  · exact (holderSpace_dist_le_sqrt (spatialSecondFDerivL w)
      (boxSlabMap n N p) (boxSlabMap n N q)).trans
      (mul_le_mul_of_nonneg_right hcomp.2.2.1 hsq)
  · exact (holderSpace_dist_le_sqrt (timeDerivL w)
      (boxSlabMap n N p) (boxSlabMap n N q)).trans
      (mul_le_mul_of_nonneg_right hcomp.2.2.2 hsq)

private lemma jetBCFOfSlab_restrict_eq_jetAt {n N m : ℕ} {C_univ : ℝ} (hC_pos : 0 < C_univ)
    (U : ∀ k : ℕ,
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox k))
    (hm : N ≤ m)
    (ha : aBox m ≤ tLBox N) (hb : bBox N ≤ bBox m)
    (hw : ‖restrictL ha hb (htLBox_lt N) (U m)‖ ≤ C_univ) (p : boxSet n N) :
    jetBCFOfSlab hC_pos (restrictL ha hb (htLBox_lt N) (U m)) hw p =
      jetAt U m p.1.1 p.1.2
        ⟨(aBox_lt_of_mem_boxSet hm p.2).le, le_bBox_of_mem_boxSet hm p.2⟩ := by
  rw [jetBCFOfSlab_apply]
  dsimp only [boxSlabMap, jetAt]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · rw [restrictL_apply, inclusion_slabMk]
  · rw [spatialFDerivL_restrictL, inclusion_slabMk]
  · rw [spatialSecondFDerivL_restrictL, inclusion_slabMk]
  · rw [timeDerivL_restrictL, inclusion_slabMk]

/-- Step 1 of diagonal compactness: extract a diagonal subsequence `diag` and continuous global
jet field `Jlim` to which the jets of `U (max (diag k) N)` converge uniformly on every box
`boxSet n N`. -/
private lemma exists_diagonal_jet_on_boxes {n : ℕ} {C_univ : ℝ} (hC_pos : 0 < C_univ)
    (U : ∀ m : ℕ,
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox m))
    (hU_bound : ∀ N m (hm : N ≤ m),
      ‖restrictL (show aBox m ≤ tLBox N by dsimp only [tLBox]; linarith [aBox_anti hm])
        (bBox_mono hm) (htLBox_lt N) (U m)‖ ≤ C_univ) :
    ∃ (diag : ℕ → ℕ) (Jlim : ℝ → EuclideanSpace ℝ (Fin n) → JetSpace n),
      StrictMono diag ∧
      Continuous (Function.uncurry Jlim) ∧
      ∀ N, ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ p : boxSet n N,
        dist (Jlim p.1.1 p.1.2)
          (jetAt U (max (diag k) N) p.1.1 p.1.2
            ⟨(aBox_lt_of_mem_boxSet (le_max_right _ _) p.2).le,
             le_bBox_of_mem_boxSet (le_max_right _ _) p.2⟩) < ε := by
  let W : ∀ N m : ℕ, ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ
      (htLBox_lt N) := fun N m ↦
    restrictL (show aBox (max m N) ≤ tLBox N by
        dsimp only [tLBox]; linarith [aBox_anti (le_max_right m N)])
      (bBox_mono (le_max_right m N)) (htLBox_lt N) (U (max m N))
  have hW_norm : ∀ N m, ‖W N m‖ ≤ C_univ := fun N m ↦ by
    have h := hU_bound N (max m N) (le_max_right m N)
    linarith only [h]
  let J : ∀ N : ℕ, ℕ → boxSet n N →ᵇ JetSpace n := fun N m ↦
    jetBCFOfSlab hC_pos (W N m) (hW_norm N m)
  obtain ⟨diag, G, hdiag_mono, hdiag_lim⟩ :=
    exists_diagonal_subseq (X := fun N ↦ boxSet n N →ᵇ JetSpace n) J fun N s _ ↦
      @exists_subseq_tendsto_of_bounded_holder (boxSet n N) (JetSpace n) _
        _ (isCompact_iff_compactSpace.mp (isCompact_boxSet n N)) _ _ _
        (boxSlabMap n N) (continuous_boxSlabMap n N) (fun k ↦ J N (s k)) 0 (24 * C_univ)
        (fun k p ↦ dist_jetBCFOfSlab_zero_le hC_pos (W N (s k)) (hW_norm N (s k)) p)
        (fun k p q ↦ dist_jetBCFOfSlab_le_sqrt hC_pos (W N (s k)) (hW_norm N (s k)) p q)
  have hJ_eq_U : ∀ N m (p : boxSet n N),
      J N m p = jetAt U (max m N) p.1.1 p.1.2
        ⟨(aBox_lt_of_mem_boxSet (le_max_right m N) p.2).le,
         le_bBox_of_mem_boxSet (le_max_right m N) p.2⟩ := fun N m p ↦ by
    dsimp only [J, W]
    exact jetBCFOfSlab_restrict_eq_jetAt hC_pos U (le_max_right m N)
      (show aBox (max m N) ≤ tLBox N by dsimp only [tLBox]; linarith [aBox_anti (le_max_right m N)])
      (bBox_mono (le_max_right m N)) (hU_bound N (max m N) (le_max_right m N)) p
  have hG_compat : ∀ N₁ N₂ (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
      (h₁ : (t, x) ∈ boxSet n N₁) (h₂ : (t, x) ∈ boxSet n N₂),
      G N₁ ⟨(t, x), h₁⟩ = G N₂ ⟨(t, x), h₂⟩ := fun N₁ N₂ t x h₁ h₂ ↦ by
    have ht1 : Tendsto (fun k ↦ J N₁ (diag k) ⟨(t, x), h₁⟩) atTop
        (𝓝 (G N₁ ⟨(t, x), h₁⟩)) := by
      have h := ((BoundedContinuousFunction.evalCLM ℝ
          (⟨(t, x), h₁⟩ : boxSet n N₁)).continuous.tendsto (G N₁)).comp (hdiag_lim N₁)
      simpa only [Function.comp_def, BoundedContinuousFunction.evalCLM_apply] using h
    have ht2 : Tendsto (fun k ↦ J N₂ (diag k) ⟨(t, x), h₂⟩) atTop
        (𝓝 (G N₂ ⟨(t, x), h₂⟩)) := by
      have h := ((BoundedContinuousFunction.evalCLM ℝ
          (⟨(t, x), h₂⟩ : boxSet n N₂)).continuous.tendsto (G N₂)).comp (hdiag_lim N₂)
      simpa only [Function.comp_def, BoundedContinuousFunction.evalCLM_apply] using h
    refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
    filter_upwards [eventually_ge_atTop (max N₁ N₂)] with k hk
    have hdk1 : N₁ ≤ diag k := (le_trans (le_max_left N₁ N₂) hk).trans (hdiag_mono.id_le k)
    have hdk2 : N₂ ≤ diag k := (le_trans (le_max_right N₁ N₂) hk).trans (hdiag_mono.id_le k)
    rw [hJ_eq_U N₁ (diag k) ⟨(t, x), h₁⟩, hJ_eq_U N₂ (diag k) ⟨(t, x), h₂⟩]
    exact jetAt_congr U (by rw [max_eq_left hdk1, max_eq_left hdk2]) t x _ _
  let Nof : ℝ → EuclideanSpace ℝ (Fin n) → ℕ := fun t x ↦ Nat.ceil (max |t| ‖x‖)
  have hmem_Nof : ∀ t x, (t, x) ∈ boxSet n (Nof t x) := fun t x ↦
    mem_boxSet_of_abs_le
      ((le_max_left |t| ‖x‖).trans ((Nat.le_ceil _).trans (by linarith)))
      ((le_max_right |t| ‖x‖).trans ((Nat.le_ceil _).trans (by linarith)))
  let Jlim : ℝ → EuclideanSpace ℝ (Fin n) → JetSpace n :=
    fun t x ↦ G (Nof t x) ⟨(t, x), hmem_Nof t x⟩
  have hJlim_eq : ∀ N (p : boxSet n N), Jlim p.1.1 p.1.2 = G N p := fun N p ↦
    hG_compat (Nof p.1.1 p.1.2) N p.1.1 p.1.2 (hmem_Nof p.1.1 p.1.2) p.2
  have hJlim_cont : Continuous (Function.uncurry Jlim) := by
    rw [continuous_iff_continuousAt]
    intro ⟨t₀, x₀⟩
    let N : ℕ := Nat.ceil (max |t₀| ‖x₀‖) + 1
    have hball_sub : Metric.ball t₀ 1 ×ˢ Metric.ball x₀ 1 ⊆ boxSet n N :=
      mem_boxSet_of_ball t₀ x₀
    have hmem : (t₀, x₀) ∈ boxSet n N :=
      hball_sub ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩
    have hnhds : boxSet n N ∈ 𝓝 (t₀, x₀) :=
      Filter.mem_of_superset
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩)
        hball_sub
    have hcontOn : ContinuousOn (Function.uncurry Jlim) (boxSet n N) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Set.domRestrict (boxSet n N) (Function.uncurry Jlim) = fun p ↦ G N p :=
        funext fun p ↦ hJlim_eq N p
      rw [hEq]
      exact (G N).continuous
    exact (hcontOn (t₀, x₀) hmem).continuousAt hnhds
  refine ⟨diag, Jlim, hdiag_mono, hJlim_cont, fun N ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hdiag_lim N) ε hε
  refine ⟨K, fun k hk p ↦ ?_⟩
  rw [← hJ_eq_U N (diag k) p, hJlim_eq N p, dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist p).trans_lt (hK k hk)

/-- Diagonal Arzelà–Ascoli extraction of a global `C^{2,1}` limit from a family `U m` of
`ParabolicC2HolderSpace (1/2)` functions on `[aBox m, bBox m]` whose restrictions to
`[tLBox N, bBox N]` (`m ≥ N`) are bounded uniformly by `C_univ`. -/
private lemma exists_entire_jet_limit {n : ℕ} {C_univ : ℝ} (hC_pos : 0 < C_univ)
    (U : ∀ m : ℕ,
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox m))
    (hU_bound : ∀ N m (hm : N ≤ m),
      ‖restrictL (show aBox m ≤ tLBox N by dsimp only [tLBox]; linarith [aBox_anti hm])
        (bBox_mono hm) (htLBox_lt N) (U m)‖ ≤ C_univ) :
    ∃ (diag : ℕ → ℕ)
      (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
      (ux : ℝ → EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (uxx : ℝ → EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono diag ∧
      Continuous (Function.uncurry u) ∧
      (∀ t x, HasDerivAt (fun s ↦ u s x) (ut t x) t) ∧
      (∀ t x, HasFDerivAt (u t) (ux t x) x) ∧
      (∀ t x, HasFDerivAt (ux t) (uxx t x) x) ∧
      (∀ t, ContDiff ℝ 2 (u t)) ∧
      ∀ N (p : boxSet n N),
        Tendsto (fun k ↦
          jetAt U (max (diag k) N) p.1.1 p.1.2
            ⟨(aBox_lt_of_mem_boxSet (le_max_right _ _) p.2).le,
             le_bBox_of_mem_boxSet (le_max_right _ _) p.2⟩)
          atTop
          (𝓝 ((u p.1.1 p.1.2, ux p.1.1 p.1.2), (uxx p.1.1 p.1.2, ut p.1.1 p.1.2))) := by
  obtain ⟨diag, Jlim, hdiag_mono, hJlim_cont, hJ_unif⟩ :=
    exists_diagonal_jet_on_boxes hC_pos U hU_bound
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ (Jlim t x).1.1
  let ux : ℝ → EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun t x ↦ (Jlim t x).1.2
  let uxx : ℝ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun t x ↦ (Jlim t x).2.1
  let ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ (Jlim t x).2.2
  have hu_cont : Continuous (Function.uncurry u) :=
    continuous_fst.comp (continuous_fst.comp hJlim_cont)
  have huxx_cont : ∀ t, Continuous (uxx t) := fun t ↦
    (continuous_fst.comp (continuous_snd.comp hJlim_cont)).comp
      (continuous_const.prodMk continuous_id)
  have hpt_jet : ∀ N (p : boxSet n N),
      Tendsto (fun k ↦
        jetAt U (max (diag k) N) p.1.1 p.1.2
          ⟨(aBox_lt_of_mem_boxSet (le_max_right _ _) p.2).le,
           le_bBox_of_mem_boxSet (le_max_right _ _) p.2⟩)
        atTop (𝓝 ((u p.1.1 p.1.2, ux p.1.1 p.1.2), (uxx p.1.1 p.1.2, ut p.1.1 p.1.2))) := by
    intro N p
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hJ_unif N ε hε
    exact ⟨K, fun k hk ↦ by rw [dist_comm]; exact hK k hk p⟩
  have hut_deriv : ∀ t₀ x₀, HasDerivAt (fun s ↦ u s x₀) (ut t₀ x₀) t₀ := by
    intro t₀ x₀
    let N : ℕ := Nat.ceil (max |t₀| ‖x₀‖) + 1
    have hsub : ∀ s ∈ Metric.ball t₀ 1, (s, x₀) ∈ boxSet n N := fun s hs ↦
      mem_boxSet_of_ball t₀ x₀ ⟨hs, Metric.mem_ball_self zero_lt_one⟩
    let fk : ℕ → ℝ → ℝ := fun k s ↦ parabolicC2TimeRightExt (U (max (diag k) N)) s x₀
    let fk' : ℕ → ℝ → ℝ := fun k s ↦ deriv (fk k) s
    refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fk) (f' := fk')
      (g := fun s ↦ u s x₀) (g' := fun s ↦ ut s x₀)
      Metric.isOpen_ball ?_ ?_ ?_ (Metric.mem_ball_self zero_lt_one)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := hJ_unif N ε hε
      filter_upwards [eventually_ge_atTop K] with k hk s hs
      have hmem := hsub s hs
      have hm : N ≤ max (diag k) N := le_max_right _ _
      have hsIoc : s ∈ Ioc (aBox (max (diag k) N)) (bBox (max (diag k) N)) :=
        ⟨aBox_lt_of_mem_boxSet hm hmem, le_bBox_of_mem_boxSet hm hmem⟩
      have hd := hasDerivAt_parabolicC2TimeRightExt (U (max (diag k) N)) hsIoc x₀
      have hfk'_eq : fk' k s =
          (jetAt U (max (diag k) N) s x₀ ⟨hsIoc.1.le, hsIoc.2⟩).2.2 := hd.deriv
      rw [hfk'_eq]
      exact (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt
        (hK k hk ⟨(s, x₀), hmem⟩)
    · refine Eventually.of_forall fun k s hs ↦ ?_
      have hmem := hsub s hs
      have hm : N ≤ max (diag k) N := le_max_right _ _
      have hsIoc : s ∈ Ioc (aBox (max (diag k) N)) (bBox (max (diag k) N)) :=
        ⟨aBox_lt_of_mem_boxSet hm hmem, le_bBox_of_mem_boxSet hm hmem⟩
      have hd := hasDerivAt_parabolicC2TimeRightExt (U (max (diag k) N)) hsIoc x₀
      have hfk'_eq : fk' k s =
          timeDerivL (U (max (diag k) N)) (slabMk x₀ ⟨s, Ioc_subset_Icc_self hsIoc⟩) := hd.deriv
      rw [hfk'_eq]
      exact hd
    · intro s hs
      have hmem := hsub s hs
      have hpt := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp
        (hpt_jet N ⟨(s, x₀), hmem⟩)
      refine hpt.congr fun k ↦ ?_
      have hm : N ≤ max (diag k) N := le_max_right _ _
      dsimp only [fk, jetAt, Function.comp_def]
      rw [parabolicC2TimeRightExt_of_mem_Icc (U (max (diag k) N))
        ⟨(aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩ x₀]
  have hux_deriv : ∀ t₀ x₀, HasFDerivAt (u t₀) (ux t₀ x₀) x₀ := by
    intro t₀ x₀
    let N : ℕ := Nat.ceil (max |t₀| ‖x₀‖) + 1
    have hsub : ∀ y ∈ Metric.ball x₀ 1, (t₀, y) ∈ boxSet n N := fun y hy ↦
      mem_boxSet_of_ball t₀ x₀ ⟨Metric.mem_ball_self zero_lt_one, hy⟩
    have ht0_mem : ∀ k, t₀ ∈ Icc (aBox (max (diag k) N)) (bBox (max (diag k) N)) := by
      intro k
      have hmem := hsub x₀ (Metric.mem_ball_self zero_lt_one)
      have hm : N ≤ max (diag k) N := le_max_right _ _
      exact ⟨(aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
    let fk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun k y ↦ U (max (diag k) N) (slabMk y ⟨t₀, ht0_mem k⟩)
    let fk' : ℕ → EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      fun k y ↦ spatialFDerivL (U (max (diag k) N)) (slabMk y ⟨t₀, ht0_mem k⟩)
    refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fk) (f' := fk')
      Metric.isOpen_ball ?_ ?_ ?_ (Metric.mem_ball_self zero_lt_one)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := hJ_unif N ε hε
      filter_upwards [eventually_ge_atTop K] with k hk y hy
      have hmem := hsub y hy
      have h12 : dist (ux t₀ y) (fk' k y) ≤
          dist (Jlim t₀ y) (jetAt U (max (diag k) N) t₀ y
            ⟨(aBox_lt_of_mem_boxSet (le_max_right _ _) hmem).le,
             le_bBox_of_mem_boxSet (le_max_right _ _) hmem⟩) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      exact h12.trans_lt (hK k hk ⟨(t₀, y), hmem⟩)
    · intro k y _
      exact (U (max (diag k) N)).hasSpatialFDerivAt ⟨t₀, ht0_mem k⟩ y
    · intro y hy
      have hmem := hsub y hy
      exact (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp
        (hpt_jet N ⟨(t₀, y), hmem⟩)
  have huxx_deriv : ∀ t₀ x₀, HasFDerivAt (ux t₀) (uxx t₀ x₀) x₀ := by
    intro t₀ x₀
    let N : ℕ := Nat.ceil (max |t₀| ‖x₀‖) + 1
    have hsub : ∀ y ∈ Metric.ball x₀ 1, (t₀, y) ∈ boxSet n N := fun y hy ↦
      mem_boxSet_of_ball t₀ x₀ ⟨Metric.mem_ball_self zero_lt_one, hy⟩
    have ht0_mem : ∀ k, t₀ ∈ Icc (aBox (max (diag k) N)) (bBox (max (diag k) N)) := by
      intro k
      have hmem := hsub x₀ (Metric.mem_ball_self zero_lt_one)
      have hm : N ≤ max (diag k) N := le_max_right _ _
      exact ⟨(aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
    let fk : ℕ → EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      fun k y ↦ spatialFDerivL (U (max (diag k) N)) (slabMk y ⟨t₀, ht0_mem k⟩)
    let fk' : ℕ → EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      fun k y ↦ spatialSecondFDerivL (U (max (diag k) N)) (slabMk y ⟨t₀, ht0_mem k⟩)
    refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fk) (f' := fk')
      Metric.isOpen_ball ?_ ?_ ?_ (Metric.mem_ball_self zero_lt_one)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := hJ_unif N ε hε
      filter_upwards [eventually_ge_atTop K] with k hk y hy
      have hmem := hsub y hy
      have h21 : dist (uxx t₀ y) (fk' k y) ≤
          dist (Jlim t₀ y) (jetAt U (max (diag k) N) t₀ y
            ⟨(aBox_lt_of_mem_boxSet (le_max_right _ _) hmem).le,
             le_bBox_of_mem_boxSet (le_max_right _ _) hmem⟩) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      exact h21.trans_lt (hK k hk ⟨(t₀, y), hmem⟩)
    · intro k y _
      exact (U (max (diag k) N)).hasSpatialSecondFDerivAt ⟨t₀, ht0_mem k⟩ y
    · intro y hy
      have hmem := hsub y hy
      exact (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp
        (hpt_jet N ⟨(t₀, y), hmem⟩)
  exact ⟨diag, u, ux, uxx, ut, hdiag_mono, hu_cont, hut_deriv, hux_deriv, huxx_deriv,
    fun t ↦ contDiff_two_of_jet (hux_deriv t) (huxx_deriv t) (huxx_cont t), hpt_jet⟩

end AncientCompactness

/-! ### Backward Fife–McLeod radiation and strong positivity confinement -/

section AncientRadiationAndHopf

/-- Passing the ancient Fife–McLeod barriers to the diagonal limit yields uniform backward
radiation `RadiatesFromWaveAtBot Ω φ c u`. -/
private lemma radiatesFromWaveAtBot_of_fifeMcLeod
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ_bdd : IsSmoothBoundedDomain Ω) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀)
    (U : ∀ m : ℕ,
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox m))
    (hU_Icc : ∀ m (p : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m)),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → U m p ∈ Icc (0 : ℝ) 1)
    (hU_pde : ∀ m (p : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m)),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
          (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          0 (habBox m) (U m) p = f (U m p))
    (hU_init : ∀ m, ∀ x ∈ closure (cylDomain Ω),
      U m (slabMk x ⟨aBox m, left_mem_Icc.mpr (habBox m).le⟩) = φ (axialCoord x + c * aBox m))
    (hU_neu : ∀ m (t : Icc (aBox m) (bBox m)),
      HasHomogLateralNeumann Ω (fun x ↦ U m (slabMk x t)))
    {diag : ℕ → ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hpt_u : ∀ N (p : boxSet n N),
      Tendsto (fun j ↦
        U (max (diag j) N)
          (slabMk p.1.2 ⟨p.1.1, (aBox_lt_of_mem_boxSet (le_max_right _ _) p.2).le,
            le_bBox_of_mem_boxSet (le_max_right _ _) p.2⟩))
        atTop (𝓝 (u p.1.1 p.1.2))) :
    RadiatesFromWaveAtBot Ω φ c u := by
  have hn0 : 0 < n := by omega
  obtain ⟨-, hφ_d, -, -, -, -, -, -⟩ := isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨-, ⟨M₁, hM₁_pos, hφ'_bdd⟩, -, -, -⟩ := wave_regularity_and_tail_bounds hf hφ
  obtain ⟨T₀, α_fm, B_fm, hT₀_le, hα_pos, hB_pos, hFM⟩ :=
    exists_ancient_fifeMcLeod_barriers hn hΩ_bdd hf hφ hk
  have hφ_lip : ∀ z₁ z₂ : ℝ, |φ z₁ - φ z₂| ≤ M₁ * |z₁ - z₂| := by
    intro z₁ z₂
    let K₁ : ℝ≥0 := ⟨M₁, hM₁_pos.le⟩
    have hl : LipschitzWith K₁ φ := lipschitzWith_of_nnNorm_deriv_le hφ_d fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (hφ'_bdd z).1]
      exact (hφ'_bdd z).2
    have h := hl.dist_le_mul z₁ z₂
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  have hu_fm : ∀ t ≤ T₀, ∀ x ∈ closure (cylDomain Ω),
      |u t x - φ (axialCoord x + c * t)| ≤ (M₁ * B_fm + 1) * Real.exp (α_fm * t) := by
    intro t htT₀ x hx
    let N : ℕ := Nat.ceil (max |t| ‖x‖ + |T₀|) + 1
    have hceil : max |t| ‖x‖ + |T₀| ≤ (Nat.ceil (max |t| ‖x‖ + |T₀|) : ℝ) :=
      Nat.le_ceil _
    have hmem : (t, x) ∈ boxSet n N := by
      have hT₀_nn : 0 ≤ |T₀| := abs_nonneg T₀
      refine mem_boxSet_of_abs_le ?_ ?_
      · have h1 : |t| ≤ max |t| ‖x‖ := le_max_left _ _
        dsimp only [N]; push_cast; linarith
      · have h1 : ‖x‖ ≤ max |t| ‖x‖ := le_max_right _ _
        dsimp only [N]; push_cast; linarith
    have haN_lt : aBox N < T₀ := by
      have h1 : 0 ≤ max |t| ‖x‖ := le_trans (abs_nonneg t) (le_max_left _ _)
      have h2 : -T₀ ≤ |T₀| := neg_le_abs T₀
      dsimp only [aBox, N]; push_cast; linarith
    have htrap_j : ∀ j : ℕ,
        let m := max (diag j) N
        let hm : N ≤ m := le_max_right _ _
        let q : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m) :=
          slabMk x ⟨t, (aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
        φ (axialCoord x + c * t - B_fm * Real.exp (α_fm * t)) - Real.exp (α_fm * t) ≤ U m q ∧
        U m q ≤ φ (axialCoord x + c * t + B_fm * Real.exp (α_fm * t)) +
          Real.exp (α_fm * t) := by
      intro j
      let m := max (diag j) N
      have hm : N ≤ m := le_max_right _ _
      have ham_lt : aBox m < T₀ := (aBox_anti hm).trans_lt haN_lt
      have hT₀_le_bm : T₀ ≤ bBox m := by dsimp only [bBox]; linarith
      have hIcc_sub : Icc (aBox m) T₀ ⊆ Icc (aBox m) (bBox m) :=
        Icc_subset_Icc_right hT₀_le_bm
      have hIoc_sub : Ioc (aBox m) T₀ ⊆ Ioc (aBox m) (bBox m) :=
        Ioc_subset_Ioc_right hT₀_le_bm
      have hbar := hFM ham_lt (u := parabolicC2TimeRightExt (U m))
        ((continuousOn_parabolicC2TimeRightExt (U m)).mono
          (Set.prod_mono hIcc_sub (subset_univ _)))
        (fun s hs y hy ↦ by
          rw [parabolicC2TimeRightExt_of_mem_Icc (U m) (hIcc_sub hs) y]
          exact hU_Icc m _ (by simpa [space_slabMk] using hy))
        (fun s hs y _ ↦ differentiableAt_parabolicC2TimeRightExt (U m) (hIoc_sub hs) y)
        (fun s hs y _ ↦ contDiffAt_one_parabolicC2TimeRightExt (U m)
          (Ioc_subset_Icc_self (hIoc_sub hs)) y)
        (fun s hs y _ ↦ contDiffAt_parabolicC2TimeRightExt (U m)
          (Ioc_subset_Icc_self (hIoc_sub hs)) y)
        (fun y hy ↦ by
          rw [parabolicC2TimeRightExt_of_mem_Icc (U m) (left_mem_Icc.mpr (habBox m).le) y,
            hU_init m y hy])
        (fun s hs y hy ↦ by
          have hy_cl : y ∈ closure (cylDomain Ω) := subset_closure hy
          have h1 := pde_parabolicC2TimeRightExt_eq_cylParabolicOpL hn0 A hk 0 (habBox m) (U m)
            (hIoc_sub hs) hy_cl
          rw [zero_mul, add_zero, hU_pde m _ (by simpa [space_slabMk] using hy_cl)] at h1
          rwa [parabolicC2TimeRightExt_of_mem_Icc (U m) (Ioc_subset_Icc_self (hIoc_sub hs)) y])
        (fun s hs y hy ν' hν ↦
          neumann_parabolicC2TimeRightExt (U m) (Ioc_subset_Icc_self (hIoc_sub hs))
            (hU_neu m ⟨s, Ioc_subset_Icc_self (hIoc_sub hs)⟩) hy hν)
        t ⟨(aBox_lt_of_mem_boxSet hm hmem).le, htT₀⟩ x hx
      rw [parabolicC2TimeRightExt_of_mem_Icc (U m)
        ⟨(aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩ x] at hbar
      exact hbar
    have hlow : φ (axialCoord x + c * t - B_fm * Real.exp (α_fm * t)) - Real.exp (α_fm * t) ≤
        u t x :=
      ge_of_tendsto (hpt_u N ⟨(t, x), hmem⟩) (Eventually.of_forall fun j ↦ (htrap_j j).1)
    have hhi : u t x ≤
        φ (axialCoord x + c * t + B_fm * Real.exp (α_fm * t)) + Real.exp (α_fm * t) :=
      le_of_tendsto (hpt_u N ⟨(t, x), hmem⟩) (Eventually.of_forall fun j ↦ (htrap_j j).2)
    have hd_lo : |φ (axialCoord x + c * t - B_fm * Real.exp (α_fm * t)) -
        φ (axialCoord x + c * t)| ≤ M₁ * (B_fm * Real.exp (α_fm * t)) := by
      have h1 := hφ_lip (axialCoord x + c * t - B_fm * Real.exp (α_fm * t)) (axialCoord x + c * t)
      have h2 : |axialCoord x + c * t - B_fm * Real.exp (α_fm * t) - (axialCoord x + c * t)| =
          B_fm * Real.exp (α_fm * t) := by
        rw [show axialCoord x + c * t - B_fm * Real.exp (α_fm * t) - (axialCoord x + c * t) =
            -(B_fm * Real.exp (α_fm * t)) by ring,
          abs_neg, abs_of_pos (mul_pos hB_pos (Real.exp_pos _))]
      rwa [h2] at h1
    have hd_hi : |φ (axialCoord x + c * t + B_fm * Real.exp (α_fm * t)) -
        φ (axialCoord x + c * t)| ≤ M₁ * (B_fm * Real.exp (α_fm * t)) := by
      have h1 := hφ_lip (axialCoord x + c * t + B_fm * Real.exp (α_fm * t)) (axialCoord x + c * t)
      have h2 : |axialCoord x + c * t + B_fm * Real.exp (α_fm * t) - (axialCoord x + c * t)| =
          B_fm * Real.exp (α_fm * t) := by
        rw [show axialCoord x + c * t + B_fm * Real.exp (α_fm * t) - (axialCoord x + c * t) =
            B_fm * Real.exp (α_fm * t) by ring,
          abs_of_pos (mul_pos hB_pos (Real.exp_pos _))]
      rwa [h2] at h1
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [(abs_le.mp hd_lo).1]
    · linarith [(abs_le.mp hd_hi).2]
  rw [radiatesFromWaveAtBot_iff]
  intro ε hε
  have hK_pos : 0 < M₁ * B_fm + 1 := by positivity
  refine ⟨min T₀ (Real.log (ε / (2 * (M₁ * B_fm + 1))) / α_fm), fun t ht x hx ↦ ?_⟩
  have h1 := hu_fm t (ht.trans (min_le_left _ _)) x hx
  have h2 : α_fm * t ≤ Real.log (ε / (2 * (M₁ * B_fm + 1))) := by
    have hle := ht.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle hα_pos.le
    rwa [mul_div_cancel₀ _ hα_pos.ne'] at hmul
  have hexp : Real.exp (α_fm * t) ≤ ε / (2 * (M₁ * B_fm + 1)) := by
    calc Real.exp (α_fm * t) ≤ Real.exp (Real.log (ε / (2 * (M₁ * B_fm + 1)))) :=
          Real.exp_le_exp.mpr h2
      _ = ε / (2 * (M₁ * B_fm + 1)) := Real.exp_log (by positivity)
  have h3 : (M₁ * B_fm + 1) * Real.exp (α_fm * t) ≤ ε / 2 := by
    calc (M₁ * B_fm + 1) * Real.exp (α_fm * t)
        ≤ (M₁ * B_fm + 1) * (ε / (2 * (M₁ * B_fm + 1))) :=
          mul_le_mul_of_nonneg_left hexp hK_pos.le
      _ = ε / 2 := by field_simp [hK_pos.ne']
  linarith

private lemma lipschitzOnWith_and_endpoints_of_admissible {f : ℝ → ℝ} {θ : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Icc 0 1) ∧ 0 ≤ f 0 ∧ f 1 ≤ 0 := by
  obtain ⟨-, -, -, hf0, hf1, -, -, -, -, -⟩ := isAdmissibleInvadingBistable_iff.mp hf
  obtain ⟨_, L_f, _, _, _, hLf, _, _, _, _, _, hlip, -, -⟩ :=
    exists_lipschitz_and_margins_of_isAdmissibleInvadingBistable hf
  refine ⟨⟨L_f, hLf⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_,
    hf0.ge, hf1.le⟩
  rw [Real.dist_eq, Real.dist_eq]
  exact hlip x hx y hy

/-- Any `[0, 1]`-valued global `C^{2,1}` entire cylindrical solution radiating from `(φ, c)` at
`-∞` is strictly confined to `(0, 1)` everywhere on `ℝ × closure (cylDomain Ω)`. -/
private lemma strict_confinement_of_ancient_sol
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ux : ℝ → EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {uxx : ℝ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous (Function.uncurry u))
    (hut_deriv : ∀ t x, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hux_deriv : ∀ t x, HasFDerivAt (u t) (ux t x) x)
    (huxx_deriv : ∀ t x, HasFDerivAt (ux t) (uxx t x) x)
    (hu_c2 : ∀ t, ContDiff ℝ 2 (u t))
    (hu_Icc : ∀ t, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc (0 : ℝ) 1)
    (hu_pde : ∀ t, ∀ x ∈ cylDomain Ω,
      deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x = f (u t x))
    (hu_neu : ∀ t, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (u t) x) (cylLiftNormal ν') = 0)
    (hu_rad : RadiatesFromWaveAtBot Ω φ c u) :
    ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Ioo 0 1 := by
  have hn0 : 0 < n := by omega
  obtain ⟨L_lip, hf_lip, hf0, hf1⟩ := lipschitzOnWith_and_endpoints_of_admissible hf
  obtain ⟨-, L_f, -, hLf, -, -, hpos_f, hle_f⟩ := exists_fClamp_bounds hf_lip hf0 hf1
  obtain ⟨M_k, hMk_nn, hk_bdd⟩ := exists_cylDrift_sup_bound hn0 hΩ.isSmoothBoundedDomain hk
  obtain ⟨-, -, -, -, hφ_Ioo, -, -, -⟩ := isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨y₀, hy₀⟩ := hΩ.nonempty
  let δ : ℝ := min (φ 0) (1 - φ 0) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min (hφ_Ioo 0).1 (sub_pos.mpr (hφ_Ioo 0).2))
  obtain ⟨T_δ, hT_δ⟩ := (radiatesFromWaveAtBot_iff.mp hu_rad) δ hδ_pos
  intro t x hx
  let t₀ : ℝ := min (t - 1) T_δ
  have ht₀_lt : t₀ < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let x_star : EuclideanSpace ℝ (Fin n) := cylCoordInsert y₀ (-c * t₀)
  have hx_star_mem : x_star ∈ cylDomain Ω := by
    rw [mem_cylDomain_iff]
    exact ⟨hn0, by simpa [x_star, cylCrossProj_cylCoordInsert hn0] using hy₀⟩
  have hclose : |u t₀ x_star - φ 0| < δ := by
    have h1 := hT_δ t₀ (min_le_right _ _) x_star (subset_closure hx_star_mem)
    rwa [show axialCoord x_star + c * t₀ = 0 by
      rw [axialCoord_cylCoordInsert hn0]; ring] at h1
  have hpos_lo : 0 < u t₀ x_star := by
    have h1 : δ ≤ φ 0 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    linarith [(abs_lt.mp hclose).1, (hφ_Ioo 0).1]
  have hpos_hi : 0 < 1 - u t₀ x_star := by
    have h1 : δ ≤ (1 - φ 0) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith [(abs_lt.mp hclose).2, (hφ_Ioo 0).2]
  have hgt0 : 0 < u t x :=
    cyl_strict_pos_of_nonneg_supersol hn hΩ hMk_nn
      (fun y hy ↦ hk_bdd y (subset_closure hy)) hLf
      hu_cont.continuousOn (fun s y hy ↦ (hu_Icc s y hy).1)
      (fun s y _ ↦ (hut_deriv s y).differentiableAt)
      (fun s y _ ↦ ((hu_c2 s).of_le one_le_two).contDiffAt)
      (fun s y _ ↦ (hu_c2 s).contDiffAt)
      (fun s y hy ↦ by
        rw [hu_pde s y hy, ← fClamp_of_mem_Icc (f := f) (hu_Icc s y (subset_closure hy))]
        exact hpos_f _ (hu_Icc s y (subset_closure hy)))
      (fun s y hy ν' hν ↦ (hu_neu s y hy ν' hν).le)
      hx_star_mem hpos_lo t ht₀_lt x hx
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ 1 - u s y
  have hw_cont : Continuous (Function.uncurry w) :=
    continuous_const.sub hu_cont
  have hw_dt : ∀ s y, HasDerivAt (fun r ↦ w r y) (-ut s y) s := fun s y ↦ by
    simpa [w] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hut_deriv s y)
  have hw_ux : ∀ s y, HasFDerivAt (w s) (-ux s y) y := fun s y ↦ by
    simpa [w] using (hasFDerivAt_const (1 : ℝ) y).fun_sub (hux_deriv s y)
  have hw_uxx : ∀ s y, HasFDerivAt (fun z ↦ -ux s z) (-uxx s y) y := fun s y ↦
    (huxx_deriv s y).neg
  have hlt1 : 0 < w t x :=
    cyl_strict_pos_of_nonneg_supersol hn hΩ hMk_nn
      (fun y hy ↦ hk_bdd y (subset_closure hy)) hLf
      hw_cont.continuousOn
      (fun s y hy ↦ sub_nonneg.mpr (hu_Icc s y hy).2)
      (fun s y _ ↦ (hw_dt s y).differentiableAt)
      (fun s y _ ↦ ((contDiff_const.sub (hu_c2 s)).of_le one_le_two).contDiffAt)
      (fun s y _ ↦ (contDiff_const.sub (hu_c2 s)).contDiffAt)
      (fun s y hy ↦ by
        have hstat_w := stationaryDriftOp_eq_of_jet k (hw_ux s) (hw_uxx s) y
        have hstat_u := stationaryDriftOp_eq_of_jet k (hux_deriv s) (huxx_deriv s) y
        have hneg : stationaryDriftOp k (w s) y = -stationaryDriftOp k (u s) y := by
          rw [hstat_w, hstat_u]
          simp only [_root_.neg_apply, Finset.sum_neg_distrib]
          ring
        rw [(hw_dt s y).deriv, hneg, ← (hut_deriv s y).deriv]
        have hp := hu_pde s y hy
        have hI := hu_Icc s y (subset_closure hy)
        have hle := hle_f (u s y) hI
        rw [fClamp_of_mem_Icc hI] at hle
        linarith only [hp, hle])
      (fun s y hy ν' hν ↦ by
        have h0 := hu_neu s y hy ν' hν
        rw [gradient, InnerProductSpace.toDual_symm_apply, (hw_ux s y).fderiv, _root_.neg_apply]
        rw [gradient, InnerProductSpace.toDual_symm_apply, (hux_deriv s y).fderiv] at h0
        linarith)
      hx_star_mem hpos_hi t ht₀_lt x hx
  exact ⟨hgt0, by dsimp only [w] at hlt1; linarith⟩

end AncientRadiationAndHopf

/-! ### Main existence theorem for ancient cylindrical bistable traveling waves -/

section AncientCylindricalWaveExistence

/-- Step 1: Construct the sequence of canonical `[0, 1]`-valued nonlinear Neumann IBVP solutions
`U m` on `[aBox m, bBox m]` starting from `φ(x₁ + c · aBox m)`. -/
private lemma exists_approx_ibvp_family
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ_bdd : IsSmoothBoundedDomain Ω) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) :
    ∃ (U : ∀ m : ℕ,
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox m)),
      (∀ m (p : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m)),
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → U m p ∈ Icc (0 : ℝ) 1) ∧
      (∀ m (p : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m)),
        (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
          cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
            (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
            0 (habBox m) (U m) p = f (U m p)) ∧
      (∀ m, ∀ x ∈ closure (cylDomain Ω),
        U m (slabMk x ⟨aBox m, left_mem_Icc.mpr (habBox m).le⟩) =
          φ (axialCoord x + c * aBox m)) ∧
      ∃ hU_neu : ∀ m (t : Icc (aBox m) (bBox m)),
        HasHomogLateralNeumann Ω (fun x ↦ U m (slabMk x t)),
      ∀ m, reconstructAtlas hn A (U m) (hU_neu m) = U m := by
  obtain ⟨-, -, -, -, hφ_Ioo, -, -, -⟩ := isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨_M_φ, -, hwave_init⟩ := exists_waveInitialDatum_bound hn hf hφ
  let u₀m : ℕ → CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ :=
    fun m ↦ (hwave_init (c * aBox m)).choose
  have hu₀m_eq : ∀ m x, u₀m m x = φ (axialCoord x + c * aBox m) :=
    fun m ↦ (hwave_init (c * aBox m)).choose_spec.2.1
  have hu₀m_neu : ∀ m, HasHomogLateralNeumann Ω (u₀m m) := fun m ↦ by
    rw [hasHomogLateralNeumann_iff]
    intro x _ ν' _
    exact (hwave_init (c * aBox m)).choose_spec.2.2 x ν'
  have hu₀m_Icc : ∀ m, ∀ x ∈ closure (cylDomain Ω), u₀m m x ∈ Icc (0 : ℝ) 1 := by
    intro m x _
    rw [hu₀m_eq m x]
    exact Ioo_subset_Icc_self (hφ_Ioo _)
  obtain ⟨L_lip, hf_lip, hf0, hf1⟩ := lipschitzOnWith_and_endpoints_of_admissible hf
  have hsol := fun m ↦
    exists_cylNonlinearNeumann_sol hn hΩ_bdd A hk hf_lip hf0 hf1 (habBox m) (u₀m m)
      (hu₀m_neu m) (hu₀m_Icc m)
  refine ⟨fun m ↦ (hsol m).choose, fun m ↦ (hsol m).choose_spec.1,
    fun m ↦ (hsol m).choose_spec.2.1, fun m x hx ↦ ?_,
    fun m ↦ (hsol m).choose_spec.2.2.2.choose, fun m ↦ (hsol m).choose_spec.2.2.2.choose_spec⟩
  rw [(hsol m).choose_spec.2.2.1 x hx, hu₀m_eq m x]

/-- Step 2: Apply universal interior-in-time parabolic Schauder smoothing uniformly across all
slabs `[aBox N, bBox N]` and approximating solutions `U m` (`m ≥ N`). -/
private lemma uniform_smoothing_bound_of_approx_family
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {f : ℝ → ℝ} {θ : ℝ} (hf : IsAdmissibleInvadingBistable f θ)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀)
    (U : ∀ m : ℕ,
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox m))
    (hU_Icc : ∀ m (p : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m)),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → U m p ∈ Icc (0 : ℝ) 1)
    (hU_pde : ∀ m (p : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m)),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
          (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          0 (habBox m) (U m) p = f (U m p))
    (hU_neu : ∀ m (t : Icc (aBox m) (bBox m)),
      HasHomogLateralNeumann Ω (fun x ↦ U m (slabMk x t)))
    (hU_can : ∀ m, reconstructAtlas hn A (U m) (hU_neu m) = U m) :
    ∃ C_univ > 0, ∀ N m (hm : N ≤ m),
      ‖restrictL (show aBox m ≤ tLBox N by dsimp only [tLBox]; linarith [aBox_anti hm])
        (bBox_mono hm) (htLBox_lt N) (U m)‖ ≤ C_univ := by
  have hn0 : 0 < n := by omega
  have hα : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  obtain ⟨L_lip, hf_lip, hf0, hf1⟩ := lipschitzOnWith_and_endpoints_of_admissible hf
  obtain ⟨M_f, L_f, hMf, hLf, hcbdd, hclip, -, -⟩ := exists_fClamp_bounds hf_lip hf0 hf1
  obtain ⟨C_univ, hCuniv_pos, hsmooth⟩ :=
    exists_interior_nonlinear_atlas_smoothing hn A hk hMf hLf
  refine ⟨C_univ, hCuniv_pos, fun N m hm ↦ ?_⟩
  let w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox N) :=
    restrictL (aBox_anti hm) (bBox_mono hm) (habBox N) (U m)
  have hw_neu : ∀ t : Icc (aBox N) (bBox N),
      HasHomogLateralNeumann Ω (fun x ↦ w (slabMk x t)) := fun t ↦ by
    have heq : (fun x ↦ w (slabMk x t)) =
        fun x ↦ U m (slabMk x
          ⟨t.1, (aBox_anti hm).trans t.2.1, t.2.2.trans (bBox_mono hm)⟩) :=
      funext fun x ↦ by dsimp only [w]; rw [restrictL_apply, inclusion_slabMk]
    rw [heq]
    exact hU_neu m ⟨t.1, (aBox_anti hm).trans t.2.1, t.2.2.trans (bBox_mono hm)⟩
  have hw_can : reconstructAtlas hn A w hw_neu = w := by
    dsimp only [w]
    rw [← restrictL_reconstructAtlas hn A (aBox_anti hm) (bBox_mono hm) (habBox N) (U m)
      (hU_neu m) hw_neu, hU_can m]
  let g : HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) (aBox N) (bBox N)) ℝ :=
    compClampHolder hMf hLf hcbdd hclip (valueHolderL hα w)
  have hsm := hsmooth (t₀ := aBox N) (t₁ := bBox N) (htLBox_lt N) w hw_neu g hw_can
    (fun p hp ↦ by
      have hI : U m (Set.inclusion (slab_subset_slab (aBox_anti hm) (bBox_mono hm)) p) ∈
          Icc (0 : ℝ) 1 := hU_Icc m _ hp
      have hw_eq : w p =
          U m (Set.inclusion (slab_subset_slab (aBox_anti hm) (bBox_mono hm)) p) :=
        restrictL_apply (U m) p
      refine ⟨?_, ?_⟩
      · rw [hw_eq]; exact abs_le.mpr ⟨by linarith [hI.1], hI.2⟩
      · dsimp only [w, g]
        rw [cylParabolicOpL_restrictL hn0 A hk 0 (aBox_anti hm) (bBox_mono hm) (habBox N) (U m) p,
          hU_pde m _ hp, compClampHolder_apply, valueHolderL_apply, restrictL_apply,
          fClamp_of_mem_Icc hI])
    (fun {s} hs hst ↦ by
      dsimp only [g]
      rw [restrictHolderL_compClampHolder hs le_rfl hMf hLf hcbdd hclip,
        restrictHolderL_valueHolderL hα hs le_rfl hst w]
      exact norm_compClampHolder_le hMf hLf hcbdd hclip _)
  have hcomp : restrictL (show aBox N ≤ tLBox N by dsimp only [tLBox]; linarith) le_rfl
      (htLBox_lt N) w =
      restrictL (show aBox m ≤ tLBox N by dsimp only [tLBox]; linarith [aBox_anti hm])
        (bBox_mono hm) (htLBox_lt N) (U m) := by
    dsimp only [w]
    exact restrictL_restrictL (U m)
  have hnorm_eq :
      ‖restrictL (show aBox N ≤ tLBox N by dsimp only [tLBox]; linarith) le_rfl
        (htLBox_lt N) w‖ =
      ‖restrictL (show aBox m ≤ tLBox N by dsimp only [tLBox]; linarith [aBox_anti hm])
        (bBox_mono hm) (htLBox_lt N) (U m)‖ := congrArg norm hcomp
  linarith only [hnorm_eq, hsm]

/-- Step 4: Verify `[0, 1]` bounds, classical parabolic PDE, and homogeneous lateral Neumann BC
for the global `C^{2,1}` diagonal limit `u`. -/
private lemma isEntireCylSol_of_jet_limit
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {f : ℝ → ℝ} {θ : ℝ} (hf : IsAdmissibleInvadingBistable f θ)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀)
    (U : ∀ m : ℕ,
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ (habBox m))
    (hU_Icc : ∀ m (p : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m)),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) → U m p ∈ Icc (0 : ℝ) 1)
    (hU_pde : ∀ m (p : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m)),
      (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω) →
        cylParabolicOpL (by omega) A (hasLocalizedCylDrift_iff.mp hk).2.1
          (hasLocalizedCylDrift_iff.mp hk).1.le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
          0 (habBox m) (U m) p = f (U m p))
    (hU_neu : ∀ m (t : Icc (aBox m) (bBox m)),
      HasHomogLateralNeumann Ω (fun x ↦ U m (slabMk x t)))
    {diag : ℕ → ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ux : ℝ → EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {uxx : ℝ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous (Function.uncurry u))
    (hut_deriv : ∀ t x, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hux_deriv : ∀ t x, HasFDerivAt (u t) (ux t x) x)
    (huxx_deriv : ∀ t x, HasFDerivAt (ux t) (uxx t x) x)
    (hu_c2 : ∀ t, ContDiff ℝ 2 (u t))
    (hpt_jet : ∀ N (p : boxSet n N),
      Tendsto (fun j ↦
        jetAt U (max (diag j) N) p.1.1 p.1.2
          ⟨(aBox_lt_of_mem_boxSet (le_max_right _ _) p.2).le,
           le_bBox_of_mem_boxSet (le_max_right _ _) p.2⟩)
        atTop
        (𝓝 ((u p.1.1 p.1.2, ux p.1.1 p.1.2), (uxx p.1.1 p.1.2, ut p.1.1 p.1.2)))) :
    (∀ t, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc (0 : ℝ) 1) ∧
    (∀ t, ∀ x ∈ cylDomain Ω,
      deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x = f (u t x)) ∧
    (∀ t, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (u t) x) (cylLiftNormal ν') = 0) ∧
    IsEntireCylSol Ω k f u := by
  have hn0 : 0 < n := by omega
  obtain ⟨L_lip, hf_lip, hf0, hf1⟩ := lipschitzOnWith_and_endpoints_of_admissible hf
  obtain ⟨-, L_f, -, hLf, -, hclip, -, -⟩ := exists_fClamp_bounds hf_lip hf0 hf1
  have hpt_u : ∀ N (p : boxSet n N),
      Tendsto (fun j ↦
        U (max (diag j) N)
          (slabMk p.1.2 ⟨p.1.1, (aBox_lt_of_mem_boxSet (le_max_right _ _) p.2).le,
            le_bBox_of_mem_boxSet (le_max_right _ _) p.2⟩))
        atTop (𝓝 (u p.1.1 p.1.2)) := fun N p ↦
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp (hpt_jet N p)
  have hu_Icc : ∀ t, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc (0 : ℝ) 1 := by
    intro t x hx
    let N : ℕ := Nat.ceil (max |t| ‖x‖)
    have hmem : (t, x) ∈ boxSet n N :=
      mem_boxSet_of_abs_le
        ((le_max_left |t| ‖x‖).trans ((Nat.le_ceil _).trans (by linarith)))
        ((le_max_right |t| ‖x‖).trans ((Nat.le_ceil _).trans (by linarith)))
    exact ⟨ge_of_tendsto (hpt_u N ⟨(t, x), hmem⟩) (Eventually.of_forall fun j ↦
        (hU_Icc _ _ (by simpa [space_slabMk] using hx)).1),
      le_of_tendsto (hpt_u N ⟨(t, x), hmem⟩) (Eventually.of_forall fun j ↦
        (hU_Icc _ _ (by simpa [space_slabMk] using hx)).2)⟩
  let K_L : ℝ≥0 := ⟨L_f, hLf⟩
  have hfc : Continuous (fClamp f) :=
    (LipschitzWith.of_dist_le_mul (K := K_L) fun s₁ s₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hclip s₁ s₂).continuous
  have hu_pde : ∀ t, ∀ x ∈ cylDomain Ω,
      deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x = f (u t x) := fun t x hx ↦ by
    have hx_cl : x ∈ closure (cylDomain Ω) := subset_closure hx
    let N : ℕ := Nat.ceil (max |t| ‖x‖)
    have hmem : (t, x) ∈ boxSet n N :=
      mem_boxSet_of_abs_le
        ((le_max_left |t| ‖x‖).trans ((Nat.le_ceil _).trans (by linarith)))
        ((le_max_right |t| ‖x‖).trans ((Nat.le_ceil _).trans (by linarith)))
    have hlim := hpt_jet N ⟨(t, x), hmem⟩
    have hlim_ux := (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hlim
    have hlim_uxx := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hlim_ut := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hlim_lap : Tendsto (fun j ↦
        ∑ i : Fin n,
          spatialSecondFDerivL (U (max (diag j) N))
            (slabMk x ⟨t, (aBox_lt_of_mem_boxSet (le_max_right _ _) hmem).le,
              le_bBox_of_mem_boxSet (le_max_right _ _) hmem⟩)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) atTop
        (𝓝 (∑ i : Fin n, uxx t x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) :=
      tendsto_finsetSum _ fun i _ ↦
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto
          _).comp (((ContinuousLinearMap.apply ℝ _
            (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto _).comp hlim_uxx)
    have hlim_dr : Tendsto (fun j ↦
        spatialFDerivL (U (max (diag j) N))
          (slabMk x ⟨t, (aBox_lt_of_mem_boxSet (le_max_right _ _) hmem).le,
            le_bBox_of_mem_boxSet (le_max_right _ _) hmem⟩) (k x)) atTop (𝓝 (ux t x (k x))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (k x)).continuous.tendsto _).comp hlim_ux
    have hlim_lhs : Tendsto (fun j ↦
        let m := max (diag j) N
        let hm : N ≤ m := le_max_right _ _
        let q : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m) :=
          slabMk x ⟨t, (aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
        timeDerivL (U m) q +
          (-(∑ i : Fin n, spatialSecondFDerivL (U m) q (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1)) + spatialFDerivL (U m) q (k x)))
        atTop
        (𝓝 (ut t x +
          (-(∑ i : Fin n, uxx t x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
            ux t x (k x)))) :=
      hlim_ut.add (hlim_lap.neg.add hlim_dr)
    have hlim_rhs : Tendsto (fun j ↦
        let m := max (diag j) N
        let hm : N ≤ m := le_max_right _ _
        let q : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m) :=
          slabMk x ⟨t, (aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
        fClamp f (U m q)) atTop (𝓝 (fClamp f (u t x))) :=
      hfc.continuousAt.tendsto.comp (hpt_u N ⟨(t, x), hmem⟩)
    have heq_j : ∀ j : ℕ,
        (let m := max (diag j) N
         let hm : N ≤ m := le_max_right _ _
         let q : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m) :=
           slabMk x ⟨t, (aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
         timeDerivL (U m) q +
           (-(∑ i : Fin n, spatialSecondFDerivL (U m) q (EuclideanSpace.single i 1)
               (EuclideanSpace.single i 1)) + spatialFDerivL (U m) q (k x))) =
        (let m := max (diag j) N
         let hm : N ≤ m := le_max_right _ _
         let q : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m) :=
           slabMk x ⟨t, (aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
         fClamp f (U m q)) := fun j ↦ by
      let m := max (diag j) N
      let hm : N ≤ m := le_max_right _ _
      let ts : Icc (aBox m) (bBox m) :=
        ⟨t, (aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
      let q : slab (E := EuclideanSpace ℝ (Fin n)) (aBox m) (bBox m) := slabMk x ts
      have hstat := stationaryDriftOp_eq_of_jet k ((U m).hasSpatialFDerivAt ts)
        ((U m).hasSpatialSecondFDerivAt ts) x
      have hk_supp : ∀ y ∈ closure (cylDomain Ω), x₀ < |axialCoord y| → k y = 0 :=
        fun y hy hax ↦ by
          rcases lt_abs.mp hax with hpos | _
          · exact (hasLocalizedCylDrift_iff.mp hk).2.2 y hy
              (Or.inr ((hasLocalizedCylDrift_iff.mp hk).1.trans hpos))
          · exact (hasLocalizedCylDrift_iff.mp hk).2.2 y hy (Or.inl (by linarith))
      have hpde_m := hU_pde m q (by simpa [q, space_slabMk] using hx_cl)
      rw [cylParabolicOpL_apply_on_closure hn0 A (hasLocalizedCylDrift_iff.mp hk).2.1
        (hasLocalizedCylDrift_iff.mp hk).1.le hk_supp (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        0 (habBox m) (U m) (by simpa [q, space_slabMk] using hx_cl)] at hpde_m
      simp only [q, space_slabMk, slabTime_slabMk, zero_mul, add_zero] at hpde_m
      rw [hstat] at hpde_m
      rw [fClamp_of_mem_Icc (hU_Icc m q (by simpa [q, space_slabMk] using hx_cl))]
      exact hpde_m
    have hfinal := tendsto_nhds_unique hlim_lhs (by simpa only [heq_j] using hlim_rhs)
    rw [(hut_deriv t x).deriv, stationaryDriftOp_eq_of_jet k (hux_deriv t) (huxx_deriv t) x,
      ← fClamp_of_mem_Icc (f := f) (hu_Icc t x hx_cl)]
    exact hfinal
  have hu_neu : ∀ t, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (u t) x) (cylLiftNormal ν') = 0 := fun t x hx ν' hν ↦ by
    let N : ℕ := Nat.ceil (max |t| ‖x‖)
    have hmem : (t, x) ∈ boxSet n N :=
      mem_boxSet_of_abs_le
        ((le_max_left |t| ‖x‖).trans ((Nat.le_ceil _).trans (by linarith)))
        ((le_max_right |t| ‖x‖).trans ((Nat.le_ceil _).trans (by linarith)))
    have hlim_ux := (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp
      (hpt_jet N ⟨(t, x), hmem⟩)
    have hlim_n : Tendsto (fun j ↦
        spatialFDerivL (U (max (diag j) N))
          (slabMk x ⟨t, (aBox_lt_of_mem_boxSet (le_max_right _ _) hmem).le,
            le_bBox_of_mem_boxSet (le_max_right _ _) hmem⟩) (cylLiftNormal ν'))
        atTop (𝓝 (ux t x (cylLiftNormal ν'))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (cylLiftNormal ν')).continuous.tendsto _).comp hlim_ux
    have hzero : ∀ j : ℕ,
        spatialFDerivL (U (max (diag j) N))
          (slabMk x ⟨t, (aBox_lt_of_mem_boxSet (le_max_right _ _) hmem).le,
            le_bBox_of_mem_boxSet (le_max_right _ _) hmem⟩)
          (cylLiftNormal ν') = 0 := fun j ↦ by
      let m := max (diag j) N
      let hm : N ≤ m := le_max_right _ _
      let ts : Icc (aBox m) (bBox m) :=
        ⟨t, (aBox_lt_of_mem_boxSet hm hmem).le, le_bBox_of_mem_boxSet hm hmem⟩
      have h1 := hasHomogLateralNeumann_iff.mp (hU_neu m ts) x hx ν' hν
      rwa [gradient, InnerProductSpace.toDual_symm_apply, (U m).fderiv_eq ts x] at h1
    have hlim0 : ux t x (cylLiftNormal ν') = 0 :=
      tendsto_nhds_unique hlim_n (by simpa only [hzero] using tendsto_const_nhds)
    rw [gradient, InnerProductSpace.toDual_symm_apply, (hux_deriv t x).fderiv]
    exact hlim0
  refine ⟨hu_Icc, hu_pde, hu_neu, ?_⟩
  rw [isEntireCylSol_iff]
  exact ⟨hu_cont.continuousOn,
    fun t x _ ↦ (hut_deriv t x).differentiableAt,
    fun t x _ ↦ ((hu_c2 t).of_le one_le_two).contDiffAt,
    fun t x _ ↦ (hu_c2 t).contDiffAt,
    hu_pde, hu_neu⟩

/-- **Berestycki–Hamel–Matano ancient cylindrical traveling-wave existence (in Lean with standard
axioms):** for
`n ≥ 2`, a smooth connected cross-section `Ω ⊆ ℝⁿ⁻¹`, an admissible invading bistable nonlinearity
`f` with threshold `θ`, a positive invading bistable wave `(φ, c)` for `f`, and a localized `C¹`
cylindrical drift `k`, there exists an entire classical cylindrical Neumann solution `u` taking
values strictly in `(0, 1)` on `ℝ × closure (cylDomain Ω)` and radiating uniformly from `(φ, c)` as
`t → -∞`. -/
theorem bhm_ancientCylindricalWave_exists_proved
    {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ : IsSmoothConnectedDomain Ω) {f : ℝ → ℝ} {θ : ℝ} {φ : ℝ → ℝ} {c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      IsEntireCylSol Ω k f u ∧
      (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Ioo 0 1) ∧
      RadiatesFromWaveAtBot Ω φ c u := by
  have hd : 0 < n - 1 := by omega
  have hΩ_bdd : IsSmoothBoundedDomain Ω := hΩ.isSmoothBoundedDomain
  obtain ⟨A⟩ := exists_fermiAtlas hd hΩ_bdd
  obtain ⟨U, hU_Icc, hU_pde, hU_init, hU_neu, hU_can⟩ :=
    exists_approx_ibvp_family hn hΩ_bdd A hf hφ hk
  obtain ⟨C_univ, hCuniv_pos, hU_bound⟩ :=
    uniform_smoothing_bound_of_approx_family hn A hf hk U hU_Icc hU_pde hU_neu hU_can
  obtain ⟨diag, u, ux, uxx, ut, -, hu_cont, hut_deriv, hux_deriv, huxx_deriv, hu_c2, hpt_jet⟩ :=
    exists_entire_jet_limit hCuniv_pos U hU_bound
  have hpt_u : ∀ N (p : boxSet n N),
      Tendsto (fun j ↦
        U (max (diag j) N)
          (slabMk p.1.2 ⟨p.1.1, (aBox_lt_of_mem_boxSet (le_max_right _ _) p.2).le,
            le_bBox_of_mem_boxSet (le_max_right _ _) p.2⟩))
        atTop (𝓝 (u p.1.1 p.1.2)) := fun N p ↦
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp (hpt_jet N p)
  obtain ⟨hu_Icc, hu_pde, hu_neu, hu_sol⟩ :=
    isEntireCylSol_of_jet_limit hn A hf hk U hU_Icc hU_pde hU_neu
      hu_cont hut_deriv hux_deriv huxx_deriv hu_c2 hpt_jet
  have hu_rad : RadiatesFromWaveAtBot Ω φ c u :=
    radiatesFromWaveAtBot_of_fifeMcLeod hn hΩ_bdd A hf hφ hk U hU_Icc hU_pde hU_init hU_neu hpt_u
  have hu_Ioo : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Set.Ioo 0 1 :=
    strict_confinement_of_ancient_sol hn hΩ hf hφ hk hu_cont hut_deriv hux_deriv huxx_deriv hu_c2
      hu_Icc hu_pde hu_neu hu_rad
  exact ⟨u, hu_sol, hu_Ioo, hu_rad⟩

end AncientCylindricalWaveExistence

end TauCeti.PDE

end
end
