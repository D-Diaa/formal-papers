module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszCorona
public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraph

/-!
# Bounded-Depth Corona Surface and Five-Invariant Induction

This module constructs the bounded-depth corona surface `MeasureTheory.coronaPiece` by recursively
gluing compact rotated $\frac{1}{2}$-Lipschitz graph patches (`MeasureTheory.coronaPatch`) onto
lower-depth pieces on Whitney stopping cubes (or alive children at bad cubes), and proves its
five core invariants (`MeasureTheory.coronaPiece_invariants`):

1. **Closedness**: `IsClosed (coronaPiece Q₀ g ε δ k W)`.
2. **Proximity**: every point of `coronaPiece Q₀ g ε δ k W` lies within
   $(\delta / 8) W.\mathrm{side}$ of `g '' W.dilate 1`.
3. **All-balls upper ADR bound** with explicit recursive constant `MeasureTheory.coronaUpperConst`.
4. **Quantitative lower BPLG bound** up to scale `coronaDiamFactor n L * W.side` with explicit
   recursive constant `MeasureTheory.coronaLowerConst`.
5. **Covering**: every all-alive point $u \in W$ with `localDepth Q₀ g ε δ W u ≤ k` has
   $g(u) \in \mathrm{coronaPiece}\, Q_0\, g\, \varepsilon\, \delta\, k\, W$.

## Main declarations

* `MeasureTheory.coronaDiamFactor`, `MeasureTheory.coronaUpperConst`,
  `MeasureTheory.coronaLowerConst`, `MeasureTheory.coronaUpperConst_pos`,
  `MeasureTheory.coronaLowerConst_pos`
* `MeasureTheory.coronaGraphMap`, `MeasureTheory.coronaPatch`, `MeasureTheory.coronaPiece`
* `MeasureTheory.coronaPiece_invariants`
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section CoronaPieceHelpers

variable {n : ℕ}

/-- Lebesgue volume of an $\ell^\infty$ closed box of half-width $R \ge 0$ in
`EuclideanSpace ℝ (Fin n)`. -/
private lemma volume_linfClosedBox (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    volume {u : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |u i - c i| ≤ R} =
      ENNReal.ofReal ((2 * R) ^ n) := by
  let S_pi : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Icc (c i - R) (c i + R)
  have heq : {u : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |u i - c i| ≤ R} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' S_pi := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_pi, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    refine forall_congr' fun i ↦ ?_
    change (-R ≤ u i - c i ∧ u i - c i ≤ R) ↔ (c i - R ≤ u i ∧ u i ≤ c i + R)
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv,
    volume_pi_pi]
  simp only [Real.volume_Icc, show ∀ i : Fin n, c i + R - (c i - R) = 2 * R from fun _ ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg zero_le_two hR)]

/-- Compactness of the closed dyadic cube `Q.dilate 1`. -/
private lemma isCompact_dilate_one (Q : DyadicCube n) : IsCompact (Q.dilate 1) := by
  have hsub : Q.dilate 1 ⊆ Metric.closedBall Q.center (Real.sqrt n * Q.side) := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlinf : linfDist u Q.center ≤ Q.side :=
      linfDist_le_of_forall Q.side_nonneg fun i ↦ by
        have hi := (DyadicCube.mem_dilate_iff.mp hu) i
        linarith [Q.side_nonneg]
    exact (norm_sub_le_sqrt_mul_linfDist u Q.center).trans
      (mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg n))
  have hcl : IsClosed (Q.dilate 1) := by
    rw [← Q.closure_toSet]; exact isClosed_closure
  exact (isCompact_closedBall Q.center _).of_isClosed_subset hcl hsub

/-- Upper $\mathcal{H}^n$-measure bound for a rotated $\frac{1}{2}$-Lipschitz graph in ANY ball
$B(y, \rho)$ (without requiring $y \in \Gamma$). -/
private lemma rotatedGraph_measure_inter_ball_le (hn : 1 ≤ n)
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΓ : IsRotatedLipschitzGraphWith (1 / 2 : ℝ≥0) Γ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) {ρ : ℝ} (hρ : 0 < ρ) :
    μH[n] (Γ ∩ Metric.ball y ρ) ≤
      ENNReal.ofReal (lipschitzGraphADRConst n (1 / 2) * (2 * ρ) ^ n) := by
  by_cases hne : (Γ ∩ Metric.ball y ρ).Nonempty
  · obtain ⟨z, hzΓ, hzy⟩ := hne
    have hball_sub : Metric.ball y ρ ⊆ Metric.ball z (2 * ρ) := fun w hw ↦ by
      rw [Metric.mem_ball] at hzy hw ⊢
      calc dist w z ≤ dist w y + dist y z := dist_triangle w y z
        _ < ρ + ρ := add_lt_add hw (dist_comm z y ▸ hzy)
        _ = 2 * ρ := by ring
    have hediam' : Metric.ediam Γ = ⊤ := by
      obtain ⟨R, φ, _, rfl⟩ := hΓ
      refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
      let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      let p1 := R ((0 : EuclideanSpace ℝ (Fin n)).snocCoords (φ 0))
      let p2 := R (((c : ℝ) • e0).snocCoords (φ ((c : ℝ) • e0)))
      have hp1 : p1 ∈ R '' Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) :=
        ⟨_, ⟨0, rfl⟩, rfl⟩
      have hp2 : p2 ∈ R '' Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) :=
        ⟨_, ⟨(c : ℝ) • e0, rfl⟩, rfl⟩
      have hdist : (c : ℝ) ≤ dist p1 p2 := by
        rw [R.isometry.dist_eq, dist_eq_norm]
        have h1 : ‖(0 : EuclideanSpace ℝ (Fin n)) - (c : ℝ) • e0‖ ≤
            ‖(0 : EuclideanSpace ℝ (Fin n)).snocCoords (φ 0) -
              ((c : ℝ) • e0).snocCoords (φ ((c : ℝ) • e0))‖ := by
          have := EuclideanSpace.norm_initCoords_le
            ((0 : EuclideanSpace ℝ (Fin n)).snocCoords (φ 0) -
              ((c : ℝ) • e0).snocCoords (φ ((c : ℝ) • e0)))
          simpa [EuclideanSpace.initCoords_sub] using this
        have he0 : ‖e0‖ = 1 := by simp [e0]
        rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg c.coe_nonneg, he0,
          mul_one] at h1
        exact h1
      calc (c : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ ≤ ENNReal.ofReal (dist p1 p2) := ENNReal.ofReal_le_ofReal hdist
        _ = edist p1 p2 := (edist_dist p1 p2).symm
        _ ≤ Metric.ediam _ := Metric.edist_le_ediam_of_mem hp1 hp2
    have hup := hΓ.isADRegularSetWith.upper_bound hzΓ (mul_pos zero_lt_two hρ)
      (by rw [hediam']; exact le_top)
    exact (measure_mono (Set.inter_subset_inter_right Γ hball_sub)).trans hup
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le

end CoronaPieceHelpers

section CoronaPieceDefs

variable {n : ℕ}

/-- Explicit diameter factor $R_{\mathrm{diam}}(n, L) = \sqrt{n} L + 1$. -/
noncomputable def coronaDiamFactor (n : ℕ) (L : ℝ≥0) : ℝ :=
  Real.sqrt n * (L : ℝ) + 1

/-- Explicit recursive upper ADR constant for `coronaPiece` at depth $k$. -/
noncomputable def coronaUpperConst (n : ℕ) (L : ℝ≥0) (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      let K₁ : ℝ := 8 * Real.sqrt n * (L : ℝ) / δ + 3
      let K₂ : ℝ := 8 * Real.sqrt n / δ + 4 * K₁ / δ
      let M_mult : ℝ := (26 : ℝ) ^ n + (coronaDiamFactor n L) ^ n * (2 * K₂) ^ n + (2 : ℝ) ^ n
      lipschitzGraphADRConst n (1 / 2) * (2 : ℝ) ^ n + M_mult * coronaUpperConst n L δ k

/-- Explicit recursive lower BPLG constant for `coronaPiece` at depth $k$. -/
noncomputable def coronaLowerConst (n : ℕ) (L : ℝ≥0) (δ : ℝ) : ℕ → ℝ
  | 0 => (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
      (δ / (64 * coronaDiamFactor n L)) ^ n
  | k + 1 => min
      ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        (δ / (64 * coronaDiamFactor n L)) ^ n)
      (coronaLowerConst n L δ k / (2 : ℝ) ^ n)

/-- Unfolding equation for `coronaDiamFactor`. -/
theorem coronaDiamFactor_def (n : ℕ) (L : ℝ≥0) :
    coronaDiamFactor n L = Real.sqrt n * (L : ℝ) + 1 := rfl

/-- At depth $0$, `coronaUpperConst` equals $1$. -/
@[simp] theorem coronaUpperConst_zero (n : ℕ) (L : ℝ≥0) (δ : ℝ) :
    coronaUpperConst n L δ 0 = 1 := rfl

private lemma coronaUpperConst_succ (n : ℕ) (L : ℝ≥0) (δ : ℝ) (k : ℕ) :
    coronaUpperConst n L δ (k + 1) =
      lipschitzGraphADRConst n (1 / 2) * (2 : ℝ) ^ n +
        ((26 : ℝ) ^ n + (coronaDiamFactor n L) ^ n *
          (2 * (8 * Real.sqrt n / δ + 4 * (8 * Real.sqrt n * (L : ℝ) / δ + 3) / δ)) ^ n +
          (2 : ℝ) ^ n) * coronaUpperConst n L δ k := rfl

/-- `coronaDiamFactor n L` is at least $1$. -/
theorem coronaDiamFactor_ge_one (n : ℕ) (L : ℝ≥0) : 1 ≤ coronaDiamFactor n L := by
  rw [coronaDiamFactor_def]; linarith [mul_nonneg (Real.sqrt_nonneg n) L.coe_nonneg]

/-- `coronaDiamFactor n L` is strictly positive. -/
theorem coronaDiamFactor_pos (n : ℕ) (L : ℝ≥0) : 0 < coronaDiamFactor n L :=
  zero_lt_one.trans_le (coronaDiamFactor_ge_one n L)

/-- Positivity of `coronaUpperConst n L δ k`. -/
theorem coronaUpperConst_pos (n : ℕ) (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    0 < coronaUpperConst n L δ k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    rw [coronaUpperConst_succ]
    have hK1 : 0 < 8 * Real.sqrt n * (L : ℝ) / δ + 3 := by positivity
    have hK2 : 0 < 8 * Real.sqrt n / δ + 4 * (8 * Real.sqrt n * (L : ℝ) / δ + 3) / δ := by
      positivity
    have hLG := lipschitzGraphADRConst_pos n (1 / 2)
    have hRd := coronaDiamFactor_pos n L
    positivity

/-- Positivity of `coronaLowerConst n L δ k`. -/
theorem coronaLowerConst_pos (n : ℕ) (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    0 < coronaLowerConst n L δ k := by
  have hω : 0 < (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (hausdorffMeasure_unitBall_pos n).ne' (hausdorffMeasure_unitBall_lt_top n).ne
  have hRd := coronaDiamFactor_pos n L
  induction k with
  | zero => unfold coronaLowerConst; positivity
  | succ k ih =>
    unfold coronaLowerConst
    exact lt_min (by positivity) (div_pos ih (by positivity))

/-- Graph parameterization map $F_W : \mathbb{R}^n \to \Gamma_W \subseteq \mathbb{R}^{n+1}$
associated to an alive good cube $W$. -/
noncomputable def coronaGraphMap (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  match treeRoot Q₀ g ε δ W with
  | some Rstar => (hyperplaneRot g ε Rstar).symm (p.snocCoords (coronaGraphFun Q₀ g ε δ W p))
  | none => 0

/-- Compact rotated $\frac{1}{2}$-Lipschitz graph patch $P_W \subseteq \Gamma_W$ thickening the
projected tree skeleton by $(\delta / 16) W.\mathrm{side}$. -/
noncomputable def coronaPatch (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  match treeRoot Q₀ g ε δ W with
  | some Rstar =>
      coronaGraphMap Q₀ g ε δ W ''
        closure (⋃ u ∈ treeSkeleton Q₀ g ε δ W,
          Metric.closedBall ((hyperplaneRot g ε Rstar (g u)).initCoords) ((δ / 16) * W.side))
  | none => ∅

/-- Bounded-depth corona surface $\Omega_k(W) \subseteq \mathbb{R}^{n+1}$ defined by recursion on
the depth budget $k \in \mathbb{N}$. -/
noncomputable def coronaPiece (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ) :
    ℕ → DyadicCube n → Set (EuclideanSpace ℝ (Fin (n + 1)))
  | 0, _ => ∅
  | k + 1, W => by
      classical
      exact if ¬ isAlive Q₀ g ε δ W then ∅
      else if badApprox g ε W then
        ⋃ C ∈ {C : DyadicCube n | C ∈ W.children ∧ isAlive Q₀ g ε δ C}, coronaPiece Q₀ g ε δ k C
      else
        coronaPatch Q₀ g ε δ W ∪
          ⋃ W' ∈ {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'},
            coronaPiece Q₀ g ε δ k W'

/-- Properties of `coronaGraphMap` on an alive good cube $W$: $2$-Lipschitz, distance-nondecreasing,
range `coronaGraph`, and interpolation on `treeSkeleton`. -/
private lemma coronaGraphMap_props (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar) :
    (∀ p₁ p₂, ‖p₁ - p₂‖ ≤ ‖coronaGraphMap Q₀ g ε δ W p₁ - coronaGraphMap Q₀ g ε δ W p₂‖) ∧
    (∀ p₁ p₂, ‖coronaGraphMap Q₀ g ε δ W p₁ - coronaGraphMap Q₀ g ε δ W p₂‖ ≤ 2 * ‖p₁ - p₂‖) ∧
    (∀ p, coronaGraphMap Q₀ g ε δ W p ∈ coronaGraph Q₀ g ε δ W) ∧
    (∀ u ∈ treeSkeleton Q₀ g ε δ W,
      coronaGraphMap Q₀ g ε δ W ((hyperplaneRot g ε Rstar (g u)).initCoords) = g u) := by
  obtain ⟨hφ_lip, hφ_eq⟩ := coronaGraphFun_spec hn hg hδ0 hε0 hεδ halW hWroot
  set φ := coronaGraphFun Q₀ g ε δ W
  set Φ := hyperplaneRot g ε Rstar
  have hmap : ∀ p, coronaGraphMap Q₀ g ε δ W p = Φ.symm (p.snocCoords (φ p)) := fun p ↦ by
    unfold coronaGraphMap; rw [hWroot]
  refine ⟨fun p₁ p₂ ↦ ?_, fun p₁ p₂ ↦ ?_, fun p ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hmap, hmap, ← map_sub, Φ.symm.norm_map]
    have h := EuclideanSpace.norm_initCoords_le (p₁.snocCoords (φ p₁) - p₂.snocCoords (φ p₂))
    simpa [EuclideanSpace.initCoords_sub] using h
  · rw [hmap, hmap, ← map_sub, Φ.symm.norm_map]
    have hsub : p₁.snocCoords (φ p₁) - p₂.snocCoords (φ p₂) =
        (p₁ - p₂).snocCoords (φ p₁ - φ p₂) := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [EuclideanSpace.snocCoords_last, EuclideanSpace.snocCoords_castSucc]
    rw [hsub]
    have hsq : ‖(p₁ - p₂).snocCoords (φ p₁ - φ p₂)‖ ^ 2 ≤ (2 * ‖p₁ - p₂‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_snocCoords]
      have hlip := hφ_lip.dist_le_mul p₁ p₂
      rw [Real.dist_eq, dist_eq_norm] at hlip
      have hφsq : (φ p₁ - φ p₂) ^ 2 ≤ ((1 / 2 : ℝ) * ‖p₁ - p₂‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hlip) 2
      nlinarith [sq_nonneg ‖p₁ - p₂‖]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp hsq
  · rw [hmap]
    change Φ.symm (p.snocCoords (φ p)) ∈ match treeRoot Q₀ g ε δ W with
      | some Rstar => (hyperplaneRot g ε Rstar).symm ''
          Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (coronaGraphFun Q₀ g ε δ W u))
      | none => ∅
    rw [hWroot]
    exact ⟨p.snocCoords (φ p), ⟨p, rfl⟩, rfl⟩
  · rw [hmap, hφ_eq u hu, EuclideanSpace.snocCoords_initCoords_last, Φ.symm_apply_apply]

/-- Compactness, proximity, and lower BPLG estimate for a single graph patch `coronaPatch`. -/
private lemma coronaPatch_props (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar) :
    IsClosed (coronaPatch Q₀ g ε δ W) ∧
    (coronaPatch Q₀ g ε δ W ⊆ coronaGraph Q₀ g ε δ W) ∧
    (∀ u ∈ treeSkeleton Q₀ g ε δ W, g u ∈ coronaPatch Q₀ g ε δ W) ∧
    (∀ y ∈ coronaPatch Q₀ g ε δ W, ∃ u ∈ W.dilate 1, ‖y - g u‖ ≤ (δ / 8) * W.side) ∧
    (∀ y ∈ coronaPatch Q₀ g ε δ W, ∀ ρ : ℝ, 0 < ρ → ρ ≤ coronaDiamFactor n L * W.side →
      ENNReal.ofReal ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        (δ / (32 * coronaDiamFactor n L)) ^ n * ρ ^ n) ≤
        μH[n] (coronaPatch Q₀ g ε δ W ∩ Metric.ball y ρ ∩ coronaGraph Q₀ g ε δ W)) := by
  obtain ⟨_, hF_up, hF_mem, hF_skel⟩ :=
    coronaGraphMap_props hn hg hδ0 hε0 hεδ halW hWroot
  set F := coronaGraphMap Q₀ g ε δ W
  set Φ := hyperplaneRot g ε Rstar
  set η : ℝ := δ / 16
  set U₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ u ∈ treeSkeleton Q₀ g ε δ W, Metric.closedBall ((Φ (g u)).initCoords) (η * W.side)
  have hpatch_eq : coronaPatch Q₀ g ε δ W = F '' closure U₀ := by
    unfold coronaPatch; rw [hWroot]
  have hF_cont : Continuous F :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun p₁ p₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact_mod_cast hF_up p₁ p₂).continuous
  have hU₀_sub : U₀ ⊆ Metric.closedBall ((Φ (g W.center)).initCoords)
      ((Real.sqrt n * (L : ℝ) + η) * W.side) := by
    rintro p hp
    obtain ⟨u, hu_sk, hp_ball⟩ := Set.mem_iUnion₂.mp hp
    rw [Metric.mem_closedBall, dist_eq_norm] at hp_ball ⊢
    have huW := treeSkeleton_subset hu_sk
    have hu_dist : ‖u - W.center‖ ≤ Real.sqrt n * W.side := by
      have hlinf : linfDist u W.center ≤ W.side :=
        linfDist_le_of_forall W.side_nonneg fun i ↦ by
          have hi := (DyadicCube.mem_dilate_iff.mp (W.toSet_subset_dilate_one huW)) i
          linarith [W.side_nonneg]
      exact (norm_sub_le_sqrt_mul_linfDist u W.center).trans
        (mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg n))
    have hgu : ‖(Φ (g u)).initCoords - (Φ (g W.center)).initCoords‖ ≤
        Real.sqrt n * (L : ℝ) * W.side := by
      rw [← EuclideanSpace.initCoords_sub, ← map_sub]
      calc ‖(Φ (g u - g W.center)).initCoords‖
          ≤ ‖Φ (g u - g W.center)‖ := EuclideanSpace.norm_initCoords_le _
        _ = ‖g u - g W.center‖ := Φ.norm_map _
        _ ≤ (L : ℝ) * ‖u - W.center‖ := by simpa [dist_eq_norm] using hg.dist_le_mul u W.center
        _ ≤ (L : ℝ) * (Real.sqrt n * W.side) := mul_le_mul_of_nonneg_left hu_dist L.coe_nonneg
        _ = Real.sqrt n * (L : ℝ) * W.side := by ring
    calc ‖p - (Φ (g W.center)).initCoords‖
        ≤ ‖p - (Φ (g u)).initCoords‖ + ‖(Φ (g u)).initCoords - (Φ (g W.center)).initCoords‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η * W.side + Real.sqrt n * (L : ℝ) * W.side := add_le_add hp_ball hgu
      _ = (Real.sqrt n * (L : ℝ) + η) * W.side := by ring
  have hcl_compact : IsCompact (closure U₀) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal hU₀_sub isClosed_closedBall)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpatch_eq]; exact (hcl_compact.image hF_cont).isClosed
  · rw [hpatch_eq]; rintro _ ⟨p, _, rfl⟩; exact hF_mem p
  · intro u hu
    rw [hpatch_eq]
    refine ⟨(Φ (g u)).initCoords, subset_closure (Set.mem_iUnion₂.mpr ⟨u, hu, ?_⟩), hF_skel u hu⟩
    rw [Metric.mem_closedBall, dist_self]
    exact mul_nonneg (by positivity) W.side_nonneg
  · intro y hy
    rw [hpatch_eq] at hy
    obtain ⟨p, hp_cl, rfl⟩ := hy
    obtain ⟨pseq, hpseq_mem, hpseq_lim⟩ := mem_closure_iff_seq_limit.mp hp_cl
    have hex_u : ∀ m : ℕ, ∃ u, u ∈ treeSkeleton Q₀ g ε δ W ∧
        pseq m ∈ Metric.closedBall ((Φ (g u)).initCoords) (η * W.side) := fun m ↦ by
      obtain ⟨u, hu, hball⟩ := Set.mem_iUnion₂.mp (hpseq_mem m)
      exact ⟨u, hu, hball⟩
    choose useq huseq_sk huseq_ball using hex_u
    have huseq_d1 : ∀ m, useq m ∈ W.dilate 1 :=
      fun m ↦ W.toSet_subset_dilate_one (treeSkeleton_subset (huseq_sk m))
    obtain ⟨u, hu_d1, φidx, hφ_mono, huseq_lim⟩ :=
      (isCompact_dilate_one W).tendsto_subseq huseq_d1
    refine ⟨u, hu_d1, ?_⟩
    have hseq_bound : ∀ m : ℕ, ‖F (pseq (φidx m)) - g (useq (φidx m))‖ ≤ (δ / 8) * W.side :=
      fun m ↦ by
        rw [← hF_skel (useq (φidx m)) (huseq_sk (φidx m))]
        have h1 := hF_up (pseq (φidx m)) ((Φ (g (useq (φidx m)))).initCoords)
        have h2 := Metric.mem_closedBall.mp (huseq_ball (φidx m))
        rw [dist_eq_norm] at h2
        calc ‖F (pseq (φidx m)) - F ((Φ (g (useq (φidx m)))).initCoords)‖
            ≤ 2 * ‖pseq (φidx m) - (Φ (g (useq (φidx m)))).initCoords‖ := h1
          _ ≤ 2 * (η * W.side) := mul_le_mul_of_nonneg_left h2 zero_le_two
          _ = (δ / 8) * W.side := by simp only [η]; ring
    have htend : Tendsto (fun m ↦ ‖F (pseq (φidx m)) - g (useq (φidx m))‖) atTop
        (𝓝 ‖F p - g u‖) :=
      ((hF_cont.continuousAt.tendsto.comp (hpseq_lim.comp hφ_mono.tendsto_atTop)).sub
        (hg.continuous.continuousAt.tendsto.comp huseq_lim)).norm
    exact le_of_tendsto htend (Eventually.of_forall hseq_bound)
  · intro y hy ρ hρ hρ_le
    rw [hpatch_eq] at hy
    obtain ⟨q, hq_cl, rfl⟩ := hy
    obtain ⟨q₀, hq₀_U, hq₀_dist⟩ :=
      Metric.mem_closure_iff.mp hq_cl (ρ / 8) (by positivity)
    obtain ⟨u, hu_sk, hq₀_ball⟩ := Set.mem_iUnion₂.mp hq₀_U
    set p_u := (Φ (g u)).initCoords
    set R_d := coronaDiamFactor n L
    have hRd_ge : 1 ≤ R_d := coronaDiamFactor_ge_one n L
    have hRd_pos : 0 < R_d := coronaDiamFactor_pos n L
    set r₁ : ℝ := (η / (2 * R_d)) * ρ
    have hr₁_pos : 0 < r₁ := by positivity
    have hr₁_le_half : r₁ ≤ (η / 2) * W.side := by
      calc r₁ = (η / (2 * R_d)) * ρ := rfl
        _ ≤ (η / (2 * R_d)) * (R_d * W.side) :=
            mul_le_mul_of_nonneg_left hρ_le (by positivity)
        _ = (η / 2) * W.side := by field_simp [hRd_pos.ne']
    have hr₁_le_ρ : r₁ ≤ ρ / 32 := by
      have h1 : η / (2 * R_d) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        simp only [η]; linarith
      calc r₁ = (η / (2 * R_d)) * ρ := rfl
        _ ≤ (1 / 32) * ρ := mul_le_mul_of_nonneg_right h1 hρ.le
        _ = ρ / 32 := by ring
    set t : ℝ := r₁ / (η * W.side)
    have hηW_pos : 0 < η * W.side := mul_pos (by positivity) W.side_pos
    have ht_nonneg : 0 ≤ t := div_nonneg hr₁_pos.le hηW_pos.le
    have ht_le_one : t ≤ 1 := (div_le_one hηW_pos).mpr (by linarith [hηW_pos])
    set q' : EuclideanSpace ℝ (Fin n) := (1 - t) • q₀ + t • p_u
    have hball_in : Metric.ball q' r₁ ⊆ Metric.closedBall p_u (η * W.side) := fun v hv ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hv
      rw [Metric.mem_closedBall, dist_eq_norm] at hq₀_ball ⊢
      have hq'p : q' - p_u = (1 - t) • (q₀ - p_u) := by simp only [q']; module
      have h1 : ‖q' - p_u‖ ≤ η * W.side - r₁ := by
        rw [hq'p, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_le_one)]
        calc (1 - t) * ‖q₀ - p_u‖ ≤ (1 - t) * (η * W.side) :=
              mul_le_mul_of_nonneg_left hq₀_ball (sub_nonneg.mpr ht_le_one)
          _ = η * W.side - r₁ := by
              rw [sub_mul, one_mul]; simp only [t]
              rw [div_mul_cancel₀ r₁ hηW_pos.ne']
      calc ‖v - p_u‖ ≤ ‖v - q'‖ + ‖q' - p_u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ r₁ + (η * W.side - r₁) := add_le_add hv.le h1
        _ = η * W.side := by ring
    have himg_sub : F '' Metric.ball q' r₁ ⊆
        coronaPatch Q₀ g ε δ W ∩ Metric.ball (F q) ρ ∩ coronaGraph Q₀ g ε δ W := by
      rintro _ ⟨v, hv, rfl⟩
      have hv_U : v ∈ closure U₀ :=
        subset_closure (Set.mem_iUnion₂.mpr ⟨u, hu_sk, hball_in hv⟩)
      have hv_P : F v ∈ coronaPatch Q₀ g ε δ W := by
        rw [hpatch_eq]; exact ⟨v, hv_U, rfl⟩
      refine ⟨⟨hv_P, ?_⟩, hF_mem v⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hq'q₀ : ‖q' - q₀‖ ≤ r₁ := by
        have hsub : q' - q₀ = t • (p_u - q₀) := by simp only [q']; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg, norm_sub_rev]
        have hq₀_b := Metric.mem_closedBall.mp hq₀_ball
        rw [dist_eq_norm] at hq₀_b
        calc t * ‖q₀ - p_u‖ ≤ t * (η * W.side) := mul_le_mul_of_nonneg_left hq₀_b ht_nonneg
          _ = r₁ := div_mul_cancel₀ r₁ hηW_pos.ne'
      have hvq : ‖v - q‖ < ρ / 2 := by
        have hv1 := Metric.mem_ball.mp hv
        rw [dist_eq_norm] at hv1 hq₀_dist
        have h1 : ‖v - q‖ ≤ ‖v - q'‖ + ‖q' - q₀‖ + ‖q₀ - q‖ := by
          have a := norm_sub_le_norm_sub_add_norm_sub v q' q
          have b := norm_sub_le_norm_sub_add_norm_sub q' q₀ q
          linarith
        rw [norm_sub_rev q q₀] at hq₀_dist
        linarith
      calc ‖F v - F q‖ ≤ 2 * ‖v - q‖ := hF_up v q
        _ < 2 * (ρ / 2) := mul_lt_mul_of_pos_left hvq zero_lt_two
        _ = ρ := by ring
    have hproj_lip : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (Φ z).initCoords) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
          ← EuclideanSpace.initCoords_sub, ← map_sub]
        exact (EuclideanSpace.norm_initCoords_le _).trans (Φ.norm_map _).le
    have hproj_img :
        (fun z ↦ (Φ z).initCoords) '' (F '' Metric.ball q' r₁) = Metric.ball q' r₁ := by
      ext v
      simp only [Set.mem_image, exists_exists_and_eq_and]
      have hleft : ∀ p, (Φ (F p)).initCoords = p := fun p ↦ by
        simp only [F, coronaGraphMap, hWroot, Φ, LinearIsometryEquiv.apply_symm_apply,
          EuclideanSpace.initCoords_snocCoords]
      simp_rw [hleft]
      exact ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
    have hmeas_ball : μH[n] (Metric.ball q' r₁) ≤ μH[n] (F '' Metric.ball q' r₁) := by
      have h1 := hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg n) (F '' Metric.ball q' r₁)
      rw [hproj_img] at h1
      simpa using h1
    set ω : ℝ := (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    have hunit : μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω :=
      (ENNReal.ofReal_toReal (hausdorffMeasure_unitBall_lt_top n).ne).symm
    have heq_ball : μH[n] (Metric.ball q' r₁) =
        ENNReal.ofReal (ω * (δ / (32 * R_d)) ^ n * ρ ^ n) := by
      rw [hausdorffMeasure_ball_euclidean n q' hr₁_pos, hunit,
        ← ENNReal.ofReal_mul (pow_nonneg hr₁_pos.le n)]
      congr 1
      have hr₁_eq : r₁ = (δ / (32 * R_d)) * ρ := by simp only [r₁, η]; ring
      rw [hr₁_eq, mul_pow]; ring
    exact heq_ball.symm.trans_le (hmeas_ball.trans (measure_mono himg_sub))

/-- Bi-Lipschitz separation of distinct Whitney stopping cube centers. -/
private lemma whitneyStop_centers_bilipschitz (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar)
    {W₁ W₂ : DyadicCube n} (hW₁ : isWhitneyStop Q₀ g ε δ W W₁)
    (hW₂ : isWhitneyStop Q₀ g ε δ W W₂) :
    (δ / 2) * ‖W₁.center - W₂.center‖ ≤ ‖g W₁.center - g W₂.center‖ := by
  by_cases hEq : W₁ = W₂
  · subst hEq; simp
  have hdisj : Disjoint W₁.toSet W₂.toSet := pairwiseDisjoint_isWhitneyStop halW hW₁ hW₂ hEq
  have hsep : (1 / 2 : ℝ) * max W₁.side W₂.side ≤ linfDist W₁.center W₂.center := by
    by_contra hlt; push Not at hlt
    have hex_i : ∃ i : Fin n,
        (1 / 2 : ℝ) * W₁.side + (1 / 2 : ℝ) * W₂.side ≤ |W₁.center i - W₂.center i| := by
      by_contra hall; push Not at hall
      let mid : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
        max ((W₁.coord i : ℝ) * W₁.side) ((W₂.coord i : ℝ) * W₂.side)
      have hmid1 : mid ∈ W₁.toSet := fun i ↦ by
        have hi := abs_lt.mp (hall i)
        simp only [mid, DyadicCube.center_apply] at hi ⊢
        exact ⟨le_max_left _ _, max_lt (by linarith [W₁.side_pos]) (by linarith)⟩
      have hmid2 : mid ∈ W₂.toSet := fun i ↦ by
        have hi := abs_lt.mp (hall i)
        simp only [mid, DyadicCube.center_apply] at hi ⊢
        exact ⟨le_max_right _ _, max_lt (by linarith) (by linarith [W₂.side_pos])⟩
      exact Set.disjoint_left.mp hdisj hmid1 hmid2
    obtain ⟨i, hi⟩ := hex_i
    have hle := abs_sub_le_linfDist W₁.center W₂.center i
    have hmax : (1 / 2 : ℝ) * max W₁.side W₂.side ≤
        (1 / 2 : ℝ) * W₁.side + (1 / 2 : ℝ) * W₂.side := by
      rcases le_total W₁.side W₂.side with h | h
      · rw [max_eq_right h]; linarith [W₁.side_pos]
      · rw [max_eq_left h]; linarith [W₂.side_pos]
    linarith
  have hd₁ := (treeDist_bounds_on_whitneyStop halW hW₁
    (W₁.toSet_subset_dilate_one W₁.center_mem_toSet)).2
  have hmin : min (rTrDist Q₀ g ε δ W W₁.center) (rTrDist Q₀ g ε δ W W₂.center) ≤
      100 * linfDist W₁.center W₂.center := by
    have hmin_le : min (rTrDist Q₀ g ε δ W W₁.center) (rTrDist Q₀ g ε δ W W₂.center) ≤
        42 * max W₁.side W₂.side :=
      (min_le_left _ _).trans (hd₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (by norm_num)))
    linarith [W₁.side_nonneg.trans (le_max_left W₁.side W₂.side)]
  exact (tree_bilipschitz_and_cone hn hg hδ0 hε0 hεδ halW hWroot
    (hW₁.2.1 W₁.center_mem_toSet) (hW₂.2.1 W₂.center_mem_toSet) hmin).1

/-- Separation of images of non-neighboring Whitney stopping cubes (even on closures `dilate 1`). -/
private lemma whitneyStop_nonneighbor_image_sep (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar)
    {W₁ W₂ : DyadicCube n} (hW₁ : isWhitneyStop Q₀ g ε δ W W₁)
    (hW₂ : isWhitneyStop Q₀ g ε δ W W₂)
    (hdisj3 : Disjoint (W₁.dilate 3) (W₂.dilate 3))
    {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (hu₁ : u₁ ∈ W₁.dilate 1) (hu₂ : u₂ ∈ W₂.dilate 1) :
    (δ / 2) * max W₁.side W₂.side ≤ ‖g u₁ - g u₂‖ := by
  have hstep : ∀ a ∈ W₁.toSet, ∀ b ∈ W₂.toSet,
      (δ / 2) * max W₁.side W₂.side ≤ ‖g a - g b‖ := fun a ha b hb ↦ by
    have hlinf1 : W₁.side ≤ linfDist a b := by
      by_contra hlt; push Not at hlt
      have hb3 : b ∈ W₁.dilate 3 := DyadicCube.mem_dilate_iff.mpr fun i ↦ by
        have ha1 := (DyadicCube.mem_dilate_iff.mp (W₁.toSet_subset_dilate_one ha)) i
        have hab := (abs_sub_le_linfDist a b i).trans_lt hlt
        have htri := abs_sub_le (b i) (a i) (W₁.center i)
        rw [abs_sub_comm (b i) (a i)] at htri
        linarith
      have hb3' : b ∈ W₂.dilate 3 := DyadicCube.mem_dilate_iff.mpr fun i ↦ by
        have hb1 := (DyadicCube.mem_dilate_iff.mp (W₂.toSet_subset_dilate_one hb)) i
        linarith [W₂.side_nonneg]
      exact Set.disjoint_left.mp hdisj3 hb3 hb3'
    have hlinf2 : W₂.side ≤ linfDist a b := by
      by_contra hlt; push Not at hlt
      have ha3 : a ∈ W₂.dilate 3 := DyadicCube.mem_dilate_iff.mpr fun i ↦ by
        have hb1 := (DyadicCube.mem_dilate_iff.mp (W₂.toSet_subset_dilate_one hb)) i
        have hab := (abs_sub_le_linfDist a b i).trans_lt hlt
        have htri := abs_sub_le (a i) (b i) (W₂.center i)
        linarith
      have ha3' : a ∈ W₁.dilate 3 := DyadicCube.mem_dilate_iff.mpr fun i ↦ by
        have ha1 := (DyadicCube.mem_dilate_iff.mp (W₁.toSet_subset_dilate_one ha)) i
        linarith [W₁.side_nonneg]
      exact Set.disjoint_left.mp hdisj3 ha3' ha3
    have hmax : max W₁.side W₂.side ≤ linfDist a b := max_le hlinf1 hlinf2
    have hda := (treeDist_bounds_on_whitneyStop halW hW₁ (W₁.toSet_subset_dilate_one ha)).2
    have hmin : min (rTrDist Q₀ g ε δ W a) (rTrDist Q₀ g ε δ W b) ≤ 100 * linfDist a b := by
      have h1 : min (rTrDist Q₀ g ε δ W a) (rTrDist Q₀ g ε δ W b) ≤ 42 * max W₁.side W₂.side :=
        (min_le_left _ _).trans (hda.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (by norm_num)))
      linarith [W₁.side_nonneg.trans (le_max_left W₁.side W₂.side)]
    have hbi := (tree_bilipschitz_and_cone hn hg hδ0 hε0 hεδ halW hWroot
      (hW₁.2.1 ha) (hW₂.2.1 hb) hmin).1
    exact (mul_le_mul_of_nonneg_left (hmax.trans (linfDist_le_norm_sub a b))
      (by positivity)).trans hbi
  rw [← W₁.closure_toSet] at hu₁
  rw [← W₂.closure_toSet] at hu₂
  obtain ⟨aseq, haseq, halim⟩ := mem_closure_iff_seq_limit.mp hu₁
  obtain ⟨bseq, hbseq, hblim⟩ := mem_closure_iff_seq_limit.mp hu₂
  have htend : Tendsto (fun m ↦ ‖g (aseq m) - g (bseq m)‖) atTop (𝓝 ‖g u₁ - g u₂‖) :=
    ((hg.continuous.continuousAt.tendsto.comp halim).sub
      (hg.continuous.continuousAt.tendsto.comp hblim)).norm
  exact ge_of_tendsto htend
    (Eventually.of_forall fun m ↦ hstep (aseq m) (haseq m) (bseq m) (hbseq m))

/-- At depth $0$, `coronaPiece` is empty. -/
@[simp] theorem coronaPiece_zero (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) : coronaPiece Q₀ g ε δ 0 W = ∅ := rfl

private lemma coronaPiece_succ_eq (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (k : ℕ) (W : DyadicCube n) :
    coronaPiece Q₀ g ε δ (k + 1) W =
      (by classical
        exact if ¬ isAlive Q₀ g ε δ W then ∅
        else if badApprox g ε W then
          ⋃ C ∈ {C : DyadicCube n | C ∈ W.children ∧ isAlive Q₀ g ε δ C},
            coronaPiece Q₀ g ε δ k C
        else
          coronaPatch Q₀ g ε δ W ∪
            ⋃ W' ∈ {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'},
              coronaPiece Q₀ g ε δ k W') := rfl

private lemma coronaPiece_succ_not_alive {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ} (k : ℕ)
    (hnot : ¬ isAlive Q₀ g ε δ W) : coronaPiece Q₀ g ε δ (k + 1) W = ∅ := by
  rw [coronaPiece_succ_eq]; simp only [hnot, not_false_eq_true, ↓reduceIte]

private lemma coronaPiece_succ_bad {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ} (k : ℕ)
    (halW : isAlive Q₀ g ε δ W) (hbadW : badApprox g ε W) :
    coronaPiece Q₀ g ε δ (k + 1) W =
      ⋃ C ∈ {C : DyadicCube n | C ∈ W.children ∧ isAlive Q₀ g ε δ C}, coronaPiece Q₀ g ε δ k C := by
  rw [coronaPiece_succ_eq]; simp only [halW, not_true_eq_false, ↓reduceIte, hbadW]

private lemma coronaPiece_succ_good {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ} (k : ℕ)
    (halW : isAlive Q₀ g ε δ W) (hgoodW : ¬ badApprox g ε W) :
    coronaPiece Q₀ g ε δ (k + 1) W =
      coronaPatch Q₀ g ε δ W ∪
        ⋃ W' ∈ {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'},
          coronaPiece Q₀ g ε δ k W' := by
  rw [coronaPiece_succ_eq]; simp only [halW, not_true_eq_false, ↓reduceIte, hgoodW]

/-- Distance from any point of `coronaPiece Q₀ g ε δ k W'` to `g W'.center`, given proximity. -/
private lemma coronaPiece_dist_center_lt {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ1 : δ ≤ 1) {Q₀ W' : DyadicCube n} {k : ℕ}
    (hprox : ∀ y ∈ coronaPiece Q₀ g ε δ k W', ∃ u ∈ W'.dilate 1, ‖y - g u‖ ≤ (δ / 8) * W'.side)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coronaPiece Q₀ g ε δ k W') :
    ‖z - g W'.center‖ < coronaDiamFactor n L * W'.side := by
  obtain ⟨u, hu_d1, hzu⟩ := hprox z hz
  have hu_c : ‖u - W'.center‖ ≤ (Real.sqrt n / 2) * W'.side := by
    have hlinf : linfDist u W'.center ≤ (1 / 2 : ℝ) * W'.side :=
      linfDist_le_of_forall (mul_nonneg (by norm_num) W'.side_nonneg) fun i ↦
        (DyadicCube.mem_dilate_iff.mp hu_d1) i
    calc ‖u - W'.center‖ ≤ Real.sqrt n * linfDist u W'.center :=
          norm_sub_le_sqrt_mul_linfDist u W'.center
      _ ≤ Real.sqrt n * ((1 / 2 : ℝ) * W'.side) :=
          mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg n)
      _ = (Real.sqrt n / 2) * W'.side := by ring
  have hgu : ‖g u - g W'.center‖ ≤ (Real.sqrt n * (L : ℝ) / 2) * W'.side := by
    calc ‖g u - g W'.center‖ ≤ (L : ℝ) * ‖u - W'.center‖ := by
          simpa [dist_eq_norm] using hg.dist_le_mul u W'.center
      _ ≤ (L : ℝ) * ((Real.sqrt n / 2) * W'.side) := mul_le_mul_of_nonneg_left hu_c L.coe_nonneg
      _ = (Real.sqrt n * (L : ℝ) / 2) * W'.side := by ring
  have htri := norm_sub_le_norm_sub_add_norm_sub z (g u) (g W'.center)
  unfold coronaDiamFactor
  have hpos : 0 < W'.side := W'.side_pos
  have hsq : 0 ≤ Real.sqrt n * (L : ℝ) * W'.side := by positivity
  nlinarith

/-- Closedness step for `coronaPiece` at an alive good cube `W`. -/
private lemma coronaPiece_good_isClosed {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ1 : δ ≤ 1) {Q₀ W : DyadicCube n} {k : ℕ}
    (hP_cl : IsClosed (coronaPatch Q₀ g ε δ W))
    (hP_skel : ∀ u ∈ treeSkeleton Q₀ g ε δ W, g u ∈ coronaPatch Q₀ g ε δ W)
    (ih_cl : ∀ W', IsClosed (coronaPiece Q₀ g ε δ k W'))
    (ih_prox : ∀ W', ∀ y ∈ coronaPiece Q₀ g ε δ k W',
      ∃ u ∈ W'.dilate 1, ‖y - g u‖ ≤ (δ / 8) * W'.side) :
    IsClosed (coronaPatch Q₀ g ε δ W ∪
      ⋃ W' ∈ {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'},
        coronaPiece Q₀ g ε δ k W') := by
  classical
  let 𝒲 : Set (DyadicCube n) :=
    {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'}
  rw [← isSeqClosed_iff_isClosed]
  intro yseq y hyseq hylim
  by_cases hinfP : ∀ N : ℕ, ∃ m ≥ N, yseq m ∈ coronaPatch Q₀ g ε δ W
  · choose idx hidx_ge hidx_P using hinfP
    let sub : ℕ → ℕ := Nat.rec (idx 0) fun _ prev ↦ idx (prev + 1)
    have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun m ↦
      lt_of_lt_of_le (Nat.lt_succ_self _) (hidx_ge (sub m + 1))
    have hsub_P : ∀ m, yseq (sub m) ∈ coronaPatch Q₀ g ε δ W := fun m ↦ by
      cases m with
      | zero => exact hidx_P 0
      | succ m => exact hidx_P (sub m + 1)
    exact Or.inl (hP_cl.mem_of_tendsto (hylim.comp hsub_mono.tendsto_atTop)
      (Eventually.of_forall hsub_P))
  · push Not at hinfP
    obtain ⟨M₀, hM₀⟩ := hinfP
    have hexW : ∀ m : ℕ, ∃ W', W' ∈ 𝒲 ∧ yseq (M₀ + m) ∈ coronaPiece Q₀ g ε δ k W' := fun m ↦ by
      rcases hyseq (M₀ + m) with hP | hU
      · exact (hM₀ (M₀ + m) (Nat.le_add_right M₀ m) hP).elim
      · obtain ⟨W', hW', hz⟩ := Set.mem_iUnion₂.mp hU
        exact ⟨W', hW', hz⟩
    choose Wseq hWseq_mem hWseq_y using hexW
    by_cases hbdd : ∃ d₀ : ℕ, ∀ N : ℕ, ∃ m ≥ N, (W.level - (Wseq m).level).toNat ≤ d₀
    · obtain ⟨d₀, hd₀⟩ := hbdd
      have hinf_in : ∃ W' ∈ subcubesUpTo W d₀, ∀ N : ℕ, ∃ m ≥ N, Wseq m = W' := by
        by_contra hall; push Not at hall
        choose fN hfN using hall
        let B : ℕ := (subcubesUpTo W d₀).sup fun W' ↦ if h : W' ∈ subcubesUpTo W d₀
          then fN W' h else 0
        obtain ⟨m, hmB, hmd⟩ := hd₀ (B + 1)
        have hWm_sub : Wseq m ∈ subcubesUpTo W d₀ :=
          mem_subcubesUpTo_iff.mpr ⟨(hWseq_mem m).1.1, (hWseq_mem m).1.2.1, hmd⟩
        have hfN_le : fN (Wseq m) hWm_sub ≤ B := by
          have := Finset.le_sup (f := fun W' ↦ if h : W' ∈ subcubesUpTo W d₀
            then fN W' h else 0) hWm_sub
          simpa [hWm_sub] using this
        exact hfN (Wseq m) hWm_sub m (by omega) rfl
      obtain ⟨W', _, hW'_inf⟩ := hinf_in
      obtain ⟨m₀, _, hm₀_eq⟩ := hW'_inf 0
      have hW'_in : W' ∈ 𝒲 := hm₀_eq ▸ hWseq_mem m₀
      choose idx hidx_ge hidx_eq using hW'_inf
      let sub : ℕ → ℕ := Nat.rec (idx 0) fun _ prev ↦ idx (prev + 1)
      have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun m ↦
        lt_of_lt_of_le (Nat.lt_succ_self _) (hidx_ge (sub m + 1))
      have hsub_y : ∀ m, yseq (M₀ + sub m) ∈ coronaPiece Q₀ g ε δ k W' := fun m ↦ by
        have h1 := hWseq_y (sub m)
        have h2 : Wseq (sub m) = W' := by
          cases m with
          | zero => exact hidx_eq 0
          | succ m => exact hidx_eq (sub m + 1)
        rwa [h2] at h1
      have hlim_shift : Tendsto (fun m ↦ yseq (M₀ + sub m)) atTop (𝓝 y) :=
        hylim.comp (StrictMono.tendsto_atTop fun a b hab ↦
          Nat.add_lt_add_left (hsub_mono hab) M₀)
      exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨W', hW'_in, (ih_cl W').mem_of_tendsto hlim_shift (Eventually.of_forall hsub_y)⟩)
    · push Not at hbdd
      have hside_tend : Tendsto (fun m ↦ (Wseq m).side) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro τ hτ
        obtain ⟨d₀, hd₀⟩ := exists_pow_lt_of_lt_one
          (div_pos hτ W.side_pos) (show (1 / 2 : ℝ) < 1 by norm_num)
        obtain ⟨N₀, hN₀⟩ := hbdd d₀
        refine ⟨N₀, fun m hm ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (Wseq m).side_pos]
        have hd_gt : d₀ < (W.level - (Wseq m).level).toNat := hN₀ m hm
        have hlev_le : (Wseq m).level ≤ W.level - (d₀ : ℤ) := by
          have := (hWseq_mem m).1.1; omega
        have hle : (Wseq m).side ≤ W.side * (1 / 2 : ℝ) ^ d₀ := by
          rw [DyadicCube.side_def, DyadicCube.side_def]
          calc (2 : ℝ) ^ (Wseq m).level
              ≤ (2 : ℝ) ^ (W.level - (d₀ : ℤ)) := zpow_le_zpow_right₀ one_le_two hlev_le
            _ = (2 : ℝ) ^ W.level * (1 / 2 : ℝ) ^ d₀ := by
                rw [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv,
                  one_div, inv_pow]
        have hlt : W.side * (1 / 2 : ℝ) ^ d₀ < τ := by
          have := (lt_div_iff₀ W.side_pos).mp hd₀; linarith
        exact hle.trans_lt hlt
      have hdiff_tend : Tendsto (fun m ↦ yseq (M₀ + m) - g (Wseq m).center) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦
          (coronaPiece_dist_center_lt hg hδ1 (ih_prox (Wseq m)) (hWseq_y m)).le) ?_
        simpa using hside_tend.const_mul (coronaDiamFactor n L)
      have hlim_shift : Tendsto (fun m ↦ yseq (M₀ + m)) atTop (𝓝 y) :=
        hylim.comp (StrictMono.tendsto_atTop fun a b hab ↦ Nat.add_lt_add_left hab M₀)
      have hg_tend : Tendsto (fun m ↦ g (Wseq m).center) atTop (𝓝 y) := by
        have h := hlim_shift.sub hdiff_tend
        simpa [sub_sub_cancel] using h
      have hg_in_P : ∀ m, g (Wseq m).center ∈ coronaPatch Q₀ g ε δ W := fun m ↦
        hP_skel (Wseq m).center (Or.inr ⟨Wseq m, (hWseq_mem m).1, rfl⟩)
      exact Or.inl (hP_cl.mem_of_tendsto hg_tend (Eventually.of_forall hg_in_P))

/-- All-balls upper ADR step for `coronaPiece` at an alive good cube `W`. -/
private lemma coronaPiece_good_upper (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar) {k : ℕ}
    (hP_sub_G : coronaPatch Q₀ g ε δ W ⊆ coronaGraph Q₀ g ε δ W)
    (ih_prox : ∀ W', ∀ y ∈ coronaPiece Q₀ g ε δ k W',
      ∃ u ∈ W'.dilate 1, ‖y - g u‖ ≤ (δ / 8) * W'.side)
    (ih_up : ∀ W' y ρ, 0 < ρ →
      μH[n] (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ) ≤
        ENNReal.ofReal (coronaUpperConst n L δ k * ρ ^ n))
    (y : EuclideanSpace ℝ (Fin (n + 1))) {ρ : ℝ} (hρ : 0 < ρ) :
    μH[n] ((coronaPatch Q₀ g ε δ W ∪
      ⋃ W' ∈ {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'},
        coronaPiece Q₀ g ε δ k W') ∩ Metric.ball y ρ) ≤
      ENNReal.ofReal (coronaUpperConst n L δ (k + 1) * ρ ^ n) := by
  classical
  let 𝒲 : Set (DyadicCube n) :=
    {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'}
  have hΓ_rot := isRotatedLipschitzGraphWith_coronaGraph hn hg hδ0 hε0 hεδ halW hWroot
  let 𝒲_large : Set (DyadicCube n) :=
    {W' ∈ 𝒲 | (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ).Nonempty ∧
      ρ ≤ (δ / 16) * W'.side}
  let 𝒲_small : Set (DyadicCube n) :=
    {W' ∈ 𝒲 | (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ).Nonempty ∧
      (δ / 16) * W'.side < ρ}
  have hsplit : (coronaPatch Q₀ g ε δ W ∪ ⋃ W' ∈ 𝒲, coronaPiece Q₀ g ε δ k W') ∩
        Metric.ball y ρ ⊆
      (coronaGraph Q₀ g ε δ W ∩ Metric.ball y ρ) ∪
      (⋃ W' ∈ 𝒲_large, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)) ∪
      (⋃ W' ∈ 𝒲_small, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)) := by
    rintro z ⟨hzP | hzU, hzb⟩
    · exact Or.inl (Or.inl ⟨hP_sub_G hzP, hzb⟩)
    · obtain ⟨W', hW', hzW'⟩ := Set.mem_iUnion₂.mp hzU
      by_cases hlg : ρ ≤ (δ / 16) * W'.side
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
          ⟨W', ⟨hW', ⟨z, hzW', hzb⟩, hlg⟩, hzW', hzb⟩))
      · exact Or.inr (Set.mem_iUnion₂.mpr
          ⟨W', ⟨hW', ⟨z, hzW', hzb⟩, not_le.mp hlg⟩, hzW', hzb⟩)
  have hpatch_le : μH[n] (coronaGraph Q₀ g ε δ W ∩ Metric.ball y ρ) ≤
      ENNReal.ofReal (lipschitzGraphADRConst n (1 / 2) * (2 : ℝ) ^ n * ρ ^ n) := by
    refine (rotatedGraph_measure_inter_ball_le hn hΓ_rot y hρ).trans_eq ?_
    congr 1; rw [mul_pow]; ring
  have hlarge_le : μH[n] (⋃ W' ∈ 𝒲_large, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)) ≤
      ENNReal.ofReal ((26 : ℝ) ^ n * coronaUpperConst n L δ k * ρ ^ n) := by
    by_cases hne : 𝒲_large.Nonempty
    · obtain ⟨W₁, hW₁_lg⟩ := hne
      have hneigh : ∀ W₂ ∈ 𝒲_large, (W₁.dilate 3 ∩ W₂.dilate 3).Nonempty := fun W₂ hW₂ ↦ by
        by_contra hdisj_not
        have hdisj3 : Disjoint (W₁.dilate 3) (W₂.dilate 3) :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hdisj_not)
        obtain ⟨z₁, hz₁_p, hz₁_b⟩ := hW₁_lg.2.1
        obtain ⟨z₂, hz₂_p, hz₂_b⟩ := hW₂.2.1
        obtain ⟨u₁, hu₁, hzu₁⟩ := ih_prox W₁ z₁ hz₁_p
        obtain ⟨u₂, hu₂, hzu₂⟩ := ih_prox W₂ z₂ hz₂_p
        have hsep := whitneyStop_nonneighbor_image_sep hn hg hδ0 hε0 hεδ halW hWroot
          hW₁_lg.1.1 hW₂.1.1 hdisj3 hu₁ hu₂
        have hz12 : ‖z₁ - z₂‖ < 2 * ρ := by
          rw [Metric.mem_ball, dist_eq_norm] at hz₁_b hz₂_b
          have htri := norm_sub_le_norm_sub_add_norm_sub z₁ y z₂
          rw [norm_sub_rev y z₂] at htri; linarith
        have hgu12 : ‖g u₁ - g u₂‖ ≤ ‖g u₁ - z₁‖ + ‖z₁ - z₂‖ + ‖z₂ - g u₂‖ := by
          have a := norm_sub_le_norm_sub_add_norm_sub (g u₁) z₁ (g u₂)
          have b := norm_sub_le_norm_sub_add_norm_sub z₁ z₂ (g u₂)
          linarith
        rw [norm_sub_rev (g u₁) z₁] at hgu12
        have hm1 : W₁.side ≤ max W₁.side W₂.side := le_max_left _ _
        have hm2 : W₂.side ≤ max W₁.side W₂.side := le_max_right _ _
        have hρ_max : ρ ≤ (δ / 16) * max W₁.side W₂.side :=
          hW₁_lg.2.2.trans (mul_le_mul_of_nonneg_left hm1 (by positivity))
        nlinarith
      have hfin_lg : 𝒲_large.Finite := by
        by_contra hinf
        obtain ⟨𝓢, h𝓢_sub, h𝓢_card⟩ :=
          Set.Infinite.exists_subset_card_eq hinf (26 ^ n + 1)
        have hle26 := card_whitneyStop_neighbors_le halW hW₁_lg.1.1 (𝓢 := 𝓢)
          fun W₂ hW₂ ↦ ⟨(h𝓢_sub hW₂).1.1, hneigh W₂ (h𝓢_sub hW₂)⟩
        omega
      let 𝓢 : Finset (DyadicCube n) := hfin_lg.toFinset
      have hcard26 : 𝓢.card ≤ 26 ^ n :=
        card_whitneyStop_neighbors_le halW hW₁_lg.1.1 fun W₂ hW₂ ↦
          ⟨(hfin_lg.mem_toFinset.mp hW₂).1.1, hneigh W₂ (hfin_lg.mem_toFinset.mp hW₂)⟩
      have hunion_eq : (⋃ W' ∈ 𝒲_large, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)) =
          ⋃ W' ∈ 𝓢, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ) := by
        ext z; simp [𝓢]
      rw [hunion_eq]
      calc μH[n] (⋃ W' ∈ 𝓢, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ))
          ≤ ∑ W' ∈ 𝓢, μH[n] (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _W' ∈ 𝓢, ENNReal.ofReal (coronaUpperConst n L δ k * ρ ^ n) :=
            Finset.sum_le_sum fun W' _ ↦ ih_up W' y ρ hρ
        _ = ENNReal.ofReal ((𝓢.card : ℝ) * (coronaUpperConst n L δ k * ρ ^ n)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((26 : ℝ) ^ n * coronaUpperConst n L δ k * ρ ^ n) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hcr : (𝓢.card : ℝ) ≤ (26 : ℝ) ^ n := by exact_mod_cast hcard26
            have hCk := coronaUpperConst_pos n L hδ0 k
            calc (𝓢.card : ℝ) * (coronaUpperConst n L δ k * ρ ^ n)
                ≤ (26 : ℝ) ^ n * (coronaUpperConst n L δ k * ρ ^ n) :=
                  mul_le_mul_of_nonneg_right hcr (by positivity)
              _ = (26 : ℝ) ^ n * coronaUpperConst n L δ k * ρ ^ n := by ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  let K₁ : ℝ := 8 * Real.sqrt n * (L : ℝ) / δ + 3
  let K₂ : ℝ := 8 * Real.sqrt n / δ + 4 * K₁ / δ
  have hsmall_le : μH[n] (⋃ W' ∈ 𝒲_small, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)) ≤
      ENNReal.ofReal ((coronaDiamFactor n L) ^ n * (2 * K₂) ^ n *
        coronaUpperConst n L δ k * ρ ^ n) := by
    by_cases hne : 𝒲_small.Nonempty
    · obtain ⟨W₀, hW₀_sm⟩ := hne
      have hcenter_near : ∀ W' ∈ 𝒲_small, ‖g W'.center - y‖ < K₁ * ρ := fun W' hW' ↦ by
        obtain ⟨z, hz_p, hz_b⟩ := hW'.2.1
        obtain ⟨u, hu_d1, hzu⟩ := ih_prox W' z hz_p
        have hW'side : W'.side < 16 / δ * ρ := by
          have h := hW'.2.2
          have h2 : W'.side < 16 * ρ / δ := by rw [lt_div_iff₀ hδ0]; linarith
          linarith [show 16 / δ * ρ = 16 * ρ / δ by ring]
        have huc : ‖u - W'.center‖ ≤ (Real.sqrt n / 2) * W'.side := by
          have hlinf : linfDist u W'.center ≤ (1 / 2 : ℝ) * W'.side :=
            linfDist_le_of_forall (mul_nonneg (by norm_num) W'.side_nonneg) fun i ↦
              (DyadicCube.mem_dilate_iff.mp hu_d1) i
          calc ‖u - W'.center‖ ≤ Real.sqrt n * linfDist u W'.center :=
                norm_sub_le_sqrt_mul_linfDist u W'.center
            _ ≤ Real.sqrt n * ((1 / 2 : ℝ) * W'.side) :=
                mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg n)
            _ = (Real.sqrt n / 2) * W'.side := by ring
        have hgu : ‖g W'.center - g u‖ ≤ (8 * Real.sqrt n * (L : ℝ) / δ) * ρ := by
          rw [norm_sub_rev]
          calc ‖g u - g W'.center‖ ≤ (L : ℝ) * ‖u - W'.center‖ := by
                simpa [dist_eq_norm] using hg.dist_le_mul u W'.center
            _ ≤ (L : ℝ) * ((Real.sqrt n / 2) * W'.side) :=
                mul_le_mul_of_nonneg_left huc L.coe_nonneg
            _ ≤ (L : ℝ) * ((Real.sqrt n / 2) * (16 / δ * ρ)) := by
                refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
                exact mul_le_mul_of_nonneg_left hW'side.le (by positivity)
            _ = (8 * Real.sqrt n * (L : ℝ) / δ) * ρ := by ring
        have hzu' : ‖g u - z‖ < 2 * ρ := by rw [norm_sub_rev]; linarith [hW'.2.2]
        rw [Metric.mem_ball, dist_eq_norm] at hz_b
        have htri : ‖g W'.center - y‖ ≤ ‖g W'.center - g u‖ + ‖g u - z‖ + ‖z - y‖ := by
          have a := norm_sub_le_norm_sub_add_norm_sub (g W'.center) (g u) y
          have b := norm_sub_le_norm_sub_add_norm_sub (g u) z y
          linarith
        simp only [K₁]; linarith
      have hbox_sub : (⋃ W' ∈ 𝒲_small, W'.toSet) ⊆
          {u : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |u i - W₀.center i| ≤ K₂ * ρ} := by
        rintro u hu
        obtain ⟨W', hW', huW'⟩ := Set.mem_iUnion₂.mp hu
        have hW'side : W'.side < 16 / δ * ρ := by
          have h := hW'.2.2
          have h2 : W'.side < 16 * ρ / δ := by rw [lt_div_iff₀ hδ0]; linarith
          linarith [show 16 / δ * ρ = 16 * ρ / δ by ring]
        have hbi := whitneyStop_centers_bilipschitz hn hg hδ0 hε0 hεδ halW hWroot
          hW'.1.1 hW₀_sm.1.1
        have hg_diff : ‖g W'.center - g W₀.center‖ < 2 * K₁ * ρ := by
          have a := hcenter_near W' hW'
          have b := hcenter_near W₀ hW₀_sm
          have htri := norm_sub_le_norm_sub_add_norm_sub (g W'.center) y (g W₀.center)
          rw [norm_sub_rev y (g W₀.center)] at htri; linarith
        have hc_diff : ‖W'.center - W₀.center‖ ≤ (4 * K₁ / δ) * ρ := by
          have h1 : (δ / 2) * ‖W'.center - W₀.center‖ ≤ 2 * K₁ * ρ := hbi.trans hg_diff.le
          have h2 : ‖W'.center - W₀.center‖ ≤ (2 * K₁ * ρ) / (δ / 2) :=
            (le_div_iff₀' (by positivity)).mpr h1
          refine h2.trans_eq ?_; field_simp [hδ0.ne']; ring
        intro i
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg n)]; norm_num; exact_mod_cast hn
        have hu1 : |u i - W'.center i| ≤ (8 * Real.sqrt n / δ) * ρ := by
          have h1 := (DyadicCube.mem_dilate_iff.mp (W'.toSet_subset_dilate_one huW')) i
          have h2 : (1 / 2 : ℝ) * W'.side ≤ (8 / δ) * ρ := by
            calc (1 / 2 : ℝ) * W'.side ≤ (1 / 2 : ℝ) * (16 / δ * ρ) :=
                  mul_le_mul_of_nonneg_left hW'side.le (by norm_num)
              _ = (8 / δ) * ρ := by ring
          have h3 : (8 / δ) * ρ ≤ (8 * Real.sqrt n / δ) * ρ := by
            have : 8 / δ ≤ 8 * Real.sqrt n / δ :=
              div_le_div_of_nonneg_right (by linarith) hδ0.le
            exact mul_le_mul_of_nonneg_right this hρ.le
          exact h1.trans (h2.trans h3)
        have hci : |W'.center i - W₀.center i| ≤ (4 * K₁ / δ) * ρ :=
          (show |W'.center i - W₀.center i| ≤ ‖W'.center - W₀.center‖ by
            simpa [PiLp.sub_apply] using
              PiLp.norm_apply_le (W'.center - W₀.center) i).trans hc_diff
        have htri := abs_sub_le (u i) (W'.center i) (W₀.center i)
        simp only [K₂]; linarith
      have hterm : ∀ W' ∈ 𝒲_small,
          μH[n] (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ) ≤
            ENNReal.ofReal (coronaUpperConst n L δ k * (coronaDiamFactor n L) ^ n) *
              volume W'.toSet := fun W' hW' ↦ by
        have hsub_b : coronaPiece Q₀ g ε δ k W' ⊆
            Metric.ball (g W'.center) (coronaDiamFactor n L * W'.side) := fun z hz ↦ by
          rw [Metric.mem_ball, dist_eq_norm]
          exact coronaPiece_dist_center_lt hg hδ1 (ih_prox W') hz
        have hup := ih_up W' (g W'.center) (coronaDiamFactor n L * W'.side)
          (mul_pos (coronaDiamFactor_pos n L) W'.side_pos)
        calc μH[n] (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)
            ≤ μH[n] (coronaPiece Q₀ g ε δ k W' ∩
                Metric.ball (g W'.center) (coronaDiamFactor n L * W'.side)) :=
              measure_mono (fun z hz ↦ ⟨hz.1, hsub_b hz.1⟩)
          _ ≤ ENNReal.ofReal (coronaUpperConst n L δ k *
                (coronaDiamFactor n L * W'.side) ^ n) := hup
          _ = ENNReal.ofReal (coronaUpperConst n L δ k * (coronaDiamFactor n L) ^ n) *
                volume W'.toSet := by
              rw [W'.volume_toSet, ← ENNReal.ofReal_mul (by
                have := coronaUpperConst_pos n L hδ0 k
                have := coronaDiamFactor_pos n L; positivity)]
              congr 1; rw [mul_pow]; ring
      have hdisj_sm : 𝒲_small.PairwiseDisjoint DyadicCube.toSet :=
        (pairwiseDisjoint_isWhitneyStop halW).subset fun W' hW' ↦ hW'.1.1
      have hvol_sm : ∑' W' : 𝒲_small, volume W'.1.toSet ≤
          ENNReal.ofReal ((2 * K₂ * ρ) ^ n) := by
        have hmeas_eq : ∑' W' : 𝒲_small, volume W'.1.toSet =
            volume (⋃ W' : 𝒲_small, W'.1.toSet) := by
          symm
          refine measure_iUnion (f := fun W' : 𝒲_small ↦ W'.1.toSet) ?_
            fun a ↦ a.1.measurableSet_toSet
          intro a b hab
          exact hdisj_sm a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
        have hunion_eq : (⋃ W' : 𝒲_small, W'.1.toSet) = ⋃ W' ∈ 𝒲_small, W'.toSet := by
          ext u; simp
        rw [hmeas_eq, hunion_eq]
        refine (measure_mono hbox_sub).trans ?_
        have hK2 : 0 ≤ K₂ := by simp only [K₂, K₁]; positivity
        rw [volume_linfClosedBox W₀.center (mul_nonneg hK2 hρ.le)]
        exact le_of_eq (by congr 1; ring)
      have hunion_sub : (⋃ W' ∈ 𝒲_small, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)) =
          ⋃ W' : 𝒲_small, (coronaPiece Q₀ g ε δ k W'.1 ∩ Metric.ball y ρ) := by
        ext z; simp
      rw [hunion_sub]
      calc μH[n] (⋃ W' : 𝒲_small, (coronaPiece Q₀ g ε δ k W'.1 ∩ Metric.ball y ρ))
          ≤ ∑' W' : 𝒲_small, μH[n] (coronaPiece Q₀ g ε δ k W'.1 ∩ Metric.ball y ρ) :=
            measure_iUnion_le _
        _ ≤ ∑' W' : 𝒲_small,
              ENNReal.ofReal (coronaUpperConst n L δ k * (coronaDiamFactor n L) ^ n) *
                volume W'.1.toSet :=
            tsum_le_tsum fun W' ↦ hterm W'.1 W'.2
        _ = ENNReal.ofReal (coronaUpperConst n L δ k * (coronaDiamFactor n L) ^ n) *
              ∑' W' : 𝒲_small, volume W'.1.toSet := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (coronaUpperConst n L δ k * (coronaDiamFactor n L) ^ n) *
              ENNReal.ofReal ((2 * K₂ * ρ) ^ n) :=
            mul_le_mul_of_nonneg_left hvol_sm zero_le
        _ = ENNReal.ofReal ((coronaDiamFactor n L) ^ n * (2 * K₂) ^ n *
              coronaUpperConst n L δ k * ρ ^ n) := by
            rw [← ENNReal.ofReal_mul (by
              have := coronaUpperConst_pos n L hδ0 k
              have := coronaDiamFactor_pos n L; positivity)]
            congr 1; rw [mul_pow]; ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  calc μH[n] ((coronaPatch Q₀ g ε δ W ∪ ⋃ W' ∈ 𝒲, coronaPiece Q₀ g ε δ k W') ∩ Metric.ball y ρ)
      ≤ μH[n] (coronaGraph Q₀ g ε δ W ∩ Metric.ball y ρ) +
          μH[n] (⋃ W' ∈ 𝒲_large, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)) +
          μH[n] (⋃ W' ∈ 𝒲_small, (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ)) := by
        refine (measure_mono hsplit).trans ?_
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (lipschitzGraphADRConst n (1 / 2) * (2 : ℝ) ^ n * ρ ^ n) +
          ENNReal.ofReal ((26 : ℝ) ^ n * coronaUpperConst n L δ k * ρ ^ n) +
          ENNReal.ofReal ((coronaDiamFactor n L) ^ n * (2 * K₂) ^ n *
            coronaUpperConst n L δ k * ρ ^ n) :=
        add_le_add (add_le_add hpatch_le hlarge_le) hsmall_le
    _ ≤ ENNReal.ofReal (coronaUpperConst n L δ (k + 1) * ρ ^ n) := by
        have hCk := coronaUpperConst_pos n L hδ0 k
        have hLG := lipschitzGraphADRConst_pos n (1 / 2)
        have hRd := coronaDiamFactor_pos n L
        have hK1 : 0 ≤ K₁ := by simp only [K₁]; positivity
        have hK2 : 0 ≤ K₂ := by simp only [K₂]; positivity
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [coronaUpperConst_succ]
        have hnon : 0 ≤ (2 : ℝ) ^ n * coronaUpperConst n L δ k * ρ ^ n := by positivity
        simp only [K₂, K₁]
        nlinarith

/-- Lower BPLG step for `coronaPiece` at an alive good cube `W`. -/
private lemma coronaPiece_good_lower (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar) {k : ℕ}
    (hP_skel : ∀ u ∈ treeSkeleton Q₀ g ε δ W, g u ∈ coronaPatch Q₀ g ε δ W)
    (hP_bplg : ∀ y ∈ coronaPatch Q₀ g ε δ W, ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ coronaDiamFactor n L * W.side →
      ENNReal.ofReal ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        (δ / (32 * coronaDiamFactor n L)) ^ n * ρ ^ n) ≤
        μH[n] (coronaPatch Q₀ g ε δ W ∩ Metric.ball y ρ ∩ coronaGraph Q₀ g ε δ W))
    (ih_prox : ∀ W', ∀ y ∈ coronaPiece Q₀ g ε δ k W',
      ∃ u ∈ W'.dilate 1, ‖y - g u‖ ≤ (δ / 8) * W'.side)
    (ih_bplg : ∀ W', ∀ y ∈ coronaPiece Q₀ g ε δ k W', ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ coronaDiamFactor n L * W'.side →
      ∃ Γ, IsRotatedLipschitzGraphWith (1 / 2 : ℝ≥0) Γ ∧
        ENNReal.ofReal (coronaLowerConst n L δ k * ρ ^ n) ≤
          μH[n] (coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y ρ ∩ Γ))
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ coronaPatch Q₀ g ε δ W ∪
      ⋃ W' ∈ {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'},
        coronaPiece Q₀ g ε δ k W')
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ coronaDiamFactor n L * W.side) :
    ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))),
      IsRotatedLipschitzGraphWith (1 / 2 : ℝ≥0) Γ ∧
      ENNReal.ofReal (coronaLowerConst n L δ (k + 1) * ρ ^ n) ≤
        μH[n] ((coronaPatch Q₀ g ε δ W ∪
          ⋃ W' ∈ {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'},
            coronaPiece Q₀ g ε δ k W') ∩ Metric.ball y ρ ∩ Γ) := by
  let 𝒲 : Set (DyadicCube n) :=
    {W' : DyadicCube n | isWhitneyStop Q₀ g ε δ W W' ∧ isAlive Q₀ g ε δ W'}
  have hΓ_rot := isRotatedLipschitzGraphWith_coronaGraph hn hg hδ0 hε0 hεδ halW hWroot
  rcases hy with hyP | hyU
  · refine ⟨coronaGraph Q₀ g ε δ W, hΓ_rot, ?_⟩
    have hsub : coronaPatch Q₀ g ε δ W ∩ Metric.ball y ρ ∩ coronaGraph Q₀ g ε δ W ⊆
        (coronaPatch Q₀ g ε δ W ∪ ⋃ W' ∈ 𝒲, coronaPiece Q₀ g ε δ k W') ∩
          Metric.ball y ρ ∩ coronaGraph Q₀ g ε δ W :=
      fun z ⟨⟨hzP, hzb⟩, hzG⟩ ↦ ⟨⟨Or.inl hzP, hzb⟩, hzG⟩
    refine le_trans ?_ ((hP_bplg y hyP ρ hρ hρ_le).trans (measure_mono hsub))
    refine ENNReal.ofReal_le_ofReal ?_
    have hlow : coronaLowerConst n L δ (k + 1) ≤
        (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
          (δ / (64 * coronaDiamFactor n L)) ^ n := min_le_left _ _
    have h64 : (δ / (64 * coronaDiamFactor n L)) ^ n ≤
        (δ / (32 * coronaDiamFactor n L)) ^ n := by
      refine pow_le_pow_left₀ (by have := coronaDiamFactor_pos n L; positivity) ?_ n
      have hRd := coronaDiamFactor_pos n L
      exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
    have hω_nn : 0 ≤ (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
      ENNReal.toReal_nonneg
    calc coronaLowerConst n L δ (k + 1) * ρ ^ n
        ≤ ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
            (δ / (64 * coronaDiamFactor n L)) ^ n) * ρ ^ n :=
          mul_le_mul_of_nonneg_right hlow (pow_nonneg hρ.le n)
      _ ≤ ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
            (δ / (32 * coronaDiamFactor n L)) ^ n) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h64 hω_nn) (pow_nonneg hρ.le n)
  · obtain ⟨W', hW'mem, hyW'⟩ := Set.mem_iUnion₂.mp hyU
    by_cases hsmall : ρ ≤ 2 * (coronaDiamFactor n L * W'.side)
    · obtain ⟨Γ, hΓ, hmeas⟩ := ih_bplg W' y hyW' (ρ / 2) (half_pos hρ) (by linarith)
      refine ⟨Γ, hΓ, ?_⟩
      have hsub : coronaPiece Q₀ g ε δ k W' ∩ Metric.ball y (ρ / 2) ∩ Γ ⊆
          (coronaPatch Q₀ g ε δ W ∪ ⋃ W'' ∈ 𝒲, coronaPiece Q₀ g ε δ k W'') ∩
            Metric.ball y ρ ∩ Γ := fun z ⟨⟨hzW', hzb⟩, hzG⟩ ↦ by
        refine ⟨⟨Or.inr (Set.mem_iUnion₂.mpr ⟨W', hW'mem, hzW'⟩), ?_⟩, hzG⟩
        rw [Metric.mem_ball] at hzb ⊢; linarith
      refine le_trans ?_ (hmeas.trans (measure_mono hsub))
      refine ENNReal.ofReal_le_ofReal ?_
      have hlow : coronaLowerConst n L δ (k + 1) ≤ coronaLowerConst n L δ k / (2 : ℝ) ^ n :=
        min_le_right _ _
      calc coronaLowerConst n L δ (k + 1) * ρ ^ n
          ≤ (coronaLowerConst n L δ k / (2 : ℝ) ^ n) * ρ ^ n :=
            mul_le_mul_of_nonneg_right hlow (pow_nonneg hρ.le n)
        _ = coronaLowerConst n L δ k * (ρ / 2) ^ n := by rw [div_pow]; ring
    · push Not at hsmall
      refine ⟨coronaGraph Q₀ g ε δ W, hΓ_rot, ?_⟩
      have hy_c : ‖y - g W'.center‖ < ρ / 2 :=
        (coronaPiece_dist_center_lt hg hδ1 (ih_prox W') hyW').trans (by linarith)
      have hc_P : g W'.center ∈ coronaPatch Q₀ g ε δ W :=
        hP_skel W'.center (Or.inr ⟨W', hW'mem.1, rfl⟩)
      have hball_sub : Metric.ball (g W'.center) (ρ / 2) ⊆ Metric.ball y ρ := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have htri := norm_sub_le_norm_sub_add_norm_sub z (g W'.center) y
        rw [norm_sub_rev (g W'.center) y] at htri; linarith
      have hsub : coronaPatch Q₀ g ε δ W ∩ Metric.ball (g W'.center) (ρ / 2) ∩
            coronaGraph Q₀ g ε δ W ⊆
          (coronaPatch Q₀ g ε δ W ∪ ⋃ W'' ∈ 𝒲, coronaPiece Q₀ g ε δ k W'') ∩
            Metric.ball y ρ ∩ coronaGraph Q₀ g ε δ W :=
        fun z ⟨⟨hzP, hzb⟩, hzG⟩ ↦ ⟨⟨Or.inl hzP, hball_sub hzb⟩, hzG⟩
      have hmeas := hP_bplg (g W'.center) hc_P (ρ / 2) (half_pos hρ) (by linarith)
      refine le_trans ?_ (hmeas.trans (measure_mono hsub))
      refine ENNReal.ofReal_le_ofReal ?_
      have hlow : coronaLowerConst n L δ (k + 1) ≤
          (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
            (δ / (64 * coronaDiamFactor n L)) ^ n := min_le_left _ _
      calc coronaLowerConst n L δ (k + 1) * ρ ^ n
          ≤ (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
              (δ / (64 * coronaDiamFactor n L)) ^ n * ρ ^ n :=
            mul_le_mul_of_nonneg_right hlow (pow_nonneg hρ.le n)
        _ = (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
              (δ / (32 * coronaDiamFactor n L)) ^ n * (ρ / 2) ^ n := by
            rw [mul_assoc, mul_assoc]; congr 1
            rw [← mul_pow, ← mul_pow]; congr 1; ring

/-- **Master five-invariant induction for `MeasureTheory.coronaPiece`**: for every depth budget
$k \in \mathbb{N}$ and every dyadic cube $W$, `coronaPiece Q₀ g ε δ k W` is closed, stays within
$(\delta / 8) W.\mathrm{side}$ of $g(W.\mathrm{dilate}\,1)$, satisfies an all-balls upper ADR bound
with `coronaUpperConst n L δ k`, satisfies a rotated $\frac{1}{2}$-Lipschitz graph lower BPLG bound
up to scale `coronaDiamFactor n L * W.side` with `coronaLowerConst n L δ k`, and covers every
all-alive point $u \in W$ with `localDepth Q₀ g ε δ W u ≤ k`. -/
theorem coronaPiece_invariants (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    (Q₀ : DyadicCube n) (k : ℕ) (W : DyadicCube n) :
    IsClosed (coronaPiece Q₀ g ε δ k W) ∧
    (∀ y ∈ coronaPiece Q₀ g ε δ k W, ∃ u ∈ W.dilate 1, ‖y - g u‖ ≤ (δ / 8) * W.side) ∧
    (∀ y : EuclideanSpace ℝ (Fin (n + 1)), ∀ ρ : ℝ, 0 < ρ →
      μH[n] (coronaPiece Q₀ g ε δ k W ∩ Metric.ball y ρ) ≤
        ENNReal.ofReal (coronaUpperConst n L δ k * ρ ^ n)) ∧
    (∀ y ∈ coronaPiece Q₀ g ε δ k W, ∀ ρ : ℝ, 0 < ρ → ρ ≤ coronaDiamFactor n L * W.side →
      ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))),
        IsRotatedLipschitzGraphWith (1 / 2 : ℝ≥0) Γ ∧
        ENNReal.ofReal (coronaLowerConst n L δ k * ρ ^ n) ≤
          μH[n] (coronaPiece Q₀ g ε δ k W ∩ Metric.ball y ρ ∩ Γ)) ∧
    (∀ u ∈ W.toSet, W.level ≤ Q₀.level → W.toSet ⊆ Q₀.toSet →
      (∀ Q : DyadicCube n, Q.level ≤ Q₀.level → Q.toSet ⊆ Q₀.toSet → u ∈ Q.toSet →
        isAlive Q₀ g ε δ Q) →
      localDepth Q₀ g ε δ W u ≤ (k : ℕ∞) → g u ∈ coronaPiece Q₀ g ε δ k W) := by
  classical
  induction k generalizing W with
  | zero =>
    rw [coronaPiece_zero]
    refine ⟨isClosed_empty, fun _ h ↦ h.elim, fun _ _ _ ↦ by simp, fun _ h ↦ h.elim,
      fun u hu hWlev hWsub hall hdep ↦ ?_⟩
    exfalso
    have halW : isAlive Q₀ g ε δ W := hall W hWlev hWsub hu
    have h0 : (1 : ℕ∞) ≤ 0 := (one_le_localDepth halW hu).trans hdep
    exact absurd h0 (by decide)
  | succ k ih =>
    by_cases halW : isAlive Q₀ g ε δ W
    · by_cases hbadW : badApprox g ε W
      · -- Case 1: alive bad cube `W`
        let aliveKids : Finset (DyadicCube n) := W.children.filter fun C ↦ isAlive Q₀ g ε δ C
        have hpiece_eq : coronaPiece Q₀ g ε δ (k + 1) W =
            ⋃ C ∈ aliveKids, coronaPiece Q₀ g ε δ k C := by
          rw [coronaPiece_succ_bad k halW hbadW]
          ext y
          simp only [Set.mem_iUnion, aliveKids, Finset.mem_filter, Set.mem_ofPred_eq]
        rw [hpiece_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact isClosed_biUnion_finset fun C _ ↦ (ih C).1
        · intro y hy
          obtain ⟨C, hCmem, hyC⟩ := Set.mem_iUnion₂.mp hy
          have hCpar : C.parent = W :=
            DyadicCube.mem_children_iff.mp (Finset.mem_filter.mp hCmem).1
          obtain ⟨u, huC, hyu⟩ := (ih C).2.1 y hyC
          have hCsub_d1 : C.dilate 1 ⊆ W.dilate 1 := by
            rw [← C.closure_toSet, ← W.closure_toSet]
            exact closure_mono (hCpar ▸ C.subset_parent)
          have hCside : C.side ≤ W.side := by
            rw [← hCpar, DyadicCube.parent_side]; linarith [C.side_nonneg]
          exact ⟨u, hCsub_d1 huC, hyu.trans (mul_le_mul_of_nonneg_left hCside (by positivity))⟩
        · intro y ρ hρ
          have hsub : (⋃ C ∈ aliveKids, coronaPiece Q₀ g ε δ k C) ∩ Metric.ball y ρ ⊆
              ⋃ C ∈ aliveKids, (coronaPiece Q₀ g ε δ k C ∩ Metric.ball y ρ) := by
            rintro z ⟨hz, hzb⟩
            obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz
            exact Set.mem_iUnion₂.mpr ⟨C, hC, hzC, hzb⟩
          have hle_sum : μH[n] ((⋃ C ∈ aliveKids, coronaPiece Q₀ g ε δ k C) ∩ Metric.ball y ρ) ≤
              ∑ C ∈ aliveKids, ENNReal.ofReal (coronaUpperConst n L δ k * ρ ^ n) :=
            (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
              (Finset.sum_le_sum fun C _ ↦ (ih C).2.2.1 y ρ hρ))
          refine hle_sum.trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : (aliveKids.card : ℝ) ≤ (2 : ℝ) ^ n := by
            have h1 : aliveKids.card ≤ W.children.card := Finset.card_filter_le _ _
            rw [W.card_children] at h1; exact_mod_cast h1
          have hCk := coronaUpperConst_pos n L hδ0 k
          have hLG := lipschitzGraphADRConst_pos n (1 / 2)
          have hRd := coronaDiamFactor_pos n L
          have hK1 : 0 ≤ 8 * Real.sqrt n * (L : ℝ) / δ + 3 := by positivity
          have hK2 : 0 ≤ 8 * Real.sqrt n / δ + 4 * (8 * Real.sqrt n * (L : ℝ) / δ + 3) / δ := by
            positivity
          have hcup : (2 : ℝ) ^ n * coronaUpperConst n L δ k ≤ coronaUpperConst n L δ (k + 1) := by
            rw [coronaUpperConst_succ]
            have h0 : 0 ≤ lipschitzGraphADRConst n (1 / 2) * (2 : ℝ) ^ n := by positivity
            have h1 : 0 ≤ (26 : ℝ) ^ n := by positivity
            have h2 : 0 ≤ (coronaDiamFactor n L) ^ n *
                (2 * (8 * Real.sqrt n / δ + 4 * (8 * Real.sqrt n * (L : ℝ) / δ + 3) / δ)) ^ n :=
              by positivity
            nlinarith
          calc (aliveKids.card : ℝ) * (coronaUpperConst n L δ k * ρ ^ n)
              ≤ (2 : ℝ) ^ n * (coronaUpperConst n L δ k * ρ ^ n) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = ((2 : ℝ) ^ n * coronaUpperConst n L δ k) * ρ ^ n := by ring
            _ ≤ coronaUpperConst n L δ (k + 1) * ρ ^ n :=
                mul_le_mul_of_nonneg_right hcup (pow_nonneg hρ.le n)
        · intro y hy ρ hρ hρ_le
          obtain ⟨C, hCmem, hyC⟩ := Set.mem_iUnion₂.mp hy
          have hCpar : C.parent = W :=
            DyadicCube.mem_children_iff.mp (Finset.mem_filter.mp hCmem).1
          have hCside : 2 * C.side = W.side := by rw [← hCpar, DyadicCube.parent_side]
          have hρ2_le : ρ / 2 ≤ coronaDiamFactor n L * C.side := by
            rw [← hCside] at hρ_le; linarith
          obtain ⟨Γ, hΓ, hmeas⟩ := (ih C).2.2.2.1 y hyC (ρ / 2) (half_pos hρ) hρ2_le
          refine ⟨Γ, hΓ, ?_⟩
          have hsub : coronaPiece Q₀ g ε δ k C ∩ Metric.ball y (ρ / 2) ∩ Γ ⊆
              (⋃ C' ∈ aliveKids, coronaPiece Q₀ g ε δ k C') ∩ Metric.ball y ρ ∩ Γ := by
            rintro z ⟨⟨hzC, hzb⟩, hzΓ⟩
            refine ⟨⟨Set.mem_iUnion₂.mpr ⟨C, hCmem, hzC⟩, ?_⟩, hzΓ⟩
            rw [Metric.mem_ball] at hzb ⊢; linarith
          refine le_trans ?_ (hmeas.trans (measure_mono hsub))
          refine ENNReal.ofReal_le_ofReal ?_
          have hlow : coronaLowerConst n L δ (k + 1) ≤ coronaLowerConst n L δ k / (2 : ℝ) ^ n :=
            min_le_right _ _
          calc coronaLowerConst n L δ (k + 1) * ρ ^ n
              ≤ (coronaLowerConst n L δ k / (2 : ℝ) ^ n) * ρ ^ n :=
                mul_le_mul_of_nonneg_right hlow (pow_nonneg hρ.le n)
            _ = coronaLowerConst n L δ k * (ρ / 2) ^ n := by rw [div_pow]; ring
        · intro u hu _ _ hall hdep
          have hu_uni : u ∈ ⋃ C ∈ W.children, C.toSet := by
            rwa [← W.toSet_eq_biUnion_children]
          obtain ⟨C, hCmem, huC⟩ := Set.mem_iUnion₂.mp hu_uni
          have hCpar : C.parent = W := DyadicCube.mem_children_iff.mp hCmem
          have hClev : C.level ≤ Q₀.level := by
            have := halW.1; rw [← hCpar, DyadicCube.parent_level] at this; omega
          have hCsub : C.toSet ⊆ Q₀.toSet := (hCpar ▸ C.subset_parent).trans halW.2.1
          have halC : isAlive Q₀ g ε δ C := hall C hClev hCsub huC
          have hdrop := localDepth_add_one_le_of_bad_child halW hbadW hCmem halC huC
          have hdepC : localDepth Q₀ g ε δ C u ≤ (k : ℕ∞) := by
            have h1 : localDepth Q₀ g ε δ C u + 1 ≤ (k : ℕ∞) + 1 := by
              simpa [Nat.cast_add, Nat.cast_one] using hdrop.trans hdep
            exact WithTop.add_le_add_iff_right ENat.one_ne_top |>.mp h1
          exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCmem, halC⟩,
            (ih C).2.2.2.2 u huC hClev hCsub hall hdepC⟩
      · -- Case 2: alive good cube `W`
        have hWne : treeRoot Q₀ g ε δ W ≠ none := mt (treeRoot_eq_none_iff halW).mp hbadW
        obtain ⟨Rstar, hWroot⟩ := Option.ne_none_iff_exists'.mp hWne
        obtain ⟨hP_cl, hP_sub_G, hP_skel, hP_prox, hP_bplg⟩ :=
          coronaPatch_props hn hg hδ0 hδ1 hε0 hεδ halW hWroot
        rw [coronaPiece_succ_good k halW hbadW]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact coronaPiece_good_isClosed hg hδ1 hP_cl hP_skel (fun W' ↦ (ih W').1)
            (fun W' ↦ (ih W').2.1)
        · rintro y (hyP | hyU)
          · exact hP_prox y hyP
          · obtain ⟨W', hW'mem, hyW'⟩ := Set.mem_iUnion₂.mp hyU
            obtain ⟨u, huW', hyu⟩ := (ih W').2.1 y hyW'
            have hsub_d1 : W'.dilate 1 ⊆ W.dilate 1 := by
              rw [← W'.closure_toSet, ← W.closure_toSet]
              exact closure_mono hW'mem.1.2.1
            have hside_le : W'.side ≤ W.side := by
              rw [DyadicCube.side_def, DyadicCube.side_def]
              exact zpow_le_zpow_right₀ one_le_two hW'mem.1.1
            exact ⟨u, hsub_d1 huW', hyu.trans (mul_le_mul_of_nonneg_left hside_le (by positivity))⟩
        · intro y ρ hρ
          exact coronaPiece_good_upper hn hg hδ0 hδ1 hε0 hεδ halW hWroot hP_sub_G
            (fun W' ↦ (ih W').2.1) (fun W' y' ρ' hρ' ↦ (ih W').2.2.1 y' ρ' hρ') y hρ
        · intro y hy ρ hρ hρ_le
          exact coronaPiece_good_lower hn hg hδ0 hδ1 hε0 hεδ halW hWroot hP_skel hP_bplg
            (fun W' ↦ (ih W').2.1) (fun W' ↦ (ih W').2.2.2.1) hy hρ hρ_le
        · intro u hu _ _ hall hdep
          rcases mem_treeResidue_or_exists_whitneyStop halW hu with hres | ⟨W', hW', huW'⟩
          · exact Or.inl (hP_skel u (Or.inl hres))
          · have hW'lev : W'.level ≤ Q₀.level := hW'.1.trans halW.1
            have hW'sub : W'.toSet ⊆ Q₀.toSet := hW'.2.1.trans halW.2.1
            have halW' : isAlive Q₀ g ε δ W' := hall W' hW'lev hW'sub huW'
            have hdrop := localDepth_add_one_le_of_whitneyStop halW hbadW hW' halW' huW'
            have hdepW' : localDepth Q₀ g ε δ W' u ≤ (k : ℕ∞) := by
              have h1 : localDepth Q₀ g ε δ W' u + 1 ≤ (k : ℕ∞) + 1 := by
                simpa [Nat.cast_add, Nat.cast_one] using hdrop.trans hdep
              exact WithTop.add_le_add_iff_right ENat.one_ne_top |>.mp h1
            exact Or.inr (Set.mem_iUnion₂.mpr
              ⟨W', ⟨hW', halW'⟩, (ih W').2.2.2.2 u huW' hW'lev hW'sub hall hdepW'⟩)
    · -- Case 3: non-alive cube `W`
      rw [coronaPiece_succ_not_alive k halW]
      refine ⟨isClosed_empty, fun _ h ↦ h.elim, fun _ _ _ ↦ by simp, fun _ h ↦ h.elim,
        fun u hu hWlev hWsub hall _ ↦ (halW (hall W hWlev hWsub hu)).elim⟩

end CoronaPieceDefs

end MeasureTheory
