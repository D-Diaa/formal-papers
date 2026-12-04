module

public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraph

/-!
# Rotated Lipschitz Graph Patches and Nested Disjoint-Ball Trees

This module provides geometric building blocks for constructing codimension-one sets in
$\mathbb{R}^{n+1}$ with Big Pieces of Lipschitz Graphs (`MeasureTheory.HasBPLGWith`):

1. **Affine similarity invariance**: positive dilations and translations $x \mapsto a x + b$
   ($a > 0$) preserve `MeasureTheory.IsADRegularSetWith`,
   `MeasureTheory.IsRotatedLipschitzGraphWith`, and `MeasureTheory.HasBPLGWith` with identical
   quantitative constants.
2. **Cone-to-graph extension**: any subset of $\mathbb{R}^{n+1}$ parameterized by a map $g$
   satisfying a quantitative cone condition relative to an injective linear map
   $L : \mathbb{R}^n \to \mathbb{R}^{n+1}$ lies on a rotated $1$-Lipschitz graph.
3. **Closed rotated $1$-Lipschitz graph patches and layered disjoint-ball trees**:
   `MeasureTheory.graphPatch` satisfies uniform $\mathcal{H}^n$ upper and lower bounds, and
   iteratively attaching pairwise disjoint doubled-ball families of patches preserves closedness,
   unbounded diameter, universal upper Ahlfors–David regularity, and universal Big Pieces of
   rotated $1$-Lipschitz graphs (`MeasureTheory.HasPatchTreeBounds.addLayer`,
   `MeasureTheory.HasPatchTreeBounds.hasBPLGWith`).

## Main declarations

* `MeasureTheory.IsADRegularSetWith.affineSim_image`,
  `MeasureTheory.IsRotatedLipschitzGraphWith.affineSim_image`,
  `MeasureTheory.HasBPLGWith.affineSim_image`: invariance under $x \mapsto a x + b$ ($a > 0$).
* `MeasureTheory.exists_rotatedLipschitzGraph_of_cone`: rotated $1$-Lipschitz graph containing a
  cone-controlled image.
* `MeasureTheory.graphPatch`: compact patch on a rotated $1$-Lipschitz graph.
* `MeasureTheory.HasPatchTreeBounds`: inductive regularity and BPLG invariant for layered patch
  constructions, with base case `MeasureTheory.IsRotatedLipschitzGraphWith.hasPatchTreeBounds`,
  layer attachment `MeasureTheory.HasPatchTreeBounds.addLayer`, and upgrade
  `MeasureTheory.HasPatchTreeBounds.hasBPLGWith`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Affine similarity invariance -/

section AffineSimilarity

variable {n : ℕ}

/-- Positive affine similarities scale $d$-dimensional Hausdorff measure by $a^d$. -/
theorem hausdorffMeasure_image_affineSim {d : ℕ} {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + 1))) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    μH[d] ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • x + b) '' S) =
      ENNReal.ofReal (a ^ d) * μH[d] S := by
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ a • x + b
  let Tinv : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ a⁻¹ • (y - b)
  have hT_lip : LipschitzWith (Real.toNNReal a) T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal a ha.le]
    simp only [T, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ha.le, le_refl]
  have hTinv_lip : LipschitzWith (Real.toNNReal a⁻¹) Tinv := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal a⁻¹ (inv_nonneg.mpr ha.le)]
    simp only [Tinv, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), le_refl]
  have hinv : Tinv '' (T '' S) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa [T, Tinv, smul_smul, inv_mul_cancel₀ ha.ne'] using hy
    · intro hx
      exact ⟨T x, ⟨x, hx, rfl⟩, by simp [T, Tinv, smul_smul, inv_mul_cancel₀ ha.ne']⟩
  have hle : μH[d] (T '' S) ≤ ENNReal.ofReal (a ^ d) * μH[d] S := by
    have h1 := hT_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d) S
    have hcoe : ((Real.toNNReal a : ℝ≥0∞) ^ (d : ℝ)) = ENNReal.ofReal (a ^ d) := by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow ha.le]; rfl
    rwa [hcoe] at h1
  have hge : ENNReal.ofReal (a ^ d) * μH[d] S ≤ μH[d] (T '' S) := by
    have h1 := hTinv_lip.hausdorffMeasure_image_le (Nat.cast_nonneg d) (T '' S)
    rw [hinv] at h1
    have hcoe : ((Real.toNNReal a⁻¹ : ℝ≥0∞) ^ (d : ℝ)) = ENNReal.ofReal (a ^ d)⁻¹ := by
      rw [ENNReal.rpow_natCast, ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.mpr ha.le)]; rfl
    rw [hcoe] at h1
    have hmul := mul_le_mul_right h1 (ENNReal.ofReal (a ^ d))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ha.le d),
      mul_inv_cancel₀ (pow_pos ha d).ne', ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  exact le_antisymm hle hge

/-- Positive affine similarities preserve balls up to radius scaling. -/
theorem image_ball_affineSim {a : ℝ} (ha : 0 < a) (b x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • y + b) '' Metric.ball x r =
      Metric.ball (a • x + b) (a * r) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ha.le]
    exact mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using mem_ball.mp hy) ha
  · intro hz
    refine ⟨a⁻¹ • (z - b), mem_ball.mpr ?_, by simp [smul_smul, mul_inv_cancel₀ ha.ne']⟩
    rw [mem_ball, dist_eq_norm] at hz
    have h1 : dist (a⁻¹ • (z - b)) x = a⁻¹ * ‖z - (a • x + b)‖ := by
      have hsub : a⁻¹ • (z - b) - x = a⁻¹ • (z - (a • x + b)) := by
        rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    rw [h1]
    calc a⁻¹ * ‖z - (a • x + b)‖ < a⁻¹ * (a * r) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr ha)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

/-- Positive affine similarities scale extended diameter by `ENNReal.ofReal a`. -/
theorem ediam_image_affineSim {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + 1)))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Metric.ediam ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • x + b) '' E) =
      ENNReal.ofReal a * Metric.ediam E := by
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ a • x + b
  have hed (x y : EuclideanSpace ℝ (Fin (n + 1))) :
      edist (T x) (T y) = ENNReal.ofReal a * edist x y := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul ha.le]
    congr 1
    simp only [T, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ha.le]
  apply le_antisymm
  · refine Metric.ediam_le fun _ hx _ hy ↦ ?_
    rcases hx with ⟨x, hxE, rfl⟩
    rcases hy with ⟨y, hyE, rfl⟩
    rw [hed x y]
    exact mul_le_mul_right (Metric.edist_le_ediam_of_mem hxE hyE) (ENNReal.ofReal a)
  · have hpos : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    have hfin : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)]
    refine Metric.ediam_le fun x hxE y hyE ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin), mul_comm, ← hed x y]
    exact Metric.edist_le_ediam_of_mem ⟨x, hxE, rfl⟩ ⟨y, hyE, rfl⟩

/-- Positive affine similarities preserve `(n, C)`-Ahlfors–David regularity with the same
constant. -/
theorem IsADRegularSetWith.affineSim_image {C a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + 1))) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E) :
    IsADRegularSetWith n C ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • x + b) '' E) := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun x ↦ a • x + b
      invFun := fun y ↦ a⁻¹ • (y - b)
      left_inv := fun x ↦ by simp [smul_smul, inv_mul_cancel₀ ha.ne']
      right_inv := fun y ↦ by simp [smul_smul, mul_inv_cancel₀ ha.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hclosed : IsClosed (e '' E) := e.isClosed_image.mpr hE.isClosed
  have hne0 : μH[n] (e '' E) ≠ 0 := by
    change μH[n] ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • x + b) '' E) ≠ 0
    rw [hausdorffMeasure_image_affineSim ha b E]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos ha n)).ne' hE.hausdorffMeasure_ne_zero
  have hinj : Function.Injective e := e.injective
  have hr_diam_of : ∀ {r : ℝ}, ENNReal.ofReal r ≤ Metric.ediam (e '' E) →
      ENNReal.ofReal (r / a) ≤ Metric.ediam E := fun {r} hr_diam ↦ by
    change ENNReal.ofReal r ≤
      Metric.ediam ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • x + b) '' E) at hr_diam
    rw [ediam_image_affineSim ha b E] at hr_diam
    have hmul : ENNReal.ofReal a * ENNReal.ofReal (r / a) ≤ ENNReal.ofReal a * Metric.ediam E := by
      rw [← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ r ha.ne']
      exact hr_diam
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top).mp hmul
  change IsADRegularSetWith n C (e '' E)
  rw [isADRegularSetWith_iff]
  refine ⟨hclosed, hne0, hE.pos_constant, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ r hr hr_diam
    have hr' : 0 < r / a := div_pos hr ha
    have hinter : e '' (E ∩ Metric.ball x (r / a)) = e '' E ∩ Metric.ball (e x) r := by
      rw [Set.image_inter hinj]
      change e '' E ∩ (fun y ↦ a • y + b) '' Metric.ball x (r / a) =
        e '' E ∩ Metric.ball (a • x + b) r
      rw [image_ball_affineSim ha b x (r / a), mul_div_cancel₀ r ha.ne']
    rw [← hinter]
    change ENNReal.ofReal (C⁻¹ * r ^ n) ≤
      μH[n] ((fun y ↦ a • y + b) '' (E ∩ Metric.ball x (r / a)))
    rw [hausdorffMeasure_image_affineSim ha b]
    have hlow := hE.lower_bound hx hr' (hr_diam_of hr_diam)
    calc ENNReal.ofReal (C⁻¹ * r ^ n)
        = ENNReal.ofReal (a ^ n) * ENNReal.ofReal (C⁻¹ * (r / a) ^ n) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg ha.le n)]
            congr 1; rw [div_pow]; field_simp [ha.ne']
      _ ≤ ENNReal.ofReal (a ^ n) * μH[n] (E ∩ Metric.ball x (r / a)) :=
            mul_le_mul_right hlow (ENNReal.ofReal (a ^ n))
  · rintro _ ⟨x, hx, rfl⟩ r hr hr_diam
    have hr' : 0 < r / a := div_pos hr ha
    have hinter : e '' (E ∩ Metric.ball x (r / a)) = e '' E ∩ Metric.ball (e x) r := by
      rw [Set.image_inter hinj]
      change e '' E ∩ (fun y ↦ a • y + b) '' Metric.ball x (r / a) =
        e '' E ∩ Metric.ball (a • x + b) r
      rw [image_ball_affineSim ha b x (r / a), mul_div_cancel₀ r ha.ne']
    rw [← hinter]
    change μH[n] ((fun y ↦ a • y + b) '' (E ∩ Metric.ball x (r / a))) ≤
      ENNReal.ofReal (C * r ^ n)
    rw [hausdorffMeasure_image_affineSim ha b]
    have hup := hE.upper_bound hx hr' (hr_diam_of hr_diam)
    calc ENNReal.ofReal (a ^ n) * μH[n] (E ∩ Metric.ball x (r / a))
        ≤ ENNReal.ofReal (a ^ n) * ENNReal.ofReal (C * (r / a) ^ n) :=
            mul_le_mul_right hup (ENNReal.ofReal (a ^ n))
      _ = ENNReal.ofReal (C * r ^ n) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg ha.le n)]
            congr 1; rw [div_pow]; field_simp [ha.ne']

/-- Positive affine similarities preserve rotated $M$-Lipschitz graphs with the same Lipschitz
constant $M$. -/
theorem IsRotatedLipschitzGraphWith.affineSim_image {M : ℝ≥0} {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + 1))) {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΓ : IsRotatedLipschitzGraphWith M Γ) :
    IsRotatedLipschitzGraphWith M ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • x + b) '' Γ) := by
  obtain ⟨R, φ, hφ, rfl⟩ := hΓ
  let b' := R.symm b
  let w := b'.initCoords
  let t := b' (Fin.last n)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ a * φ (a⁻¹ • (v - w)) + t
  have hψ : LipschitzWith M ψ := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    simp only [ψ, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      abs_of_pos ha]
    have hd := hφ.dist_le_mul (a⁻¹ • (v₁ - w)) (a⁻¹ • (v₂ - w))
    rw [Real.dist_eq] at hd
    have hdist : dist (a⁻¹ • (v₁ - w)) (a⁻¹ • (v₂ - w)) = a⁻¹ * dist v₁ v₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    rw [hdist] at hd
    calc a * |φ (a⁻¹ • (v₁ - w)) - φ (a⁻¹ • (v₂ - w))|
        ≤ a * ((M : ℝ) * (a⁻¹ * dist v₁ v₂)) := mul_le_mul_of_nonneg_left hd ha.le
      _ = (M : ℝ) * dist v₁ v₂ := by field_simp [ha.ne']
  refine ⟨R, ψ, hψ, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(a • u + w).snocCoords (ψ (a • u + w)), ⟨a • u + w, rfl⟩, ?_⟩
    have hψ_eval : ψ (a • u + w) = a * φ u + t := by
      simp [ψ, smul_smul, inv_mul_cancel₀ ha.ne']
    rw [hψ_eval, EuclideanSpace.snocCoords_add, EuclideanSpace.snocCoords_smul,
      EuclideanSpace.snocCoords_initCoords_last b', map_add, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    let u := a⁻¹ • (v - w)
    refine ⟨R (u.snocCoords (φ u)), ⟨u.snocCoords (φ u), ⟨u, rfl⟩, rfl⟩, ?_⟩
    have h1 : a • u + w = v := by
      simp [u, smul_smul, mul_inv_cancel₀ ha.ne']
    have h2 : a * φ u + t = ψ v := rfl
    change a • R (u.snocCoords (φ u)) + b = R (v.snocCoords (ψ v))
    rw [← LinearIsometryEquiv.apply_symm_apply R b, ← map_smul, ← map_add]
    congr 1
    rw [← EuclideanSpace.snocCoords_initCoords_last (R.symm b), ← EuclideanSpace.snocCoords_smul,
      ← EuclideanSpace.snocCoords_add, h1, h2]

/-- Positive affine similarities preserve `MeasureTheory.HasBPLGWith` with identical constants. -/
theorem HasBPLGWith.affineSim_image {C ε a : ℝ} {M : ℝ≥0} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + 1))) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : HasBPLGWith n C ε M E) :
    HasBPLGWith n C ε M ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • x + b) '' E) := by
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ a • x + b
  have hinj : Function.Injective T := fun x y hxy ↦
    smul_right_injective _ ha.ne' (add_right_cancel hxy)
  refine ⟨hE.isADRegularSetWith.affineSim_image ha b, hE.eps_pos, hE.lip_pos, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ r hr hr_diam
  have hr' : 0 < r / a := div_pos hr ha
  have hr'_diam : ENNReal.ofReal (r / a) ≤ Metric.ediam E := by
    rw [ediam_image_affineSim ha b E] at hr_diam
    have hmul : ENNReal.ofReal a * ENNReal.ofReal (r / a) ≤ ENNReal.ofReal a * Metric.ediam E := by
      rw [← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ r ha.ne']
      exact hr_diam
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top).mp hmul
  obtain ⟨Γ, hΓ, hmeas⟩ := hE.exists_graph hx hr' hr'_diam
  refine ⟨T '' Γ, hΓ.affineSim_image ha b, ?_⟩
  have hinter : T '' (E ∩ Metric.ball x (r / a) ∩ Γ) = T '' E ∩ Metric.ball (T x) r ∩ T '' Γ := by
    rw [Set.image_inter hinj, Set.image_inter hinj, image_ball_affineSim ha b x (r / a),
      mul_div_cancel₀ r ha.ne']
  rw [← hinter, hausdorffMeasure_image_affineSim ha b]
  calc ENNReal.ofReal (ε * r ^ n)
      = ENNReal.ofReal (a ^ n) * ENNReal.ofReal (ε * (r / a) ^ n) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg ha.le n)]
          congr 1; rw [div_pow]; field_simp [ha.ne']
    _ ≤ ENNReal.ofReal (a ^ n) * μH[n] (E ∩ Metric.ball x (r / a) ∩ Γ) :=
          mul_le_mul_right hmeas (ENNReal.ofReal (a ^ n))

end AffineSimilarity

/-! ### Section 2: Rotated Lipschitz graphs from quantitative cone conditions -/

section ConeToGraph

/-- Given a subspace $W \subseteq \mathbb{R}^{n+1}$ of dimension $n$, construct a linear isometry
equivalence $R \in \mathrm{O}(n+1)$ mapping the horizontal coordinate hyperplane
$\{(u, 0) : u \in \mathbb{R}^n\}$ onto $W$. -/
theorem exists_linearIsometryEquiv_range_subspace {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hW : Module.finrank ℝ W = n) :
    ∃ R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ∀ w ∈ W, (R.symm w) (Fin.last n) = 0 ∧ ‖(R.symm w).initCoords‖ = ‖w‖ := by
  have hP : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hW] at hsum
    omega
  let bW : OrthonormalBasis (Fin n) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let bP : OrthonormalBasis (Fin 1) ℝ Wᗮ := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hP)
  let f : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun x ↦ (bW.repr.symm x.initCoords : EuclideanSpace ℝ (Fin (n + 1))) +
        (x (Fin.last n)) • (bP 0 : EuclideanSpace ℝ (Fin (n + 1)))
      map_add' := fun x y ↦ by
        simp only [EuclideanSpace.initCoords_add, map_add, Submodule.coe_add, PiLp.add_apply,
          add_smul]
        abel
      map_smul' := fun c x ↦ by
        simp only [EuclideanSpace.initCoords_smul, map_smul, Submodule.coe_smul, PiLp.smul_apply,
          smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
    intro x
    have horth : ⟪(bW.repr.symm x.initCoords : EuclideanSpace ℝ (Fin (n + 1))),
        (x (Fin.last n)) • (bP 0 : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ = 0 := by
      rw [inner_smul_right,
        Submodule.inner_right_of_mem_orthogonal (bW.repr.symm x.initCoords).2 (bP 0).2, mul_zero]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(bW.repr.symm x.initCoords : EuclideanSpace ℝ (Fin (n + 1))) +
        (x (Fin.last n)) • (bP 0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = ‖x‖ ^ 2
    have h1 : ‖(bW.repr.symm x.initCoords : EuclideanSpace ℝ (Fin (n + 1)))‖ = ‖x.initCoords‖ :=
      LinearIsometryEquiv.norm_map bW.repr.symm x.initCoords
    have h2 : ‖(bP 0 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
      bP.orthonormal.1 0
    rw [norm_add_sq_real, horth, mul_zero, add_zero, h1, norm_smul, h2, mul_one,
      Real.norm_eq_abs, sq_abs]
    have hx := EuclideanSpace.norm_sq_snocCoords x.initCoords (x (Fin.last n))
    rw [EuclideanSpace.snocCoords_initCoords_last] at hx
    exact hx.symm
  let fi : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ⟨f, hnorm⟩
  let R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    fi.toLinearIsometryEquiv rfl
  refine ⟨R, fun w hw ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin n) := bW.repr ⟨w, hw⟩
  have hRu : R (u.snocCoords 0) = w := by
    change f (u.snocCoords 0) = w
    simp [f, u]
  have hsymm : R.symm w = u.snocCoords 0 := by
    rw [← hRu, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨by rw [hsymm, EuclideanSpace.snocCoords_last], ?_⟩
  rw [hsymm, EuclideanSpace.initCoords_snocCoords]
  simp [u]

/-- If $L : \mathbb{R}^n \to \mathbb{R}^{n+1}$ is $\sigma$-expanding and $g$ satisfies the cone
bound $\lVert (g(u_1) - g(u_2)) - L(u_1 - u_2) \rVert \le \frac{\sigma}{2} \lVert u_1 - u_2 \rVert$
on $U \subseteq \mathbb{R}^n$, then $g(U)$ is contained in a rotated $1$-Lipschitz graph. -/
theorem exists_rotatedLipschitzGraph_of_cone {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hL : ∀ v, σ * ‖v‖ ≤ ‖L v‖)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hcone : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖(g u₁ - g u₂) - L (u₁ - u₂)‖ ≤ (σ / 2) * ‖u₁ - u₂‖) :
    ∃ (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      LipschitzWith 1 φ ∧
        ∀ u ∈ U,
          g u = R (((R.symm (g u)).initCoords).snocCoords (φ (R.symm (g u)).initCoords)) := by
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : σ * ‖v‖ ≤ 0 := by simpa [hv] using hL v
    have hvn : ‖v‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hσ) (norm_nonneg v)
    exact norm_eq_zero.mp hvn
  have hW : Module.finrank ℝ (LinearMap.range L) = n := by
    rw [LinearMap.finrank_range_of_inj hLinj, finrank_euclideanSpace_fin]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_range_subspace (LinearMap.range L) hW
  let P : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) := fun y ↦ (R.symm y).initCoords
  let h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ (R.symm y) (Fin.last n)
  have hlip_pair : ∀ u₁ ∈ U, ∀ u₂ ∈ U, |h (g u₁) - h (g u₂)| ≤ dist (P (g u₁)) (P (g u₂)) := by
    intro u₁ hu₁ u₂ hu₂
    let w := L (u₁ - u₂)
    let e := (g u₁ - g u₂) - w
    have hw_mem : w ∈ LinearMap.range L := ⟨u₁ - u₂, rfl⟩
    have hw_norm : σ * ‖u₁ - u₂‖ ≤ ‖w‖ := hL (u₁ - u₂)
    have he_norm : ‖e‖ ≤ ‖w‖ / 2 := (hcone u₁ hu₁ u₂ hu₂).trans (by linarith)
    have hRw := hR w hw_mem
    have hg_eq : g u₁ - g u₂ = w + e := by simp [e]
    have hh_sub : h (g u₁) - h (g u₂) = h e := by
      have hlin : R.symm (g u₁) - R.symm (g u₂) = R.symm w + R.symm e := by
        rw [← map_sub, hg_eq, map_add]
      change (R.symm (g u₁) - R.symm (g u₂)) (Fin.last n) = (R.symm e) (Fin.last n)
      rw [hlin, PiLp.add_apply, hRw.1, zero_add]
    have hhe : |h e| ≤ ‖e‖ := by
      have h1 : |h e| = ‖(R.symm e) (Fin.last n)‖ := rfl
      rw [h1]
      exact (PiLp.norm_apply_le (R.symm e) (Fin.last n)).trans_eq (R.symm.norm_map e)
    have hP_sub : P (g u₁) - P (g u₂) = P w + P e := by
      simp only [P, ← EuclideanSpace.initCoords_sub, ← map_sub, hg_eq, map_add,
        EuclideanSpace.initCoords_add]
    have hPe : ‖P e‖ ≤ ‖e‖ :=
      (EuclideanSpace.norm_initCoords_le (R.symm e)).trans_eq (R.symm.norm_map e)
    have hP_low : ‖w‖ / 2 ≤ ‖P (g u₁) - P (g u₂)‖ := by
      rw [hP_sub]
      have htri := norm_sub_le (P w + P e) (P e)
      rw [add_sub_cancel_right] at htri
      linarith [hRw.2]
    rw [dist_eq_norm, hh_sub]
    linarith
  have hPg_inj : Function.Injective (fun u : U ↦ P (g u.1)) := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    have hhd : |h (g u₁) - h (g u₂)| = 0 :=
      le_antisymm (by simpa [heq] using hlip_pair u₁ hu₁ u₂ hu₂) (abs_nonneg _)
    have hh_eq : h (g u₁) = h (g u₂) := sub_eq_zero.mp (abs_eq_zero.mp hhd)
    have hR_eq : R.symm (g u₁) = R.symm (g u₂) := by
      rw [← EuclideanSpace.snocCoords_initCoords_last (R.symm (g u₁)),
        ← EuclideanSpace.snocCoords_initCoords_last (R.symm (g u₂))]
      exact congrArg₂ EuclideanSpace.snocCoords heq hh_eq
    have hg_eq : g u₁ = g u₂ := R.symm.injective hR_eq
    have hbound := hcone u₁ hu₁ u₂ hu₂
    rw [hg_eq, sub_self, zero_sub, norm_neg] at hbound
    have hvn : ‖u₁ - u₂‖ = 0 := by
      have h1 := hL (u₁ - u₂)
      have h2 : σ * ‖u₁ - u₂‖ ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right h2 hσ) (norm_nonneg _)
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hvn))
  let S : Set (EuclideanSpace ℝ (Fin n)) := (fun u ↦ P (g u)) '' U
  let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    Function.extend (fun u : U ↦ P (g u.1)) (fun u : U ↦ h (g u.1)) (fun _ ↦ 0)
  have hφ₀_eq : ∀ u ∈ U, φ₀ (P (g u)) = h (g u) := fun u hu ↦
    hPg_inj.extend_apply (fun x : U ↦ h (g x.1)) (fun _ ↦ 0) ⟨u, hu⟩
  have hφ₀_lip : LipschitzOnWith 1 φ₀ S := by
    refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
    rcases hv₁ with ⟨u₁, hu₁, rfl⟩
    rcases hv₂ with ⟨u₂, hu₂, rfl⟩
    change dist (φ₀ (P (g u₁))) (φ₀ (P (g u₂))) ≤ (1 : ℝ≥0) * dist (P (g u₁)) (P (g u₂))
    rw [hφ₀_eq u₁ hu₁, hφ₀_eq u₂ hu₂, NNReal.coe_one, one_mul, Real.dist_eq]
    exact hlip_pair u₁ hu₁ u₂ hu₂
  obtain ⟨φ, hφ_lip, hφ_eq⟩ := hφ₀_lip.extend_real
  refine ⟨R, φ, hφ_lip, fun u hu ↦ ?_⟩
  have hmem : P (g u) ∈ S := ⟨u, hu, rfl⟩
  have hval : φ (P (g u)) = h (g u) := (hφ_eq hmem).symm.trans (hφ₀_eq u hu)
  rw [show (R.symm (g u)).initCoords = P (g u) from rfl, hval]
  change g u = R ((R.symm (g u)).initCoords.snocCoords ((R.symm (g u)) (Fin.last n)))
  rw [EuclideanSpace.snocCoords_initCoords_last, LinearIsometryEquiv.apply_symm_apply]

end ConeToGraph

/-! ### Section 3: Closed rotated $1$-Lipschitz graph patches -/

section GraphPatch

/-- The closed patch on a rotated Lipschitz graph $R\{(u, \varphi(u))\}$ over the closed base ball
$\overline{B}(u_0, \rho) \subseteq \mathbb{R}^n$. -/
noncomputable def graphPatch {n : ℕ}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  R '' ((fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) '' Metric.closedBall u₀ ρ)

/-- Membership characterization for `MeasureTheory.graphPatch`. -/
@[simp, grind =] theorem mem_graphPatch_iff {n : ℕ}
    {R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ graphPatch R φ u₀ ρ ↔
      ∃ u ∈ Metric.closedBall u₀ ρ, R (u.snocCoords (φ u)) = y := by
  simp only [graphPatch, mem_image, exists_exists_and_eq_and]

/-- Every `MeasureTheory.graphPatch` is contained in its ambient rotated graph. -/
theorem graphPatch_subset_graph {n : ℕ}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    graphPatch R φ u₀ ρ ⊆
      R '' (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) := by
  rintro y hy
  obtain ⟨u, _, rfl⟩ := mem_graphPatch_iff.mp hy
  exact ⟨u.snocCoords (φ u), ⟨u, rfl⟩, rfl⟩

/-- Every `MeasureTheory.graphPatch` of a Lipschitz function is compact. -/
theorem isCompact_graphPatch {n : ℕ} {M : ℝ≥0}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    IsCompact (graphPatch R φ u₀ ρ) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) :=
    (EuclideanSpace.lipschitzWith_snocCoords hφ).continuous
  exact ((isCompact_closedBall u₀ ρ).image hcont).image R.continuous

/-- Every `MeasureTheory.graphPatch` of a Lipschitz function is closed. -/
theorem isClosed_graphPatch {n : ℕ} {M : ℝ≥0}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith M φ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    IsClosed (graphPatch R φ u₀ ρ) :=
  (isCompact_graphPatch R hφ u₀ ρ).isClosed

/-- Extended diameter of any rotated $M$-Lipschitz graph in $\mathbb{R}^{n+1}$ ($n \ge 1$) is
$\top$. -/
theorem IsRotatedLipschitzGraphWith.ediam_eq_top {n : ℕ} (hn : 1 ≤ n) {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith M Γ) :
    Metric.ediam Γ = ⊤ := by
  obtain ⟨R, φ, _, rfl⟩ := hΓ
  refine ENNReal.eq_top_of_forall_nnreal_le fun t ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (t : ℝ)
  have hd_ge : (t : ℝ) ≤ dist (R (u.snocCoords (φ u)))
      (R ((0 : EuclideanSpace ℝ (Fin n)).snocCoords (φ 0))) := by
    rw [R.isometry.dist_eq]
    have hanti := (EuclideanSpace.antilipschitzWith_snocCoords φ).le_mul_dist u 0
    simp only [NNReal.coe_one, one_mul, dist_zero_right, PiLp.norm_single,
      Real.norm_of_nonneg t.coe_nonneg, u] at hanti
    exact hanti
  calc (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ edist (R (u.snocCoords (φ u))) (R ((0 : EuclideanSpace ℝ (Fin n)).snocCoords (φ 0))) := by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd_ge
    _ ≤ Metric.ediam (R '' Set.range fun u ↦ u.snocCoords (φ u)) :=
        Metric.edist_le_ediam_of_mem ⟨u.snocCoords (φ u), ⟨u, rfl⟩, rfl⟩
          ⟨(0 : EuclideanSpace ℝ (Fin n)).snocCoords (φ 0), ⟨0, rfl⟩, rfl⟩

/-- Universal ball upper bound on a rotated $1$-Lipschitz graph in $\mathbb{R}^{n+1}$ ($n \ge 1$)
for an arbitrary center $y \in \mathbb{R}^{n+1}$ (not necessarily on the graph). -/
theorem hausdorffMeasure_inter_ball_le_of_rotatedGraph {n : ℕ} (hn : 1 ≤ n)
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith 1 Γ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) {s : ℝ} (hs : 0 < s) :
    μH[n] (Γ ∩ Metric.ball y s) ≤ ENNReal.ofReal (lipschitzGraphADRConst n 1 * (2 * s) ^ n) := by
  by_cases hne : (Γ ∩ Metric.ball y s).Nonempty
  · obtain ⟨z, hzΓ, hzy⟩ := hne
    have hsub : Γ ∩ Metric.ball y s ⊆ Γ ∩ Metric.ball z (2 * s) := fun w ⟨hwΓ, hwy⟩ ↦
      ⟨hwΓ, mem_ball.mpr (by
        have h1 := mem_ball.mp hwy
        have h2 := mem_ball.mp hzy
        linarith [dist_triangle_right w z y])⟩
    exact (measure_mono hsub).trans (hΓ.isADRegularSetWith.upper_bound hzΓ (by positivity)
      (by simp [hΓ.ediam_eq_top hn]))
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le

/-- Upper $\mathcal{H}^n$ measure bound for a `MeasureTheory.graphPatch` of a $1$-Lipschitz
function. -/
theorem hausdorffMeasure_graphPatch_le {n : ℕ} (hn : 1 ≤ n)
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith 1 φ)
    (u₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    μH[n] (graphPatch R φ u₀ ρ) ≤
      ENNReal.ofReal (lipschitzGraphADRConst n 1 * (2 * ρ) ^ n) := by
  let Γ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    R '' (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))
  have hΓ : IsRotatedLipschitzGraphWith 1 Γ := ⟨R, φ, hφ, rfl⟩
  let z₀ := R (u₀.snocCoords (φ u₀))
  have hsub : graphPatch R φ u₀ ρ ⊆ Γ ∩ Metric.ball z₀ (2 * ρ) := by
    rintro y hy
    obtain ⟨u, hu, rfl⟩ := mem_graphPatch_iff.mp hy
    refine ⟨⟨u.snocCoords (φ u), ⟨u, rfl⟩, rfl⟩, mem_ball.mpr ?_⟩
    rw [R.isometry.dist_eq]
    have hlip := (EuclideanSpace.lipschitzWith_snocCoords hφ).dist_le_mul u u₀
    have hsq : Real.sqrt (1 + (1 : ℝ) ^ 2) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [NNReal.coe_one, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hlip
    have hdu : dist u u₀ ≤ ρ := mem_closedBall.mp hu
    have hsq_nn : 0 ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) := Real.sqrt_nonneg _
    calc dist (u.snocCoords (φ u)) (u₀.snocCoords (φ u₀))
        ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) * dist u u₀ := hlip
      _ ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) * ρ := mul_le_mul_of_nonneg_left hdu hsq_nn
      _ < 2 * ρ := mul_lt_mul_of_pos_right hsq hρ
  exact (measure_mono hsub).trans (hΓ.isADRegularSetWith.upper_bound
    ⟨u₀.snocCoords (φ u₀), ⟨u₀, rfl⟩, rfl⟩ (by positivity) (by simp [hΓ.ediam_eq_top hn]))

/-- Lower $\mathcal{H}^n$ ball-measure bound for a `MeasureTheory.graphPatch` of a $1$-Lipschitz
function at every point $y$ of the patch and scale $0 < s \le 4\rho$. -/
theorem hausdorffMeasure_graphPatch_inter_ball_ge {n : ℕ}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : LipschitzWith 1 φ)
    (u₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ graphPatch R φ u₀ ρ)
    {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 4 * ρ) :
    ENNReal.ofReal ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal /
        (8 : ℝ) ^ n * s ^ n) ≤
      μH[n] (graphPatch R φ u₀ ρ ∩ Metric.ball y s) := by
  obtain ⟨u₁, hu₁, rfl⟩ := mem_graphPatch_iff.mp hy
  let t : ℝ := s / (8 * ρ)
  have ht_pos : 0 < t := div_pos hs (by positivity)
  have ht_le : t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let u₂ : EuclideanSpace ℝ (Fin n) := (1 - t) • u₁ + t • u₀
  have hu₂_u₀ : dist u₂ u₀ ≤ ρ - s / 8 := by
    have hsub : u₂ - u₀ = (1 - t) • (u₁ - u₀) := by
      dsimp [u₂]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1 : ‖u₁ - u₀‖ ≤ ρ := by simpa [dist_eq_norm] using mem_closedBall.mp hu₁
    calc (1 - t) * ‖u₁ - u₀‖ ≤ (1 - t) * ρ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ρ - s / 8 := by dsimp [t]; field_simp [hρ.ne']
  have hu₂_u₁ : dist u₂ u₁ ≤ s / 8 := by
    have hsub : u₂ - u₁ = t • (u₀ - u₁) := by
      dsimp [u₂]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : ‖u₀ - u₁‖ ≤ ρ := by
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using mem_closedBall.mp hu₁
    calc t * ‖u₀ - u₁‖ ≤ t * ρ := mul_le_mul_of_nonneg_left h1 ht_pos.le
      _ = s / 8 := by dsimp [t]; field_simp [hρ.ne']
  let proj : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (R.symm z).initCoords
  have hproj_lip : LipschitzWith 1 proj :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_one, one_mul]
      calc dist (proj a) (proj b) ≤ dist (R.symm a) (R.symm b) := by
            simpa [proj] using
              EuclideanSpace.lipschitzWith_initCoords.dist_le_mul (R.symm a) (R.symm b)
        _ = dist a b := R.symm.isometry.dist_eq a b
  have hsub_ball : Metric.ball u₂ (s / 8) ⊆
      proj '' (graphPatch R φ u₀ ρ ∩ Metric.ball (R (u₁.snocCoords (φ u₁))) s) := by
    intro u hu
    have hu_u₂ : dist u u₂ < s / 8 := mem_ball.mp hu
    have hu_closed : u ∈ Metric.closedBall u₀ ρ := by
      rw [mem_closedBall]
      linarith [dist_triangle u u₂ u₀]
    have hu_u₁ : dist u u₁ < s / 4 := by
      linarith [dist_triangle u u₂ u₁]
    refine ⟨R (u.snocCoords (φ u)), ⟨mem_graphPatch_iff.mpr ⟨u, hu_closed, rfl⟩,
      mem_ball.mpr ?_⟩, ?_⟩
    · rw [R.isometry.dist_eq]
      have hlip := (EuclideanSpace.lipschitzWith_snocCoords hφ).dist_le_mul u u₁
      have hsq : Real.sqrt (1 + (1 : ℝ) ^ 2) < 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [NNReal.coe_one, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hlip
      have hsq_nn : 0 ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) := Real.sqrt_nonneg _
      calc dist (u.snocCoords (φ u)) (u₁.snocCoords (φ u₁))
          ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) * dist u u₁ := hlip
        _ ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) * (s / 4) :=
            mul_le_mul_of_nonneg_left hu_u₁.le hsq_nn
        _ < 4 * (s / 4) := mul_lt_mul_of_pos_right hsq (by positivity)
        _ = s := by ring
    · simp [proj]
  have hproj_le : μH[n] (proj '' (graphPatch R φ u₀ ρ ∩ Metric.ball (R (u₁.snocCoords (φ u₁))) s)) ≤
      μH[n] (graphPatch R φ u₀ ρ ∩ Metric.ball (R (u₁.snocCoords (φ u₁))) s) := by
    simpa using hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg n) _
  set ω : ℝ := (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hunit : μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal (hausdorffMeasure_unitBall_lt_top n).ne).symm
  have hmeas_ball : μH[n] (Metric.ball u₂ (s / 8)) = ENNReal.ofReal (ω / (8 : ℝ) ^ n * s ^ n) := by
    rw [hausdorffMeasure_ball_euclidean n u₂ (by positivity), hunit,
      ← ENNReal.ofReal_mul (pow_nonneg (by positivity) n), div_pow]
    congr 1; ring
  exact hmeas_ball.symm.trans_le ((measure_mono hsub_ball).trans hproj_le)

end GraphPatch

/-! ### Section 4: Layered disjoint-ball patch trees and BPLG theorem -/

section PatchTree

/-- Inductive invariant for layered rotated $1$-Lipschitz graph patch sets in $\mathbb{R}^{n+1}$:
$\Omega$ is closed, has infinite extended diameter, satisfies a universal upper $\mathcal{H}^n$
ball bound with constant $A > 0$ at every ambient center $y \in \mathbb{R}^{n+1}$ and scale
$s > 0$, and satisfies a universal Big Pieces of rotated $1$-Lipschitz graphs bound with fraction
$\varepsilon > 0$ at every $y \in \Omega$ and scale $s > 0$. -/
def HasPatchTreeBounds (n : ℕ) (A ε : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsClosed Ω ∧ Metric.ediam Ω = ⊤ ∧ 0 < A ∧ 0 < ε ∧
    (∀ y : EuclideanSpace ℝ (Fin (n + 1)), ∀ s : ℝ, 0 < s →
      μH[n] (Ω ∩ Metric.ball y s) ≤ ENNReal.ofReal (A * s ^ n)) ∧
    (∀ y ∈ Ω, ∀ s : ℝ, 0 < s →
      ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraphWith 1 Γ ∧
        ENNReal.ofReal (ε * s ^ n) ≤ μH[n] (Ω ∩ Metric.ball y s ∩ Γ))

/-- Definitional characterization of `MeasureTheory.HasPatchTreeBounds`. -/
@[simp, grind =] theorem hasPatchTreeBounds_iff {n : ℕ} {A ε : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasPatchTreeBounds n A ε Ω ↔
      IsClosed Ω ∧ Metric.ediam Ω = ⊤ ∧ 0 < A ∧ 0 < ε ∧
        (∀ y : EuclideanSpace ℝ (Fin (n + 1)), ∀ s : ℝ, 0 < s →
          μH[n] (Ω ∩ Metric.ball y s) ≤ ENNReal.ofReal (A * s ^ n)) ∧
        (∀ y ∈ Ω, ∀ s : ℝ, 0 < s →
          ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraphWith 1 Γ ∧
            ENNReal.ofReal (ε * s ^ n) ≤ μH[n] (Ω ∩ Metric.ball y s ∩ Γ)) := Iff.rfl

/-- Base constant for the universal upper ball bound on a single rotated $1$-Lipschitz graph. -/
noncomputable def patchTreeBaseUpper (n : ℕ) : ℝ :=
  lipschitzGraphADRConst n 1 * (2 : ℝ) ^ n

/-- Base constant for the universal BPLG lower bound on a single rotated $1$-Lipschitz graph. -/
noncomputable def patchTreeBaseLower (n : ℕ) : ℝ :=
  (lipschitzGraphADRConst n 1)⁻¹

/-- Updated upper constant after attaching one layer of pairwise disjoint doubled-ball patches. -/
noncomputable def patchTreeStepUpper (n : ℕ) (A ε : ℝ) : ℝ :=
  A + patchTreeBaseUpper n + (lipschitzGraphADRConst n 1 / ε) * A * (4 : ℝ) ^ n

/-- Updated lower BPLG constant after attaching one layer of pairwise disjoint doubled-ball
patches. -/
noncomputable def patchTreeStepLower (n : ℕ) (ε : ℝ) : ℝ :=
  min (ε / (2 : ℝ) ^ n)
    ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / (32 : ℝ) ^ n)

/-- Positivity of `MeasureTheory.patchTreeBaseUpper`. -/
theorem patchTreeBaseUpper_pos (n : ℕ) : 0 < patchTreeBaseUpper n := by
  unfold patchTreeBaseUpper
  have h1 := lipschitzGraphADRConst_pos n 1
  positivity

/-- Positivity of `MeasureTheory.patchTreeBaseLower`. -/
theorem patchTreeBaseLower_pos (n : ℕ) : 0 < patchTreeBaseLower n :=
  inv_pos.mpr (lipschitzGraphADRConst_pos n 1)

/-- Positivity of `MeasureTheory.patchTreeStepUpper`. -/
theorem patchTreeStepUpper_pos (n : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    0 < patchTreeStepUpper n A ε := by
  unfold patchTreeStepUpper
  have h1 := patchTreeBaseUpper_pos n
  have h2 := lipschitzGraphADRConst_pos n 1
  positivity

/-- Positivity of `MeasureTheory.patchTreeStepLower`. -/
theorem patchTreeStepLower_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < patchTreeStepLower n ε := by
  unfold patchTreeStepLower
  have hω : 0 < (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (hausdorffMeasure_unitBall_pos n).ne'
      (hausdorffMeasure_unitBall_lt_top n).ne
  exact lt_min (by positivity) (by positivity)

/-- Depth-$k$ lower BPLG constant for a `HasPatchTreeBounds` hierarchy. -/
noncomputable def patchTreeLower : ℕ → ℕ → ℝ
  | n, 0 => patchTreeBaseLower n
  | n, k + 1 => patchTreeStepLower n (patchTreeLower n k)

/-- Depth-$k$ upper constant for a `HasPatchTreeBounds` hierarchy. -/
noncomputable def patchTreeUpper : ℕ → ℕ → ℝ
  | n, 0 => patchTreeBaseUpper n
  | n, k + 1 => patchTreeStepUpper n (patchTreeUpper n k) (patchTreeLower n k)

/-- Base case: every rotated $1$-Lipschitz graph in $\mathbb{R}^{n+1}$ ($n \ge 1$) satisfies
`MeasureTheory.HasPatchTreeBounds`. -/
theorem IsRotatedLipschitzGraphWith.hasPatchTreeBounds {n : ℕ} (hn : 1 ≤ n)
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : IsRotatedLipschitzGraphWith 1 Γ) :
    HasPatchTreeBounds n (patchTreeBaseUpper n) (patchTreeBaseLower n) Γ := by
  have hed := hΓ.ediam_eq_top hn
  refine ⟨hΓ.isClosed, hed, patchTreeBaseUpper_pos n, patchTreeBaseLower_pos n, ?_, ?_⟩
  · intro y s hs
    have h := hausdorffMeasure_inter_ball_le_of_rotatedGraph hn hΓ y hs
    simpa [patchTreeBaseUpper, mul_pow, mul_assoc, mul_comm, mul_left_comm] using h
  · intro y hy s hs
    refine ⟨Γ, hΓ, ?_⟩
    rw [inter_assoc, inter_comm (Metric.ball y s) Γ, ← inter_assoc, inter_self]
    exact hΓ.isADRegularSetWith.lower_bound hy hs (by simp [hed])

private lemma addLayer_isClosed {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_closed : IsClosed Ω)
    {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n + 1))) (r : ι → ℝ)
    (R : ι → (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ∀ α, LipschitzWith 1 (φ α))
    (u : ι → EuclideanSpace ℝ (Fin n))
    (hsub : ∀ α, graphPatch (R α) (φ α) (u α) (r α / 4) ⊆ Metric.ball (x α) (r α))
    (hattach : ∀ α, ∃ z ∈ Ω, dist (x α) z ≤ r α / 2)
    (hdisj : Pairwise fun α β ↦
      Disjoint (Metric.ball (x α) (2 * r α)) (Metric.ball (x β) (2 * r β))) :
    IsClosed (Ω ∪ ⋃ α : ι, graphPatch (R α) (φ α) (u α) (r α / 4)) := by
  let S : ι → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun α ↦ graphPatch (R α) (φ α) (u α) (r α / 4)
  have hS_closed (α : ι) : IsClosed (S α) := isClosed_graphPatch (R α) (hφ α) (u α) (r α / 4)
  rw [← closure_subset_iff_isClosed]
  intro y hy
  by_cases hyΩ : y ∈ Ω
  · exact Or.inl hyΩ
  · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ_closed.isOpen_compl y hyΩ
    have huniq : ∀ α β, (S α ∩ Metric.ball y (δ / 4)).Nonempty →
        (S β ∩ Metric.ball y (δ / 4)).Nonempty → α = β := by
      have hmem_ball : ∀ α, (S α ∩ Metric.ball y (δ / 4)).Nonempty →
          y ∈ Metric.ball (x α) (2 * r α) := by
        rintro α ⟨w, hwS, hwy⟩
        obtain ⟨z, hzΩ, hzx⟩ := hattach α
        have hwy_lt : dist w y < δ / 4 := mem_ball.mp hwy
        have hwx_lt : dist w (x α) < r α := mem_ball.mp (hsub α hwS)
        have hzy_ge : δ ≤ dist z y := by
          by_contra hlt
          push Not at hlt
          exact hδ_sub (mem_ball.mpr hlt) hzΩ
        have htri1 : dist z y ≤ dist z (x α) + dist (x α) w + dist w y := by
          linarith [dist_triangle z (x α) y, dist_triangle (x α) w y]
        have hr_gt : δ / 2 < r α := by
          rw [dist_comm z (x α), dist_comm (x α) w] at htri1
          linarith
        have htri2 : dist y (x α) ≤ dist y w + dist w (x α) := dist_triangle y w (x α)
        rw [dist_comm y w] at htri2
        rw [mem_ball]
        linarith
      intro α β hα hβ
      by_contra hne
      exact disjoint_left.mp (hdisj hne) (hmem_ball α hα) (hmem_ball β hβ)
    have hexists_near : ∀ t > 0, ∃ α, (S α ∩ Metric.ball y t).Nonempty := by
      intro t ht
      have hmin : 0 < min t (δ / 4) := lt_min ht (by positivity)
      obtain ⟨w, hwΩ', hwy⟩ := Metric.mem_closure_iff.mp hy (min t (δ / 4)) hmin
      have hwy' : w ∈ Metric.ball y (min t (δ / 4)) := by
        rw [mem_ball, dist_comm]; exact hwy
      have hw_not_Ω : w ∉ Ω := hδ_sub (Metric.ball_subset_ball ((min_le_right _ _).trans
        (by linarith)) hwy')
      rcases hwΩ' with hwΩ | hwU
      · exact absurd hwΩ hw_not_Ω
      · obtain ⟨α, hwS⟩ := mem_iUnion.mp hwU
        exact ⟨α, w, hwS, Metric.ball_subset_ball (min_le_left _ _) hwy'⟩
    obtain ⟨α₀, hα₀⟩ := hexists_near (δ / 4) (by positivity)
    have hy_cl : y ∈ closure (S α₀) := by
      rw [Metric.mem_closure_iff]
      intro t ht
      obtain ⟨α, w, hwS, hwy⟩ := hexists_near (min t (δ / 4)) (lt_min ht (by positivity))
      have hα_eq : α = α₀ :=
        huniq α α₀ ⟨w, hwS, Metric.ball_subset_ball (min_le_right _ _) hwy⟩ hα₀
      subst hα_eq
      refine ⟨w, hwS, ?_⟩
      rw [dist_comm]
      exact (mem_ball.mp hwy).trans_le (min_le_left _ _)
    exact Or.inr (mem_iUnion.mpr ⟨α₀, by
      change y ∈ S α₀; rw [← (hS_closed α₀).closure_eq]; exact hy_cl⟩)

private lemma addLayer_upper {n : ℕ} (hn : 1 ≤ n) {A ε : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : HasPatchTreeBounds n A ε Ω)
    {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n + 1))) (r : ι → ℝ) (hr : ∀ α, 0 < r α)
    (R : ι → (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ∀ α, LipschitzWith 1 (φ α))
    (u : ι → EuclideanSpace ℝ (Fin n))
    (hsub : ∀ α, graphPatch (R α) (φ α) (u α) (r α / 4) ⊆ Metric.ball (x α) (r α))
    (hattach : ∀ α, ∃ z ∈ Ω, dist (x α) z ≤ r α / 2)
    (hdisj : Pairwise fun α β ↦
      Disjoint (Metric.ball (x α) (2 * r α)) (Metric.ball (x β) (2 * r β)))
    (y : EuclideanSpace ℝ (Fin (n + 1))) {s : ℝ} (hs : 0 < s) :
    μH[n] ((Ω ∪ ⋃ α : ι, graphPatch (R α) (φ α) (u α) (r α / 4)) ∩ Metric.ball y s) ≤
      ENNReal.ofReal (patchTreeStepUpper n A ε * s ^ n) := by
  let S : ι → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun α ↦ graphPatch (R α) (φ α) (u α) (r α / 4)
  let Γ : ι → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun α ↦ R α '' (Set.range fun v : EuclideanSpace ℝ (Fin n) ↦ v.snocCoords (φ α v))
  obtain ⟨hΩ_closed, _, hA_pos, hε_pos, hΩ_up, hΩ_low⟩ := hΩ
  let Ibig : Set ι := {α | (S α ∩ Metric.ball y s).Nonempty ∧ s ≤ r α}
  let Ismall : Set ι := {α | (S α ∩ Metric.ball y s).Nonempty ∧ r α < s}
  have hdecomp : (Ω ∪ ⋃ α : ι, S α) ∩ Metric.ball y s ⊆
      (Ω ∩ Metric.ball y s) ∪ (⋃ α ∈ Ibig, S α ∩ Metric.ball y s) ∪
        (⋃ α ∈ Ismall, S α ∩ Metric.ball y s) := by
    rintro w ⟨hwΩ', hwy⟩
    rcases hwΩ' with hwΩ | hwU
    · exact Or.inl (Or.inl ⟨hwΩ, hwy⟩)
    · obtain ⟨α, hwS⟩ := mem_iUnion.mp hwU
      by_cases hsr : s ≤ r α
      · exact Or.inl (Or.inr (mem_biUnion ⟨⟨w, hwS, hwy⟩, hsr⟩ ⟨hwS, hwy⟩))
      · exact Or.inr (mem_biUnion ⟨⟨w, hwS, hwy⟩, lt_of_not_ge hsr⟩ ⟨hwS, hwy⟩)
  have hIbig_sub : Ibig.Subsingleton := by
    intro α hα β hβ
    have hmem : ∀ γ ∈ Ibig, y ∈ Metric.ball (x γ) (2 * r γ) := by
      rintro γ ⟨⟨w, hwS, hwy⟩, hsr⟩
      have h1 : dist y w < s := by rw [dist_comm]; exact mem_ball.mp hwy
      have h2 : dist w (x γ) < r γ := mem_ball.mp (hsub γ hwS)
      rw [mem_ball]
      linarith [dist_triangle y w (x γ)]
    by_contra hne
    exact disjoint_left.mp (hdisj hne) (hmem α hα) (hmem β hβ)
  have hbig_le : μH[n] (⋃ α ∈ Ibig, S α ∩ Metric.ball y s) ≤
      ENNReal.ofReal (patchTreeBaseUpper n * s ^ n) := by
    by_cases hne : Ibig.Nonempty
    · obtain ⟨α₀, hα₀⟩ := hne
      have hsub_single : (⋃ α ∈ Ibig, S α ∩ Metric.ball y s) ⊆ Γ α₀ ∩ Metric.ball y s := by
        refine iUnion₂_subset fun α hα ↦ ?_
        rw [hIbig_sub hα hα₀]
        exact inter_subset_inter_left _ (graphPatch_subset_graph (R α₀) (φ α₀) (u α₀) (r α₀ / 4))
      have h1 := (measure_mono hsub_single).trans
        (hausdorffMeasure_inter_ball_le_of_rotatedGraph hn ⟨R α₀, φ α₀, hφ α₀, rfl⟩ y hs)
      simpa [patchTreeBaseUpper, mul_pow, mul_assoc, mul_comm, mul_left_comm] using h1
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp
  have hIsmall_count : Ismall.Countable := by
    have hdisj_sub : Pairwise fun a b : Ismall ↦
        Disjoint (Metric.ball (x a.1) (2 * r a.1)) (Metric.ball (x b.1) (2 * r b.1)) :=
      fun a b hab ↦ hdisj (Subtype.coe_ne_coe.mpr hab)
    exact Set.countable_coe_iff.mp (Pairwise.countable_of_isOpen_disjoint hdisj_sub
      (fun _ ↦ Metric.isOpen_ball)
      (fun a ↦ ⟨x a.1, Metric.mem_ball_self (by have := hr a.1; positivity)⟩))
  have hsmall_each (α : ι) :
      μH[n] (S α ∩ Metric.ball y s) ≤
        ENNReal.ofReal (lipschitzGraphADRConst n 1 / ε) *
          μH[n] (Ω ∩ Metric.ball (x α) (2 * r α)) := by
    have hrα : 0 < r α := hr α
    have h1 : μH[n] (S α ∩ Metric.ball y s) ≤
        ENNReal.ofReal (lipschitzGraphADRConst n 1 * (r α / 2) ^ n) := by
      have h0 : μH[n] (S α ∩ Metric.ball y s) ≤ μH[n] (S α) := measure_mono inter_subset_left
      have h2 := hausdorffMeasure_graphPatch_le hn (R α) (hφ α) (u α) (by positivity : 0 < r α / 4)
      have h3 : 2 * (r α / 4) = r α / 2 := by ring
      rw [h3] at h2
      exact h0.trans h2
    obtain ⟨z, hzΩ, hzx⟩ := hattach α
    have hball_sub : Metric.ball z (r α / 2) ⊆ Metric.ball (x α) (2 * r α) := by
      intro p hp
      have h1' : dist p z < r α / 2 := mem_ball.mp hp
      rw [mem_ball]
      linarith [dist_triangle p z (x α), dist_comm (x α) z]
    obtain ⟨_, _, hz_low⟩ := hΩ_low z hzΩ (r α / 2) (by positivity)
    have h2 : ENNReal.ofReal (ε * (r α / 2) ^ n) ≤ μH[n] (Ω ∩ Metric.ball (x α) (2 * r α)) :=
      hz_low.trans (measure_mono (inter_subset_left.trans (inter_subset_inter_right Ω hball_sub)))
    have hCLG_pos : 0 < lipschitzGraphADRConst n 1 := lipschitzGraphADRConst_pos n 1
    calc μH[n] (S α ∩ Metric.ball y s)
        ≤ ENNReal.ofReal (lipschitzGraphADRConst n 1 * (r α / 2) ^ n) := h1
      _ = ENNReal.ofReal (lipschitzGraphADRConst n 1 / ε) *
            ENNReal.ofReal (ε * (r α / 2) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hε_pos.ne']
      _ ≤ ENNReal.ofReal (lipschitzGraphADRConst n 1 / ε) *
            μH[n] (Ω ∩ Metric.ball (x α) (2 * r α)) :=
          mul_le_mul_right h2 _
  have hsmall_ball_sub (α : ι) (hα : α ∈ Ismall) :
      Metric.ball (x α) (2 * r α) ⊆ Metric.ball y (4 * s) := by
    rcases hα with ⟨⟨w, hwS, hwy⟩, hr_lt⟩
    intro p hp
    have h1 : dist p (x α) < 2 * r α := mem_ball.mp hp
    have h2 : dist (x α) w < r α := by rw [dist_comm]; exact mem_ball.mp (hsub α hwS)
    have h3 : dist w y < s := mem_ball.mp hwy
    rw [mem_ball]
    linarith [dist_triangle p (x α) y, dist_triangle (x α) w y]
  have hsmall_le : μH[n] (⋃ α ∈ Ismall, S α ∩ Metric.ball y s) ≤
      ENNReal.ofReal ((lipschitzGraphADRConst n 1 / ε) * A * (4 : ℝ) ^ n * s ^ n) := by
    have _ : Countable Ismall := hIsmall_count.to_subtype
    have hunion_eq : (⋃ α ∈ Ismall, S α ∩ Metric.ball y s) =
        ⋃ a : Ismall, S a.1 ∩ Metric.ball y s := by
      ext p; simp
    rw [hunion_eq]
    have hstep1 : μH[n] (⋃ a : Ismall, S a.1 ∩ Metric.ball y s) ≤
        ∑' a : Ismall, μH[n] (S a.1 ∩ Metric.ball y s) := measure_iUnion_le _
    have hstep2 : ∑' a : Ismall, μH[n] (S a.1 ∩ Metric.ball y s) ≤
        ∑' a : Ismall, ENNReal.ofReal (lipschitzGraphADRConst n 1 / ε) *
          μH[n] (Ω ∩ Metric.ball (x a.1) (2 * r a.1)) :=
      tsum_le_tsum fun a ↦ hsmall_each a.1
    have hstep3 : (∑' a : Ismall, ENNReal.ofReal (lipschitzGraphADRConst n 1 / ε) *
          μH[n] (Ω ∩ Metric.ball (x a.1) (2 * r a.1))) =
        ENNReal.ofReal (lipschitzGraphADRConst n 1 / ε) *
          μH[n] (⋃ a : Ismall, (Ω ∩ Metric.ball (x a.1) (2 * r a.1))) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion]
      · intro a b hab
        exact (hdisj (Subtype.coe_ne_coe.mpr hab)).mono inter_subset_right inter_subset_right
      · intro _
        exact hΩ_closed.measurableSet.inter measurableSet_ball
    have hsub_4s : (⋃ a : Ismall, (Ω ∩ Metric.ball (x a.1) (2 * r a.1))) ⊆
        Ω ∩ Metric.ball y (4 * s) :=
      iUnion_subset fun a ↦ inter_subset_inter_right Ω (hsmall_ball_sub a.1 a.2)
    have hstep4 : μH[n] (⋃ a : Ismall, (Ω ∩ Metric.ball (x a.1) (2 * r a.1))) ≤
        ENNReal.ofReal (A * (4 * s) ^ n) :=
      (measure_mono hsub_4s).trans (hΩ_up y (4 * s) (by positivity))
    have hCLG_pos := lipschitzGraphADRConst_pos n 1
    calc μH[n] (⋃ a : Ismall, S a.1 ∩ Metric.ball y s)
        ≤ ENNReal.ofReal (lipschitzGraphADRConst n 1 / ε) *
            ENNReal.ofReal (A * (4 * s) ^ n) :=
          (hstep1.trans hstep2).trans (hstep3 ▸ mul_le_mul_right hstep4 _)
      _ = ENNReal.ofReal ((lipschitzGraphADRConst n 1 / ε) * A * (4 : ℝ) ^ n * s ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_pow]; ring
  have hCLG_pos := lipschitzGraphADRConst_pos n 1
  have hbase_pos := patchTreeBaseUpper_pos n
  calc μH[n] ((Ω ∪ ⋃ α : ι, S α) ∩ Metric.ball y s)
      ≤ μH[n] ((Ω ∩ Metric.ball y s) ∪ (⋃ α ∈ Ibig, S α ∩ Metric.ball y s)) +
          μH[n] (⋃ α ∈ Ismall, S α ∩ Metric.ball y s) :=
        (measure_mono hdecomp).trans (measure_union_le _ _)
    _ ≤ (μH[n] (Ω ∩ Metric.ball y s) + μH[n] (⋃ α ∈ Ibig, S α ∩ Metric.ball y s)) +
          μH[n] (⋃ α ∈ Ismall, S α ∩ Metric.ball y s) :=
        add_le_add_left (measure_union_le _ _) _
    _ ≤ (ENNReal.ofReal (A * s ^ n) + ENNReal.ofReal (patchTreeBaseUpper n * s ^ n)) +
          ENNReal.ofReal ((lipschitzGraphADRConst n 1 / ε) * A * (4 : ℝ) ^ n * s ^ n) :=
        add_le_add (add_le_add (hΩ_up y s hs) hbig_le) hsmall_le
    _ = ENNReal.ofReal (patchTreeStepUpper n A ε * s ^ n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; unfold patchTreeStepUpper; ring

private lemma addLayer_lower {n : ℕ} {A ε : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : HasPatchTreeBounds n A ε Ω)
    {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n + 1))) (r : ι → ℝ) (hr : ∀ α, 0 < r α)
    (R : ι → (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ∀ α, LipschitzWith 1 (φ α))
    (u : ι → EuclideanSpace ℝ (Fin n))
    (hsub : ∀ α, graphPatch (R α) (φ α) (u α) (r α / 4) ⊆ Metric.ball (x α) (r α))
    (hattach : ∀ α, ∃ z ∈ Ω, dist (x α) z ≤ r α / 2)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ Ω ∪ ⋃ α : ι, graphPatch (R α) (φ α) (u α) (r α / 4))
    {s : ℝ} (hs : 0 < s) :
    ∃ Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraphWith 1 Γ₀ ∧
      ENNReal.ofReal (patchTreeStepLower n ε * s ^ n) ≤
        μH[n] ((Ω ∪ ⋃ α : ι, graphPatch (R α) (φ α) (u α) (r α / 4)) ∩ Metric.ball y s ∩ Γ₀) := by
  let S : ι → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun α ↦ graphPatch (R α) (φ α) (u α) (r α / 4)
  let Γ : ι → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun α ↦ R α '' (Set.range fun v : EuclideanSpace ℝ (Fin n) ↦ v.snocCoords (φ α v))
  obtain ⟨_, _, _, hε_pos, _, hΩ_low⟩ := hΩ
  rcases hy with hyΩ | hyU
  · obtain ⟨Γ₀, hΓ₀, hmeas⟩ := hΩ_low y hyΩ s hs
    refine ⟨Γ₀, hΓ₀, ?_⟩
    have hle_ε : patchTreeStepLower n ε ≤ ε := by
      refine (min_le_left _ _).trans ?_
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      exact div_le_self hε_pos.le hpow
    refine (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hle_ε (pow_nonneg hs.le n))).trans ?_
    exact hmeas.trans (measure_mono (inter_subset_inter_left _ (inter_subset_inter_left _
      subset_union_left)))
  · obtain ⟨α, hyS⟩ := mem_iUnion.mp hyU
    have hrα : 0 < r α := hr α
    by_cases hs_small : s ≤ 4 * r α
    · refine ⟨Γ α, ⟨R α, φ α, hφ α, rfl⟩, ?_⟩
      have hs4 : 0 < s / 4 := by positivity
      have hs4_le : s / 4 ≤ 4 * (r α / 4) := by linarith
      have hlow := hausdorffMeasure_graphPatch_inter_ball_ge (R α) (hφ α) (u α)
        (by positivity : 0 < r α / 4) hyS hs4 hs4_le
      have hsub_all : S α ∩ Metric.ball y (s / 4) ⊆ (Ω ∪ ⋃ β, S β) ∩ Metric.ball y s ∩ Γ α := by
        rintro p ⟨hpS, hpy⟩
        exact ⟨⟨Or.inr (mem_iUnion.mpr ⟨α, hpS⟩),
          Metric.ball_subset_ball (by linarith) hpy⟩,
          graphPatch_subset_graph (R α) (φ α) (u α) (r α / 4) hpS⟩
      have hconst : patchTreeStepLower n ε * s ^ n ≤
          (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / (8 : ℝ) ^ n *
            (s / 4) ^ n := by
        have h1 : patchTreeStepLower n ε ≤
            (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / (32 : ℝ) ^ n :=
          min_le_right _ _
        have h2 : (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / (32 : ℝ) ^ n *
            s ^ n =
            (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / (8 : ℝ) ^ n *
              (s / 4) ^ n := by
          rw [div_pow, show (32 : ℝ) = 8 * 4 by norm_num, mul_pow]
          ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hs.le n)
      exact (ENNReal.ofReal_le_ofReal hconst).trans (hlow.trans (measure_mono hsub_all))
    · push Not at hs_small
      obtain ⟨z, hzΩ, hzx⟩ := hattach α
      have hyx : dist y (x α) < r α := mem_ball.mp (hsub α hyS)
      have hyz : dist y z < s / 2 := by
        linarith [dist_triangle y (x α) z]
      have hball_sub : Metric.ball z (s / 2) ⊆ Metric.ball y s := by
        intro p hp
        have hpz : dist p z < s / 2 := mem_ball.mp hp
        rw [mem_ball]
        linarith [dist_triangle p z y, dist_comm y z]
      obtain ⟨Γ₀, hΓ₀, hmeas⟩ := hΩ_low z hzΩ (s / 2) (by positivity)
      refine ⟨Γ₀, hΓ₀, ?_⟩
      have hconst : patchTreeStepLower n ε * s ^ n ≤ ε * (s / 2) ^ n := by
        have h1 : patchTreeStepLower n ε ≤ ε / (2 : ℝ) ^ n := min_le_left _ _
        have h2 : ε / (2 : ℝ) ^ n * s ^ n = ε * (s / 2) ^ n := by rw [div_pow]; ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hs.le n)
      have hsub_all : Ω ∩ Metric.ball z (s / 2) ∩ Γ₀ ⊆ (Ω ∪ ⋃ β, S β) ∩ Metric.ball y s ∩ Γ₀ :=
        inter_subset_inter_left _ (inter_subset_inter subset_union_left hball_sub)
      exact (ENNReal.ofReal_le_ofReal hconst).trans (hmeas.trans (measure_mono hsub_all))

/-- Attaching a family of closed rotated $1$-Lipschitz graph patches whose doubled ambient balls
are pairwise disjoint and whose centers stay within half a radius of $\Omega$ preserves
`MeasureTheory.HasPatchTreeBounds` with explicit quantitative constants. -/
theorem HasPatchTreeBounds.addLayer {n : ℕ} (hn : 1 ≤ n) {A ε : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : HasPatchTreeBounds n A ε Ω)
    {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n + 1))) (r : ι → ℝ) (hr : ∀ α, 0 < r α)
    (R : ι → (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ∀ α, LipschitzWith 1 (φ α))
    (u : ι → EuclideanSpace ℝ (Fin n))
    (hsub : ∀ α, graphPatch (R α) (φ α) (u α) (r α / 4) ⊆ Metric.ball (x α) (r α))
    (hattach : ∀ α, ∃ z ∈ Ω, dist (x α) z ≤ r α / 2)
    (hdisj : Pairwise fun α β ↦
      Disjoint (Metric.ball (x α) (2 * r α)) (Metric.ball (x β) (2 * r β))) :
    HasPatchTreeBounds n (patchTreeStepUpper n A ε) (patchTreeStepLower n ε)
      (Ω ∪ ⋃ α : ι, graphPatch (R α) (φ α) (u α) (r α / 4)) :=
  ⟨addLayer_isClosed hΩ.1 x r R φ hφ u hsub hattach hdisj,
    top_unique (hΩ.2.1 ▸ Metric.ediam_mono subset_union_left),
    patchTreeStepUpper_pos n hΩ.2.2.1 hΩ.2.2.2.1,
    patchTreeStepLower_pos n hΩ.2.2.2.1,
    fun y _ hs ↦ addLayer_upper hn hΩ x r hr R φ hφ u hsub hattach hdisj y hs,
    fun _ hy _ hs ↦ addLayer_lower hΩ x r hr R φ hφ u hsub hattach hy hs⟩

/-- Any set satisfying `MeasureTheory.HasPatchTreeBounds n A ε Ω` is quantitatively BPLG with
constants $(\max(A, \varepsilon^{-1}), \varepsilon, 1)$. -/
theorem HasPatchTreeBounds.hasBPLGWith {n : ℕ} {A ε : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : HasPatchTreeBounds n A ε Ω) :
    HasBPLGWith n (max A ε⁻¹) ε 1 Ω := by
  obtain ⟨hclosed, hediam, hA_pos, hε_pos, hup, hlow⟩ := hΩ
  have hne : Ω.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, Metric.ediam_empty] at hediam
    exact ENNReal.zero_ne_top hediam
  have hC_pos : 0 < max A ε⁻¹ := lt_of_lt_of_le hA_pos (le_max_left _ _)
  have hne0 : μH[n] Ω ≠ 0 := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨Γ, _, hmeas⟩ := hlow y hy 1 zero_lt_one
    intro h0
    have hle : μH[n] (Ω ∩ Metric.ball y 1 ∩ Γ) = 0 :=
      measure_mono_null (inter_subset_left.trans inter_subset_left) h0
    have hpos : 0 < ENNReal.ofReal (ε * (1 : ℝ) ^ n) := ENNReal.ofReal_pos.mpr (by positivity)
    exact (hpos.trans_le hmeas).ne' hle
  have hADR : IsADRegularSetWith n (max A ε⁻¹) Ω := by
    rw [isADRegularSetWith_iff]
    refine ⟨hclosed, hne0, hC_pos, ?_, ?_⟩
    · intro x hx r hr _
      obtain ⟨Γ, _, hmeas⟩ := hlow x hx r hr
      have hinv : (max A ε⁻¹)⁻¹ ≤ ε := by
        have h1 : ε⁻¹ ≤ max A ε⁻¹ := le_max_right A ε⁻¹
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hε_pos) h1
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hinv (pow_nonneg hr.le n))).trans
        (hmeas.trans (measure_mono inter_subset_left))
    · intro x _ r hr _
      exact (hup x r hr).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left A ε⁻¹) (pow_nonneg hr.le n)))
  refine ⟨hADR, hε_pos, by simp, fun x hx r hr _ ↦ hlow x hx r hr⟩

end PatchTree

end MeasureTheory
