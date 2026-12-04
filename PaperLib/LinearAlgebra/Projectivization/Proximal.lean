module

public import PaperLib.LinearAlgebra.Projectivization.ChordalMetric
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Proximal Automorphisms, Hilbert Chordal Geometry, and `(r, ε)`-Proximality

Metric dynamics of continuous linear automorphisms on `ℙ ℝ V` with the chordal metric
`Projectivization.Chordal.instMetricSpace` over a real inner product space `V`.

## Main declarations

- **Projective action & hyperplane geometry**: `projAction`, `projAction_def`, `projAction_mk`,
  `projAction_one`, `projAction_mul`, `projAction_pow`, `projAction_symm_projAction`,
  `projAction_projAction_symm`, `norm_inv_smul_sub_le_of_one_le_norm`,
  `chordalDist_mk_eq_sqrt_of_norm_eq_one`, `chordalDist_le_sqrt_two`, `chordalDist_projAction_le`,
  `continuous_projAction`, `chordalDist_projAction_self_le_of_norm_sub_one_lt_one`,
  `infDist_orthogonal_projectivization_eq_sqrt`,
  `abs_inner_le_infDist_orthogonal_projectivization`,
  `infDist_orthogonal_projectivization_le_sqrt_two_mul_abs_inner`,
  `projectivization_subset_thickening_iff_comm`.
- **Proximality & `(r, ε)`-proximality**: `IsProximal`, `isProximal_def`, `attractivePt`,
  `repulsiveSubspace`, `repulsiveHyperplane`, `repulsiveHyperplane_def`, `leadingEigenModulus`,
  `IsProximal.exists_decomp`, `IsProximal.invariants_eq`, `IsProximal.leadingEigenModulus_pos`,
  `IsProximal.finrank_repulsiveSubspace_add_one`, `IsProximal.tendsto_projAction_pow`,
  `IsProximal.pow`, `IsProximal.conj`, `IsREpsProximal`, `isREpsProximal_def`,
  `isREpsProximal_iff`, `IsREpsProximal.r_le_sqrt_two_div_two`, `IsREpsProximal.eps_lt_one`,
  `IsREpsProximal.mono_r`, `IsREpsProximal.mono_eps`, `IsREpsProximal.pow`.
- **Breuillard–Gelander bound & eventual `(r, ε)`-proximality**:
  `lipschitzOnWith_projAction_of_singularValue_ratio`, `not_lipschitzOnWith_div_sq_diag_finTwo`,
  `IsProximal.eventually_isREpsProximal`, `IsProximal.exists_tendsto_zero_isREpsProximal_pow`.
-/

public section

open scoped LinearAlgebra.Projectivization InnerProductSpace Projectivization.Chordal

namespace Projectivization

/-! ### Projective linear action, sharp Hilbert contraction, and hyperplane geometry -/

section ProjAction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Projective action `ℙ ℝ V → ℙ ℝ V` of a continuous linear automorphism `g`. -/
noncomputable def projAction (g : V ≃L[ℝ] V) : ℙ ℝ V → ℙ ℝ V :=
  Projectivization.map g.toLinearMap g.injective

/-- Unfolding equation for `Projectivization.projAction`. -/
theorem projAction_def (g : V ≃L[ℝ] V) :
    projAction g = Projectivization.map g.toLinearMap g.injective := by rfl

/-- Evaluation of `projAction g` on `mk ℝ v hv`. -/
@[simp, grind =]
theorem projAction_mk (g : V ≃L[ℝ] V) {v : V} (hv : v ≠ 0) :
    projAction g (mk ℝ v hv) = mk ℝ (g v) (map_zero g.toLinearMap ▸ g.injective.ne hv) := by rfl

/-- The identity automorphism acts trivially on `ℙ ℝ V`. -/
@[simp, grind =]
theorem projAction_one (x : ℙ ℝ V) : projAction (1 : V ≃L[ℝ] V) x = x := by
  induction x using Projectivization.ind with | h v hv => rfl

/-- Composition law for `projAction`. -/
@[simp, grind =]
theorem projAction_mul (g h : V ≃L[ℝ] V) (x : ℙ ℝ V) :
    projAction (g * h) x = projAction g (projAction h x) := by
  induction x using Projectivization.ind with | h v hv => rfl

/-- Iteration law for `projAction (g ^ n)`. -/
@[simp, grind =]
theorem projAction_pow (g : V ≃L[ℝ] V) (n : ℕ) (x : ℙ ℝ V) :
    projAction (g ^ n) x = (projAction g)^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ', projAction_mul, Function.iterate_succ_apply', ih]

/-- Left-inverse cancellation for `projAction g.symm` and `projAction g`. -/
@[simp, grind =]
theorem projAction_symm_projAction (g : V ≃L[ℝ] V) (x : ℙ ℝ V) :
    projAction g.symm (projAction g x) = x := by
  induction x using Projectivization.ind with | h v hv => simp [projAction_mk]

/-- Right-inverse cancellation for `projAction g` and `projAction g.symm`. -/
@[simp, grind =]
theorem projAction_projAction_symm (g : V ≃L[ℝ] V) (x : ℙ ℝ V) :
    projAction g (projAction g.symm x) = x := by
  induction x using Projectivization.ind with | h v hv => simp [projAction_mk]

private lemma norm_inv_smul_self {v : V} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

omit [NormedSpace ℝ V] in
private lemma ne_zero_of_norm_eq_one {v : V} (hv : ‖v‖ = 1) : v ≠ 0 :=
  norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)

private lemma mk_smul_eq {c : ℝ} (hc : c ≠ 0) {v : V} (hv : v ≠ 0) :
    mk ℝ (c • v) (smul_ne_zero hc hv) = mk ℝ v hv := (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c, rfl⟩

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 :=
  Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma mem_biproximal_of_dist_le {x y : ℙ ℝ V} {W : Submodule ℝ V} {r d ε : ℝ}
    (hW : (W.projectivization : Set (ℙ ℝ V)).Nonempty)
    (hx : r ≤ Metric.infDist x (W.projectivization : Set (ℙ ℝ V)))
    (hxy : dist y x ≤ d) (h : ε + d ≤ r) : y ∈ biproximalDomainSubspace W ε := by
  rw [mem_biproximalDomainSubspace_iff, Metric.le_infDist hW]; intro z hz
  linarith [hx.trans (Metric.infDist_le_dist_of_mem hz), dist_triangle x y z, dist_comm y x]

end ProjAction

section HilbertGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma sub_inner_smul_mem_orth {u n : V} (hn : ‖n‖ = 1) : u - ⟪u, n⟫_ℝ • n ∈ (ℝ ∙ n)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; simp [inner_sub_left, inner_smul_left, hn]

private lemma norm_add_sq_of_orth {a : ℝ} {e w : V} (he : ‖e‖ = 1) (hw : ⟪w, e⟫_ℝ = 0) :
    ‖a • e + w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, conj_trivial, real_inner_comm, hw, mul_zero, mul_zero,
    add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

private lemma abs_le_norm_add_of_orth {a : ℝ} {e w : V} (he : ‖e‖ = 1) (hw : ⟪w, e⟫_ℝ = 0) :
    |a| ≤ ‖a • e + w‖ := by
  nlinarith [norm_add_sq_of_orth (a := a) he hw, sq_abs a, norm_nonneg (a • e + w), sq_nonneg ‖w‖]

private lemma norm_le_norm_add_of_orth {a : ℝ} {e w : V} (he : ‖e‖ = 1) (hw : ⟪w, e⟫_ℝ = 0) :
    ‖w‖ ≤ ‖a • e + w‖ := by
  nlinarith [norm_add_sq_of_orth (a := a) he hw, norm_nonneg w, norm_nonneg (a • e + w),
    sq_nonneg a]

private lemma ne_bot_of_finrank_add_one {W : Submodule ℝ V}
    (hW : Module.finrank ℝ W + 1 = Module.finrank ℝ V) (hdim : 2 ≤ Module.finrank ℝ V) : W ≠ ⊥ :=
  fun hbot ↦ by rw [hbot, finrank_bot] at hW; omega

private lemma inner_ne_zero_of_isCompl {vp n : V} (hv : vp ≠ 0) {W : Submodule ℝ V}
    (hc : IsCompl (ℝ ∙ vp) W) (hW : W = (ℝ ∙ n)ᗮ) : ⟪vp, n⟫_ℝ ≠ 0 := fun h0 ↦ hv <|
  (Submodule.mem_bot ℝ).mp <| hc.inf_eq_bot ▸ ⟨Submodule.mem_span_singleton_self vp,
    hW.symm ▸ (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr h0⟩

private lemma dist_projAction_le_of_one_le {g : V ≃L[ℝ] V} {x y : ℙ ℝ V} {c₁ c₂ : ℝ} {u v : V}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hx : mk ℝ u hu0 = x) (hy : mk ℝ v hv0 = y)
    (h1 : 1 ≤ ‖c₁ • g u‖) (h2 : 1 ≤ ‖c₂ • g v‖) :
    dist (projAction g x) (projAction g y) ≤ ‖c₁ • g u - c₂ • g v‖ := by
  have ha0 : c₁ • g u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hb0 : c₂ • g v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hc1 : c₁ ≠ 0 := fun h ↦ ha0 (by simp [h]); have hc2 : c₂ ≠ 0 := fun h ↦ hb0 (by simp [h])
  have hgu : g u ≠ 0 := fun h ↦ ha0 (by simp [h]); have hgv : g v ≠ 0 := fun h ↦ hb0 (by simp [h])
  rw [← hx, ← hy, projAction_mk, projAction_mk, ← mk_smul_eq hc1 hgu, ← mk_smul_eq hc2 hgv,
    Chordal.dist_eq_chordalDist]
  exact chordalDist_mk_le_norm_sub_of_one_le_norm (K := ℝ) ha0 hb0 h1 h2

/-- Sharp Hilbert-space radial projection contraction for `1 ≤ ‖a‖` and `1 ≤ ‖b‖`. -/
theorem norm_inv_smul_sub_le_of_one_le_norm {a b : V} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ ‖a - b‖ := by
  have ha0 : 0 < ‖a‖ := by linarith
  have hb0 : 0 < ‖b‖ := by linarith
  have hsq : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_inv_smul_self (norm_pos_iff.mp ha0),
      norm_inv_smul_self (norm_pos_iff.mp hb0), inner_smul_left, inner_smul_right, conj_trivial]
    have hdiff := mul_nonneg (sub_nonneg.mpr (real_inner_le_norm a b))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ha hb)))
    have hid : (‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) - (1 ^ 2 - 2 * (‖a‖⁻¹ * (‖b‖⁻¹ * ⟪a, b⟫_ℝ)) +
        1 ^ 2) = (‖a‖ - ‖b‖) ^ 2 + 2 * ((‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) * (1 - (‖a‖ * ‖b‖)⁻¹)) := by
      field_simp [ha0.ne', hb0.ne']; ring
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  nlinarith [norm_nonneg (‖a‖⁻¹ • a - ‖b‖⁻¹ • b), norm_nonneg (a - b)]

/-- Exact chordal distance for unit vectors: `d([u], [v]) = √(2 - 2 * |⟪u, v⟫|)`. -/
theorem chordalDist_mk_eq_sqrt_of_norm_eq_one {u v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) :
    (mk ℝ u hu).chordalDist (mk ℝ v hv) = Real.sqrt (2 - 2 * |⟪u, v⟫_ℝ|) := by
  have hsub : ‖u - v‖ = Real.sqrt (2 - 2 * ⟪u, v⟫_ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hu1, hv1]; congr 1; ring
  have hneg : ‖(-1 : ℝ) • u - v‖ = Real.sqrt (2 + 2 * ⟪u, v⟫_ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_one, one_mul, hu1, hv1, inner_smul_left, conj_trivial]; congr 1; ring
  have hset : {r : ℝ | ∃ ζ : ℝ, ‖ζ‖ = 1 ∧ r = ‖ζ • u - v‖} =
      {Real.sqrt (2 - 2 * ⟪u, v⟫_ℝ), Real.sqrt (2 + 2 * ⟪u, v⟫_ℝ)} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨ζ, hζ, hr⟩ ↦ ?_, fun h ↦ h.elim
      (fun h ↦ ⟨1, norm_one, by simpa using h.trans hsub.symm⟩)
      (fun h ↦ ⟨-1, by simp, h.trans hneg.symm⟩)⟩
    rcases (abs_eq zero_le_one).mp (Real.norm_eq_abs ζ ▸ hζ) with rfl | rfl
    · exact Or.inl (by simpa [hr] using hsub)
    · exact Or.inr (hr.trans hneg)
  rw [chordalDist_eq_sInf_unitScalar_of_norm_eq_one hu hv hu1 hv1, hset, csInf_pair]
  rcases le_total 0 ⟪u, v⟫_ℝ with h | h
  · rw [abs_of_nonneg h, min_eq_left (Real.sqrt_le_sqrt (by linarith))]
  · rw [abs_of_nonpos h, min_eq_right (Real.sqrt_le_sqrt (by linarith))]; congr 1; ring

/-- In a real inner product space, `x.chordalDist y ≤ √2`. -/
theorem chordalDist_le_sqrt_two (x y : ℙ ℝ V) : x.chordalDist y ≤ Real.sqrt 2 := by
  have h := chordalDist_mk_eq_sqrt_of_norm_eq_one x.unitRep_ne_zero y.unitRep_ne_zero
    x.norm_unitRep y.norm_unitRep
  rw [x.mk_unitRep, y.mk_unitRep] at h
  exact h.trans_le (Real.sqrt_le_sqrt (by linarith [abs_nonneg ⟪x.unitRep, y.unitRep⟫_ℝ]))

/-- Sharp Lipschitz bound for `projAction h`: `d(h x, h y) ≤ ‖h‖ * ‖h⁻¹‖ * d(x, y)`. -/
theorem chordalDist_projAction_le (h : V ≃L[ℝ] V) (x y : ℙ ℝ V) :
    dist (projAction h x) (projAction h y) ≤
      ‖(h : V →L[ℝ] V)‖ * ‖(h.symm : V →L[ℝ] V)‖ * dist x y := by
  obtain ⟨ζ, hζ1, hdist⟩ := exists_unit_scalar_chordalDist_eq x y
  set u := ζ • x.unitRep; set c := ‖(h.symm : V →L[ℝ] V)‖; have hζ0 := ne_zero_of_norm_eq_one hζ1
  have hge : ∀ {w : V}, ‖w‖ = 1 → 1 ≤ ‖c • h w‖ := fun {w} hw ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (by rw [ContinuousLinearEquiv.symm_apply_apply, hw] : (1 : ℝ) = ‖h.symm (h w)‖).trans_le
      ((h.symm : V →L[ℝ] V).le_opNorm (h w))
  calc dist (projAction h x) (projAction h y)
      ≤ ‖c • h u - c • h y.unitRep‖ := dist_projAction_le_of_one_le (smul_ne_zero hζ0
          x.unitRep_ne_zero) y.unitRep_ne_zero
          (by rw [mk_smul_eq hζ0 x.unitRep_ne_zero, x.mk_unitRep]) y.mk_unitRep
          (hge (by rw [norm_smul, hζ1, x.norm_unitRep, one_mul])) (hge y.norm_unitRep)
    _ ≤ c * (‖(h : V →L[ℝ] V)‖ * ‖u - y.unitRep‖) := by
        rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((h : V →L[ℝ] V).le_opNorm _) (norm_nonneg _)
    _ = ‖(h : V →L[ℝ] V)‖ * c * dist x y := by rw [Chordal.dist_eq_chordalDist, hdist]; ring

/-- The projective action of every `h : V ≃L[ℝ] V` is continuous for the chordal metric. -/
theorem continuous_projAction (h : V ≃L[ℝ] V) : Continuous (projAction h) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (‖(h : V →L[ℝ] V)‖ * ‖(h.symm : V →L[ℝ] V)‖))
    fun x y ↦ by rw [Real.coe_toNNReal _ (by positivity)]; exact chordalDist_projAction_le h x y
  ).continuous

/-- Sharp norm and displacement bounds for an automorphism `h` with `δ = ‖h - 1‖ < 1`. -/
theorem chordalDist_projAction_self_le_of_norm_sub_one_lt_one (h : V ≃L[ℝ] V)
    (hδ : ‖(h : V →L[ℝ] V) - 1‖ < 1) :
    ‖(h : V →L[ℝ] V)‖ ≤ 1 + ‖(h : V →L[ℝ] V) - 1‖ ∧
    ‖(h.symm : V →L[ℝ] V)‖ ≤ (1 - ‖(h : V →L[ℝ] V) - 1‖)⁻¹ ∧
    (∀ x : ℙ ℝ V, dist (projAction h x) x ≤
      ‖(h : V →L[ℝ] V) - 1‖ / (1 - ‖(h : V →L[ℝ] V) - 1‖)) ∧
    (∀ x : ℙ ℝ V, dist (projAction h.symm x) x ≤
      ‖(h : V →L[ℝ] V) - 1‖ * (1 + ‖(h : V →L[ℝ] V) - 1‖) /
        (1 - ‖(h : V →L[ℝ] V) - 1‖)) := by
  set δ := ‖(h : V →L[ℝ] V) - 1‖; have hδ0 : 0 ≤ δ := norm_nonneg _
  have h1δ : 0 < 1 - δ := by linarith
  have hnorm_h : ‖(h : V →L[ℝ] V)‖ ≤ 1 + δ := by
    have htri := norm_add_le (1 : V →L[ℝ] V) ((h : V →L[ℝ] V) - 1); rw [add_sub_cancel] at htri
    have h1 : ‖(1 : V →L[ℝ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le; linarith
  have hlower : ∀ v : V, (1 - δ) * ‖v‖ ≤ ‖h v‖ := fun v ↦ by
    have h1 := norm_sub_norm_le v (v - h v); rw [sub_sub_cancel, norm_sub_rev] at h1
    have h2 : ‖h v - v‖ ≤ δ * ‖v‖ := ((h : V →L[ℝ] V) - 1).le_opNorm v; nlinarith
  have hnorm_symm : ‖(h.symm : V →L[ℝ] V)‖ ≤ (1 - δ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1δ.le) fun w ↦ by
      have hw := hlower (h.symm w); rw [ContinuousLinearEquiv.apply_symm_apply] at hw
      rwa [inv_mul_eq_div, le_div_iff₀' h1δ]
  have hdisp : ∀ x : ℙ ℝ V, dist (projAction h x) x ≤ δ / (1 - δ) := fun x ↦ by
    set u := x.unitRep; set c := (1 - δ)⁻¹; have hc : 0 < c := inv_pos.mpr h1δ
    have hcu1 : 1 ≤ ‖c • u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, x.norm_unitRep, mul_one]
      exact (one_le_inv₀ h1δ).mpr (by linarith)
    have hchu1 : 1 ≤ ‖c • h u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      have hu := hlower u; rw [x.norm_unitRep, mul_one] at hu
      exact (inv_mul_cancel₀ h1δ.ne').symm.trans_le (mul_le_mul_of_nonneg_left hu hc.le)
    have hcu0 : c • u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hchu0 : c • h u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hle := chordalDist_mk_le_norm_sub_of_one_le_norm (K := ℝ) hchu0 hcu0 hchu1 hcu1
    rw [mk_smul_eq hc.ne' (fun h0 ↦ hchu0 (by simp [h0])), mk_smul_eq hc.ne' x.unitRep_ne_zero,
      ← projAction_mk h x.unitRep_ne_zero, x.mk_unitRep, ← Chordal.dist_eq_chordalDist] at hle
    exact hle.trans (by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_eq_inv_mul]
      have h2 := mul_le_mul_of_nonneg_left (((h : V →L[ℝ] V) - 1).le_opNorm u) hc.le
      rwa [x.norm_unitRep, mul_one] at h2)
  refine ⟨hnorm_h, hnorm_symm, hdisp, fun x ↦ ?_⟩
  have hsym := hdisp (projAction h.symm x); rw [projAction_projAction_symm, dist_comm] at hsym
  exact hsym.trans ((div_le_div_iff_of_pos_right h1δ).mpr (by nlinarith))

/-- Exact distance from `[u]` (`‖u‖ = 1`) to `((ℝ ∙ n)ᗮ).projectivization`. -/
theorem infDist_orthogonal_projectivization_eq_sqrt {n u : V} (hn1 : ‖n‖ = 1) (hu1 : ‖u‖ = 1)
    (hu : u ≠ 0) (horth : (ℝ ∙ n)ᗮ ≠ ⊥) :
    Metric.infDist (mk ℝ u hu) (((ℝ ∙ n)ᗮ).projectivization : Set (ℙ ℝ V)) =
      Real.sqrt (2 - 2 * Real.sqrt (1 - ⟪u, n⟫_ℝ ^ 2)) := by
  set t := ⟪u, n⟫_ℝ; set w := u - t • n; have hw_orth : w ∈ (ℝ ∙ n)ᗮ := sub_inner_smul_mem_orth hn1
  have hw_norm : ‖w‖ = Real.sqrt (1 - t ^ 2) := by
    have h := norm_add_sq_of_orth (a := t) hn1
      ((Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw_orth)
    rw [show t • n + w = u by simp [w], hu1] at h
    rw [← Real.sqrt_sq (norm_nonneg w)]; congr 1; linarith
  refine le_antisymm ?_ (Metric.le_infDist ((Submodule.projectivization_nonempty_iff _).mpr horth)
    |>.mpr fun y hy ↦ ?_)
  · have hex : ∃ v₁ ∈ (ℝ ∙ n)ᗮ, ‖v₁‖ = 1 ∧ ⟪u, v₁⟫_ℝ = ‖w‖ := by
      by_cases hw0 : w = 0
      · obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
        refine ⟨‖v‖⁻¹ • v, Submodule.smul_mem _ _ hv_mem, norm_inv_smul_self hv0, ?_⟩
        rw [sub_eq_zero.mp hw0, hw0, norm_zero, inner_smul_left, conj_trivial,
          (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (Submodule.smul_mem _ _ hv_mem),
          mul_zero]
      · refine ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw_orth, norm_inv_smul_self hw0, ?_⟩
        have hwn := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hw_orth
        rw [inner_smul_right, show ⟪u, w⟫_ℝ = ‖w‖ ^ 2 by
          rw [show u = w + t • n by simp [w], inner_add_left, inner_smul_left, conj_trivial, hwn,
            mul_zero, add_zero, real_inner_self_eq_norm_sq]]; field_simp [norm_ne_zero_iff.mpr hw0]
    obtain ⟨v₁, hv₁_mem, hv₁1, huv⟩ := hex; have hv₁0 := ne_zero_of_norm_eq_one hv₁1
    exact (Metric.infDist_le_dist_of_mem ((Submodule.mk_mem_projectivization_iff _ hv₁0).mpr
      hv₁_mem)).trans_eq (by
        rw [Chordal.dist_eq_chordalDist, chordalDist_mk_eq_sqrt_of_norm_eq_one hu hv₁0 hu1 hv₁1,
          huv, abs_of_nonneg (norm_nonneg w), hw_norm])
  · have hny := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp
      ((Submodule.mk_mem_projectivization_iff _ _).mp (y.mk_unitRep.symm ▸ hy))
    have huy : |⟪u, y.unitRep⟫_ℝ| ≤ ‖w‖ := by
      rw [show ⟪u, y.unitRep⟫_ℝ = ⟪w, y.unitRep⟫_ℝ by
        simp [w, inner_sub_left, inner_smul_left, hny]]
      simpa [y.norm_unitRep] using abs_real_inner_le_norm w y.unitRep
    rw [Chordal.dist_eq_chordalDist, ← y.mk_unitRep,
      chordalDist_mk_eq_sqrt_of_norm_eq_one hu y.unitRep_ne_zero hu1 y.norm_unitRep, ← hw_norm]
    exact Real.sqrt_le_sqrt (by linarith)

/-- Lower bound for hyperplane distance: `|⟪u, n⟫| ≤ infDist [u] ((ℝ ∙ n)ᗮ).projectivization`. -/
theorem abs_inner_le_infDist_orthogonal_projectivization {n u : V} (hn1 : ‖n‖ = 1) (hu1 : ‖u‖ = 1)
    (hu : u ≠ 0) (horth : (ℝ ∙ n)ᗮ ≠ ⊥) :
    |⟪u, n⟫_ℝ| ≤ Metric.infDist (mk ℝ u hu) (((ℝ ∙ n)ᗮ).projectivization : Set (ℙ ℝ V)) := by
  simpa [hu1, hn1, Real.norm_eq_abs] using norm_inner_div_le_infDist_orthogonal_projectivization
    (K := ℝ) (ne_zero_of_norm_eq_one hn1) hu horth

/-- Upper bound for hyperplane distance: `infDist [u] ((ℝ ∙ n)ᗮ).projectivization ≤ √2 |⟪u, n⟫|`. -/
theorem infDist_orthogonal_projectivization_le_sqrt_two_mul_abs_inner {n u : V} (hn1 : ‖n‖ = 1)
    (hu1 : ‖u‖ = 1) (hu : u ≠ 0) (horth : (ℝ ∙ n)ᗮ ≠ ⊥) :
    Metric.infDist (mk ℝ u hu) (((ℝ ∙ n)ᗮ).projectivization : Set (ℙ ℝ V)) ≤
      Real.sqrt 2 * |⟪u, n⟫_ℝ| := by
  rw [infDist_orthogonal_projectivization_eq_sqrt hn1 hu1 hu horth]
  have ht2 : 0 ≤ 1 - ⟪u, n⟫_ℝ ^ 2 := by
    have h1 : |⟪u, n⟫_ℝ| ≤ 1 := by simpa [hu1, hn1] using abs_real_inner_le_norm u n
    linarith [sq_abs ⟪u, n⟫_ℝ ▸ pow_le_one₀ (abs_nonneg _) h1]
  have hs0 := Real.sqrt_nonneg (1 - ⟪u, n⟫_ℝ ^ 2)
  have hs1 : Real.sqrt (1 - ⟪u, n⟫_ℝ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  exact (Real.sqrt_le_sqrt (show 2 - 2 * Real.sqrt (1 - ⟪u, n⟫_ℝ ^ 2) ≤ 2 * ⟪u, n⟫_ℝ ^ 2 by
    nlinarith [Real.sq_sqrt ht2])).trans_eq
    (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs])

private lemma orthogonal_projectivization_subset_thickening_iff {n₁ n₂ : V} (hn₁ : ‖n₁‖ = 1)
    (hn₂ : ‖n₂‖ = 1) (hn₁0 : n₁ ≠ 0) (hn₂0 : n₂ ≠ 0) (h2 : (ℝ ∙ n₂)ᗮ ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    (((ℝ ∙ n₁)ᗮ).projectivization : Set (ℙ ℝ V)) ⊆
        Metric.thickening ε (((ℝ ∙ n₂)ᗮ).projectivization : Set (ℙ ℝ V)) ↔
      dist (mk ℝ n₁ hn₁0) (mk ℝ n₂ hn₂0) < ε := by
  have hne2 := (Submodule.projectivization_nonempty_iff _).mpr h2
  set z := n₂ - ⟪n₂, n₁⟫_ℝ • n₁; have hz_orth : z ∈ (ℝ ∙ n₁)ᗮ := sub_inner_smul_mem_orth hn₁
  have hz_sq : ‖z‖ ^ 2 = 1 - ⟪n₁, n₂⟫_ℝ ^ 2 := by
    have h := norm_add_sq_of_orth (a := ⟪n₂, n₁⟫_ℝ) hn₁
      ((Submodule.mem_orthogonal_singleton_iff_inner_left).mp hz_orth)
    rw [show ⟪n₂, n₁⟫_ℝ • n₁ + z = n₂ by simp [z], hn₂, real_inner_comm] at h; linarith
  have hd_eq : dist (mk ℝ n₁ hn₁0) (mk ℝ n₂ hn₂0) = Real.sqrt (2 - 2 * |⟪n₁, n₂⟫_ℝ|) :=
    chordalDist_mk_eq_sqrt_of_norm_eq_one hn₁0 hn₂0 hn₁ hn₂
  refine ⟨fun hsub ↦ ?_, fun hlt x hx ↦ ?_⟩
  · by_cases hz0 : z = 0
    · have : |⟪n₁, n₂⟫_ℝ| = 1 := by
        have : |⟪n₁, n₂⟫_ℝ| ^ 2 = 1 := by
          rw [sq_abs]; nlinarith [hz_sq, show ‖z‖ = 0 by simp [hz0]]
        nlinarith [abs_nonneg ⟪n₁, n₂⟫_ℝ]
      rw [hd_eq, this]; simpa using hε
    · let u := ‖z‖⁻¹ • z; have hu1 := norm_inv_smul_self hz0; have hu0 := ne_zero_of_norm_eq_one hu1
      have hlt := (Metric.mem_thickening_iff_infDist_lt hne2).mp
        (hsub ((Submodule.mk_mem_projectivization_iff _ hu0).mpr (Submodule.smul_mem _ _ hz_orth)))
      have hun2 : ⟪u, n₂⟫_ℝ = ‖z‖ := by
        have hzn1 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hz_orth
        rw [show u = ‖z‖⁻¹ • z from rfl, inner_smul_left, conj_trivial, show ⟪z, n₂⟫_ℝ = ‖z‖ ^ 2 by
          conv_lhs => rw [show n₂ = z + ⟪n₂, n₁⟫_ℝ • n₁ by simp [z]]
          rw [inner_add_right, inner_smul_right, hzn1, mul_zero, add_zero,
            real_inner_self_eq_norm_sq]]; field_simp [norm_ne_zero_iff.mpr hz0]
      rw [infDist_orthogonal_projectivization_eq_sqrt hn₂ hu1 hu0 h2, hun2, hz_sq,
        sub_sub_cancel, Real.sqrt_sq_eq_abs] at hlt; rwa [hd_eq]
  · rw [Metric.mem_thickening_iff_infDist_lt hne2, ← x.mk_unitRep,
      infDist_orthogonal_projectivization_eq_sqrt hn₂ x.norm_unitRep x.unitRep_ne_zero h2]
    have hxn1 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp
      ((Submodule.mk_mem_projectivization_iff _ _).mp (x.mk_unitRep.symm ▸ hx))
    have hxn2_le : ⟪x.unitRep, n₂⟫_ℝ ^ 2 ≤ 1 - ⟪n₁, n₂⟫_ℝ ^ 2 := by
      rw [show ⟪x.unitRep, n₂⟫_ℝ = ⟪x.unitRep, z⟫_ℝ by
        simp [z, inner_sub_right, inner_smul_right, hxn1], ← hz_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [x.norm_unitRep] using abs_real_inner_le_norm x.unitRep z) 2
    refine lt_of_le_of_lt (hd_eq.symm ▸ Real.sqrt_le_sqrt ?_) hlt
    linarith [Real.sqrt_sq_eq_abs ⟪n₁, n₂⟫_ℝ ▸ Real.sqrt_le_sqrt (by linarith :
      ⟪n₁, n₂⟫_ℝ ^ 2 ≤ 1 - ⟪x.unitRep, n₂⟫_ℝ ^ 2)]

private lemma exists_unit_normal_of_codim_one [FiniteDimensional ℝ V] {W : Submodule ℝ V}
    (hW : Module.finrank ℝ W + 1 = Module.finrank ℝ V) :
    ∃ n : V, ‖n‖ = 1 ∧ n ≠ 0 ∧ W = (ℝ ∙ n)ᗮ := by
  have hdim : Module.finrank ℝ Wᗮ = 1 := by have := W.finrank_add_finrank_orthogonal; omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun (hbot : Wᗮ = ⊥) ↦ by rw [hbot, finrank_bot] at hdim; omega)
  let n := ‖v‖⁻¹ • v; have hn1 := norm_inv_smul_self hv0; have hn0 := ne_zero_of_norm_eq_one hn1
  exact ⟨n, hn1, hn0, by rw [Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.smul_mem _ _ hv_mem)))
    (by rw [finrank_span_singleton hn0, hdim]), W.orthogonal_orthogonal]⟩

/-- Hyperplane Hausdorff symmetry for codimension-`1` subspaces `W₁, W₂` (`2 ≤ finrank ℝ V`). -/
theorem projectivization_subset_thickening_iff_comm [FiniteDimensional ℝ V]
    {W₁ W₂ : Submodule ℝ V} (hW₁ : Module.finrank ℝ W₁ + 1 = Module.finrank ℝ V)
    (hW₂ : Module.finrank ℝ W₂ + 1 = Module.finrank ℝ V) (hdim : 2 ≤ Module.finrank ℝ V)
    {ε : ℝ} (hε : 0 < ε) :
    (W₁.projectivization : Set (ℙ ℝ V)) ⊆
        Metric.thickening ε (W₂.projectivization : Set (ℙ ℝ V)) ↔
      (W₂.projectivization : Set (ℙ ℝ V)) ⊆
        Metric.thickening ε (W₁.projectivization : Set (ℙ ℝ V)) := by
  obtain ⟨n₁, hn₁, hn₁0, rfl⟩ := exists_unit_normal_of_codim_one hW₁
  obtain ⟨n₂, hn₂, hn₂0, rfl⟩ := exists_unit_normal_of_codim_one hW₂
  rw [orthogonal_projectivization_subset_thickening_iff hn₁ hn₂ hn₁0 hn₂0
      (ne_bot_of_finrank_add_one hW₂ hdim) hε,
    orthogonal_projectivization_subset_thickening_iff hn₂ hn₁ hn₂0 hn₁0
      (ne_bot_of_finrank_add_one hW₁ hdim) hε, dist_comm]

end HilbertGeometry

/-! ### Proximal automorphisms -/

section Proximal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An automorphism `g : V ≃L[ℝ] V` is *proximal* if it has a simple dominant real eigenvalue
`α ≠ 0` on a unit eigenvector `vp` with a complementary `g`-invariant subspace `W` satisfying
`‖g^n|_W‖ / |α|^n → 0`. -/
def IsProximal (g : V ≃L[ℝ] V) : Prop :=
  ∃ (vp : V) (α : ℝ) (W : Submodule ℝ V),
    ‖vp‖ = 1 ∧ α ≠ 0 ∧ g vp = α • vp ∧ IsCompl (ℝ ∙ vp) W ∧ W.map g.toLinearMap ≤ W ∧
    Filter.Tendsto
      (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W.subtypeL‖ / |α| ^ n)
      Filter.atTop (nhds 0)

/-- Unfolding equation for `Projectivization.IsProximal`. -/
theorem isProximal_def (g : V ≃L[ℝ] V) :
    IsProximal g ↔ ∃ (vp : V) (α : ℝ) (W : Submodule ℝ V),
      ‖vp‖ = 1 ∧ α ≠ 0 ∧ g vp = α • vp ∧ IsCompl (ℝ ∙ vp) W ∧ W.map g.toLinearMap ≤ W ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W.subtypeL‖ / |α| ^ n)
        Filter.atTop (nhds 0) := by rfl

private lemma pow_apply_eigen (g : V ≃L[ℝ] V) {v : V} {α : ℝ} (hv : g v = α • v) (n : ℕ) :
    (g ^ n) v = α ^ n • v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [pow_succ', show (g * g ^ n) v = g ((g ^ n) v) from rfl, ih, map_smul, hv, smul_smul,
      pow_succ', mul_comm]

private lemma pow_mem_invariant (g : V ≃L[ℝ] V) {W : Submodule ℝ V}
    (hW : W.map g.toLinearMap ≤ W) {w : V} (hw : w ∈ W) (n : ℕ) : (g ^ n) w ∈ W := by
  induction n with | zero => exact hw | succ n ih => rw [pow_succ']; exact hW ⟨(g ^ n) w, ih, rfl⟩

private lemma exists_unique_decomp_of_isCompl {vp : V} (hvp : vp ≠ 0) {W : Submodule ℝ V}
    (hcompl : IsCompl (ℝ ∙ vp) W) (u : V) : ∃! c : ℝ, u - c • vp ∈ W := by
  obtain ⟨_, hy, w, hw, hsum⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : u ∈ (ℝ ∙ vp) ⊔ W)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨c, by rw [← hsum]; simpa using hw, fun c' hc' ↦ ?_⟩
  have hsub : (c - c') • vp ∈ (ℝ ∙ vp) ⊓ W :=
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self vp), by
      rw [show (c - c') • vp = (u - c' • vp) - w by rw [← hsum, sub_smul]; abel]
      exact W.sub_mem hc' hw⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot, smul_eq_zero] at hsub; linarith [hsub.resolve_right hvp]

private lemma norm_apply_le_opNorm_subtypeL (f : V →L[ℝ] V) {W : Submodule ℝ V} {w : V}
    (hw : w ∈ W) : ‖f w‖ ≤ ‖f.comp W.subtypeL‖ * ‖w‖ := by
  simpa using (f.comp W.subtypeL).le_opNorm ⟨w, hw⟩

private lemma tendsto_inv_pow_smul_of_mem {g : V ≃L[ℝ] V} {α : ℝ} {W : Submodule ℝ V}
    (ht : Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W.subtypeL‖ / |α| ^ n)
      Filter.atTop (nhds 0)) {w : V} (hw : w ∈ W) :
    Filter.Tendsto (fun n : ℕ ↦ (α⁻¹ ^ n) • (g ^ n) w) Filter.atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n ↦ ‖w‖ * (‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W.subtypeL‖ / |α| ^ n))
    (fun n ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv]
      exact (mul_le_mul_of_nonneg_left (norm_apply_le_opNorm_subtypeL
        ((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V) hw) (by positivity)).trans_eq
        (by rw [inv_pow, div_eq_inv_mul]; ring))
    (by simpa using ht.const_mul ‖w‖)

private lemma tendsto_inv_pow_smul_decomp {g : V ≃L[ℝ] V} {v u : V} {α c : ℝ} {W : Submodule ℝ V}
    (hα : α ≠ 0) (heig : g v = α • v) (hcW : u - c • v ∈ W)
    (ht : Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W.subtypeL‖ / |α| ^ n)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (α⁻¹ ^ n) • (g ^ n) u) Filter.atTop (nhds (c • v)) := by
  simp_rw [show ∀ n : ℕ, (α⁻¹ ^ n) • (g ^ n) u = c • v + (α⁻¹ ^ n) • (g ^ n) (u - c • v) from
    fun n ↦ by
      have hu := congrArg (g ^ n) (show u = c • v + (u - c • v) by abel)
      rw [hu, map_add, map_smul, pow_apply_eigen g heig n, smul_add, smul_smul, smul_smul]
      congr 2; rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hα, one_pow, one_mul]]
  simpa using tendsto_const_nhds.add (tendsto_inv_pow_smul_of_mem ht hcW)

private lemma tendsto_projAction_pow_of_witness {g : V ≃L[ℝ] V} {vp : V} {α : ℝ} {W : Submodule ℝ V}
    (hv1 : ‖vp‖ = 1) (hα : α ≠ 0) (heig : g vp = α • vp) (hcompl : IsCompl (ℝ ∙ vp) W)
    (htend : Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W.subtypeL‖ /
      |α| ^ n) Filter.atTop (nhds 0)) {x : ℙ ℝ V} (hx : x ∉ (W.projectivization : Set (ℙ ℝ V))) :
    Filter.Tendsto (fun n : ℕ ↦ projAction (g ^ n) x) Filter.atTop
      (nhds (mk ℝ vp (ne_zero_of_norm_eq_one hv1))) := by
  have hv0 := ne_zero_of_norm_eq_one hv1
  obtain ⟨c, hcW, -⟩ := exists_unique_decomp_of_isCompl hv0 hcompl x.unitRep
  have hc0 : c ≠ 0 := fun h0 ↦ hx (by
    rw [← x.mk_unitRep, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
    simpa [h0] using hcW)
  have herr : Filter.Tendsto (fun n : ℕ ↦ 2 * ‖(c * α ^ n)⁻¹ • (g ^ n) (x.unitRep - c • vp)‖)
      Filter.atTop (nhds 0) :=
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa using (tendsto_inv_pow_smul_of_mem htend hcW).const_smul c⁻¹)).const_mul 2 :
        Filter.Tendsto (fun n : ℕ ↦ 2 * ‖c⁻¹ • (α⁻¹ ^ n) • (g ^ n) (x.unitRep - c • vp)‖)
          Filter.atTop (nhds 0)).congr fun n ↦ by
      rw [smul_smul, show c⁻¹ * α⁻¹ ^ n = (c * α ^ n)⁻¹ by rw [mul_inv, inv_pow, mul_comm]]
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herr ε hε
  refine ⟨N, fun n hn ↦ ?_⟩; have hca := mul_ne_zero hc0 (pow_ne_zero n hα)
  let p := (c * α ^ n)⁻¹ • (g ^ n) x.unitRep
  have hp0 : p ≠ 0 := smul_ne_zero (inv_ne_zero hca)
    (map_zero (g ^ n).toLinearMap ▸ (g ^ n).injective.ne x.unitRep_ne_zero)
  have hp_eq : p - vp = (c * α ^ n)⁻¹ • (g ^ n) (x.unitRep - c • vp) := by
    have hgn := congrArg (g ^ n) (show x.unitRep = c • vp + (x.unitRep - c • vp) by abel)
    rw [map_add, map_smul, pow_apply_eigen g heig n, ← mul_smul] at hgn
    simp only [p, hgn, smul_add, smul_smul, inv_mul_cancel₀ hca, one_smul, add_sub_cancel_left]
  have hmk : mk ℝ p hp0 = projAction (g ^ n) x := by
    rw [← x.mk_unitRep, projAction_mk]; exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨(c * α ^ n)⁻¹, rfl⟩
  have hlt := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact lt_of_le_of_lt (by rw [Chordal.dist_eq_chordalDist, ← hmk, ← hp_eq]; exact
    chordalDist_mk_le_norm_sub_of_norm_eq_one hp0 hv0 hv1) hlt

private lemma proximal_witness_unique {g : V ≃L[ℝ] V} {v₁ v₂ : V} {α₁ α₂ : ℝ}
    {W₁ W₂ : Submodule ℝ V} (hv₁ : ‖v₁‖ = 1) (hα₁ : α₁ ≠ 0) (heig₁ : g v₁ = α₁ • v₁)
    (hc₁ : IsCompl (ℝ ∙ v₁) W₁)
    (ht₁ : Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W₁.subtypeL‖ /
      |α₁| ^ n) Filter.atTop (nhds 0))
    (hv₂ : ‖v₂‖ = 1) (hα₂ : α₂ ≠ 0) (heig₂ : g v₂ = α₂ • v₂) (hc₂ : IsCompl (ℝ ∙ v₂) W₂)
    (ht₂ : Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W₂.subtypeL‖ /
      |α₂| ^ n) Filter.atTop (nhds 0)) :
    mk ℝ v₁ (ne_zero_of_norm_eq_one hv₁) = mk ℝ v₂ (ne_zero_of_norm_eq_one hv₂) ∧
      α₁ = α₂ ∧ W₁ = W₂ := by
  have hv₁0 := ne_zero_of_norm_eq_one hv₁; have hv₂0 := ne_zero_of_norm_eq_one hv₂
  have hpn : ∀ {vb : V} {αa αb : ℝ}, ‖vb‖ = 1 → g vb = αb • vb → ∀ n : ℕ,
      ‖(αa⁻¹ ^ n) • (g ^ n) vb‖ = (|αb| / |αa|) ^ n := fun hvb heigb n ↦ by
    rw [pow_apply_eigen g heigb n, smul_smul, norm_smul, hvb, mul_one, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_inv, abs_pow, div_pow, div_eq_inv_mul, inv_pow, mul_comm]
  have hv₂_not : v₂ ∉ W₁ := fun hmem ↦ by
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_inv_pow_smul_of_mem ht₁ hmem)
    simp_rw [hpn hv₂ heig₂] at h0
    have hlt : |α₂| < |α₁| := by
      by_contra hge; push Not at hge
      linarith [ge_of_tendsto h0 (Filter.Eventually.of_forall fun n ↦
        one_le_pow₀ ((one_le_div (abs_pos.mpr hα₁)).mpr hge))]
    obtain ⟨c, hcW₂, -⟩ := exists_unique_decomp_of_isCompl hv₂0 hc₂ v₁
    have hvn := (tendsto_inv_pow_smul_decomp hα₂ heig₂ hcW₂ ht₂).norm
    simp_rw [hpn hv₁ heig₁] at hvn
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (abs_pos.mpr hα₂)).mpr hlt)) |c|
      (by simpa [norm_smul, hv₂] using hvn)
  have htend_v₂ := tendsto_projAction_pow_of_witness hv₁ hα₁ heig₁ hc₁ ht₁ (x := mk ℝ v₂ hv₂0)
    (by simp [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, hv₂_not])
  simp_rw [show ∀ n : ℕ, projAction (g ^ n) (mk ℝ v₂ hv₂0) = mk ℝ v₂ hv₂0 from fun n ↦ by
    rw [projAction_mk]
    exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨α₂ ^ n, (pow_apply_eigen g heig₂ n).symm⟩] at htend_v₂
  have hmk_eq : mk ℝ v₁ hv₁0 = mk ℝ v₂ hv₂0 := tendsto_nhds_unique htend_v₂ tendsto_const_nhds
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ v₁ v₂ hv₁0 hv₂0).mp hmk_eq
  have hα_eq : α₁ = α₂ := sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul, ← heig₁, ← (show g v₁ = α₂ • v₁ by rw [← hc, map_smul, heig₂, smul_comm]),
      sub_self])).resolve_right hv₁0)
  have hW_le : ∀ {vb : V} {α : ℝ} {Wa Wb : Submodule ℝ V}, ‖vb‖ = 1 → α ≠ 0 → g vb = α • vb →
      IsCompl (ℝ ∙ vb) Wb →
      Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp Wa.subtypeL‖ / |α| ^ n)
        Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp Wb.subtypeL‖ / |α| ^ n)
        Filter.atTop (nhds 0) → Wa ≤ Wb := fun hvb hα heigb hcb hta htb w hwWa ↦ by
    obtain ⟨d, hdWb, -⟩ := exists_unique_decomp_of_isCompl (ne_zero_of_norm_eq_one hvb) hcb w
    have hd0 : d = 0 := (smul_eq_zero.mp (tendsto_nhds_unique (tendsto_inv_pow_smul_decomp hα heigb
      hdWb htb) (tendsto_inv_pow_smul_of_mem hta hwWa))).resolve_right (ne_zero_of_norm_eq_one hvb)
    simpa [hd0] using hdWb
  exact ⟨hmk_eq, hα_eq, le_antisymm
    (hW_le hv₂ hα₂ heig₂ hc₂ (hα_eq ▸ ht₁) ht₂) (hW_le hv₁ hα₁ heig₁ hc₁ (hα_eq.symm ▸ ht₂) ht₁)⟩

/-- The unique attractive projective fixed point `x₊(g)` of a proximal automorphism `g`. -/
noncomputable def attractivePt [Nontrivial V] (g : V ≃L[ℝ] V) : ℙ ℝ V := by
  classical
  exact if h : IsProximal g then
    mk ℝ h.choose (ne_zero_of_norm_eq_one h.choose_spec.choose_spec.choose_spec.1)
  else mk ℝ (exists_ne (0 : V)).choose (exists_ne (0 : V)).choose_spec

/-- The unique complementary `g`-invariant repulsive hyperplane `V_-(g)` of `g`. -/
noncomputable def repulsiveSubspace (g : V ≃L[ℝ] V) : Submodule ℝ V := by
  classical exact if h : IsProximal g then h.choose_spec.choose_spec.choose else ⊥

/-- The repulsive projective hyperplane `X_-(g) = ℙ(V_-(g))` of `g`. -/
noncomputable def repulsiveHyperplane (g : V ≃L[ℝ] V) : Set (ℙ ℝ V) :=
  ((repulsiveSubspace g).projectivization : Set (ℙ ℝ V))

/-- The leading eigenvalue modulus `|α| > 0` of a proximal automorphism `g`. -/
noncomputable def leadingEigenModulus (g : V ≃L[ℝ] V) : ℝ := by
  classical exact if h : IsProximal g then |h.choose_spec.choose| else 0

/-- Unfolding equation for `Projectivization.repulsiveHyperplane`. -/
theorem repulsiveHyperplane_def (g : V ≃L[ℝ] V) :
    repulsiveHyperplane g = ((repulsiveSubspace g).projectivization : Set (ℙ ℝ V)) := by rfl

/-- Canonical witness decomposition of a proximal automorphism `g`. -/
theorem IsProximal.exists_decomp [Nontrivial V] {g : V ≃L[ℝ] V} (hg : IsProximal g) :
    ∃ (vp : V) (hv1 : ‖vp‖ = 1) (α : ℝ), α ≠ 0 ∧ g vp = α • vp ∧
      mk ℝ vp (norm_ne_zero_iff.mp (hv1.symm ▸ one_ne_zero)) = attractivePt g ∧
      |α| = leadingEigenModulus g ∧ IsCompl (ℝ ∙ vp) (repulsiveSubspace g) ∧
      (repulsiveSubspace g).map g.toLinearMap ≤ repulsiveSubspace g ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp (repulsiveSubspace g).subtypeL‖ /
          leadingEigenModulus g ^ n) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨hv1, hα, heig, hcompl, hinv, htend⟩ := hg.choose_spec.choose_spec.choose_spec
  have hW : repulsiveSubspace g = hg.choose_spec.choose_spec.choose := by
    simp only [repulsiveSubspace, hg, ↓reduceDIte]
  have hl : leadingEigenModulus g = |hg.choose_spec.choose| := by
    simp only [leadingEigenModulus, hg, ↓reduceDIte]
  exact ⟨hg.choose, hv1, hg.choose_spec.choose, hα, heig,
    by simp only [attractivePt, hg, ↓reduceDIte], hl.symm, hW ▸ hcompl, hW ▸ hinv,
    by rw [hW, hl]; exact htend⟩

/-- Uniqueness of the proximal invariants from any proximality witness `(vp, α, W)`. -/
theorem IsProximal.invariants_eq [Nontrivial V] {g : V ≃L[ℝ] V} {vp : V} {α : ℝ}
    {W : Submodule ℝ V} (hv1 : ‖vp‖ = 1) (hα : α ≠ 0) (heig : g vp = α • vp)
    (hcompl : IsCompl (ℝ ∙ vp) W) (hinv : W.map g.toLinearMap ≤ W)
    (htend : Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W.subtypeL‖ /
      |α| ^ n) Filter.atTop (nhds 0)) :
    IsProximal g ∧ attractivePt g = mk ℝ vp (norm_ne_zero_iff.mp (hv1.symm ▸ one_ne_zero)) ∧
    repulsiveSubspace g = W ∧ leadingEigenModulus g = |α| := by
  have hg : IsProximal g := ⟨vp, α, W, hv1, hα, heig, hcompl, hinv, htend⟩
  obtain ⟨v₀, hv₀, α₀, hα₀, heig₀, hmk₀, hmod₀, hc₀, -, ht₀⟩ := hg.exists_decomp
  obtain ⟨hmk, hα_eq, hW_eq⟩ :=
    proximal_witness_unique hv₀ hα₀ heig₀ hc₀ (hmod₀ ▸ ht₀) hv1 hα heig hcompl htend
  exact ⟨hg, hmk₀.symm.trans hmk, hW_eq, hmod₀.symm.trans (congrArg abs hα_eq)⟩

/-- The leading eigenvalue modulus of a proximal automorphism is strictly positive. -/
theorem IsProximal.leadingEigenModulus_pos [Nontrivial V] {g : V ≃L[ℝ] V} (hg : IsProximal g) :
    0 < leadingEigenModulus g := by
  obtain ⟨-, -, α, hα, -, -, hmod, -, -, -⟩ := hg.exists_decomp; exact hmod ▸ abs_pos.mpr hα

/-- The repulsive subspace of a proximal automorphism has codimension `1` in finite dimension. -/
theorem IsProximal.finrank_repulsiveSubspace_add_one [Nontrivial V] [FiniteDimensional ℝ V]
    {g : V ≃L[ℝ] V} (hg : IsProximal g) :
    Module.finrank ℝ (repulsiveSubspace g) + 1 = Module.finrank ℝ V := by
  obtain ⟨vp, hv1, -, -, -, -, -, hcompl, -, -⟩ := hg.exists_decomp
  have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [finrank_span_singleton (ne_zero_of_norm_eq_one hv1)] at h1; omega

/-- Every point outside `repulsiveHyperplane g` converges to `attractivePt g` under `g ^ n`. -/
theorem IsProximal.tendsto_projAction_pow [Nontrivial V] {g : V ≃L[ℝ] V} (hg : IsProximal g)
    {x : ℙ ℝ V} (hx : x ∉ repulsiveHyperplane g) :
    Filter.Tendsto (fun n : ℕ ↦ projAction (g ^ n) x) Filter.atTop (nhds (attractivePt g)) := by
  obtain ⟨vp, hv1, α, hα, heig, hmk, hmod, hcompl, -, htend⟩ := hg.exists_decomp
  rw [← hmk]; exact tendsto_projAction_pow_of_witness hv1 hα heig hcompl (hmod ▸ htend) hx

/-- Positive powers `g ^ m` (`1 ≤ m`) of a proximal automorphism are proximal. -/
theorem IsProximal.pow [Nontrivial V] {g : V ≃L[ℝ] V} (hg : IsProximal g) {m : ℕ} (hm : 1 ≤ m) :
    IsProximal (g ^ m) ∧ attractivePt (g ^ m) = attractivePt g ∧
    repulsiveSubspace (g ^ m) = repulsiveSubspace g ∧
    leadingEigenModulus (g ^ m) = leadingEigenModulus g ^ m := by
  obtain ⟨vp, hv1, α, hα, heig, hmk, hmod, hcompl, hinv, htend⟩ := hg.exists_decomp
  obtain ⟨hprox, hattr, hrep, hlead⟩ := IsProximal.invariants_eq hv1 (pow_ne_zero m hα)
    (pow_apply_eigen g heig m) hcompl (fun _ ⟨w, hw, hw'⟩ ↦ hw' ▸ pow_mem_invariant g hinv hw m)
    ((htend.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦
      le_trans hn (Nat.le_mul_of_pos_left n hm)⟩)).congr fun n ↦ by simp [pow_mul, abs_pow, hmod])
  exact ⟨hprox, hattr.trans hmk, hrep, by rw [hlead, abs_pow, hmod]⟩

/-- Conjugates `h * g * h.symm` of a proximal automorphism are proximal. -/
theorem IsProximal.conj [Nontrivial V] {g : V ≃L[ℝ] V} (hg : IsProximal g) (h : V ≃L[ℝ] V) :
    IsProximal (h * g * h.symm) ∧ attractivePt (h * g * h.symm) = projAction h (attractivePt g) ∧
    repulsiveSubspace (h * g * h.symm) = (repulsiveSubspace g).map h.toLinearMap ∧
    leadingEigenModulus (h * g * h.symm) = leadingEigenModulus g := by
  obtain ⟨vp, hv1, α, hα, heig, hmk, hmod, hcompl, hinv, htend⟩ := hg.exists_decomp
  have hhv0 : h vp ≠ 0 := map_zero h.toLinearMap ▸ h.injective.ne (ne_zero_of_norm_eq_one hv1)
  let W' := (repulsiveSubspace g).map h.toLinearMap
  have hspan' : ℝ ∙ (‖h vp‖⁻¹ • h vp) = (ℝ ∙ vp).map h.toLinearMap := by
    simpa [Submodule.map_span] using Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr hhv0))) (h vp)
  have hconj_pow : ∀ n : ℕ, (h * g * h.symm) ^ n = h * g ^ n * h.symm := fun n ↦ by
    induction n with
    | zero => ext v; exact (h.apply_symm_apply v).symm
    | succ n ih =>
      rw [pow_succ', ih, pow_succ']; ext v
      change h (g (h.symm (h ((g ^ n) (h.symm v))))) = h (g ((g ^ n) (h.symm v)))
      rw [ContinuousLinearEquiv.symm_apply_apply]
  have htend' : Filter.Tendsto (fun n : ℕ ↦
      ‖(((h * g * h.symm) ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W'.subtypeL‖ / |α| ^ n)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (g := fun n ↦ ‖(h : V →L[ℝ] V)‖ * ‖(h.symm : V →L[ℝ] V)‖ *
        (‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp (repulsiveSubspace g).subtypeL‖ /
          leadingEigenModulus g ^ n))
      (fun n ↦ by
        have hop : ‖(((h * g * h.symm) ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp W'.subtypeL‖ ≤
            ‖(h : V →L[ℝ] V)‖ * ‖(h.symm : V →L[ℝ] V)‖ *
              ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp (repulsiveSubspace g).subtypeL‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨_, w, hw, rfl⟩ ↦ by
            change ‖((h * g * h.symm) ^ n) (h w)‖ ≤ _ * ‖h w‖
            rw [hconj_pow n]; change ‖h ((g ^ n) (h.symm (h w)))‖ ≤ _
            rw [ContinuousLinearEquiv.symm_apply_apply]
            exact (((h : V →L[ℝ] V).le_opNorm ((g ^ n) w)).trans (mul_le_mul_of_nonneg_left
              ((norm_apply_le_opNorm_subtypeL ((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V) hw).trans
                (mul_le_mul_of_nonneg_left (by simpa using (h.symm : V →L[ℝ] V).le_opNorm (h w))
                  (norm_nonneg _))) (norm_nonneg _))).trans_eq (by ring)
        rw [hmod]
        exact (div_le_div_of_nonneg_right hop
          (pow_nonneg hg.leadingEigenModulus_pos.le n)).trans_eq (by ring))
      (by simpa using htend.const_mul (‖(h : V →L[ℝ] V)‖ * ‖(h.symm : V →L[ℝ] V)‖))
  have hW'_inv : W'.map (h * g * h.symm).toLinearMap ≤ W' := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨g w, hinv ⟨w, hw, rfl⟩, by change h (g w) = h (g (h.symm (h w))); simp⟩
  obtain ⟨hprox, hattr, hrep, hlead⟩ := IsProximal.invariants_eq (norm_inv_smul_self hhv0) hα
    (show h (g (h.symm (‖h vp‖⁻¹ • h vp))) = α • (‖h vp‖⁻¹ • h vp) by
      rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, map_smul, heig, map_smul, map_smul,
        smul_comm])
    (hspan' ▸ hcompl.map (Submodule.orderIsoMapComap h.toLinearEquiv)) hW'_inv htend'
  exact ⟨hprox, hattr.trans (by
      rw [← hmk, projAction_mk]; exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖h vp‖⁻¹, rfl⟩),
    hrep, hlead.trans hmod⟩

end Proximal

/-! ### `(r, ε)`-proximality -/

section REpsProximal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]

/-- A proximal automorphism `g : V ≃L[ℝ] V` is `(r, ε)`-proximal if `0 < ε ≤ r`,
`2 * r ≤ infDist (attractivePt g) (repulsiveHyperplane g)`, and `projAction g` maps
`biproximalDomainSubspace (repulsiveSubspace g) ε` into `Metric.ball (attractivePt g) ε` as an
`ε`-Lipschitz map. -/
def IsREpsProximal (r ε : ℝ) (g : V ≃L[ℝ] V) : Prop :=
  0 < ε ∧ ε ≤ r ∧ IsProximal g ∧
  2 * r ≤ Metric.infDist (attractivePt g) (repulsiveHyperplane g) ∧
  Set.MapsTo (projAction g) (biproximalDomainSubspace (repulsiveSubspace g) ε)
    (Metric.ball (attractivePt g) ε) ∧
  LipschitzOnWith (Real.toNNReal ε) (projAction g)
    (biproximalDomainSubspace (repulsiveSubspace g) ε)

/-- Unfolding equation for `Projectivization.IsREpsProximal`. -/
theorem isREpsProximal_def (r ε : ℝ) (g : V ≃L[ℝ] V) :
    IsREpsProximal r ε g ↔ 0 < ε ∧ ε ≤ r ∧ IsProximal g ∧
      2 * r ≤ Metric.infDist (attractivePt g) (repulsiveHyperplane g) ∧
      Set.MapsTo (projAction g) (biproximalDomainSubspace (repulsiveSubspace g) ε)
        (Metric.ball (attractivePt g) ε) ∧
      LipschitzOnWith (Real.toNNReal ε) (projAction g)
        (biproximalDomainSubspace (repulsiveSubspace g) ε) := by rfl

/-- Characterization of `Projectivization.IsREpsProximal`. -/
@[simp, grind =]
theorem isREpsProximal_iff (r ε : ℝ) (g : V ≃L[ℝ] V) :
    IsREpsProximal r ε g ↔ 0 < ε ∧ ε ≤ r ∧ IsProximal g ∧
      2 * r ≤ Metric.infDist (attractivePt g) (repulsiveHyperplane g) ∧
      Set.MapsTo (projAction g) (biproximalDomainSubspace (repulsiveSubspace g) ε)
        (Metric.ball (attractivePt g) ε) ∧
      LipschitzOnWith (Real.toNNReal ε) (projAction g)
        (biproximalDomainSubspace (repulsiveSubspace g) ε) := by rfl

/-- Any `(r, ε)`-proximal automorphism has nontrivial repulsive subspace and `r ≤ √2 / 2`. -/
theorem IsREpsProximal.r_le_sqrt_two_div_two {r ε : ℝ} {g : V ≃L[ℝ] V}
    (hg : IsREpsProximal r ε g) : repulsiveSubspace g ≠ ⊥ ∧ r ≤ Real.sqrt 2 / 2 := by
  obtain ⟨y, hy⟩ : (repulsiveHyperplane g).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 := hg.2.2.2.1; rw [hempty, Metric.infDist_empty] at h0; linarith [hg.1, hg.2.1]
  exact ⟨(Submodule.projectivization_nonempty_iff _).mp ⟨y, hy⟩, by
    linarith [(hg.2.2.2.1.trans (Metric.infDist_le_dist_of_mem hy)).trans
      (chordalDist_le_sqrt_two _ _)]⟩

/-- Any `(r, ε)`-proximal automorphism automatically satisfies `ε < 1`. -/
theorem IsREpsProximal.eps_lt_one {r ε : ℝ} {g : V ≃L[ℝ] V} (hg : IsREpsProximal r ε g) :
    ε < 1 := by linarith [hg.r_le_sqrt_two_div_two.2, hg.2.1, sqrt_two_lt_two]

/-- Monotonicity of `IsREpsProximal` in the separation parameter `r`. -/
theorem IsREpsProximal.mono_r {r r' ε : ℝ} {g : V ≃L[ℝ] V} (hg : IsREpsProximal r ε g)
    (h1 : ε ≤ r') (h2 : r' ≤ r) : IsREpsProximal r' ε g :=
  ⟨hg.1, h1, hg.2.2.1, by linarith [hg.2.2.2.1], hg.2.2.2.2.1, hg.2.2.2.2.2⟩

/-- Monotonicity of `IsREpsProximal` in the contraction parameter `ε`. -/
theorem IsREpsProximal.mono_eps {r ε ε' : ℝ} {g : V ≃L[ℝ] V} (hg : IsREpsProximal r ε g)
    (h1 : ε ≤ ε') (h2 : ε' ≤ r) : IsREpsProximal r ε' g :=
  have hsub := biproximalDomainSubspace_antitone (repulsiveSubspace g) h1
  ⟨lt_of_lt_of_le hg.1 h1, h2, hg.2.2.1, hg.2.2.2.1,
    (hg.2.2.2.2.1.mono_left hsub).mono_right (Metric.ball_subset_ball h1),
    (hg.2.2.2.2.2.mono hsub).weaken (Real.toNNReal_le_toNNReal h1)⟩

/-- Positive powers `g ^ n` (`1 ≤ n`) of an `(r, ε)`-proximal automorphism are `(r, ε)`-proximal. -/
theorem IsREpsProximal.pow {r ε : ℝ} {g : V ≃L[ℝ] V} (hg : IsREpsProximal r ε g) {n : ℕ}
    (hn : 1 ≤ n) : IsREpsProximal r ε (g ^ n) := by
  obtain ⟨hprox, hattr, hrep, -⟩ := hg.2.2.1.pow hn
  have hball_sub : Metric.ball (attractivePt g) ε ⊆
      biproximalDomainSubspace (repulsiveSubspace g) ε := fun y hy ↦
    mem_biproximal_of_dist_le
      ((Submodule.projectivization_nonempty_iff _).mpr hg.r_le_sqrt_two_div_two.1)
      hg.2.2.2.1 (Metric.mem_ball.mp hy).le (by linarith [hg.2.1])
  have hstep : ∀ k : ℕ, 1 ≤ k → Set.MapsTo (projAction (g ^ k))
      (biproximalDomainSubspace (repulsiveSubspace g) ε) (Metric.ball (attractivePt g) ε) ∧
      LipschitzOnWith (Real.toNNReal ε) (projAction (g ^ k))
        (biproximalDomainSubspace (repulsiveSubspace g) ε) := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simpa using And.intro hg.2.2.2.2.1 hg.2.2.2.2.2
      · obtain ⟨hm, hl⟩ := ih (Nat.succ_le_succ (Nat.zero_le k))
        rw [show projAction (g ^ (k + 2)) = projAction g ∘ projAction (g ^ (k + 1)) from
          funext fun x ↦ by rw [pow_succ', projAction_mul]; rfl]
        refine ⟨hg.2.2.2.2.1.comp (hm.mono_right hball_sub),
          (hg.2.2.2.2.2.comp hl (hm.mono_right hball_sub)).weaken ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hg.1.le]
        nlinarith [hg.eps_lt_one, hg.1]
  obtain ⟨hm, hl⟩ := hstep n hn
  exact ⟨hg.1, hg.2.1, hprox, by simpa [hattr, repulsiveHyperplane, hrep] using hg.2.2.2.1,
    by simpa [hattr, hrep] using hm, by simpa [hrep] using hl⟩

end REpsProximal

/-! ### Breuillard–Gelander singular-value bound and eventual `(r, ε)`-proximality -/

section BreuillardGelander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Corrected Breuillard–Gelander singular-value Lipschitz bound: `projAction g` is
`(4 * δ / r^2)`-Lipschitz on `biproximalDomainSubspace (ℝ ∙ e₁)ᗮ r`. -/
theorem lipschitzOnWith_projAction_of_singularValue_ratio {e₁ : V} (he₁ : ‖e₁‖ = 1)
    (g : V ≃L[ℝ] V) {a₁ δ r : ℝ} (ha₁ : 0 < a₁) (hδ : 0 < δ) (hr : 0 < r)
    (horth_img : ∀ w ∈ (ℝ ∙ e₁)ᗮ, ⟪g e₁, g w⟫_ℝ = 0)
    (hnorm₁ : ‖g e₁‖ = a₁) (hnormH : ∀ w ∈ (ℝ ∙ e₁)ᗮ, ‖g w‖ ≤ δ * a₁ * ‖w‖) :
    LipschitzOnWith (Real.toNNReal (4 * δ / r ^ 2)) (projAction g)
      (biproximalDomainSubspace (ℝ ∙ e₁)ᗮ r) := by
  set H : Submodule ℝ V := (ℝ ∙ e₁)ᗮ
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy; rw [Real.coe_toNNReal _ (by positivity)]
  have hHne : H ≠ ⊥ := fun hbot ↦ by
    have h0 := (mem_biproximalDomainSubspace_iff H r x).mp hx
    rw [Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      (Submodule.projectivization_nonempty_iff _).mp hne hbot, Metric.infDist_empty] at h0; linarith
  obtain ⟨ζ, hζ1, hdist⟩ := exists_unit_scalar_chordalDist_eq x y
  set u := ζ • x.unitRep; set v := y.unitRep; have hζ0 := ne_zero_of_norm_eq_one hζ1
  have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, hζ1]
  have hu0 : u ≠ 0 := smul_ne_zero hζ0 x.unitRep_ne_zero
  set s := ⟪u, e₁⟫_ℝ; set t := ⟪v, e₁⟫_ℝ; set u' := u - s • e₁; set v' := v - t • e₁
  have hu'H : u' ∈ H := sub_inner_smul_mem_orth he₁
  have hv'H : v' ∈ H := sub_inner_smul_mem_orth he₁
  have hs_lb : r ≤ Real.sqrt 2 * |s| := le_trans ((mem_biproximalDomainSubspace_iff H r x).mp hx)
    ((by rw [← x.mk_unitRep]; exact mk_smul_eq hζ0 _ : mk ℝ u hu0 = x) ▸
      infDist_orthogonal_projectivization_le_sqrt_two_mul_abs_inner he₁ hu1 hu0 hHne)
  have ht_lb : r ≤ Real.sqrt 2 * |t| := le_trans ((mem_biproximalDomainSubspace_iff H r y).mp hy)
    (y.mk_unitRep ▸ infDist_orthogonal_projectivization_le_sqrt_two_mul_abs_inner he₁
      y.norm_unitRep y.unitRep_ne_zero hHne)
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_lb; linarith
  have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at ht_lb; linarith
  have hdec : ∀ {w : V} {c : ℝ}, c ≠ 0 →
      (c * a₁)⁻¹ • g w = a₁⁻¹ • g e₁ + (c * a₁)⁻¹ • g (w - c • e₁) := fun {w c} hc ↦ by
    have hgw := congrArg g (show w = c • e₁ + (w - c • e₁) by abel)
    simp only [hgw, map_add, map_smul, smul_add, smul_smul]; congr 2; field_simp [hc, ha₁.ne']
  have hnorm_pq : ∀ {c : ℝ} {w : V}, w ∈ H → 1 ≤ ‖a₁⁻¹ • g e₁ + c • g w‖ := fun {c w} hw ↦ by
    have he1 : ‖a₁⁻¹ • g e₁‖ = 1 := by
      rw [norm_smul, hnorm₁, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha₁),
        inv_mul_cancel₀ ha₁.ne']
    simpa using abs_le_norm_add_of_orth (a := 1) he1 (w := c • g w) (by
      rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm, horth_img w hw]; simp)
  have hcomb_norm : ‖t • u' - s • v'‖ ≤ ‖u - v‖ := by
    have h2 : ‖t • u' - s • v'‖ ≤ |t| * ‖u' - v'‖ + |t - s| * ‖v'‖ := by
      rw [show t • u' - s • v' = t • (u' - v') + (t - s) • v' by module]
      simpa [norm_smul] using norm_add_le (t • (u' - v')) ((t - s) • v')
    have hv_sq : t ^ 2 + ‖v'‖ ^ 2 = 1 := by
      have h := norm_add_sq_of_orth (a := t) he₁
        ((Submodule.mem_orthogonal_singleton_iff_inner_left).mp hv'H)
      rw [show t • e₁ + v' = v by simp [v'], y.norm_unitRep] at h; linarith
    have huv_sq : (t - s) ^ 2 + ‖u' - v'‖ ^ 2 = ‖u - v‖ ^ 2 := by
      have h := norm_add_sq_of_orth (a := s - t) he₁
        ((Submodule.mem_orthogonal_singleton_iff_inner_left).mp (H.sub_mem hu'H hv'H))
      rw [show (s - t) • e₁ + (u' - v') = u - v by simp only [u', v']; module] at h
      linarith [show (s - t) ^ 2 = (t - s) ^ 2 by ring]
    nlinarith [sq_nonneg (|t| * |t - s| - ‖v'‖ * ‖u' - v'‖), sq_abs t, sq_abs (t - s),
      norm_nonneg (t • u' - s • v'), norm_nonneg (u - v),
      mul_nonneg (abs_nonneg t) (norm_nonneg (u' - v')),
      mul_nonneg (abs_nonneg (t - s)) (norm_nonneg v')]
  have hinv_st : (|s| * |t|)⁻¹ ≤ 2 / r ^ 2 := by
    rw [inv_eq_one_div,
      div_le_div_iff₀ (mul_pos (abs_pos.mpr hs0) (abs_pos.mpr ht0)) (sq_pos_of_pos hr)]
    nlinarith [mul_le_mul hs_lb ht_lb hr.le (by positivity),
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc dist (projAction g x) (projAction g y)
      ≤ ‖(s * a₁)⁻¹ • g u - (t * a₁)⁻¹ • g v‖ := dist_projAction_le_of_one_le hu0 y.unitRep_ne_zero
          (by rw [mk_smul_eq hζ0 x.unitRep_ne_zero, x.mk_unitRep]) y.mk_unitRep
          (hdec hs0 ▸ hnorm_pq hu'H) (hdec ht0 ▸ hnorm_pq hv'H)
    _ = (|s| * |t| * a₁)⁻¹ * ‖g (t • u' - s • v')‖ := by
        rw [show (s * a₁)⁻¹ • g u - (t * a₁)⁻¹ • g v = (s * t * a₁)⁻¹ • g (t • u' - s • v') by
          rw [hdec hs0, hdec ht0, add_sub_add_left_eq_sub]
          conv_rhs => rw [map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul,
            show (s * t * a₁)⁻¹ * t = (s * a₁)⁻¹ by field_simp [hs0, ht0, ha₁.ne'],
            show (s * t * a₁)⁻¹ * s = (t * a₁)⁻¹ by field_simp [hs0, ht0, ha₁.ne']],
          norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_mul, abs_of_pos ha₁]
    _ ≤ (|s| * |t| * a₁)⁻¹ * (δ * a₁ * ‖u - v‖) := by
        gcongr; exact (hnormH _ (H.sub_mem (H.smul_mem t hu'H) (H.smul_mem s hv'H))).trans
          (mul_le_mul_of_nonneg_left hcomb_norm (by positivity))
    _ = δ * (|s| * |t|)⁻¹ * dist x y := by
        rw [Chordal.dist_eq_chordalDist, hdist]
        field_simp [ha₁.ne', (abs_pos.mpr hs0).ne', (abs_pos.mpr ht0).ne']
    _ ≤ δ * (2 / r ^ 2) * dist x y := by gcongr
    _ ≤ (4 * δ / r ^ 2) * dist x y := by
        have h2 : 0 ≤ 2 * δ / r ^ 2 := by positivity
        have heq : 4 * δ / r ^ 2 = δ * (2 / r ^ 2) + 2 * δ / r ^ 2 := by ring
        exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

/-- Counterexample showing the literal Breuillard–Gelander constant `δ / r^2` fails for the
chordal metric: `g = diag(1, 1/10)` on `EuclideanSpace ℝ (Fin 2)` with `r = 1`, `δ = 1/10`. -/
theorem not_lipschitzOnWith_div_sq_diag_finTwo :
    let g : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ({ toFun := fun v ↦ WithLp.toLp 2 ![v 0, (1 / 10 : ℝ) * v 1]
         invFun := fun v ↦ WithLp.toLp 2 ![v 0, 10 * v 1]
         map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
         map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
         left_inv := fun v ↦ by ext i; fin_cases i <;> simp
         right_inv := fun v ↦ by ext i; fin_cases i <;> simp } :
        EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv
    ¬ LipschitzOnWith (Real.toNNReal (1 / 10 : ℝ)) (projAction g)
        (biproximalDomainSubspace (ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) := by
  intro g hlip; rw [lipschitzOnWith_iff_dist_le_mul] at hlip
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2]
  have he₀1 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁1 : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hu₁1 : ‖u₁‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [u₁, Fin.sum_univ_two, div_pow]; norm_num
  have he₀0 := ne_zero_of_norm_eq_one he₀1; have hu₁0 := ne_zero_of_norm_eq_one hu₁1
  have hH_eq : (ℝ ∙ e₁) = (ℝ ∙ e₀)ᗮ := by
    ext v; rw [Submodule.mem_orthogonal_singleton_iff_inner_left, Submodule.mem_span_singleton,
      show ⟪v, e₀⟫_ℝ = v 0 by rw [PiLp.inner_apply]; simp [e₀]]
    refine ⟨fun ⟨c, hc⟩ ↦ by rw [← hc]; simp [e₁], fun h0 ↦ ⟨v 1, ?_⟩⟩
    ext i; fin_cases i <;> simp [e₁, h0]
  have hHne : (ℝ ∙ e₀)ᗮ ≠ ⊥ := fun hbot ↦ ne_zero_of_norm_eq_one he₁1
    ((Submodule.mem_bot ℝ).mp (hbot ▸ hH_eq ▸ Submodule.mem_span_singleton_self e₁))
  have hx₁ : mk ℝ u₁ hu₁0 ∈ biproximalDomainSubspace (ℝ ∙ e₁) 1 := by
    rw [mem_biproximalDomainSubspace_iff, hH_eq,
      infDist_orthogonal_projectivization_eq_sqrt he₀1 hu₁1 hu₁0 hHne,
      show ⟪u₁, e₀⟫_ℝ = Real.sqrt 3 / 2 by rw [PiLp.inner_apply]; simp [u₁, e₀], div_pow,
      Real.sq_sqrt (by norm_num), show Real.sqrt (1 - 3 / 2 ^ 2) = 1 / 2 by
        rw [show (1 - 3 / 2 ^ 2 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hx₂ : mk ℝ e₀ he₀0 ∈ biproximalDomainSubspace (ℝ ∙ e₁) 1 := by
    rw [mem_biproximalDomainSubspace_iff, hH_eq,
      infDist_orthogonal_projectivization_eq_sqrt he₀1 he₀1 he₀0 hHne, real_inner_self_eq_norm_sq,
      he₀1]; simp
  have hineq := hlip (mk ℝ u₁ hu₁0) hx₁ (mk ℝ e₀ he₀0) hx₂
  rw [Real.coe_toNNReal _ (by norm_num)] at hineq
  have hd_in : dist (mk ℝ u₁ hu₁0) (mk ℝ e₀ he₀0) ≤ 13 / 25 := by
    have hsq : ‖u₁ - e₀‖ ^ 2 ≤ (13 / 25 : ℝ) ^ 2 := by
      have h3 : (173 / 100 : ℝ) < Real.sqrt 3 :=
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100) ▸
          Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      rw [PiLp.norm_sq_eq_of_L2]; simp [u₁, e₀, Fin.sum_univ_two]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact (chordalDist_mk_le_of_norm_eq_one (K := ℝ) hu₁0 he₀0 hu₁1 he₀1).trans
      (by nlinarith [norm_nonneg (u₁ - e₀)])
  set m := ‖g u₁‖
  have hm_sq : m ^ 2 = 301 / 400 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [g, u₁, Fin.sum_univ_two, div_pow]; norm_num
  have hm_pos : 0 < m := norm_pos_iff.mpr fun h0 ↦ by
    have : m = 0 := norm_eq_zero.mpr h0; rw [this] at hm_sq; norm_num at hm_sq
  have hm_lt : m < 9 / 10 := by nlinarith
  have hgu₁0 : g u₁ ≠ 0 := norm_pos_iff.mp hm_pos
  let w₁ := m⁻¹ • g u₁
  have hw₁1 := norm_inv_smul_self hgu₁0; have hw₁0 := ne_zero_of_norm_eq_one hw₁1
  have he₀_orth : e₀ ∈ (ℝ ∙ e₁)ᗮ := (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr
    (by rw [PiLp.inner_apply]; simp [e₀, e₁])
  have h1ne : (ℝ ∙ e₁)ᗮ ≠ ⊥ := fun hb ↦ he₀0 ((Submodule.mem_bot ℝ).mp (hb ▸ he₀_orth))
  have hd_out : 1 / (20 * m) ≤
      dist (projAction g (mk ℝ u₁ hu₁0)) (projAction g (mk ℝ e₀ he₀0)) := by
    have hlb := (abs_inner_le_infDist_orthogonal_projectivization he₁1 hw₁1 hw₁0 h1ne).trans
      (Metric.infDist_le_dist_of_mem
        ((Submodule.mk_mem_projectivization_iff (ℝ ∙ e₁)ᗮ he₀0).mpr he₀_orth))
    have hge₀ : projAction g (mk ℝ e₀ he₀0) = mk ℝ e₀ he₀0 := by
      rw [projAction_mk]
      exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by ext i; fin_cases i <;> simp [g, e₀]⟩
    rw [show mk ℝ w₁ hw₁0 = projAction g (mk ℝ u₁ hu₁0) by
        rw [projAction_mk]; exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨m⁻¹, rfl⟩, ← hge₀,
      show ⟪w₁, e₁⟫_ℝ = 1 / (20 * m) by
        rw [show w₁ = m⁻¹ • g u₁ from rfl, inner_smul_left, conj_trivial,
          show ⟪g u₁, e₁⟫_ℝ = 1 / 20 by rw [PiLp.inner_apply]; simp [g, u₁, e₁]; norm_num]; ring,
      abs_of_pos (by positivity)] at hlb; exact hlb
  have hgt : (1 / 18 : ℝ) < 1 / (20 * m) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  linarith

/-- Eventual `(r, ε)`-proximality of powers of a proximal automorphism. -/
theorem IsProximal.eventually_isREpsProximal [Nontrivial V] [FiniteDimensional ℝ V]
    {g : V ≃L[ℝ] V} (hg : IsProximal g) (hdim : 2 ≤ Module.finrank ℝ V) :
    let r : ℝ := Metric.infDist (attractivePt g) (repulsiveHyperplane g) / 2
    0 < r ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r → ∀ᶠ n in Filter.atTop, IsREpsProximal r ε (g ^ n) := by
  intro r
  obtain ⟨vp, hv1, α, hα, heig, hmk, hmod, hcompl, -, htend⟩ := hg.exists_decomp
  have hv0 := ne_zero_of_norm_eq_one hv1; have hWdim := hg.finrank_repulsiveSubspace_add_one
  have hlead_pos := hg.leadingEigenModulus_pos
  obtain ⟨nW, hnW1, -, hWeq⟩ := exists_unit_normal_of_codim_one hWdim
  have hWne : (ℝ ∙ nW)ᗮ ≠ ⊥ := hWeq ▸ ne_bot_of_finrank_add_one hWdim hdim
  have hv_ne : ⟪vp, nW⟫_ℝ ≠ 0 := inner_ne_zero_of_isCompl hv0 hcompl hWeq
  set γ := |⟪vp, nW⟫_ℝ|; have hγ_pos : 0 < γ := abs_pos.mpr hv_ne
  have hγ_le1 : γ ≤ 1 := by simpa [hv1, hnW1] using abs_real_inner_le_norm vp nW
  have hr_pos : 0 < r := by
    have hlb := abs_inner_le_infDist_orthogonal_projectivization hnW1 hv1 hv0 hWne
    rw [hmk, ← hWeq] at hlb; simp only [r, repulsiveHyperplane]; linarith
  refine ⟨hr_pos, fun ε hε hεr ↦ ?_⟩
  set M : ℕ → ℝ := fun n ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp (repulsiveSubspace g).subtypeL‖ /
    leadingEigenModulus g ^ n
  set K := max (2 * Real.sqrt 2 * (1 + γ⁻¹) / ε) (8 * (1 + γ⁻¹) / (γ * ε ^ 2))
  have hev := (by simpa using htend.const_mul K :
    Filter.Tendsto (fun n ↦ K * M n) Filter.atTop (nhds 0)).eventually
    (gt_mem_nhds (lt_min hε one_pos))
  filter_upwards [Filter.eventually_ge_atTop 1, hev] with n hn hKM
  obtain ⟨hprox, hattr, hrep, -⟩ := hg.pow hn
  have hKM_lt_ε : K * M n < ε := lt_of_lt_of_le hKM (min_le_left _ _)
  have hKM_lt_1 : K * M n < 1 := lt_of_lt_of_le hKM (min_le_right _ _)
  have hMn_nn : 0 ≤ M n := div_nonneg (norm_nonneg _) (pow_nonneg hlead_pos.le n)
  let c : V → ℝ := fun u ↦ ⟪u, nW⟫_ℝ / ⟪vp, nW⟫_ℝ; let w : V → V := fun u ↦ u - c u • vp
  have hw_mem : ∀ u, w u ∈ repulsiveSubspace g := fun u ↦ by
    rw [hWeq, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [w, c, inner_sub_left, inner_smul_left, div_mul_cancel₀ _ hv_ne]
  have hc_bounds : ∀ {x : ℙ ℝ V} {u : V}, ‖u‖ = 1 → (hu0 : u ≠ 0) → mk ℝ u hu0 = x →
      x ∈ biproximalDomainSubspace (repulsiveSubspace g) ε →
      ε / Real.sqrt 2 ≤ |c u| ∧ |c u| ≤ γ⁻¹ ∧ ‖w u‖ ≤ 1 + γ⁻¹ := fun {x u} hu1 hu0 hux hx ↦ by
    have h1 := ((mem_biproximalDomainSubspace_iff _ _ _).mp hx).trans
      (hux ▸ hWeq ▸ infDist_orthogonal_projectivization_le_sqrt_two_mul_abs_inner hnW1 hu1 hu0 hWne)
    have h2 : |⟪u, nW⟫_ℝ| ≤ 1 := by simpa [hu1, hnW1] using abs_real_inner_le_norm u nW
    have hcu : |c u| = |⟪u, nW⟫_ℝ| / γ := abs_div _ _
    have hlb : ε / Real.sqrt 2 ≤ |c u| := by
      rw [hcu, div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) hγ_pos]
      nlinarith [mul_le_mul_of_nonneg_left h1 hγ_pos.le,
        mul_le_mul_of_nonneg_right hγ_le1 (abs_nonneg ⟪u, nW⟫_ℝ)]
    have hub : |c u| ≤ γ⁻¹ := by
      rw [hcu, div_eq_mul_inv]; simpa using mul_le_mul_of_nonneg_right h2 (by positivity)
    refine ⟨hlb, hub, (norm_sub_le u (c u • vp)).trans ?_⟩
    rw [hu1, norm_smul, Real.norm_eq_abs, hv1, mul_one]; linarith
  have hgn_dec : ∀ {u : V}, c u ≠ 0 →
      (c u * α ^ n)⁻¹ • (g ^ n) u = vp + (c u * α ^ n)⁻¹ • (g ^ n) (w u) := fun {u} hcu ↦ by
    have h1 := congrArg (g ^ n) (show u = c u • vp + w u by simp [w])
    rw [map_add, map_smul, pow_apply_eigen g heig n, ← mul_smul] at h1
    rw [h1, smul_add, smul_smul, inv_mul_cancel₀ (mul_ne_zero hcu (pow_ne_zero n hα)), one_smul]
  have herr_le : ∀ {u : V}, ε / Real.sqrt 2 ≤ |c u| → ‖w u‖ ≤ 1 + γ⁻¹ →
      2 * ‖(c u * α ^ n)⁻¹ • (g ^ n) (w u)‖ ≤ K * M n := fun {u} hclb hwu ↦ by
    have hcu_pos : 0 < |c u| := lt_of_lt_of_le (by positivity) hclb
    have hgn_w := norm_apply_le_opNorm_subtypeL ((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V) (hw_mem u)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_pow, hmod, ← mul_assoc]
    have h1 := (mul_le_mul_of_nonneg_left
        (hgn_w.trans (mul_le_mul_of_nonneg_left hwu (norm_nonneg _)))
        (show (0 : ℝ) ≤ 2 * (|c u| * leadingEigenModulus g ^ n)⁻¹ by positivity)).trans_eq
      (show _ = 2 * |c u|⁻¹ * (1 + γ⁻¹) * M n by
        simp only [M]; field_simp [hcu_pos.ne', (pow_pos hlead_pos n).ne'])
    have hinv : |c u|⁻¹ ≤ Real.sqrt 2 / ε := by
      rw [inv_le_comm₀ hcu_pos (by positivity), inv_div]; exact hclb
    have h2 : 2 * |c u|⁻¹ * (1 + γ⁻¹) ≤ K := le_trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (by norm_num)) (by positivity)).trans_eq (by ring))
      (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hMn_nn)
  refine ⟨hε, hεr, hprox, by
      rw [hattr, repulsiveHyperplane, hrep]; dsimp only [r, repulsiveHyperplane]; linarith, ?_, ?_⟩
  · intro x hx; rw [hattr, Metric.mem_ball]; rw [hrep] at hx
    obtain ⟨hclb, -, hwu⟩ := hc_bounds x.norm_unitRep x.unitRep_ne_zero x.mk_unitRep hx
    have hcu0 : c x.unitRep ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hclb)
    let p := (c x.unitRep * α ^ n)⁻¹ • (g ^ n) x.unitRep
    have hp0 : p ≠ 0 := smul_ne_zero (inv_ne_zero (mul_ne_zero hcu0 (pow_ne_zero n hα)))
      (map_zero (g ^ n).toLinearMap ▸ (g ^ n).injective.ne x.unitRep_ne_zero)
    have hmkp : mk ℝ p hp0 = projAction (g ^ n) x := by
      rw [← x.mk_unitRep, projAction_mk]; exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨_, rfl⟩
    have hdist_le : dist (projAction (g ^ n) x) (attractivePt g) ≤
        2 * ‖(c x.unitRep * α ^ n)⁻¹ • (g ^ n) (w x.unitRep)‖ := by
      rw [← hmkp, ← hmk, Chordal.dist_eq_chordalDist]
      simpa [p, hgn_dec hcu0] using chordalDist_mk_le_norm_sub_of_norm_eq_one hp0 hv0 hv1
    exact (hdist_le.trans (herr_le hclb hwu)).trans_lt hKM_lt_ε
  · rw [hrep, lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy; rw [Real.coe_toNNReal _ hε.le]
    obtain ⟨ζ, hζ1, hdist⟩ := exists_unit_scalar_chordalDist_eq x y
    set u := ζ • x.unitRep; set v := y.unitRep; have hζ0 := ne_zero_of_norm_eq_one hζ1
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, hζ1]
    have hu0 : u ≠ 0 := smul_ne_zero hζ0 x.unitRep_ne_zero
    have hux : mk ℝ u hu0 = x := by rw [mk_smul_eq hζ0 x.unitRep_ne_zero, x.mk_unitRep]
    obtain ⟨hcu_lb, hcu_ub, hwu⟩ := hc_bounds hu1 hu0 hux hx
    obtain ⟨hcv_lb, hcv_ub, hwv⟩ := hc_bounds y.norm_unitRep y.unitRep_ne_zero y.mk_unitRep hy
    have hcu0 : c u ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hcu_lb)
    have hcv0 : c v ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hcv_lb)
    have h2ge : ∀ {z : V}, ε / Real.sqrt 2 ≤ |c z| → ‖w z‖ ≤ 1 + γ⁻¹ →
        1 ≤ ‖(2 * (c z * α ^ n)⁻¹) • (g ^ n) z‖ := fun {z} hclb hwz ↦ by
      have hcz0 : c z ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hclb)
      rw [mul_smul, hgn_dec hcz0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have htri := norm_sub_norm_le vp (-((c z * α ^ n)⁻¹ • (g ^ n) (w z)))
      rw [sub_neg_eq_add, norm_neg, hv1] at htri; linarith [herr_le hclb hwz]
    have hdiff_c : |c v - c u| ≤ γ⁻¹ * ‖u - v‖ := by
      rw [show c v - c u = ⟪v - u, nW⟫_ℝ / ⟪vp, nW⟫_ℝ by simp [c, inner_sub_left, sub_div],
        abs_div, div_eq_mul_inv, mul_comm, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left
        (by simpa [hnW1] using abs_real_inner_le_norm (v - u) nW) (by positivity)
    have hdiff_w : ‖w u - w v‖ ≤ (1 + γ⁻¹) * ‖u - v‖ := by
      rw [show w u - w v = (u - v) + (c v - c u) • vp by simp only [w]; module]
      exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, hv1, mul_one]; nlinarith)
    have hcomb : ‖c v • w u - c u • w v‖ ≤ 2 * γ⁻¹ * (1 + γ⁻¹) * ‖u - v‖ := by
      rw [show c v • w u - c u • w v = c v • (w u - w v) + (c v - c u) • w v by module]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        nlinarith [mul_le_mul hcv_ub hdiff_w (norm_nonneg _) (by positivity),
          mul_le_mul hdiff_c hwv (norm_nonneg _) (by positivity)])
    have hle := dist_projAction_le_of_one_le hu0 y.unitRep_ne_zero hux y.mk_unitRep
      (h2ge hcu_lb hwu) (h2ge hcv_lb hwv)
    have heq_diff : (2 * (c u * α ^ n)⁻¹) • (g ^ n) u - (2 * (c v * α ^ n)⁻¹) • (g ^ n) v =
        (2 * (c u * c v * α ^ n)⁻¹) • (g ^ n) (c v • w u - c u • w v) := by
      rw [mul_smul, mul_smul, hgn_dec hcu0, hgn_dec hcv0, ← smul_sub, add_sub_add_left_eq_sub,
        smul_sub, smul_smul, smul_smul]
      conv_rhs => rw [map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul]
      congr 1 <;> (congr 1; field_simp [hcu0, hcv0, pow_ne_zero n hα])
    rw [heq_diff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num), abs_inv, abs_mul,
      abs_mul, abs_pow, hmod] at hle
    have hgn_c := norm_apply_le_opNorm_subtypeL ((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V)
      ((repulsiveSubspace g).sub_mem ((repulsiveSubspace g).smul_mem (c v) (hw_mem u))
        ((repulsiveSubspace g).smul_mem (c u) (hw_mem v)))
    have hinv_cv : (|c u| * |c v|)⁻¹ ≤ 2 / ε ^ 2 := by
      rw [inv_eq_one_div,
        div_le_div_iff₀ (mul_pos (abs_pos.mpr hcu0) (abs_pos.mpr hcv0)) (sq_pos_of_pos hε)]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have := mul_le_mul hcu_lb hcv_lb (by positivity) (abs_nonneg _)
      rw [show ε / Real.sqrt 2 * (ε / Real.sqrt 2) = ε ^ 2 / 2 by
        rw [div_mul_div_comm, ← sq, ← sq, hsq2]] at this
      linarith
    have hstep1 : 2 * (|c u| * |c v| * leadingEigenModulus g ^ n)⁻¹ *
        ‖(g ^ n) (c v • w u - c u • w v)‖ ≤ (8 * (1 + γ⁻¹) / (γ * ε ^ 2)) * M n * dist x y := by
      have h1 := (mul_le_mul_of_nonneg_left
          (hgn_c.trans (mul_le_mul_of_nonneg_left hcomb (norm_nonneg _)))
          (show (0 : ℝ) ≤ 2 * (|c u| * |c v| * leadingEigenModulus g ^ n)⁻¹ by
            positivity)).trans_eq
        (show _ = 4 * γ⁻¹ * (1 + γ⁻¹) * (|c u| * |c v|)⁻¹ * M n * dist x y by
          rw [Chordal.dist_eq_chordalDist, hdist]; simp only [M]
          field_simp [(abs_pos.mpr hcu0).ne', (abs_pos.mpr hcv0).ne', (pow_pos hlead_pos n).ne']
          ring)
      have h3 := (mul_le_mul_of_nonneg_left hinv_cv
          (show (0 : ℝ) ≤ 4 * γ⁻¹ * (1 + γ⁻¹) by positivity)).trans_eq
        (show _ = 8 * (1 + γ⁻¹) / (γ * ε ^ 2) by field_simp [hγ_pos.ne', hε.ne']; ring)
      exact h1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hMn_nn) dist_nonneg)
    exact hle.trans (hstep1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hMn_nn).trans hKM_lt_ε.le) dist_nonneg))

/-- Sequential form of eventual `(r, ε)`-proximality of powers of a proximal automorphism. -/
theorem IsProximal.exists_tendsto_zero_isREpsProximal_pow [Nontrivial V] [FiniteDimensional ℝ V]
    {g : V ≃L[ℝ] V} (hg : IsProximal g) (hdim : 2 ≤ Module.finrank ℝ V) :
    let r : ℝ := Metric.infDist (attractivePt g) (repulsiveHyperplane g) / 2
    0 < r ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, IsREpsProximal r (ε n) (g ^ n) := by
  classical
  intro r; obtain ⟨hr_pos, hev⟩ := hg.eventually_isREpsProximal hdim
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, IsREpsProximal r (r / (k + 1 : ℝ)) (g ^ n) := fun k ↦
    Filter.eventually_atTop.mp (hev _ (div_pos hr_pos (by positivity))
      (div_le_self hr_pos.le (by linarith)))
  let N : ℕ → ℕ := Nat.rec (hex 0).choose fun k prev ↦ max (prev + 1) (hex (k + 1)).choose
  have hN_mono : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ k, (hex k).choose ≤ N k := fun k ↦ by
    cases k with | zero => exact le_refl _ | succ k => exact le_max_right _ _
  have hfind_ex : ∀ n : ℕ, ∃ k, n < N (k + 1) := fun n ↦ by
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hN_mono.tendsto_atTop (n + 1))
    exact ⟨k, lt_trans (lt_of_lt_of_le (Nat.lt_succ_self n) (hk k (le_refl k)))
      (hN_mono (Nat.lt_succ_self k))⟩
  let idx : ℕ → ℕ := fun n ↦ Nat.find (hfind_ex n)
  refine ⟨hr_pos, fun n ↦ r / (idx n + 1 : ℝ), ?_, Filter.eventually_atTop.mpr ⟨N 0, fun n hn ↦ ?_⟩⟩
  · rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨K, hK⟩ := exists_nat_gt (r / η)
    refine ⟨N K, fun n hn ↦ ?_⟩
    have hK_le : K ≤ idx n := by
      by_contra hlt; push Not at hlt
      have hspec : n < N (idx n + 1) := Nat.find_spec (hfind_ex n)
      have hle : N (idx n + 1) ≤ N K := hN_mono.monotone (Nat.succ_le_of_lt hlt); omega
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr_pos (by positivity))]
    exact ((div_le_div_of_nonneg_left hr_pos.le (lt_trans (div_pos hr_pos hη) hK)
      (by exact_mod_cast (by omega : K ≤ idx n + 1))).trans_lt
      (div_lt_div_of_pos_left hr_pos (div_pos hr_pos hη) hK)).trans_eq (div_div_cancel₀ hr_pos.ne')
  · refine (hex (idx n)).choose_spec n (le_trans (hN_ge (idx n)) ?_)
    cases hk : idx n with
    | zero => exact hn
    | succ m =>
      have hmin := Nat.find_min (hfind_ex n) (show m < idx n by omega); push Not at hmin; exact hmin

end BreuillardGelander

end Projectivization
