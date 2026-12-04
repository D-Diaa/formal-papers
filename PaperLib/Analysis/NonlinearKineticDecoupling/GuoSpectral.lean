module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDissipation

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Spectral Gap and Macroscopic Coercivity of the Linearized Boltzmann Operator

1. Positivity of `sphereSurfaceMeasure d` on open sets meeting the unit sphere, and pointwise
   vanishing of continuous functions vanishing a.e. for `(volume.prod volume).prod
   (sphereSurfaceMeasure d)`.
2. Characterization of continuous collision invariants ($d \ge 2$) as quadratic polynomials
   $a + \langle \beta, v \rangle + c \lVert v \rVert^2$ without differentiability hypotheses.
3. Characterization of the nullspace of $\langle L h, h \rangle_{L^2}$ via `ContDiffBump`
   mollification and finite-rank $(d + 2)$-point interpolation.
4. Elementary Hilbert-space spectral gap (`exists_guoSpectralGap_l2`) for $I - \tilde K$ via
   the compactness of $\tilde K$ and the coercivity inequality
   $\langle L h, h \rangle_{L^2} \ge \lambda_0 \lVert (I - P) h \rVert_{L^2_\nu}^2$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal RealInnerProductSpace Topology Convolution

namespace MeasureTheory

/-! ### Section 1: Sphere Support and Continuous A.E.-Zero Reduction -/

section SphereSupport

/-- For $d \ge 1$, every open set intersecting the unit sphere has strictly positive
`sphereSurfaceMeasure d` measure. -/
lemma sphereSurfaceMeasure_pos_of_isOpen {d : ℕ} (hd : 0 < d)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {ω₀ : EuclideanSpace ℝ (Fin d)} (hω₀ : ω₀ ∈ O) (hn : ‖ω₀‖ = 1) :
    0 < sphereSurfaceMeasure d O := by
  let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ‖x‖⁻¹ • x
  let p₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • ω₀
  have hp₀_norm : ‖p₀‖ = 1 / 2 := by
    simp [p₀, norm_smul, hn]
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hp₀_norm
    norm_num at hp₀_norm
  have hp₀_ball : p₀ ∈ puncturedUnitBall d :=
    mem_puncturedUnitBall.mpr ⟨by linarith, hp₀_ne⟩
  have hp₀_pi : proj p₀ = ω₀ := by
    dsimp only [proj, p₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hn, mul_one, smul_smul]
    norm_num
  have hcont_on : ContinuousOn proj (puncturedUnitBall d) := fun x hx ↦
    ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr (mem_puncturedUnitBall.mp hx).2)).smul
      continuousAt_id).continuousWithinAt
  have hopen_pub : IsOpen (puncturedUnitBall d) := by
    rw [puncturedUnitBall_def]
    exact Metric.isOpen_ball.sdiff isClosed_singleton
  have hU_open : IsOpen (puncturedUnitBall d ∩ proj ⁻¹' O) :=
    hcont_on.isOpen_inter_preimage hopen_pub hO
  have hU_ne : (puncturedUnitBall d ∩ proj ⁻¹' O).Nonempty :=
    ⟨p₀, hp₀_ball, by simpa only [Set.mem_preimage, hp₀_pi] using hω₀⟩
  have hU_pos : 0 < volume (puncturedUnitBall d ∩ proj ⁻¹' O) := hU_open.measure_pos volume hU_ne
  rw [sphereSurfaceMeasure_def, smul_apply, smul_eq_mul]
  have hπ_meas : Measurable proj := continuous_norm.measurable.inv.smul measurable_id
  rw [Measure.map_apply hπ_meas hO.measurableSet, Measure.restrict_apply (hπ_meas hO.measurableSet)]
  rw [Set.inter_comm]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hd)).ne' hU_pos.ne'

/-- A continuous function vanishing almost everywhere with respect to
`(volume.prod volume).prod (sphereSurfaceMeasure d)` vanishes everywhere on
$\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{S}^{d-1}$. -/
lemma eq_zero_of_continuous_ae_eq_zero_triple {d : ℕ} (hd : 0 < d)
    {F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F)
    (hae : F =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)] 0)
    (v vStar uω : EuclideanSpace ℝ (Fin d)) (hu : ‖uω‖ = 1) :
    F ((v, vStar), uω) = 0 := by
  by_contra hne
  let S : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := F ⁻¹' ({0}ᶜ)
  have hS_open : IsOpen S := isClosed_singleton.isOpen_compl.preimage hF
  have hmem : ((v, vStar), uω) ∈ S := hne
  have hnhds : S ∈ 𝓝 ((v, vStar), uω) := hS_open.mem_nhds hmem
  rw [nhds_prod_eq, nhds_prod_eq] at hnhds
  rcases Filter.mem_prod_iff.mp hnhds with ⟨U12, hU12, U3, hU3, hsub1⟩
  rcases Filter.mem_prod_iff.mp hU12 with ⟨U1, hU1, U2, hU2, hsub2⟩
  rcases mem_nhds_iff.mp hU1 with ⟨V1, hV1_sub, hV1_open, hv1⟩
  rcases mem_nhds_iff.mp hU2 with ⟨V2, hV2_sub, hV2_open, hv2⟩
  rcases mem_nhds_iff.mp hU3 with ⟨V3, hV3_sub, hV3_open, hv3⟩
  have hbox_sub : (V1 ×ˢ V2) ×ˢ V3 ⊆ S := fun q hq ↦
    hsub1 ⟨hsub2 ⟨hV1_sub hq.1.1, hV2_sub hq.1.2⟩, hV3_sub hq.2⟩
  have hpos1 : 0 < volume V1 := hV1_open.measure_pos volume ⟨v, hv1⟩
  have hpos2 : 0 < volume V2 := hV2_open.measure_pos volume ⟨vStar, hv2⟩
  have hpos3 : 0 < sphereSurfaceMeasure d V3 :=
    sphereSurfaceMeasure_pos_of_isOpen hd hV3_open hv3 hu
  have hpos_box : 0 < ((volume.prod volume).prod (sphereSurfaceMeasure d)) ((V1 ×ˢ V2) ×ˢ V3) := by
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (ENNReal.mul_pos hpos1.ne' hpos2.ne').ne' hpos3.ne'
  have hnull : ((volume.prod volume).prod (sphereSurfaceMeasure d)) S = 0 := by
    change ((volume.prod volume).prod (sphereSurfaceMeasure d)) {q | ¬ F q = 0} = 0
    exact ae_iff.mp hae
  exact (hpos_box.trans_le (measure_mono hbox_sub)).ne' hnull

end SphereSupport

/-! ### Section 2: Continuous Collision Invariants for $d \ge 2$ -/

section ContinuousCollisionInvariants

private lemma continuous_additive_nonneg {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) :
    ∀ x, 0 ≤ x → f x = f 1 * x := by
  have hnat : ∀ n : ℕ, ∀ u, 0 ≤ u → f ((n : ℝ) * u) = (n : ℝ) * f u := by
    intro n u hu
    induction n with
    | zero =>
      have h0 : f 0 = 0 := by
        have := hadd 0 0 le_rfl le_rfl
        rw [add_zero] at this
        linarith
      simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd ((n : ℝ) * u) u (by positivity) hu, ih]
      ring
  have hrat : ∀ p q : ℕ, 0 < q → f ((p : ℝ) / (q : ℝ)) = f 1 * ((p : ℝ) / (q : ℝ)) := by
    intro p q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have h1 : (q : ℝ) * f (1 / (q : ℝ)) = f 1 := by
      have h := hnat q (1 / (q : ℝ)) (by positivity)
      rw [mul_one_div_cancel hq_pos.ne'] at h
      exact h.symm
    have hinv : f (1 / (q : ℝ)) = f 1 / (q : ℝ) := (eq_div_iff hq_pos.ne').mpr (by linarith)
    have hp := hnat p (1 / (q : ℝ)) (by positivity)
    rw [show (p : ℝ) * (1 / (q : ℝ)) = (p : ℝ) / (q : ℝ) by ring, hinv] at hp
    rw [hp]
    ring
  intro x hx
  let q : ℕ → ℝ := fun n ↦ (Nat.floor (((n : ℝ) + 1) * x) : ℝ) / ((n : ℝ) + 1)
  have hq_nn : ∀ n : ℕ, 0 ≤ q n := fun n ↦ by positivity
  have hq_val : ∀ n : ℕ, f (q n) = f 1 * q n := fun n ↦ by
    have := hrat (Nat.floor (((n : ℝ) + 1) * x)) (n + 1) (Nat.succ_pos n)
    push_cast at this
    exact this
  have hq_tendsto : Tendsto q atTop (𝓝 x) := by
    have hsub : ∀ n : ℕ, |q n - x| ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : (Nat.floor (((n : ℝ) + 1) * x) : ℝ) ≤ ((n : ℝ) + 1) * x :=
        Nat.floor_le (by positivity)
      have hlt : ((n : ℝ) + 1) * x < (Nat.floor (((n : ℝ) + 1) * x) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [abs_le]
      dsimp only [q]
      constructor
      · rw [le_sub_iff_add_le, div_eq_mul_inv, div_eq_mul_inv]
        nlinarith [inv_pos.mpr hpos, mul_inv_cancel₀ hpos.ne']
      · rw [sub_le_iff_le_add, div_eq_mul_inv, div_eq_mul_inv]
        nlinarith [inv_pos.mpr hpos, mul_inv_cancel₀ hpos.ne']
    have hbound : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hsub n)
      hbound
  have hq_within : Tendsto q atTop (𝓝[Set.Ici 0] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tendsto
      (.of_forall fun n ↦ hq_nn n)
  have hlim1 : Tendsto (fun n ↦ f (q n)) atTop (𝓝 (f x)) :=
    (hcont x hx).tendsto.comp hq_within
  have hlim2 : Tendsto (fun n ↦ f 1 * q n) atTop (𝓝 (f 1 * x)) :=
    tendsto_const_nhds.mul hq_tendsto
  have hlim2' : Tendsto (fun n ↦ f (q n)) atTop (𝓝 (f 1 * x)) :=
    hlim2.congr fun n ↦ (hq_val n).symm
  exact tendsto_nhds_unique hlim1 hlim2'

private lemma elasticPostVel_perp {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : inner ℝ x y = 0) (hy : y ≠ 0) :
    let uω := ‖y‖⁻¹ • y
    ‖uω‖ = 1 ∧ elasticPostVel x y uω = x + y ∧ elasticPostVelStar x y uω = 0 := by
  intro uω
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hu : ‖uω‖ = 1 := by
    simp [uω, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ hyn]
  have hinn : inner ℝ (x - y) uω = -‖y‖ := by
    rw [inner_sub_left, inner_smul_right, inner_smul_right, hxy, real_inner_self_eq_norm_sq]
    field_simp [hyn]
    ring
  have hsm : inner ℝ (x - y) uω • uω = -y := by
    rw [hinn, smul_smul, neg_mul, mul_inv_cancel₀ hyn, neg_one_smul]
  refine ⟨hu, ?_, ?_⟩
  · rw [elasticPostVel_apply, hsm, sub_neg_eq_add]
  · rw [elasticPostVelStar_apply, hsm, add_neg_cancel]

/-- Every continuous elastic collision invariant on $\mathbb{R}^d$ ($d \ge 2$) is a quadratic
polynomial $a + \langle \beta, v \rangle + c \lVert v \rVert^2$. -/
theorem continuous_collisionInvariant_eq_quadratic {d : ℕ} (hd : 2 ≤ d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_inv : ∀ v vStar uω : EuclideanSpace ℝ (Fin d), ‖uω‖ = 1 →
      ψ (elasticPostVel v vStar uω) + ψ (elasticPostVelStar v vStar uω) - ψ v - ψ vStar = 0) :
    ∃ (a c : ℝ) (β : EuclideanSpace ℝ (Fin d)),
      ∀ v, ψ v = a + inner ℝ β v + c * ‖v‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ψ v - ψ 0
  have hg_cont : Continuous g := hψ_cont.sub continuous_const
  have hg_zero : g 0 = 0 := sub_self _
  have hg_orth : ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ x y = 0 → g (x + y) = g x + g y := by
    intro x y hxy
    by_cases hy : y = 0
    · simp [hy, hg_zero]
    · obtain ⟨hu, hp1, hp2⟩ := elasticPostVel_perp hxy hy
      have h0 := hψ_inv x y (‖y‖⁻¹ • y) hu
      rw [hp1, hp2] at h0
      dsimp only [g]
      linarith
  let gEven : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (g v + g (-v)) / 2
  let gOdd : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (g v - g (-v)) / 2
  have hgEven_cont : Continuous gEven := (hg_cont.add (hg_cont.comp continuous_neg)).div_const 2
  have hgOdd_cont : Continuous gOdd := (hg_cont.sub (hg_cont.comp continuous_neg)).div_const 2
  have hgEven_neg : ∀ v, gEven (-v) = gEven v := fun v ↦ by dsimp only [gEven]; rw [neg_neg]; ring
  have hgOdd_neg : ∀ v, gOdd (-v) = -gOdd v := fun v ↦ by dsimp only [gOdd]; rw [neg_neg]; ring
  have hgEven_orth : ∀ x y, inner ℝ x y = 0 → gEven (x + y) = gEven x + gEven y := by
    intro x y hxy
    have hxy_neg : inner ℝ (-x) (-y) = 0 := by simpa [inner_neg_left, inner_neg_right] using hxy
    have h1 := hg_orth x y hxy
    have h2 := hg_orth (-x) (-y) hxy_neg
    dsimp only [gEven]
    rw [neg_add, h1, h2]
    ring
  have hgOdd_orth : ∀ x y, inner ℝ x y = 0 → gOdd (x + y) = gOdd x + gOdd y := by
    intro x y hxy
    have hxy_neg : inner ℝ (-x) (-y) = 0 := by simpa [inner_neg_left, inner_neg_right] using hxy
    have h1 := hg_orth x y hxy
    have h2 := hg_orth (-x) (-y) hxy_neg
    dsimp only [gOdd]
    rw [neg_add, h1, h2]
    ring
  have hgEven_eq_of_norm : ∀ x y, ‖x‖ = ‖y‖ → gEven x = gEven y := by
    intro x y hxy
    let u := (1 / 2 : ℝ) • (x + y)
    let w := (1 / 2 : ℝ) • (x - y)
    have hux : u + w = x := by dsimp only [u, w]; rw [← smul_add]; ext i; simp; ring
    have huy : u - w = y := by dsimp only [u, w]; rw [← smul_sub]; ext i; simp; ring
    have huw : inner ℝ u w = 0 := by
      dsimp only [u, w]
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x, hxy]
      ring
    have huw_neg : inner ℝ u (-w) = 0 := by rw [inner_neg_right, huw, neg_zero]
    calc gEven x = gEven (u + w) := by rw [hux]
      _ = gEven u + gEven w := hgEven_orth u w huw
      _ = gEven u + gEven (-w) := by rw [hgEven_neg]
      _ = gEven (u + (-w)) := (hgEven_orth u (-w) huw_neg).symm
      _ = gEven y := by rw [← sub_eq_add_neg, huy]
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct, hi₀₁]
  let hEven : ℝ → ℝ := fun r ↦ gEven (Real.sqrt r • e₀)
  have hhEven_cont : ContinuousOn hEven (Set.Ici 0) :=
    (hgEven_cont.comp ((Real.continuous_sqrt).smul continuous_const)).continuousOn
  have hhEven_add : ∀ r s, 0 ≤ r → 0 ≤ s → hEven (r + s) = hEven r + hEven s := by
    intro r s hr hs
    let x := Real.sqrt r • e₀
    let y := Real.sqrt s • e₁
    have hxy : inner ℝ x y = 0 := by
      dsimp only [x, y]
      rw [inner_smul_left, inner_smul_right, he₀₁, mul_zero, mul_zero]
    have hnorm_sum : ‖Real.sqrt (r + s) • e₀‖ = ‖x + y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, hxy, mul_zero, add_zero,
        norm_smul, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (add_nonneg hr hs), Real.sq_sqrt hr, Real.sq_sqrt hs]
    calc hEven (r + s) = gEven (x + y) := hgEven_eq_of_norm _ _ hnorm_sum
      _ = gEven x + gEven y := hgEven_orth x y hxy
      _ = hEven r + hEven s := by
          congr 1
          refine hgEven_eq_of_norm y (Real.sqrt s • e₀) ?_
          simp [y, norm_smul, he₀, he₁]
  have hgEven_formula : ∀ v, gEven v = hEven 1 * ‖v‖ ^ 2 := by
    intro v
    have hnv : ‖v‖ = ‖Real.sqrt (‖v‖ ^ 2) • e₀‖ := by
      rw [Real.sqrt_sq (norm_nonneg v), norm_smul, he₀, mul_one,
        Real.norm_of_nonneg (norm_nonneg v)]
    rw [hgEven_eq_of_norm v (Real.sqrt (‖v‖ ^ 2) • e₀) hnv]
    exact continuous_additive_nonneg hhEven_cont hhEven_add (‖v‖ ^ 2) (sq_nonneg _)
  have hgOdd_coord : ∀ (i : Fin d) (r : ℝ),
      gOdd (r • EuclideanSpace.single i 1) = gOdd (EuclideanSpace.single i 1) * r := by
    intro i r
    let j : Fin d := if i = i₀ then i₁ else i₀
    have hij : i ≠ j := by
      dsimp only [j]
      split_ifs with h
      · rw [h]; exact hi₀₁
      · exact h
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hei : ‖ei‖ = 1 := by simp [ei]
    have hej : ‖ej‖ = 1 := by simp [ej]
    have heij : inner ℝ ei ej = 0 := by
      simp [ei, ej, EuclideanSpace.inner_eq_star_dotProduct, hij]
    let fCoord : ℝ → ℝ := fun t ↦ gOdd (t • ei)
    have hf_cont : ContinuousOn fCoord (Set.Ici 0) :=
      (hgOdd_cont.comp (continuous_id.smul continuous_const)).continuousOn
    have hf_add : ∀ s t, 0 ≤ s → 0 ≤ t → fCoord (s + t) = fCoord s + fCoord t := by
      intro s t hs ht
      let u := s • ei + Real.sqrt (s * t) • ej
      let w := t • ei + (-(Real.sqrt (s * t))) • ej
      have huw : inner ℝ u w = 0 := by
        dsimp only [u, w]
        have heji : inner ℝ ej ei = 0 := by rw [real_inner_comm, heij]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hei, hej, heij, heji]
        have hsq : Real.sqrt (s * t) * Real.sqrt (s * t) = s * t :=
          Real.mul_self_sqrt (mul_nonneg hs ht)
        linarith
      have hsum : u + w = (s + t) • ei := by
        dsimp only [u, w]
        rw [add_smul, neg_smul]
        abel
      have hu_val : gOdd u = fCoord s + gOdd (Real.sqrt (s * t) • ej) :=
        hgOdd_orth _ _
          (by rw [real_inner_smul_left, real_inner_smul_right, heij, mul_zero, mul_zero])
      have hw_val : gOdd w = fCoord t - gOdd (Real.sqrt (s * t) • ej) := by
        rw [hgOdd_orth _ _
          (by rw [real_inner_smul_left, real_inner_smul_right, heij, mul_zero, mul_zero])]
        rw [neg_smul, hgOdd_neg]
        ring
      have htot := hgOdd_orth u w huw
      rw [hsum, hu_val, hw_val] at htot
      dsimp only [fCoord]
      linarith
    have hnonneg : ∀ x, 0 ≤ x → fCoord x = fCoord 1 * x :=
      continuous_additive_nonneg hf_cont hf_add
    rcases le_or_gt 0 r with hr | hr
    · simpa [fCoord, ei] using hnonneg r hr
    · have hr0 : 0 ≤ -r := by linarith
      have hneg := hnonneg (-r) hr0
      dsimp only [fCoord, ei] at hneg ⊢
      rw [one_smul, neg_smul, hgOdd_neg] at hneg
      linarith
  let β : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ gOdd (EuclideanSpace.single i 1))
  have hgOdd_sum : ∀ (s : Finset (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      gOdd (∑ i ∈ s, v i • EuclideanSpace.single i 1) =
        ∑ i ∈ s, gOdd (v i • EuclideanSpace.single i 1) := by
    intro s v
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : gOdd 0 = 0 := by
        have := hgOdd_neg 0
        rw [neg_zero] at this
        linarith
      exact h0
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      have horth : inner ℝ (v a • EuclideanSpace.single a (1 : ℝ))
          (∑ i ∈ s, v i • EuclideanSpace.single i (1 : ℝ)) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : a ≠ i := fun h ↦ has (h ▸ hi)
        rw [inner_smul_left, inner_smul_right]
        simp [EuclideanSpace.inner_eq_star_dotProduct, hne]
      rw [hgOdd_orth _ _ horth, ih]
  have hgOdd_formula : ∀ v, gOdd v = inner ℝ β v := by
    intro v
    have hv_eq : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_eq, hgOdd_sum]
    simp_rw [hgOdd_coord]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, β]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨ψ 0, hEven 1, β, fun v ↦ ?_⟩
  have hsplit : g v = gOdd v + gEven v := by
    dsimp only [gOdd, gEven]; ring
  have hψv : ψ v = ψ 0 + g v := by dsimp only [g]; ring
  rw [hψv, hsplit, hgOdd_formula v, hgEven_formula v]
  ring

end ContinuousCollisionInvariants

/-! ### Section 3: $L^2(\nu)$-Nullspace of $L$ via `ContDiffBump` Mollification -/

section LinearizedNullspace

private noncomputable def evalMatrix {d : ℕ}
    (pts : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Matrix.of fun i j ↦
    if hj0 : j.1 = 0 then 1
    else if hjd : j.1 ≤ d then pts i ⟨j.1 - 1, by omega⟩
    else ‖pts i‖ ^ 2

private lemma continuous_evalMatrix_det (d : ℕ) :
    Continuous (fun pts : Fin (d + 2) → EuclideanSpace ℝ (Fin d) ↦ (evalMatrix pts).det) := by
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  dsimp only [evalMatrix, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) _).comp (continuous_apply i)
  · exact (continuous_norm.comp (continuous_apply i)).pow 2

private noncomputable def refPoints {d : ℕ} (hd : 2 ≤ d) :
    Fin (d + 2) → EuclideanSpace ℝ (Fin d) := fun i ↦
  if hi0 : i.1 = 0 then 0
  else if hid : i.1 ≤ d then EuclideanSpace.single ⟨i.1 - 1, by omega⟩ 1
  else -EuclideanSpace.single ⟨0, by omega⟩ 1

private lemma det_evalMatrix_refPoints_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    (evalMatrix (refPoints hd)).det ≠ 0 := by
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  rcases hdet with ⟨c, hc_ne, hc0⟩
  apply hc_ne
  have hrow : ∀ i : Fin (d + 2),
      c 0 + (∑ k : Fin d, refPoints hd i k * c ⟨k.1 + 1, by omega⟩) +
        ‖refPoints hd i‖ ^ 2 * c ⟨d + 1, by omega⟩ = 0 := fun i ↦ by
    have hi := congr_fun hc0 i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hi
    have h0 : evalMatrix (refPoints hd) i 0 = 1 := by
      simp [evalMatrix]
    have hlast : evalMatrix (refPoints hd) i ⟨d + 1, by omega⟩ = ‖refPoints hd i‖ ^ 2 := by
      simp [evalMatrix, show ¬(d + 1 ≤ d) by omega]
    have hmid : (∑ k : Fin d, evalMatrix (refPoints hd) i (Fin.succ (Fin.castSucc k)) *
        c (Fin.succ (Fin.castSucc k))) =
        ∑ k : Fin d, refPoints hd i k * c ⟨k.1 + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hev : evalMatrix (refPoints hd) i (Fin.succ (Fin.castSucc k)) = refPoints hd i k := by
        simp [evalMatrix]
      have hc_eq : Fin.succ (Fin.castSucc k) = (⟨k.1 + 1, by omega⟩ : Fin (d + 2)) := by
        ext; simp
      rw [hev, hc_eq]
    have hfin_last : Fin.succ (Fin.last d) = (⟨d + 1, by omega⟩ : Fin (d + 2)) := by
      ext; simp
    rw [h0, one_mul, hfin_last, hlast, hmid] at hi
    linarith
  have hc0_val : c 0 = 0 := by
    have h0 := hrow 0
    have href0 : refPoints hd 0 = 0 := by simp [refPoints]
    have hsum0 : (∑ k : Fin d, refPoints hd 0 k * c ⟨k.1 + 1, by omega⟩) = 0 := by
      simp [href0]
    rw [hsum0, href0, norm_zero, zero_pow two_ne_zero, zero_mul, add_zero, add_zero] at h0
    exact h0
  have hre1 : c ⟨1, by omega⟩ + c ⟨d + 1, by omega⟩ = 0 := by
    have h1 := hrow ⟨1, by omega⟩
    have href1 : refPoints hd ⟨1, by omega⟩ = EuclideanSpace.single ⟨0, by omega⟩ 1 := by
      simp [refPoints, show 1 ≤ d by omega]
    rw [hc0_val, zero_add, href1] at h1
    have hnorm : ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) :
        EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    rw [hnorm, one_pow, one_mul] at h1
    have hsum : (∑ k : Fin d, (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) k * c ⟨k.1 + 1, by omega⟩) = c ⟨1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro k _ hk
        have hne : k ≠ ⟨0, by omega⟩ := hk
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at h1
    exact h1
  have hre_neg : -c ⟨1, by omega⟩ + c ⟨d + 1, by omega⟩ = 0 := by
    have hd1 := hrow ⟨d + 1, by omega⟩
    have hrefd : refPoints hd ⟨d + 1, by omega⟩ = -EuclideanSpace.single ⟨0, by omega⟩ 1 := by
      simp [refPoints, show ¬(d + 1 ≤ d) by omega]
    rw [hc0_val, zero_add, hrefd, norm_neg] at hd1
    have hnorm : ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) :
        EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    rw [hnorm, one_pow, one_mul] at hd1
    have hsum : (∑ k : Fin d, (-EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) k * c ⟨k.1 + 1, by omega⟩) = -c ⟨1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro k _ hk
        have hne : k ≠ ⟨0, by omega⟩ := hk
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at hd1
    exact hd1
  have hc_last : c ⟨d + 1, by omega⟩ = 0 := by linarith
  ext j
  simp only [Pi.zero_apply]
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    rw [hj_eq]
    exact hc0_val
  · by_cases hjd : j.1 ≤ d
    · let k : Fin d := ⟨j.1 - 1, by omega⟩
      have hrowk := hrow ⟨k.1 + 1, by omega⟩
      have hrefk : refPoints hd ⟨k.1 + 1, by omega⟩ = EuclideanSpace.single k 1 := by
        simp [refPoints, show k.1 + 1 ≤ d by omega]
      rw [hc0_val, zero_add, hc_last, mul_zero, add_zero, hrefk] at hrowk
      have hsum : (∑ m : Fin d, (EuclideanSpace.single k (1 : ℝ) :
          EuclideanSpace ℝ (Fin d)) m * c ⟨m.1 + 1, by omega⟩) = c ⟨k.1 + 1, by omega⟩ := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hm
          simp [hm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum] at hrowk
      have hj_eq : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [hj_eq]
      exact hrowk
    · have hj_lt : j.1 < d + 2 := j.isLt
      have hj_last : j = ⟨d + 1, by omega⟩ := Fin.ext (show j.1 = d + 1 by omega)
      rw [hj_last]
      exact hc_last

private lemma ae_pos_symCutoffProfile_triple {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      0 < symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) := by
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  let B : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    {q | symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) ≤ 0}
  have hB_meas : MeasurableSet B := by
    refine measurableSet_le ((measurable_symCutoffProfile b).comp ?_) measurable_const
    exact (continuous_inner.measurable.comp
      ((continuous_fst.fst.sub continuous_fst.snd).measurable.prodMk measurable_snd)).div
      (continuous_norm.comp (continuous_fst.fst.sub continuous_fst.snd)).measurable
  have hne_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards with v
      filter_upwards [ae_ne_volume hd v] with vStar hv
      exact hv.symm
    · exact (isClosed_diagonal.isOpen_compl.measurableSet)
  have hslice_null : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p.1 ≠ p.2 →
      sphereSurfaceMeasure d ((fun uω ↦ (p, uω)) ⁻¹' B) = 0 := by
    intro p hp
    let e : EuclideanSpace ℝ (Fin d) := ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)
    have hsub_ne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsub_ne)]
    let S0 : Set ℝ := {s | symCutoffProfile b s ≤ 0}
    have hS0_meas : MeasurableSet S0 :=
      measurableSet_le (measurable_symCutoffProfile b) measurable_const
    let g : ℝ → ℝ≥0∞ := S0.indicator (fun _ ↦ 1)
    have hg_meas : Measurable g := measurable_const.indicator hS0_meas
    have hlint := lintegral_comp_inner_sphereSurfaceMeasure hd he hg_meas
    have hS0_null : (volume.restrict (Set.Icc (-1 : ℝ) 1)) S0 = 0 := by
      simpa only [S0, ← not_lt] using ae_iff.mp (symCutoffProfile_pos_ae hb)
    have hrhs0 : (∫⁻ s in Set.Icc (-1 : ℝ) 1,
        g s * ENNReal.ofReal ((1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      have hS0_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), s ∉ S0 :=
        ae_iff.mpr (by simpa using hS0_null)
      filter_upwards [hS0_ae] with s hs
      simp [g, Set.indicator_of_notMem hs]
    rw [hrhs0, mul_zero] at hlint
    have hlhs : (∫⁻ w, g (inner ℝ e w) ∂sphereSurfaceMeasure d) =
        sphereSurfaceMeasure d ((fun uω ↦ (p, uω)) ⁻¹' B) := by
      have hset : (fun w ↦ g (inner ℝ e w)) =
          ((fun uω ↦ (p, uω)) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext w
        have hinn : inner ℝ e w = inner ℝ (p.1 - p.2) w / ‖p.1 - p.2‖ := by
          dsimp only [e]; rw [real_inner_smul_left]; ring
        dsimp only [g, Set.indicator_apply, Set.mem_preimage, B, S0]
        change (if symCutoffProfile b (inner ℝ e w) ≤ 0 then 1 else 0) =
          if symCutoffProfile b (inner ℝ (p.1 - p.2) w / ‖p.1 - p.2‖) ≤ 0 then 1 else 0
        rw [hinn]
      rw [hset, lintegral_indicator]
      · simp
      · exact hB_meas.preimage (measurable_const.prodMk measurable_id)
    rw [← hlhs, hlint]
  have hB_null : μ B = 0 := by
    rw [Measure.prod_apply hB_meas]
    have hae0 : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        sphereSurfaceMeasure d ((fun uω ↦ (p, uω)) ⁻¹' B)) =ᵐ[volume.prod volume] 0 := by
      filter_upwards [hne_ae] with p hp
      exact hslice_null p hp
    rw [lintegral_congr_ae hae0]
    simp only [Pi.zero_apply, lintegral_zero]
  rw [ae_iff]
  simpa only [B, not_lt] using hB_null

private lemma locallyIntegrable_div_sqrt_standardMaxwellian {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : MemLp h 2 volume) :
    LocallyIntegrable (fun v ↦ h v / Real.sqrt (standardMaxwellian d v)) volume := by
  have hh_loc : LocallyIntegrable h volume := hh.locallyIntegrable one_le_two
  have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      (Real.sqrt (standardMaxwellian d v))⁻¹) :=
    ((contDiff_sqrt_standardMaxwellian d).continuous).inv₀
      (fun v ↦ (sqrt_standardMaxwellian_pos v).ne')
  exact (hh_loc.mul_continuous hc).congr (.of_forall fun v ↦ (div_eq_mul_inv _ _).symm)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have ha : Tendsto (f a) atTop (𝓝 (l a)) := hf a (Finset.mem_insert_self a s)
    have hs : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert has] using ha.add hs

private lemma eq_macroProj_of_integral_guoLinearL_mul_self_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h)
    (h0 : (∫ v, guoLinearL d γ b h v * h v) = 0) :
    ∃ (a c : ℝ) (β : EuclideanSpace ℝ (Fin d)),
      h =ᵐ[volume] fun v ↦
        (a + inner ℝ β v + c * ‖v‖ ^ 2) * Real.sqrt (standardMaxwellian d v) := by
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ h v / Real.sqrt (standardMaxwellian d v)
  have hdiss_ae :=
    ae_dissipation_eq_zero_of_integral_guoLinearL_mul_self_eq_zero hd hγ₀ hγ₁ hb hh h0
  have hne_ae : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ∂μ, q.1.1 ≠ q.1.2 := by
    have hp_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂(volume.prod volume), p.1 ≠ p.2 := by
      have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ¬p.1 ≠ p.2} := by
        simpa only [not_ne_iff] using
          (isClosed_eq (continuous_fst : Continuous (Prod.fst :
            EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _))
            continuous_snd).measurableSet
      rw [ae_iff, Measure.prod_apply hs]
      refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun v ↦ ?_)
      have hsub : Prod.mk v ⁻¹'
          {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ¬p.1 ≠ p.2} = {v} := by
        ext vStar; simp [eq_comm]
      dsimp only [Pi.zero_apply]
      rw [hsub]
      have hne_v : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, z ≠ v := ae_ne_volume hd v
      rw [ae_iff] at hne_v
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using hne_v
    exact Measure.quasiMeasurePreserving_fst.ae hp_ae
  have hΔ_ae : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
        φ q.1.1 - φ q.1.2) =ᵐ[μ] 0 := by
    filter_upwards [hdiss_ae, hne_ae, ae_pos_symCutoffProfile_triple hd hb] with q hq hqne hqb
    dsimp only [Pi.zero_apply] at hq ⊢
    have hnorm_pos : 0 < ‖q.1.1 - q.1.2‖ ^ γ :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqne)) γ
    have hM1 : 0 < standardMaxwellian d q.1.1 := globalMaxwellian_pos (u := 0) one_pos one_pos _
    have hM2 : 0 < standardMaxwellian d q.1.2 := globalMaxwellian_pos (u := 0) one_pos one_pos _
    have hcoef : 0 < ‖q.1.1 - q.1.2‖ ^ γ *
        symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 := by positivity
    rcases mul_eq_zero.mp hq with h1 | h2
    · exact absurd h1 hcoef.ne'
    · exact sq_eq_zero_iff.mp h2
  have hh_l2 : MemLp h 2 volume :=
    (memLp_two_iff_integrable_sq hh.1).mpr (hh.mem_l2 hd hγ₀ hγ₁ hb)
  have hφ_loc : LocallyIntegrable φ volume := locallyIntegrable_div_sqrt_standardMaxwellian hh_l2
  have hφ_aem : AEStronglyMeasurable φ volume :=
    (hh.1.mul ((contDiff_sqrt_standardMaxwellian d).continuous.inv₀
      (fun v ↦ (sqrt_standardMaxwellian_pos v).ne')).aestronglyMeasurable).congr
      (.of_forall fun v ↦ (div_eq_mul_inv _ _).symm)
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := hφ_aem.mk φ
  have hφ_eq : φ =ᵐ[volume] φ₀ := hφ_aem.ae_eq_mk
  have hφ₀_meas : Measurable φ₀ := hφ_aem.stronglyMeasurable_mk.measurable
  have hφ₀_loc : LocallyIntegrable φ₀ volume := hφ_loc.congr hφ_eq
  let bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n] }
  let φn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦
    (bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₀
  have hφn_cont : ∀ n, Continuous (φn n) := fun n ↦
    (bump n).hasCompactSupport_normed.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (bump n).continuous_normed hφ₀_loc
  have hφn_tendsto : ∀ᵐ v ∂volume, Tendsto (fun n ↦ φn n v) atTop (𝓝 (φ₀ v)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_ ?_ hφ₀_loc
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · refine .of_forall fun n ↦ ?_
      dsimp only [bump]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
      exact le_rfl
  have hqmp_fst : QuasiMeasurePreserving (fun q : (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ q.1.1) μ volume :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := volume)).comp
      (Measure.quasiMeasurePreserving_fst
        (μ := (volume.prod volume : Measure (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d))))
        (ν := sphereSurfaceMeasure d))
  have hqmp_snd : QuasiMeasurePreserving (fun q : (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ q.1.2) μ volume :=
    (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := volume)).comp
      (Measure.quasiMeasurePreserving_fst
        (μ := (volume.prod volume : Measure (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d))))
        (ν := sphereSurfaceMeasure d))
  let elasticPostVelMap : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ elasticPostVel q.1.1 q.1.2 q.2
  have hΔ₀_ae : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      φ₀ (elasticPostVel q.1.1 q.1.2 q.2) + φ₀ (elasticPostVelStar q.1.1 q.1.2 q.2) -
        φ₀ q.1.1 - φ₀ q.1.2) =ᵐ[μ] 0 := by
    have hq1 := hqmp_fst.ae hφ_eq
    have hq2 := hqmp_snd.ae hφ_eq
    have hq3 : (fun q ↦ φ (elasticPostVel q.1.1 q.1.2 q.2)) =ᵐ[μ]
        fun q ↦ φ₀ (elasticPostVel q.1.1 q.1.2 q.2) := by
      have hmp_el : MeasurePreserving (elasticTripleMap d) μ μ :=
        measurePreserving_elasticTripleMap d
      have heq1 : (fun q ↦ φ (elasticPostVel q.1.1 q.1.2 q.2)) =
          fun q ↦ φ ((elasticTripleMap d q).1.1) := funext fun q ↦ by
        simp [elasticTripleMap_def]
      have heq2 : (fun q ↦ φ₀ (elasticPostVel q.1.1 q.1.2 q.2)) =
          fun q ↦ φ₀ ((elasticTripleMap d q).1.1) := funext fun q ↦ by
        simp [elasticTripleMap_def]
      rw [heq1, heq2]
      exact hmp_el.quasiMeasurePreserving.ae hq1
    have hq4 : (fun q ↦ φ (elasticPostVelStar q.1.1 q.1.2 q.2)) =ᵐ[μ]
        fun q ↦ φ₀ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
      have hmp_els : MeasurePreserving (elasticSwapTripleMap d) μ μ :=
        measurePreserving_elasticSwapTripleMap d
      have heq1 : (fun q ↦ φ (elasticPostVelStar q.1.1 q.1.2 q.2)) =
          fun q ↦ φ ((elasticSwapTripleMap d q).1.1) := funext fun q ↦ by
        simp [elasticSwapTripleMap_def]
      have heq2 : (fun q ↦ φ₀ (elasticPostVelStar q.1.1 q.1.2 q.2)) =
          fun q ↦ φ₀ ((elasticSwapTripleMap d q).1.1) := funext fun q ↦ by
        simp [elasticSwapTripleMap_def]
      rw [heq1, heq2]
      exact hmp_els.quasiMeasurePreserving.ae hq1
    filter_upwards [hΔ_ae, hq1, hq2, hq3, hq4] with q hq h1 h2 h3 h4
    dsimp only [Pi.zero_apply] at hq ⊢
    linarith
  let G₀ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ φ₀ (elasticPostVel q.1.1 q.1.2 q.2) + φ₀ (elasticPostVelStar q.1.1 q.1.2 q.2) -
      φ₀ q.1.1 - φ₀ q.1.2
  let T : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
    fun t q ↦ ((q.1.1 - t, q.1.2 - t), q.2)
  have hT_mp : ∀ t, MeasurePreserving (T t) μ μ := fun t ↦
    ((measurePreserving_sub_right volume t).prod
      (measurePreserving_sub_right volume t)).prod (MeasurePreserving.id _)
  have hT_el : ∀ (t : EuclideanSpace ℝ (Fin d))
      (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)),
      elasticPostVel (q.1.1 - t) (q.1.2 - t) q.2 =
        elasticPostVel q.1.1 q.1.2 q.2 - t := fun t q ↦ by
    simp only [elasticPostVel_apply, sub_sub_sub_cancel_right]
    abel
  have hT_els : ∀ (t : EuclideanSpace ℝ (Fin d))
      (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)),
      elasticPostVelStar (q.1.1 - t) (q.1.2 - t) q.2 =
        elasticPostVelStar q.1.1 q.1.2 q.2 - t := fun t q ↦ by
    simp only [elasticPostVelStar_apply, sub_sub_sub_cancel_right]
    abel
  have hG₀_meas : Measurable G₀ := by
    have hel1 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hel2 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact (((hφ₀_meas.comp hel1.measurable).add (hφ₀_meas.comp hel2.measurable)).sub
      (hφ₀_meas.comp (measurable_fst.comp measurable_fst))).sub
      (hφ₀_meas.comp (measurable_snd.comp measurable_fst))
  have hT_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
      ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) ↦
      T p.1 p.2) :=
    (((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub measurable_fst).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).sub measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd)
  have hset_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) ×
      ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) |
      G₀ (T p.1 p.2) = 0} :=
    measurableSet_eq_fun (hG₀_meas.comp hT_meas) measurable_const
  have hae_tq : ∀ᵐ q ∂μ, ∀ᵐ t ∂volume, G₀ (T t q) = 0 := by
    rw [← Measure.ae_ae_comm hset_meas]
    filter_upwards with t
    exact (hT_mp t).quasiMeasurePreserving.ae hΔ₀_ae
  have hφn_inv : ∀ n (v vStar uω : EuclideanSpace ℝ (Fin d)), ‖uω‖ = 1 →
      φn n (elasticPostVel v vStar uω) + φn n (elasticPostVelStar v vStar uω) -
        φn n v - φn n vStar = 0 := by
    intro n v vStar uω hu
    refine eq_zero_of_continuous_ae_eq_zero_triple (by omega : 0 < d)
      (F := fun q ↦ φn n (elasticPostVel q.1.1 q.1.2 q.2) +
        φn n (elasticPostVelStar q.1.1 q.1.2 q.2) - φn n q.1.1 - φn n q.1.2)
      ?_ ?_ v vStar uω hu
    · have hel1 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      have hel2 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact (((hφn_cont n).comp hel1).add ((hφn_cont n).comp hel2)).sub
        ((hφn_cont n).comp (continuous_fst.comp continuous_fst)) |>.sub
        ((hφn_cont n).comp (continuous_snd.comp continuous_fst))
    · filter_upwards [hae_tq] with q hq
      dsimp only [Pi.zero_apply]
      have hint_term : ∀ x : EuclideanSpace ℝ (Fin d),
          Integrable (fun t ↦ (bump n).normed volume t * φ₀ (x - t)) volume := fun x ↦
        (bump n).hasCompactSupport_normed.convolutionExists_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (bump n).continuous_normed hφ₀_loc x
      have hint1 := hint_term (elasticPostVel q.1.1 q.1.2 q.2)
      have hint2 := hint_term (elasticPostVelStar q.1.1 q.1.2 q.2)
      have hint3 := hint_term q.1.1
      have hint4 := hint_term q.1.2
      have hconv_eq : ∀ x, φn n x = ∫ t, (bump n).normed volume t * φ₀ (x - t) := fun x ↦ by
        dsimp only [φn, convolution_def]
        rfl
      rw [hconv_eq, hconv_eq, hconv_eq, hconv_eq]
      have hadd12 : Integrable (fun t ↦
          (bump n).normed volume t * φ₀ (elasticPostVel q.1.1 q.1.2 q.2 - t) +
          (bump n).normed volume t * φ₀ (elasticPostVelStar q.1.1 q.1.2 q.2 - t)) volume :=
        hint1.add hint2
      have hsub123 : Integrable (fun t ↦
          (bump n).normed volume t * φ₀ (elasticPostVel q.1.1 q.1.2 q.2 - t) +
          (bump n).normed volume t * φ₀ (elasticPostVelStar q.1.1 q.1.2 q.2 - t) -
          (bump n).normed volume t * φ₀ (q.1.1 - t)) volume := hadd12.sub hint3
      have htot_eq : (∫ t, (bump n).normed volume t * G₀ (T t q)) =
          (∫ t, (bump n).normed volume t * φ₀ (elasticPostVel q.1.1 q.1.2 q.2 - t)) +
            (∫ t, (bump n).normed volume t * φ₀ (elasticPostVelStar q.1.1 q.1.2 q.2 - t)) -
            (∫ t, (bump n).normed volume t * φ₀ (q.1.1 - t)) -
            (∫ t, (bump n).normed volume t * φ₀ (q.1.2 - t)) := by
        have hfun : (fun t ↦ (bump n).normed volume t * G₀ (T t q)) =
            fun t ↦ ((bump n).normed volume t * φ₀ (elasticPostVel q.1.1 q.1.2 q.2 - t) +
              (bump n).normed volume t * φ₀ (elasticPostVelStar q.1.1 q.1.2 q.2 - t) -
              (bump n).normed volume t * φ₀ (q.1.1 - t)) -
              (bump n).normed volume t * φ₀ (q.1.2 - t) := by
          ext t
          dsimp only [G₀, T]
          rw [hT_el t q, hT_els t q]
          ring
        rw [hfun, integral_sub hsub123 hint4, integral_sub hadd12 hint3,
          integral_add hint1 hint2]
      rw [← htot_eq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hq] with t ht
      dsimp only [Pi.zero_apply] at ht ⊢
      rw [ht, mul_zero]
  have hpoly_n : ∀ n, ∃ (an cn : ℝ) (βn : EuclideanSpace ℝ (Fin d)),
      ∀ v, φn n v = an + inner ℝ βn v + cn * ‖v‖ ^ 2 := fun n ↦
    continuous_collisionInvariant_eq_quadratic hd (hφn_cont n) (hφn_inv n)
  choose an cn βn hφn_poly using hpoly_n
  have hdet_ne : (evalMatrix (refPoints hd)).det ≠ 0 := det_evalMatrix_refPoints_ne_zero hd
  have hopen_det :
      IsOpen {pts : Fin (d + 2) → EuclideanSpace ℝ (Fin d) | (evalMatrix pts).det ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage (continuous_evalMatrix_det d)
  have hnhds_det : {pts | (evalMatrix pts).det ≠ 0} ∈ 𝓝 (refPoints hd) :=
    hopen_det.mem_nhds hdet_ne
  rw [nhds_pi] at hnhds_det
  rcases Filter.mem_pi.mp hnhds_det with ⟨I, _, t, ht_mem, ht_sub⟩
  have hpts_ex : ∀ i : Fin (d + 2), ∃ p : EuclideanSpace ℝ (Fin d),
      p ∈ t i ∧ Tendsto (fun n ↦ φn n p) atTop (𝓝 (φ₀ p)) := fun i ↦ by
    obtain ⟨U, hU_sub, hU_open, hiU⟩ := mem_nhds_iff.mp (ht_mem i)
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨refPoints hd i, hiU⟩
    have hnonempty : (U ∩ {p | Tendsto (fun n ↦ φn n p) atTop (𝓝 (φ₀ p))}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_c : U ⊆ {p | ¬ Tendsto (fun n ↦ φn n p) atTop (𝓝 (φ₀ p))} := fun x hx hxt ↦ by
        have hx0 : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin d))) := hempty ▸ ⟨hx, hxt⟩
        exact hx0
      have hnull : volume {p | ¬ Tendsto (fun n ↦ φn n p) atTop (𝓝 (φ₀ p))} = 0 := by
        simpa only [ae_iff] using hφn_tendsto
      exact (hU_pos.trans_le (measure_mono hsub_c)).ne' hnull
    rcases hnonempty with ⟨p, hpU, hpt⟩
    exact ⟨p, hU_sub hpU, hpt⟩
  choose pts hpts_I hpts_lim using hpts_ex
  have hpts_det : (evalMatrix pts).det ≠ 0 := ht_sub (fun i _ ↦ hpts_I i)
  have hpts_unit : IsUnit (evalMatrix pts).det := isUnit_iff_ne_zero.mpr hpts_det
  let cvec : ℕ → Fin (d + 2) → ℝ := fun n j ↦
    if hj0 : j.1 = 0 then an n
    else if hjd : j.1 ≤ d then (βn n) ⟨j.1 - 1, by omega⟩
    else cn n
  have hcvec_eq : ∀ n, Matrix.mulVec (evalMatrix pts) (cvec n) = fun i ↦ φn n (pts i) :=
      fun n ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : evalMatrix pts i 0 = 1 := by simp [evalMatrix]
    have hc0 : cvec n 0 = an n := by simp [cvec]
    have hfin_last : Fin.succ (Fin.last d) = (⟨d + 1, by omega⟩ : Fin (d + 2)) := by
      ext; simp
    have hlast : evalMatrix pts i ⟨d + 1, by omega⟩ = ‖pts i‖ ^ 2 := by
      simp [evalMatrix, show ¬(d + 1 ≤ d) by omega]
    have hclast : cvec n ⟨d + 1, by omega⟩ = cn n := by
      simp [cvec, show ¬(d + 1 ≤ d) by omega]
    have hmid : (∑ k : Fin d, evalMatrix pts i (Fin.succ (Fin.castSucc k)) *
        cvec n (Fin.succ (Fin.castSucc k))) = inner ℝ (βn n) (pts i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsuc : Fin.succ (Fin.castSucc k) = (⟨k.1 + 1, by omega⟩ : Fin (d + 2)) := by
        ext; simp
      rw [hsuc]
      have hev : evalMatrix pts i ⟨k.1 + 1, by omega⟩ = pts i k := by simp [evalMatrix]
      have hcv : cvec n ⟨k.1 + 1, by omega⟩ = (βn n) k := by simp [cvec]
      rw [hev, hcv, mul_comm]
    rw [h0, hc0, hfin_last, hlast, hclast, hmid, hφn_poly n (pts i)]
    ring
  have hcvec_sol : ∀ n, cvec n = Matrix.mulVec (evalMatrix pts)⁻¹ (fun i ↦ φn n (pts i)) :=
      fun n ↦ by
    rw [← hcvec_eq n, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hpts_unit, Matrix.one_mulVec]
  let cLim : Fin (d + 2) → ℝ := Matrix.mulVec (evalMatrix pts)⁻¹ (fun i ↦ φ₀ (pts i))
  have hcvec_tendsto :
      ∀ j : Fin (d + 2), Tendsto (fun n ↦ cvec n j) atTop (𝓝 (cLim j)) := fun j ↦ by
    have hlin : (fun n ↦ cvec n j) =
        fun n ↦ ∑ i : Fin (d + 2), (evalMatrix pts)⁻¹ j i * φn n (pts i) :=
      funext fun n ↦ by rw [hcvec_sol n, Matrix.mulVec]; rfl
    rw [hlin]
    dsimp only [cLim, Matrix.mulVec, dotProduct]
    exact tendsto_finset_sum_real _ fun i _ ↦ tendsto_const_nhds.mul (hpts_lim i)
  let aLim : ℝ := cLim 0
  let βLim : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ cLim ⟨k.1 + 1, by omega⟩)
  let cQuadLim : ℝ := cLim ⟨d + 1, by omega⟩
  have ha_lim : Tendsto an atTop (𝓝 aLim) := by
    simpa [cvec] using hcvec_tendsto 0
  have hβ_lim : ∀ k : Fin d, Tendsto (fun n ↦ (βn n) k) atTop (𝓝 (βLim k)) := fun k ↦ by
    simpa [cvec, βLim] using hcvec_tendsto ⟨k.1 + 1, by omega⟩
  have hc_lim : Tendsto cn atTop (𝓝 cQuadLim) := by
    simpa [cvec] using hcvec_tendsto ⟨d + 1, by omega⟩
  have hφ₀_ae_eq : φ₀ =ᵐ[volume] fun v ↦ aLim + inner ℝ βLim v + cQuadLim * ‖v‖ ^ 2 := by
    filter_upwards [hφn_tendsto] with v hv
    have hlim_rhs : Tendsto (fun n ↦ an n + inner ℝ (βn n) v + cn n * ‖v‖ ^ 2) atTop
        (𝓝 (aLim + inner ℝ βLim v + cQuadLim * ‖v‖ ^ 2)) := by
      refine (ha_lim.add ?_).add (hc_lim.mul tendsto_const_nhds)
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact tendsto_finset_sum_real _ fun k _ ↦ tendsto_const_nhds.mul (hβ_lim k)
    have hlim_rhs' : Tendsto (fun n ↦ φn n v) atTop
        (𝓝 (aLim + inner ℝ βLim v + cQuadLim * ‖v‖ ^ 2)) :=
      hlim_rhs.congr fun n ↦ (hφn_poly n v).symm
    exact tendsto_nhds_unique hv hlim_rhs'
  refine ⟨aLim, cQuadLim, βLim, ?_⟩
  filter_upwards [hφ_eq, hφ₀_ae_eq] with v hv1 hv2
  have hM : 0 < Real.sqrt (standardMaxwellian d v) := sqrt_standardMaxwellian_pos v
  have hφv : h v = φ v * Real.sqrt (standardMaxwellian d v) := by
    dsimp only [φ]
    exact (div_mul_cancel₀ _ hM.ne').symm
  rw [hφv, hv1, hv2]

private lemma integrable_guoBasis_mul_guoBasis (d : ℕ) (j k : Fin (d + 2)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ guoBasis d j v * guoBasis d k v) volume := by
  obtain ⟨Cj, _, hCj⟩ := guoBasis_abs_le d j
  obtain ⟨Ck, _, hCk⟩ := guoBasis_abs_le d k
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (guoBasis d j v * guoBasis d k v) / standardMaxwellian d v) :=
    ((measurable_guoBasis d j).mul (measurable_guoBasis d k)).div
      (contDiff_standardMaxwellian d).continuous.measurable
  refine (integrable_poly_mul_standardMaxwellian 2 (C := 4 * Cj * Ck) hm fun v ↦ ?_).congr
    (.of_forall fun v ↦
      div_mul_cancel₀ _ (globalMaxwellian_pos (u := 0) one_pos one_pos v).ne')
  have hMpos : 0 < standardMaxwellian d v := globalMaxwellian_pos (u := 0) one_pos one_pos v
  have h4 : (1 + ‖v‖) ^ 4 ≤ 4 * (1 + ‖v‖ ^ 2) ^ 2 := by
    have h1 : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖v‖ - 1)]
    calc (1 + ‖v‖) ^ 4 = ((1 + ‖v‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (1 + ‖v‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 * (1 + ‖v‖ ^ 2) ^ 2 := by ring
  rw [abs_div, abs_mul, abs_of_pos hMpos, div_le_iff₀ hMpos]
  calc |guoBasis d j v| * |guoBasis d k v|
      ≤ (Cj * (1 + ‖v‖) ^ 2 * Real.sqrt (standardMaxwellian d v)) *
          (Ck * (1 + ‖v‖) ^ 2 * Real.sqrt (standardMaxwellian d v)) :=
        mul_le_mul (hCj v) (hCk v) (abs_nonneg _) (by positivity)
    _ = Cj * Ck * (1 + ‖v‖) ^ 4 *
          (Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d v)) := by ring
    _ = Cj * Ck * (1 + ‖v‖) ^ 4 * standardMaxwellian d v := by
        rw [Real.mul_self_sqrt hMpos.le]
    _ ≤ Cj * Ck * (4 * (1 + ‖v‖ ^ 2) ^ 2) * standardMaxwellian d v := by gcongr
    _ = 4 * Cj * Ck * (1 + ‖v‖ ^ 2) ^ 2 * standardMaxwellian d v := by ring

private lemma eq_zero_ae_of_ortho_guoBasis_and_L_zero {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h)
    (h0 : (∫ v, guoLinearL d γ b h v * h v) = 0)
    (horth : ∀ j : Fin (d + 2), (∫ v, h v * guoBasis d j v) = 0) :
    h =ᵐ[volume] 0 := by
  obtain ⟨a, c, β, hae⟩ := eq_macroProj_of_integral_guoLinearL_mul_self_eq_zero hd hγ₀ hγ₁ hb hh h0
  let coeff : Fin (d + 2) → ℝ := fun j ↦
    if hj0 : j.1 = 0 then a + c * d
    else if hjd : j.1 ≤ d then β ⟨j.1 - 1, by omega⟩
    else c * Real.sqrt (2 * d)
  have hsum_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      (a + inner ℝ β v + c * ‖v‖ ^ 2) * Real.sqrt (standardMaxwellian d v) =
        ∑ j : Fin (d + 2), coeff j * guoBasis d j v := fun v ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hc0 : coeff 0 = a + c * d := by simp [coeff]
    have hfin_last : Fin.succ (Fin.last d) = (⟨d + 1, by omega⟩ : Fin (d + 2)) := by
      ext; simp
    have hclast : coeff ⟨d + 1, by omega⟩ = c * Real.sqrt (2 * d) := by
      simp [coeff, show ¬(d + 1 ≤ d) by omega]
    have hmid : (∑ k : Fin d, coeff (Fin.succ (Fin.castSucc k)) *
        guoBasis d (Fin.succ (Fin.castSucc k)) v) =
        inner ℝ β v * Real.sqrt (standardMaxwellian d v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsuc : Fin.succ (Fin.castSucc k) = (⟨k.1 + 1, by omega⟩ : Fin (d + 2)) := by
        ext; simp
      rw [hsuc]
      have hck : coeff ⟨k.1 + 1, by omega⟩ = β k := by simp [coeff]
      rw [hck, guoBasis_coord]
      ring
    rw [hc0, guoBasis_zero, hfin_last, hclast, guoBasis_energy, hmid]
    have hd_pos : (0 : ℝ) < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hd_pos.ne']
    ring
  have hae_sum : h =ᵐ[volume] fun v ↦ ∑ j : Fin (d + 2), coeff j * guoBasis d j v := by
    filter_upwards [hae] with v hv
    rw [hv, hsum_eq v]
  have hcoeff0 : ∀ k : Fin (d + 2), coeff k = 0 := fun k ↦ by
    have hmul_ae : (fun v ↦ h v * guoBasis d k v) =ᵐ[volume]
        fun v ↦ ∑ j : Fin (d + 2), coeff j * (guoBasis d j v * guoBasis d k v) := by
      filter_upwards [hae_sum] with v hv
      rw [hv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_term : ∀ j : Fin (d + 2),
        Integrable (fun v ↦ coeff j * (guoBasis d j v * guoBasis d k v)) volume := fun j ↦
      (integrable_guoBasis_mul_guoBasis d j k).const_mul (coeff j)
    have hsum_int : (∫ v, ∑ j : Fin (d + 2), coeff j * (guoBasis d j v * guoBasis d k v)) =
        ∑ j : Fin (d + 2), coeff j * ∫ v, guoBasis d j v * guoBasis d k v := by
      have hind : ∀ s : Finset (Fin (d + 2)),
          Integrable (fun v ↦ ∑ j ∈ s, coeff j * (guoBasis d j v * guoBasis d k v)) volume ∧
          (∫ v, ∑ j ∈ s, coeff j * (guoBasis d j v * guoBasis d k v)) =
            ∑ j ∈ s, coeff j * ∫ v, guoBasis d j v * guoBasis d k v := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert a s has ih =>
          have ha_int := hint_term a
          have hsum_eq' : (fun v ↦ ∑ j ∈ insert a s, coeff j * (guoBasis d j v * guoBasis d k v)) =
              fun v ↦ coeff a * (guoBasis d a v * guoBasis d k v) +
                ∑ j ∈ s, coeff j * (guoBasis d j v * guoBasis d k v) :=
            funext fun v ↦ Finset.sum_insert has
          rw [hsum_eq']
          refine ⟨ha_int.add ih.1, ?_⟩
          rw [integral_add ha_int ih.1, integral_const_mul, ih.2, Finset.sum_insert has]
      exact (hind Finset.univ).2
    have hk_eq := horth k
    rw [integral_congr_ae hmul_ae, hsum_int] at hk_eq
    simp_rw [integral_guoBasis_mul_eq hd _ k] at hk_eq
    simpa using hk_eq
  filter_upwards [hae_sum] with v hv
  simp [hv, hcoeff0]

end LinearizedNullspace

/-! ### Section 4: Hilbert-Space Spectral Gap and Coercivity of $L$ -/

section SpectralGap

/-- Elementary Hilbert-space inequality $\lVert A x \rVert^2 \le \lVert A \rVert \langle A x, x
\rangle$ for any bounded symmetric positive semidefinite operator $A$. -/
lemma norm_sq_le_opNorm_mul_inner_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H →L[ℝ] H) (hSymm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hNonneg : ∀ x, 0 ≤ ⟪A x, x⟫) (x : H) :
    ‖A x‖ ^ 2 ≤ ‖A‖ * ⟪A x, x⟫ := by
  by_cases hAx : A x = 0
  · simp [hAx]
  · have hpos : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAx)
    have hquad : ∀ t : ℝ, 0 ≤ ⟪A x, x⟫ + 2 * t * ‖A x‖ ^ 2 + t ^ 2 * ⟪A (A x), A x⟫ := fun t ↦ by
      have h := hNonneg (x + t • A x)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
        at h
      have h1 : ⟪A (A x), x⟫ = ⟪A x, A x⟫ := hSymm (A x) x
      have h2 : ⟪A x, A x⟫ = ‖A x‖ ^ 2 := real_inner_self_eq_norm_sq _
      rw [h1, h2] at h
      have hsqt : t * (t * ⟪A (A x), A x⟫) = t ^ 2 * ⟪A (A x), A x⟫ := by ring
      linarith [h, hsqt]
    have hdisc : (‖A x‖ ^ 2) ^ 2 ≤ ⟪A x, x⟫ * ⟪A (A x), A x⟫ := by
      have hA2_nn : 0 ≤ ⟪A (A x), A x⟫ := hNonneg (A x)
      rcases eq_or_lt_of_le hA2_nn with h0 | hA2_pos
      · by_contra hlt
        have h' : ⟪A x, x⟫ * ⟪A (A x), A x⟫ < (‖A x‖ ^ 2) ^ 2 := lt_of_not_ge hlt
        rw [← h0, mul_zero] at h'
        have hq := hquad (-(⟪A x, x⟫ + 1) / (2 * ‖A x‖ ^ 2))
        rw [← h0, mul_zero, add_zero] at hq
        have heq : 2 * (-(⟪A x, x⟫ + 1) / (2 * ‖A x‖ ^ 2)) * ‖A x‖ ^ 2 = -(⟪A x, x⟫ + 1) := by
          field_simp [hpos.ne']
        linarith
      · have hq := hquad (-‖A x‖ ^ 2 / ⟪A (A x), A x⟫)
        have hcalc : (⟪A x, x⟫ + 2 * (-‖A x‖ ^ 2 / ⟪A (A x), A x⟫) * ‖A x‖ ^ 2 +
            (-‖A x‖ ^ 2 / ⟪A (A x), A x⟫) ^ 2 * ⟪A (A x), A x⟫) * ⟪A (A x), A x⟫ =
            ⟪A x, x⟫ * ⟪A (A x), A x⟫ - (‖A x‖ ^ 2) ^ 2 := by
          field_simp [hA2_pos.ne']; ring
        have hmul_nn : 0 ≤ ⟪A x, x⟫ * ⟪A (A x), A x⟫ - (‖A x‖ ^ 2) ^ 2 := by
          rw [← hcalc]
          exact mul_nonneg hq hA2_pos.le
        linarith
    have hA_bd : ⟪A (A x), A x⟫ ≤ ‖A‖ * ‖A x‖ ^ 2 := by
      calc ⟪A (A x), A x⟫ ≤ ‖A (A x)‖ * ‖A x‖ := real_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖A x‖) * ‖A x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm (A x)) (norm_nonneg _)
        _ = ‖A‖ * ‖A x‖ ^ 2 := by ring
    have hprod_le : (‖A x‖ ^ 2) ^ 2 ≤ (‖A‖ * ⟪A x, x⟫) * ‖A x‖ ^ 2 := by
      calc (‖A x‖ ^ 2) ^ 2 ≤ ⟪A x, x⟫ * ⟪A (A x), A x⟫ := hdisc
        _ ≤ ⟪A x, x⟫ * (‖A‖ * ‖A x‖ ^ 2) := mul_le_mul_of_nonneg_left hA_bd (hNonneg x)
        _ = (‖A‖ * ⟪A x, x⟫) * ‖A x‖ ^ 2 := by ring
    rw [sq (‖A x‖ ^ 2)] at hprod_le
    exact le_of_mul_le_mul_right hprod_le hpos

private lemma memLp_invSqrtNuBasis {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (j : Fin (d + 2)) :
    MemLp (fun v ↦ invSqrtNu d γ b v * guoBasis d j v) 2 volume := by
  obtain ⟨Cν, hCν, hnu⟩ := exists_invSqrtNu_le hd hγ₀ hγ₁ hb
  have hm : AEStronglyMeasurable (fun v ↦ invSqrtNu d γ b v * guoBasis d j v) volume :=
    ((measurable_invSqrtNu hγ₀ hγ₁ b).mul (measurable_guoBasis d j)).aestronglyMeasurable
  have hsq : Integrable (fun v ↦ (invSqrtNu d γ b v * guoBasis d j v) ^ 2) volume := by
    have hint_j : Integrable (fun v ↦ (guoBasis d j v) ^ 2) volume :=
      (integrable_guoBasis_mul_guoBasis d j j).congr (.of_forall fun v ↦ (sq _).symm)
    refine (hint_j.const_mul (Cν ^ 2)).mono' (hm.pow 2) (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have h1 : (invSqrtNu d γ b v) ^ 2 ≤ Cν ^ 2 :=
      pow_le_pow_left₀ (invSqrtNu_nonneg _ _ _ _) (hnu v) 2
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _) |>.trans_eq (by ring)
  exact (memLp_two_iff_integrable_sq hm).mpr hsq

private noncomputable def invSqrtNuBasis {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (j : Fin (d + 2)) :
    EuclideanSpace ℝ (Fin d) →₂[volume] ℝ :=
  (memLp_invSqrtNuBasis hd hγ₀ hγ₁ hb j).toLp _

private lemma invSqrtNuBasis_apply_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (j : Fin (d + 2)) :
    (invSqrtNuBasis hd hγ₀ hγ₁ hb j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ invSqrtNu d γ b v * guoBasis d j v :=
  MemLp.coeFn_toLp (memLp_invSqrtNuBasis hd hγ₀ hγ₁ hb j)

private lemma inner_sub_guoLinearKTilde_eq_integral_guoLinearL {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) :
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ invSqrtNu d γ b v * f v
    ⟪f, f⟫ - ⟪guoLinearKTilde hd hγ₀ hγ₁ hb f, f⟫ = ∫ v, guoLinearL d γ b h v * h v := by
  intro h
  have hh_nu : guoNuMem d γ b h := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
  have hnorm_sq : ⟪f, f⟫ = ∫ v, guoCollisionFreq d γ b v * (h v) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← integral_sq_coe_l2 f]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [h]
    rw [mul_pow, invSqrtNu_sq hd hγ₀ hγ₁ hb v]
    have hnu_pos : 0 < guoCollisionFreq d γ b v := by
      have hsq : (invSqrtNu d γ b v) ^ 2 = (guoCollisionFreq d γ b v)⁻¹ :=
        invSqrtNu_sq hd hγ₀ hγ₁ hb v
      have hip : 0 < (guoCollisionFreq d γ b v)⁻¹ := by
        rw [← hsq]; exact sq_pos_of_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v)
      exact inv_pos.mp hip
    field_simp [hnu_pos.ne']
  have hK_eq : ⟪guoLinearKTilde hd hγ₀ hγ₁ hb f, f⟫ = ∫ v, guoLinearK d γ b h v * h v := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [guoLinearKTilde_apply_ae hd hγ₀ hγ₁ hb f] with v hv
    simp only [RCLike.inner_apply, conj_trivial, hv, h]
    ring
  obtain ⟨_, _, hK_le⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
  obtain ⟨hmK, hintK, _⟩ := hK_le hh_nu
  have iK := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hmK hintK hh_nu).1
  have heqL : (fun v ↦ guoLinearL d γ b h v * h v) =
      fun v ↦ guoCollisionFreq d γ b v * (h v) ^ 2 - guoLinearK d γ b h v * h v := by
    ext v
    simp only [guoLinearL_def]
    ring
  rw [hnorm_sq, hK_eq, heqL, integral_sub hh_nu.2 iK]

private theorem exists_guoSpectralGap_l2 {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ,
      (∀ j : Fin (d + 2), ⟪f, invSqrtNuBasis hd hγ₀ hγ₁ hb j⟫ = 0) →
      c₀ * ‖f‖ ^ 2 ≤ ⟪f, f⟫ - ⟪guoLinearKTilde hd hγ₀ hγ₁ hb f, f⟫ := by
  let KTilde := guoLinearKTilde hd hγ₀ hγ₁ hb
  let A : (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →₂[volume] ℝ) := ContinuousLinearMap.id ℝ _ - KTilde
  have hA_symm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y ↦ by
    simp only [A, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right]
    rw [isSymm_guoLinearKTilde hd hγ₀ hγ₁ hb x y]
  have hA_nonneg : ∀ x, 0 ≤ ⟪A x, x⟫ := fun x ↦ by
    simp only [A, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left]
    rw [inner_sub_guoLinearKTilde_eq_integral_guoLinearL hd hγ₀ hγ₁ hb x]
    exact integral_guoLinearL_mul_self_nonneg hd hγ₀ hγ₁ hb
      (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb x).1
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ,
      ‖f‖ = 1 ∧ (∀ j : Fin (d + 2), ⟪f, invSqrtNuBasis hd hγ₀ hγ₁ hb j⟫ = 0) ∧
      ⟪A f, f⟫ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨g, hg_orth, hg_lt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_right, map_zero,
        inner_zero_left, sub_self] at hg_lt
      exact (lt_irrefl (0 : ℝ)) hg_lt
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ := (‖g‖⁻¹) • g
    refine ⟨f, ?_, ?_, ?_⟩
    · simp [f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn.le), inv_mul_cancel₀ hgn.ne']
    · intro j
      dsimp only [f]
      rw [inner_smul_left, conj_trivial, hg_orth j, mul_zero]
    · have hA_eq : ⟪A f, f⟫ = (‖g‖ ^ 2)⁻¹ * (⟪g, g⟫ - ⟪KTilde g, g⟫) := by
        simp only [f, A, sub_apply, ContinuousLinearMap.id_apply,
          map_smul, inner_smul_left, inner_smul_right, conj_trivial, inner_sub_left]
        ring
      rw [hA_eq, inv_mul_lt_iff₀ (sq_pos_of_pos hgn)]
      linarith
  choose fn hfn_norm hfn_orth hfn_lt using hex
  have hAfn_tendsto : Tendsto (fun n ↦ A (fn n)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp_rw [sub_zero]
    have hsq_le : ∀ n : ℕ, ‖A (fn n)‖ ^ 2 ≤ ‖A‖ / ((n : ℝ) + 1) := fun n ↦ by
      calc ‖A (fn n)‖ ^ 2 ≤ ‖A‖ * ⟪A (fn n), fn n⟫ :=
            norm_sq_le_opNorm_mul_inner_of_nonneg A hA_symm hA_nonneg (fn n)
        _ ≤ ‖A‖ * (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hfn_lt n).le (norm_nonneg A)
        _ = ‖A‖ / ((n : ℝ) + 1) := by ring
    have hlim_bd : Tendsto (fun n : ℕ ↦ Real.sqrt (‖A‖ / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ‖A‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 (‖A‖ * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h0
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (‖A‖ * (1 / ((n : ℝ) + 1))))
          atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h0
      rw [Real.sqrt_zero] at hsq
      exact hsq.congr fun n ↦ by congr 1; ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_bd
    exact Real.le_sqrt_of_sq_le (hsq_le n)
  have hK_cpt : IsCompact (closure (KTilde '' Metric.closedBall 0 1)) :=
    (isCompactOperator_guoLinearKTilde hd hγ₀ hγ₁ hb).isCompact_closure_image_closedBall 1
  have hK_mem : ∀ n : ℕ, KTilde (fn n) ∈ closure (KTilde '' Metric.closedBall 0 1) := fun n ↦
    subset_closure ⟨fn n, by simp [Metric.mem_closedBall, hfn_norm n], rfl⟩
  obtain ⟨w, _, s, hs_strict, hs_tend⟩ := hK_cpt.tendsto_subseq hK_mem
  have hfn_sub_tend : Tendsto (fun k ↦ fn (s k)) atTop (𝓝 w) := by
    have heq : (fun k ↦ fn (s k)) = fun k ↦ A (fn (s k)) + KTilde (fn (s k)) := funext fun k ↦ by
      simp [A]
    rw [heq, show w = 0 + w by rw [zero_add]]
    exact (hAfn_tendsto.comp hs_strict.tendsto_atTop).add hs_tend
  have hw_norm : ‖w‖ = 1 := by
    have hlim_n : Tendsto (fun k ↦ ‖fn (s k)‖) atTop (𝓝 ‖w‖) :=
      continuous_norm.continuousAt.tendsto.comp hfn_sub_tend
    have hconst : Tendsto (fun k : ℕ ↦ ‖fn (s k)‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k ↦ (hfn_norm (s k)).symm
    exact tendsto_nhds_unique hlim_n hconst
  have hw_orth : ∀ j : Fin (d + 2), ⟪w, invSqrtNuBasis hd hγ₀ hγ₁ hb j⟫ = 0 := fun j ↦ by
    have hlim : Tendsto (fun k ↦ ⟪fn (s k), invSqrtNuBasis hd hγ₀ hγ₁ hb j⟫) atTop
        (𝓝 ⟪w, invSqrtNuBasis hd hγ₀ hγ₁ hb j⟫) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hfn_sub_tend
    have hconst : Tendsto (fun k : ℕ ↦ ⟪fn (s k), invSqrtNuBasis hd hγ₀ hγ₁ hb j⟫) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hfn_orth (s k) j).symm
    exact tendsto_nhds_unique hlim hconst
  have hw_A : ⟪A w, w⟫ = 0 := by
    have hlim : Tendsto (fun k ↦ ⟪A (fn (s k)), fn (s k)⟫) atTop (𝓝 ⟪A w, w⟫) :=
      ((A.continuous.inner continuous_id).continuousAt.tendsto.comp hfn_sub_tend)
    have h0 : Tendsto (fun k ↦ ⟪A (fn (s k)), fn (s k)⟫) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ hA_nonneg (fn (s k))) (fun k ↦ (hfn_lt (s k)).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hs_strict.tendsto_atTop
    exact tendsto_nhds_unique hlim h0
  let hw_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ invSqrtNu d γ b v * w v
  have hw_nu : guoNuMem d γ b hw_fun := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb w).1
  have hw_L0 : (∫ v, guoLinearL d γ b hw_fun v * hw_fun v) = 0 := by
    have heq := inner_sub_guoLinearKTilde_eq_integral_guoLinearL hd hγ₀ hγ₁ hb w
    have hAw : ⟪A w, w⟫ = ⟪w, w⟫ - ⟪KTilde w, w⟫ := by
      simp [A, inner_sub_left]
    rw [← heq, ← hAw, hw_A]
  have hw_orth_fun : ∀ j : Fin (d + 2), (∫ v, hw_fun v * guoBasis d j v) = 0 := fun j ↦ by
    have hinner : (∫ v, hw_fun v * guoBasis d j v) = ⟪w, invSqrtNuBasis hd hγ₀ hγ₁ hb j⟫ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [invSqrtNuBasis_apply_ae hd hγ₀ hγ₁ hb j] with v hv
      simp only [RCLike.inner_apply, conj_trivial, hv, hw_fun]
      ring
    rw [hinner, hw_orth j]
  have hw_ae0 := eq_zero_ae_of_ortho_guoBasis_and_L_zero hd hγ₀ hγ₁ hb hw_nu hw_L0 hw_orth_fun
  have hw0 : (w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hw_ae0] with v hv
    dsimp only [hw_fun, Pi.zero_apply] at hv ⊢
    rcases mul_eq_zero.mp hv with hnu0 | hwv0
    · exact absurd hnu0 (invSqrtNu_pos hd hγ₀ hγ₁ hb v).ne'
    · exact hwv0
  have hw_eq0 : w = 0 := Lp.ext (hw0.trans (Lp.coeFn_zero ℝ 2 volume).symm)
  rw [hw_eq0, norm_zero] at hw_norm
  norm_num at hw_norm

private lemma guoLinearL_congr_ae {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₁ : guoNuMem d γ b h₁) (hh₂ : guoNuMem d γ b h₂) (hae : h₁ =ᵐ[volume] h₂) :
    guoLinearL d γ b h₁ =ᵐ[volume] guoLinearL d γ b h₂ := by
  let δ : EuclideanSpace ℝ (Fin d) → ℝ := h₁ - h₂
  have hδ_zero : δ =ᵐ[volume] 0 := hae.mono fun v hv ↦ by
    dsimp only [δ, Pi.sub_apply, Pi.zero_apply]
    linarith
  have hδ_nu : guoNuMem d γ b δ := hh₁.sub hd hγ₀ hγ₁ hb hh₂
  have hδ_nsq : guoNuNormSq d γ b δ = 0 := by
    rw [guoNuNormSq_def]
    refine integral_eq_zero_of_ae (hδ_zero.mono fun v hv ↦ ?_)
    dsimp only [Pi.zero_apply] at hv ⊢
    rw [hv, sq, mul_zero, mul_zero]
  obtain ⟨C, _, hK_le⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
  obtain ⟨_, hintK, hbdK⟩ := hK_le hδ_nu
  have hint0 : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b δ v) ^ 2) = 0 := by
    refine le_antisymm (hbdK.trans_eq (by rw [hδ_nsq, mul_zero])) (integral_nonneg fun v ↦ ?_)
    rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun v ↦ by
    rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)) hintK).mp hint0
  have hKδ : guoLinearK d γ b δ =ᵐ[volume] 0 := hae0.mono fun v hv ↦ by
    dsimp only [Pi.zero_apply] at hv ⊢
    have hip : 0 < (guoCollisionFreq d γ b v)⁻¹ := by
      rw [← invSqrtNu_sq hd hγ₀ hγ₁ hb v]
      exact sq_pos_of_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v)
    rcases mul_eq_zero.mp hv with h1 | h2
    · exact absurd h1 hip.ne'
    · exact sq_eq_zero_iff.mp h2
  have hLδ : guoLinearL d γ b δ =ᵐ[volume] 0 := by
    filter_upwards [hδ_zero, hKδ] with v hv1 hv2
    simp only [guoLinearL_def, Pi.zero_apply] at hv1 hv2 ⊢
    rw [hv1, hv2, mul_zero, sub_zero]
  have hsplit : h₁ = h₂ + δ := funext fun v ↦ by dsimp only [δ, Pi.add_apply, Pi.sub_apply]; ring
  filter_upwards [guoLinearL_add_ae hd hγ₀ hγ₁ hb hh₂ hδ_nu, hLδ] with v hv1 hv2
  dsimp only [Pi.zero_apply] at hv2
  rw [hsplit, hv1, hv2, add_zero]

/-- Macroscopic coercivity (spectral gap) of the linearized Boltzmann operator $L = \nu - K$:
there exists $\lambda_0 > 0$ depending only on $(d, \gamma, b)$ such that
$\langle L h, h \rangle_{L^2} \ge \lambda_0 \int_{\mathbb{R}^d} \nu(v)\,(h - P h)^2\, dv$
for every $h \in L^2_\nu(\mathbb{R}^d)$. -/
theorem exists_guoSpectralGap {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      c₀ * guoNuNormSq d γ b (h - guoMacroProj d h) ≤ ∫ v, guoLinearL d γ b h v * h v := by
  obtain ⟨c₀, hc₀, hgap⟩ := exists_guoSpectralGap_l2 hd hγ₀ hγ₁ hb
  refine ⟨c₀, hc₀, fun {h} hh ↦ ?_⟩
  let P := guoMacroProj d h
  let g := h - P
  have hP_nu : guoNuMem d γ b P := guoNuMem_guoMacroProj hd hγ₀ hγ₁ hb h
  have hg_nu : guoNuMem d γ b g := hh.sub hd hγ₀ hγ₁ hb hP_nu
  have hg_orth : ∀ j : Fin (d + 2), (∫ v, g v * guoBasis d j v) = 0 := fun j ↦ by
    have hh_l2 : Integrable (fun v ↦ (h v) ^ 2) volume := hh.mem_l2 hd hγ₀ hγ₁ hb
    have hP_l2 : Integrable (fun v ↦ (P v) ^ 2) volume := hP_nu.mem_l2 hd hγ₀ hγ₁ hb
    have hj_l2 : Integrable (fun v ↦ (guoBasis d j v) ^ 2) volume :=
      (integrable_guoBasis_mul_guoBasis d j j).congr (.of_forall fun v ↦ (sq _).symm)
    have ihj : Integrable (fun v ↦ h v * guoBasis d j v) volume := by
      refine (hh_l2.add hj_l2).mono' (hh.1.mul (measurable_guoBasis d j).aestronglyMeasurable)
        (.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|h v| - |guoBasis d j v|), sq_abs (h v), sq_abs (guoBasis d j v)]
    have iPj : Integrable (fun v ↦ P v * guoBasis d j v) volume := by
      refine (hP_l2.add hj_l2).mono' (hP_nu.1.mul (measurable_guoBasis d j).aestronglyMeasurable)
        (.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|P v| - |guoBasis d j v|), sq_abs (P v), sq_abs (guoBasis d j v)]
    have hsplit : (fun v ↦ g v * guoBasis d j v) =
        fun v ↦ h v * guoBasis d j v - P v * guoBasis d j v := funext fun v ↦ by
      dsimp only [g, Pi.sub_apply]; ring
    rw [hsplit, integral_sub ihj iPj, integral_guoMacroProj_mul_guoBasis hd h j, sub_self]
  have hmem_f : MemLp (fun v ↦ Real.sqrt (guoCollisionFreq d γ b v) * g v) 2 volume := by
    have hm_nu : Measurable (guoCollisionFreq d γ b) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
    have hm : AEStronglyMeasurable
        (fun v ↦ Real.sqrt (guoCollisionFreq d γ b v) * g v) volume :=
      (hm_nu.sqrt.aestronglyMeasurable).mul hg_nu.1
    have hsq : Integrable
        (fun v ↦ (Real.sqrt (guoCollisionFreq d γ b v) * g v) ^ 2) volume := by
      refine hg_nu.2.congr (.of_forall fun v ↦ ?_)
      have hnu_pos : 0 < guoCollisionFreq d γ b v := by
        have hsq := invSqrtNu_sq hd hγ₀ hγ₁ hb v
        have hip : 0 < (guoCollisionFreq d γ b v)⁻¹ := by
          rw [← hsq]; exact sq_pos_of_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v)
        exact inv_pos.mp hip
      dsimp only
      rw [mul_pow, Real.sq_sqrt hnu_pos.le]
    exact (memLp_two_iff_integrable_sq hm).mpr hsq
  let f : EuclideanSpace ℝ (Fin d) →₂[volume] ℝ := hmem_f.toLp _
  have hf_ae : (⇑f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ Real.sqrt (guoCollisionFreq d γ b v) * g v :=
    MemLp.coeFn_toLp hmem_f
  have hinv_sqrt_mul : ∀ v, invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v) = 1 :=
    fun v ↦ by
      have hsq := invSqrtNu_sq hd hγ₀ hγ₁ hb v
      have hip_pos : 0 < (guoCollisionFreq d γ b v)⁻¹ := by
        rw [← hsq]; exact sq_pos_of_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v)
      have hnu_pos : 0 < guoCollisionFreq d γ b v := inv_pos.mp hip_pos
      have hprod_pos : 0 < invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v) :=
        mul_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v) (Real.sqrt_pos.mpr hnu_pos)
      have hsq1 : (invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v)) ^ 2 = 1 := by
        rw [mul_pow, hsq, Real.sq_sqrt hnu_pos.le, inv_mul_cancel₀ hnu_pos.ne']
      nlinarith
  have hf_orth : ∀ j : Fin (d + 2), ⟪f, invSqrtNuBasis hd hγ₀ hγ₁ hb j⟫ = 0 := fun j ↦ by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun v ↦ ⟪f v, invSqrtNuBasis hd hγ₀ hγ₁ hb j v⟫) =ᵐ[volume]
        fun v ↦ g v * guoBasis d j v := by
      filter_upwards [hf_ae, invSqrtNuBasis_apply_ae hd hγ₀ hγ₁ hb j] with v hfv hjv
      simp only [RCLike.inner_apply, conj_trivial, hfv, hjv]
      calc (invSqrtNu d γ b v * guoBasis d j v) *
            (Real.sqrt (guoCollisionFreq d γ b v) * g v)
          = (invSqrtNu d γ b v * Real.sqrt (guoCollisionFreq d γ b v)) *
              (g v * guoBasis d j v) := by ring
        _ = g v * guoBasis d j v := by rw [hinv_sqrt_mul v, one_mul]
    rw [integral_congr_ae hae, hg_orth j]
  have hf_norm_sq : ‖f‖ ^ 2 = guoNuNormSq d γ b g := by
    rw [← integral_sq_coe_l2 f, guoNuNormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with v hv
    have hnu_pos : 0 < guoCollisionFreq d γ b v := by
      have hsq := invSqrtNu_sq hd hγ₀ hγ₁ hb v
      have hip : 0 < (guoCollisionFreq d γ b v)⁻¹ := by
        rw [← hsq]; exact sq_pos_of_pos (invSqrtNu_pos hd hγ₀ hγ₁ hb v)
      exact inv_pos.mp hip
    rw [hv, mul_pow, Real.sq_sqrt hnu_pos.le]
  have hf_L : ⟪f, f⟫ - ⟪guoLinearKTilde hd hγ₀ hγ₁ hb f, f⟫ =
      ∫ v, guoLinearL d γ b g v * g v := by
    rw [inner_sub_guoLinearKTilde_eq_integral_guoLinearL hd hγ₀ hγ₁ hb f]
    let gf : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ invSqrtNu d γ b v * f v
    have hgf_nu : guoNuMem d γ b gf := (guoNuMem_invSqrtNu_mul hd hγ₀ hγ₁ hb f).1
    have hgf_ae : gf =ᵐ[volume] g := by
      filter_upwards [hf_ae] with v hv
      dsimp only [gf]
      rw [hv, ← mul_assoc, hinv_sqrt_mul v, one_mul]
    have hLg := guoLinearL_congr_ae hd hγ₀ hγ₁ hb hgf_nu hg_nu hgf_ae
    refine integral_congr_ae ?_
    filter_upwards [hLg, hgf_ae] with v hv1 hv2
    dsimp only [gf] at hv2
    rw [hv1, hv2]
  have hL_eq : (∫ v, guoLinearL d γ b g v * g v) = ∫ v, guoLinearL d γ b h v * h v := by
    have hh_eq : h = g + P := funext fun v ↦ by dsimp only [g, Pi.add_apply, Pi.sub_apply]; ring
    have hLP0 : guoLinearL d γ b P =ᵐ[volume] 0 := guoLinearL_guoMacroProj_ae_zero hd hγ₀ hγ₁ hb h
    have hLh_ae : guoLinearL d γ b h =ᵐ[volume] guoLinearL d γ b g := by
      rw [hh_eq]
      filter_upwards [guoLinearL_add_ae hd hγ₀ hγ₁ hb hg_nu hP_nu, hLP0] with v hv1 hv2
      rw [hv1, hv2, Pi.zero_apply, add_zero]
    have hLg_mul_P : (∫ v, guoLinearL d γ b g v * P v) = 0 := by
      rw [integral_guoLinearL_mul_eq hd hγ₀ hγ₁ hb hg_nu hP_nu]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hLP0] with v hv
      rw [hv, Pi.zero_apply, mul_zero]
    obtain ⟨_, _, hL_bd⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
    have iLg_g : Integrable (fun v ↦ guoLinearL d γ b g v * g v) volume := by
      obtain ⟨hmg, hintg, _⟩ := hL_bd hg_nu
      have iKg := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hmg hintg hg_nu).1
      have heq : (fun v ↦ guoLinearL d γ b g v * g v) =
          fun v ↦ guoCollisionFreq d γ b v * (g v) ^ 2 - guoLinearK d γ b g v * g v := by
        ext v; simp only [guoLinearL_def]; ring
      rw [heq]; exact hg_nu.2.sub iKg
    have iLg_P : Integrable (fun v ↦ guoLinearL d γ b g v * P v) volume := by
      obtain ⟨hmg, hintg, _⟩ := hL_bd hg_nu
      have iKP := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hmg hintg hP_nu).1
      have inuP := hg_nu.integrable_mul_nu hd hγ₀ hγ₁ hb hP_nu
      have heq : (fun v ↦ guoLinearL d γ b g v * P v) =
          fun v ↦ guoCollisionFreq d γ b v * g v * P v - guoLinearK d γ b g v * P v := by
        ext v; simp only [guoLinearL_def]; ring
      rw [heq]; exact inuP.sub iKP
    have hmul_ae : (fun v ↦ guoLinearL d γ b h v * h v) =ᵐ[volume]
        fun v ↦ guoLinearL d γ b g v * g v + guoLinearL d γ b g v * P v := by
      filter_upwards [hLh_ae] with v hv
      rw [hv, hh_eq]
      dsimp only [Pi.add_apply]
      ring
    rw [integral_congr_ae hmul_ae, integral_add iLg_g iLg_P, hLg_mul_P, add_zero]
  have hmain := hgap f hf_orth
  rw [hf_norm_sq, hf_L, hL_eq] at hmain
  exact hmain

end SpectralGap

end MeasureTheory
