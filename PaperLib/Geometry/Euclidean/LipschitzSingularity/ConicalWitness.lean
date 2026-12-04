module

public import PaperLib.Geometry.Euclidean.LipschitzSingularity.FastCycleWitness

import PaperLib.Topology.Dimension.EuclideanDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# Concrete Witnesses for Contracting Flows, Inner Equivalence, and Conicality

Positive and negative `[Nontrivial]` witnesses in `EuclideanSpace ℝ (Fin 3)` for
`HasLinkContractingFlow`, `IsInnerBiLipschitzArcEquiv`, `IsInnerMetricallyConicalTo`, and
`IsInnerMetricallyConical`.

## Main declarations

- `unitCircle3D`: upper hemisphere circle on `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` generating
  `unitCone3D`.
- `unitCircle3D_def`, `mem_unitCircle3D_iff`: definitional equality and membership equivalence for
  `unitCircle3D`.
- `hasLinkContractingFlow_unitCone3D`, `not_hasLinkContractingFlow_id_unitCone3D`: positive and
  negative `HasLinkContractingFlow` witnesses on `unitCone3D`.
- `isInnerBiLipschitzArcEquiv_refl_radialRay3D`,
  `not_isInnerBiLipschitzArcEquiv_quad_radialRay3D`: positive and negative
  `IsInnerBiLipschitzArcEquiv` witnesses.
- `isInnerMetricallyConicalTo_unitCone3D`, `not_isInnerMetricallyConicalTo_betaHorn_point`:
  positive and negative `IsInnerMetricallyConicalTo` witnesses.
- `isInnerMetricallyConical_unitCone3D`, `not_isInnerMetricallyConical_betaHorn`: unconditional
  (under standard Lean axioms) positive and negative `IsInnerMetricallyConical` witnesses.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal ENNReal unitInterval

namespace LipschitzSingularity

open PaperLib.LipschitzSingularity

/-! ### Positive and Negative Witnesses for Contracting Flows, Inner Equiv, and Conicality -/
section ConicalAndFlowWitnesses

/-- The upper hemisphere circle on the unit 2-sphere whose radial cone is `unitCone3D`. -/
def unitCircle3D : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {u | u.1 0 ^ 2 + u.1 1 ^ 2 = u.1 2 ^ 2 ∧ 0 ≤ u.1 2}

theorem unitCircle3D_def :
    unitCircle3D = {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      u.1 0 ^ 2 + u.1 1 ^ 2 = u.1 2 ^ 2 ∧ 0 ≤ u.1 2} := rfl

@[simp, grind =] theorem mem_unitCircle3D_iff {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    u ∈ unitCircle3D ↔ u.1 0 ^ 2 + u.1 1 ^ 2 = u.1 2 ^ 2 ∧ 0 ≤ u.1 2 := Iff.rfl

private lemma isClosed_unitCircle3D : IsClosed unitCircle3D :=
  (isClosed_eq
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val).pow 2 |>.add
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val).pow 2))
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).pow 2)).inter
    (isClosed_le continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val))

private lemma unitCircle3D_nonempty : unitCircle3D.Nonempty := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2]
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    change Real.sqrt (‖Real.sqrt 2 / 2‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖Real.sqrt 2 / 2‖ ^ 2) = 1
    simp only [Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero]
    have hsum : (Real.sqrt 2 / 2) ^ 2 + 0 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      linarith [show (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 4 by ring]
    rw [hsum, Real.sqrt_one]
  exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv⟩,
    ⟨by change (Real.sqrt 2 / 2) ^ 2 + 0 ^ 2 = (Real.sqrt 2 / 2) ^ 2; ring,
     by change (0 : ℝ) ≤ Real.sqrt 2 / 2; positivity⟩⟩

private lemma unitCone3D_eq_radialCone : unitCone3D = radialCone unitCircle3D := by
  ext p; rw [mem_unitCone3D_iff, mem_radialCone_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hxy, hp2⟩
    by_cases hp0 : p = 0
    · rcases unitCircle3D_nonempty with ⟨u, hu⟩
      exact ⟨u, hu, 0, le_rfl, by simp [hp0]⟩
    · have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnp.ne'])⟩
      refine ⟨u, ⟨?_, mul_nonneg (inv_nonneg.mpr hnp.le) hp2⟩, ‖p‖, hnp.le,
        smul_inv_smul₀ hnp.ne' p⟩
      have h0 : u.1 0 = ‖p‖⁻¹ * p 0 := rfl
      have h1 : u.1 1 = ‖p‖⁻¹ * p 1 := rfl
      have h2 : u.1 2 = ‖p‖⁻¹ * p 2 := rfl
      change u.1 0 ^ 2 + u.1 1 ^ 2 = u.1 2 ^ 2
      rw [h0, h1, h2]
      calc (‖p‖⁻¹ * p 0) ^ 2 + (‖p‖⁻¹ * p 1) ^ 2
          = ‖p‖⁻¹ ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
        _ = ‖p‖⁻¹ ^ 2 * p 2 ^ 2 := by rw [hxy]
        _ = (‖p‖⁻¹ * p 2) ^ 2 := by ring
  · rintro ⟨u, ⟨hxy, hu2⟩, r, hr, rfl⟩
    refine ⟨?_, mul_nonneg hr hu2⟩
    change (r * u.1 0) ^ 2 + (r * u.1 1) ^ 2 = (r * u.1 2) ^ 2
    calc (r * u.1 0) ^ 2 + (r * u.1 1) ^ 2
        = r ^ 2 * (u.1 0 ^ 2 + u.1 1 ^ 2) := by ring
      _ = r ^ 2 * u.1 2 ^ 2 := by rw [hxy]
      _ = (r * u.1 2) ^ 2 := by ring

/-- Positive `HasLinkContractingFlow` witness: radial scaling on `unitCone3D`. -/
theorem hasLinkContractingFlow_unitCone3D :
    HasLinkContractingFlow unitCone3D (fun y t ↦ (t : ℝ) • y) := by
  refine ⟨((continuous_subtype_val.comp continuous_snd).smul continuous_fst).continuousOn,
    fun y _ ↦ one_smul ℝ y, fun y _ ↦ zero_smul ℝ y, fun y hy t ↦ ?_, fun y _ t ↦ ?_⟩
  · rw [unitCone3D_eq_radialCone] at hy ⊢; exact smul_mem_radialCone t.2.1 hy
  · rw [norm_smul, Real.norm_of_nonneg t.2.1]

/-- Negative `HasLinkContractingFlow` witness: the stationary flow on `unitCone3D` fails the apex
condition at `0`. -/
theorem not_hasLinkContractingFlow_id_unitCone3D :
    ¬ HasLinkContractingFlow unitCone3D (fun y (_ : unitInterval) ↦ y) := by
  intro hflow
  have hy : WithLp.toLp 2 ![(1 : ℝ), 0, 1] ∈ unitCone3D := by simp [mem_unitCone3D_iff]
  have h0 := hflow.2.2.1 _ hy
  exact absurd (congrArg (· 2) h0) one_ne_zero

/-- Positive `IsInnerBiLipschitzArcEquiv` witness: the identity homeomorphism on the vertical ray
`radialCone {e₂}`. -/
theorem isInnerBiLipschitzArcEquiv_refl_radialRay3D :
    let e₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨WithLp.toLp 2 ![0, 0, 1], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Real.sqrt_one]⟩
    IsInnerBiLipschitzArcEquiv (Homeomorph.refl (radialCone ({e₂} : Set _))) := by
  intro e₂
  let R := radialCone ({e₂} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have hmemR {p : EuclideanSpace ℝ (Fin 3)} : p ∈ R ↔ p 0 = 0 ∧ p 1 = 0 ∧ 0 ≤ p 2 := by
    rw [mem_radialCone_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, r, hr, rfl⟩
      rw [mem_singleton_iff.mp hu]
      refine ⟨by simp [e₂], by simp [e₂], mul_nonneg hr (by simp [e₂])⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨e₂, mem_singleton _, p 2, h2, ?_⟩
      ext i; fin_cases i <;> simp [e₂, h0, h1]
  have hconvR : Convex ℝ R := by
    rintro x hx y hy a b ha hb _
    rcases hmemR.mp hx with ⟨hx0, hx1, hx2⟩
    rcases hmemR.mp hy with ⟨hy0, hy1, hy2⟩
    exact hmemR.mpr ⟨by simp [hx0, hy0], by simp [hx1, hy1],
      add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2)⟩
  have hpush : IsInnerLipschitzArcPush R R (Homeomorph.refl R) := by
    intro A hA γ hγ
    obtain ⟨_, δ, hδ, -, hmem⟩ := hγ
    let γ' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![0, 0, t]
    have hγ_eq {t : ℝ} (ht : t ∈ Icc 0 δ) : γ t = γ' t := by
      rcases hmemR.mp (hA (hmem t ht).1) with ⟨h0, h1, h2⟩
      have hn : ‖γ t‖ = t := (hmem t ht).2
      have hsq : ‖γ t‖ = Real.sqrt (‖γ t 0‖ ^ 2 + ‖γ t 1‖ ^ 2 + ‖γ t 2‖ ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      rw [h0, h1, norm_zero, zero_pow two_ne_zero, zero_add, zero_add, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq h2, hn] at hsq
      ext i; fin_cases i <;> simp [γ', h0, h1, hsq.symm]
    have hγ' : IsNormArcIn ((fun x : R ↦ (x : EuclideanSpace ℝ (Fin 3))) ''
        (Subtype.val ⁻¹' A)) γ' := by
      refine ⟨by ext i; fin_cases i <;> simp [γ'], δ, hδ, ?_, fun t ht ↦ ?_⟩
      · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const;
            exact continuous_const; exact continuous_id])).continuousOn
      · refine ⟨⟨⟨γ t, hA (hmem t ht).1⟩, (hmem t ht).1, by simp [hγ_eq ht]⟩, ?_⟩
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp [γ', Real.sqrt_sq ht.1]
    refine ⟨γ', hγ', ?_, 1, 1, one_pos, fun u hu v hv ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have htp : γ t ∈ R := hA (hmem t ⟨ht.1.le, ht.2.le⟩).1
      refine ⟨htp, ?_⟩
      have h1 : (Homeomorph.refl R ⟨γ t, htp⟩ : EuclideanSpace ℝ (Fin 3)) = γ t := rfl
      rw [h1, hγ_eq ⟨ht.1.le, ht.2.le⟩, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [γ', Real.sqrt_sq ht.1.le]
    · have huR : γ' u ∈ R := hmemR.mpr ⟨rfl, rfl, hu.1⟩
      have hvR : γ' v ∈ R := hmemR.mpr ⟨rfl, rfl, hv.1⟩
      rw [hconvR.innerEDistOn_eq_edist huR hvR, ENNReal.coe_one, one_mul,
        edist_dist, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, edist_dist,
        Real.dist_eq]
      simp [γ', Real.sqrt_sq_eq_abs]
  exact ⟨fun _ ↦ Iff.rfl, ⟨1, 1, one_pos, one_pos, fun _ _ ↦ ⟨by simp, by simp⟩⟩,
    ⟨1, 1, zero_lt_one, zero_lt_one, fun _ ↦ ⟨by simp, by simp⟩⟩, hpush, hpush⟩

/-- Negative `IsInnerBiLipschitzArcEquiv` witness: scaling `(0, 0, t) ↦ (0, 0, t^2)` on the
vertical ray `radialCone {e₂}` fails lower inner-Lipschitzness near `0`. -/
theorem not_isInnerBiLipschitzArcEquiv_quad_radialRay3D :
    ∃ (L : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (e : radialCone L ≃ₜ radialCone L),
      (∀ x : radialCone L,
        (e x : EuclideanSpace ℝ (Fin 3)) = 0 ↔ (x : EuclideanSpace ℝ (Fin 3)) = 0) ∧
      ¬ IsInnerBiLipschitzArcEquiv e := by
  let e₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_one]⟩
  let L : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := {e₂}
  have hmemL {p : EuclideanSpace ℝ (Fin 3)} : p ∈ radialCone L ↔ p 0 = 0 ∧ p 1 = 0 ∧ 0 ≤ p 2 := by
    rw [mem_radialCone_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, r, hr, rfl⟩
      rw [mem_singleton_iff.mp hu]
      refine ⟨by simp [e₂], by simp [e₂], mul_nonneg hr (by simp [e₂])⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨e₂, mem_singleton _, p 2, h2, ?_⟩
      ext i; fin_cases i <;> simp [e₂, h0, h1]
  have hsq_mem {p : radialCone L} :
      WithLp.toLp 2 ![0, 0, p.1 2 ^ 2] ∈ radialCone L :=
    hmemL.mpr ⟨rfl, rfl, sq_nonneg _⟩
  have hsqrt_mem {p : radialCone L} :
      WithLp.toLp 2 ![0, 0, Real.sqrt (p.1 2)] ∈ radialCone L :=
    hmemL.mpr ⟨rfl, rfl, Real.sqrt_nonneg _⟩
  let e : radialCone L ≃ₜ radialCone L :=
    { toFun := fun p ↦ ⟨WithLp.toLp 2 ![0, 0, p.1 2 ^ 2], hsq_mem⟩
      invFun := fun p ↦ ⟨WithLp.toLp 2 ![0, 0, Real.sqrt (p.1 2)], hsqrt_mem⟩
      left_inv := fun p ↦ Subtype.ext <| by
        rcases hmemL.mp p.2 with ⟨h0, h1, h2⟩
        ext i; fin_cases i <;> simp [h0, h1, Real.sqrt_sq h2]
      right_inv := fun p ↦ Subtype.ext <| by
        rcases hmemL.mp p.2 with ⟨h0, h1, h2⟩
        ext i; fin_cases i <;> simp [h0, h1, Real.sq_sqrt h2]
      continuous_toFun := ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
              continuous_subtype_val).pow 2)).subtype_mk _
      continuous_invFun := ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
              continuous_subtype_val).sqrt)).subtype_mk _ }
  refine ⟨L, e, fun p ↦ ?_, fun he ↦ ?_⟩
  · rcases hmemL.mp p.2 with ⟨h0, h1, h2⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hp2 : p.1 2 = 0 := sq_eq_zero_iff.mp (by simpa [e] using congrArg (· 2) h)
      ext i; fin_cases i <;> simp [h0, h1, hp2]
    · ext i; fin_cases i <;> simp [e, h]
  · obtain ⟨_, ⟨c, _, hc, _, hbilip⟩, -⟩ := he
    let t : ℝ := min (1 / 2) ((c : ℝ) / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have h0L : (0 : EuclideanSpace ℝ (Fin 3)) ∈ radialCone L :=
      zero_mem_radialCone (singleton_nonempty e₂)
    have htL : WithLp.toLp 2 ![0, 0, t] ∈ radialCone L := hmemL.mpr ⟨rfl, rfl, ht_pos.le⟩
    have hb1 := (hbilip ⟨0, h0L⟩ ⟨WithLp.toLp 2 ![0, 0, t], htL⟩).1
    have hed_lo : ENNReal.ofReal t ≤ innerEDistOn (radialCone L) 0 (WithLp.toLp 2 ![0, 0, t]) := by
      refine le_trans ?_ (edist_le_innerEDistOn (radialCone L) 0 (WithLp.toLp 2 ![0, 0, t]))
      rw [edist_dist, dist_eq_norm, zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Real.sqrt_sq ht_pos.le]
    have hconvL : Convex ℝ (radialCone L) := by
      rintro x hx y hy a b ha hb _
      rcases hmemL.mp hx with ⟨hx0, hx1, hx2⟩
      rcases hmemL.mp hy with ⟨hy0, hy1, hy2⟩
      exact hmemL.mpr ⟨by simp [hx0, hy0], by simp [hx1, hy1],
        add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2)⟩
    have hed_hi : innerEDistOn (radialCone L) (e ⟨0, h0L⟩).1
        (e ⟨WithLp.toLp 2 ![0, 0, t], htL⟩).1 ≤ ENNReal.ofReal (t ^ 2) := by
      rw [hconvL.innerEDistOn_eq_edist (e ⟨0, h0L⟩).2 (e ⟨WithLp.toLp 2 ![0, 0, t], htL⟩).2]
      have h0eq : (e ⟨0, h0L⟩).1 = 0 := by ext i; fin_cases i <;> simp [e]
      have hteq : (e ⟨WithLp.toLp 2 ![0, 0, t], htL⟩).1 = WithLp.toLp 2 ![0, 0, t ^ 2] := rfl
      rw [h0eq, hteq, edist_dist, dist_eq_norm, zero_sub, norm_neg,
        EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Real.sqrt_sq (sq_nonneg t)]
    have hmul : ENNReal.ofReal ((c : ℝ) * t) ≤ ENNReal.ofReal (t ^ 2) := by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
      exact (mul_right_mono hed_lo).trans (hb1.trans hed_hi)
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg t)] at hmul
    nlinarith [min_le_right (1 / 2 : ℝ) ((c : ℝ) / 2)]

/-- Positive `IsInnerMetricallyConicalTo` witness: `unitCone3D` is inner-metrically conical onto
the unit circle `unitCircle3D`. -/
theorem isInnerMetricallyConicalTo_unitCone3D :
    IsInnerMetricallyConicalTo unitCone3D unitCircle3D := by
  rw [unitCone3D_eq_radialCone]
  exact isInnerMetricallyConicalTo_radialCone unitCircle3D_nonempty

private lemma mem_radialCone_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) :
    r • (v : E) ∈ radialCone ({v} : Set (sphere (0 : E) 1)) :=
  mem_radialCone_iff.mpr ⟨v, mem_singleton v, r, hr, rfl⟩

/-- Negative `IsInnerMetricallyConicalTo` witness: `betaHorn β` (`β > 1`) is not inner-metrically
conical onto a single ray `radialCone {v}`. -/
theorem not_isInnerMetricallyConicalTo_betaHorn_point {N : ℕ} {β : ℝ} (hβ : 1 < β)
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ¬ IsInnerMetricallyConicalTo (betaHorn β)
      ({v} : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) := by
  rintro ⟨_, _, e, -, -⟩
  have h1 : (2 : WithBot ℕ∞) ≤ coveringDim (betaHorn β) :=
    two_le_coveringDim_of_betaHorn_ball_subset hβ one_pos fun _ hp ↦ hp.1
  have h2 : coveringDim (betaHorn β) = coveringDim (radialCone ({v} : Set _)) :=
    e.coveringDim_congr
  let g : radialCone ({v} : Set _) → ℝ := fun w ↦ ‖(w : EuclideanSpace ℝ (Fin N))‖
  have hg_emb : IsClosedEmbedding g := by
    let h : ℝ → radialCone ({v} : Set _) := fun r ↦
      if hr : 0 ≤ r then ⟨r • v.1, mem_radialCone_singleton v hr⟩
      else ⟨0, zero_mem_radialCone (singleton_nonempty v)⟩
    have hleft : Function.LeftInverse h g := fun w ↦ Subtype.ext <| by
      rcases mem_radialCone_iff.mp w.2 with ⟨u, hu, r, hr, hwu⟩
      rw [mem_singleton_iff.mp hu] at hwu
      have hnw : ‖(w : EuclideanSpace ℝ (Fin N))‖ = r := by
        rw [← hwu, norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere v, mul_one]
      dsimp only [g, h]
      rw [dite_eq_left (norm_nonneg _)]
      exact hnw.symm ▸ hwu
    have hcomp_eq : (Subtype.val ∘ h : ℝ → EuclideanSpace ℝ (Fin N)) ∘ g = Subtype.val :=
      funext fun w ↦ congrArg Subtype.val (hleft w)
    have hcont_sub : Continuous (Subtype.val ∘ h : ℝ → EuclideanSpace ℝ (Fin N)) := by
      rw [show (Subtype.val ∘ h : ℝ → EuclideanSpace ℝ (Fin N)) = fun r ↦ (max r 0) • v.1 from
        funext fun r ↦ by
          dsimp only [Function.comp_apply, h]
          by_cases hr : 0 ≤ r
          · rw [dite_eq_left hr, max_eq_left hr]
          · rw [dite_eq_right hr, max_eq_right (le_of_not_ge hr), zero_smul]]
      exact ((continuous_id.max continuous_const).smul continuous_const)
    have hg_ind : Topology.IsInducing g := Topology.IsInducing.of_comp
      (continuous_norm.comp continuous_subtype_val) hcont_sub
      (by rw [hcomp_eq]; exact Topology.IsInducing.subtypeVal)
    have hrange : range g = Ici (0 : ℝ) := Set.ext fun r ↦ ⟨fun ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _,
      fun hr ↦ ⟨⟨r • v.1, mem_radialCone_singleton v hr⟩, by
        simp [g, norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere v]⟩⟩
    exact ⟨⟨hg_ind, hleft.injective⟩, hrange ▸ isClosed_Ici⟩
  have h3 : coveringDim (radialCone ({v} : Set _)) ≤ 1 := by
    have hpi := coveringDim_pi_real_le 1
    rw [← (Homeomorph.funUnique (Fin 1) ℝ).symm.coveringDim_congr] at hpi
    exact hg_emb.coveringDim_le.trans hpi
  exact absurd (h1.trans (h2 ▸ h3)) (by decide)

/-- Positive `IsInnerMetricallyConical` witness: `unitCone3D` is inner-metrically conical. -/
theorem isInnerMetricallyConical_unitCone3D : IsInnerMetricallyConical unitCone3D :=
  ⟨3, unitCircle3D, isClosed_unitCircle3D, isInnerMetricallyConicalTo_unitCone3D⟩

private lemma innerEDistOn_radialCone_zero_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Set (sphere (0 : F) 1)} (u : sphere (0 : F) 1) (hu : u ∈ L)
    {s : ℝ} (hs : 0 ≤ s) :
    innerEDistOn (radialCone L) 0 (s • (u : F)) ≤ ENNReal.ofReal s := by
  have hsub : radialCone ({u} : Set _) ⊆ radialCone L := fun x hx ↦ by
    rcases mem_radialCone_iff.mp hx with ⟨v, hv, r, hr, rfl⟩
    exact mem_radialCone_iff.mpr ⟨v, singleton_subset_iff.mpr hu hv, r, hr, rfl⟩
  have hconv : Convex ℝ (radialCone ({u} : Set (sphere (0 : F) 1))) := by
    rintro x hx y hy a b ha hb _
    rcases mem_radialCone_iff.mp hx with ⟨ux, hux, rx, hrx, rfl⟩
    rcases mem_radialCone_iff.mp hy with ⟨uy, huy, ry, hry, rfl⟩
    rw [mem_singleton_iff.mp hux, mem_singleton_iff.mp huy]
    refine mem_radialCone_iff.mpr ⟨u, mem_singleton u, a * rx + b * ry,
      add_nonneg (mul_nonneg ha hrx) (mul_nonneg hb hry), ?_⟩
    rw [smul_smul, smul_smul, ← add_smul]
  refine (innerEDistOn_mono hsub 0 (s • (u : F))).trans ?_
  rw [hconv.innerEDistOn_eq_edist (zero_mem_radialCone (singleton_nonempty u))
    (mem_radialCone_singleton u hs),
    edist_dist, dist_eq_norm, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg hs, norm_eq_of_mem_sphere u, mul_one]

private lemma rpow_sub_rpow_le_mul {β t₁ t₂ : ℝ} (hβ : 1 ≤ β)
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    t₂ ^ β - t₁ ^ β ≤ β * (t₂ - t₁) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ s ^ β) (interior (Icc t₁ t₂)) := fun x hx ↦ by
      rw [interior_Icc] at hx
      exact ((Real.hasDerivAt_rpow_const (Or.inl
        (ht₁.trans_lt hx.1).ne')).differentiableAt).differentiableWithinAt
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ β) (Icc t₁ t₂) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
    have hbound : ∀ x ∈ interior (Icc t₁ t₂), deriv (fun s : ℝ ↦ s ^ β) x ≤ β := fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := ht₁.trans_lt hx.1
      rw [(Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).deriv]
      have h1 : x ^ (β - 1) ≤ 1 := Real.rpow_le_one hx0.le (hx.2.le.trans ht₂) (sub_nonneg.mpr hβ)
      nlinarith [show (0 : ℝ) ≤ β by linarith]
    exact Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc t₁ t₂) hcont hdiff hbound
      t₁ ⟨le_rfl, hlt.le⟩ t₂ ⟨hlt.le, le_rfl⟩ hlt.le

private lemma eVariationOn_unitInterval_le_of_lipschitzWith {M : Type*} [PseudoEMetricSpace M]
    {K : ℝ≥0} {p : unitInterval → M} (hlip : LipschitzWith K p) :
    eVariationOn p univ ≤ (K : ENNReal) := by
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (p (u (i + 1))) (p (u i))
      ≤ ∑ i ∈ Finset.range n, (K : ENNReal) * edist (u (i + 1)) (u i) :=
        Finset.sum_le_sum fun i _ ↦ hlip (u (i + 1)) (u i)
    _ = (K : ENNReal) * ∑ i ∈ Finset.range n, edist (u (i + 1)) (u i) := by rw [Finset.mul_sum]
    _ = (K : ENNReal) * ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((u (i + 1) : ℝ) - (u i : ℝ)) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Subtype.edist_eq, edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hu (Nat.le_succ i))))]
    _ = (K : ENNReal) *
          ENNReal.ofReal (∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hu (Nat.le_succ i)))]
    _ = (K : ENNReal) * ENNReal.ofReal ((u n : ℝ) - (u 0 : ℝ)) := by
        rw [Finset.sum_range_sub (fun k ↦ (u k : ℝ))]
    _ ≤ (K : ENNReal) * 1 := mul_right_mono
          (ENNReal.ofReal_le_one.mpr (by linarith [(u n).2.2, (u 0).2.1]))
    _ = (K : ENNReal) := mul_one _

private lemma innerEDistOn_betaHorn_zero_le {β : ℝ} (hβ : 1 < β)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ betaHorn β) (hz1 : x 2 ≤ 1) :
    innerEDistOn (betaHorn β) 0 x ≤ ENNReal.ofReal (2 * β + 1) := by
  rcases mem_betaHorn_iff.mp hx with ⟨hxy, hz⟩
  have h0B : (0 : EuclideanSpace ℝ (Fin 3)) ∈ betaHorn β := by
    simp [mem_betaHorn_iff, Real.zero_rpow (by positivity : 2 * β ≠ 0)]
  let γ : unitInterval → betaHorn β := fun t ↦
    ⟨WithLp.toLp 2 ![(t : ℝ) ^ β * x 0, (t : ℝ) ^ β * x 1, (t : ℝ) * x 2], by
      rw [mem_betaHorn_iff]; refine ⟨?_, mul_nonneg t.2.1 hz⟩
      change ((t : ℝ) ^ β * x 0) ^ 2 + ((t : ℝ) ^ β * x 1) ^ 2 = ((t : ℝ) * x 2) ^ (2 * β)
      calc ((t : ℝ) ^ β * x 0) ^ 2 + ((t : ℝ) ^ β * x 1) ^ 2
          = ((t : ℝ) ^ β) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = (t : ℝ) ^ (2 * β) * x 2 ^ (2 * β) := by
            rw [hxy, ← Real.rpow_two ((t : ℝ) ^ β), ← Real.rpow_mul t.2.1, mul_comm β 2]
        _ = ((t : ℝ) * x 2) ^ (2 * β) := (Real.mul_rpow t.2.1 hz).symm⟩
  have hcont : Continuous γ := ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_subtype_val.rpow_const fun _ ↦ Or.inr (by positivity)).mul
          continuous_const
      · exact (continuous_subtype_val.rpow_const fun _ ↦ Or.inr (by positivity)).mul
          continuous_const
      · exact continuous_subtype_val.mul continuous_const)).subtype_mk _
  have hγ0 : γ 0 = ⟨0, h0B⟩ := Subtype.ext <| by
    ext i; fin_cases i <;> simp [γ, Real.zero_rpow (by linarith : β ≠ 0)]
  have hγ1 : γ 1 = ⟨x, hx⟩ := Subtype.ext <| by
    ext i; fin_cases i
    · change (1 : ℝ) ^ β * x 0 = x 0; rw [Real.one_rpow, one_mul]
    · change (1 : ℝ) ^ β * x 1 = x 1; rw [Real.one_rpow, one_mul]
    · change (1 : ℝ) * x 2 = x 2; rw [one_mul]
  let p : Path (⟨0, h0B⟩ : betaHorn β) ⟨x, hx⟩ := ⟨⟨γ, hcont⟩, hγ0, hγ1⟩
  let K : ℝ≥0 := ⟨2 * β + 1, by positivity⟩
  have hlip : LipschitzWith K (⇑p) := fun t₁ t₂ ↦ by
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [edist_comm (p t₁), edist_comm t₁ t₂]
      exact this t₂ t₁ (le_of_not_ge hle)
    rw [Subtype.edist_eq, edist_dist, dist_eq_norm, Subtype.edist_eq, edist_dist, Real.dist_eq,
      abs_sub_comm (t₁ : ℝ) (t₂ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle)),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2β_le : x 2 ^ (2 * β) ≤ 1 := Real.rpow_le_one hz hz1 (by positivity)
    have hc0 : |x 0| ≤ 1 := by
      have hsq : |x 0| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (x 1)]
      nlinarith [abs_nonneg (x 0)]
    have hc1 : |x 1| ≤ 1 := by
      have hsq : |x 1| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (x 0)]
      nlinarith [abs_nonneg (x 1)]
    have hrp : 0 ≤ (t₂ : ℝ) ^ β - (t₁ : ℝ) ^ β :=
      sub_nonneg.mpr (Real.rpow_le_rpow t₁.2.1 hle (by linarith))
    have hmvt : (t₂ : ℝ) ^ β - (t₁ : ℝ) ^ β ≤ β * ((t₂ : ℝ) - (t₁ : ℝ)) :=
      rpow_sub_rpow_le_mul hβ.le t₁.2.1 hle t₂.2.2
    have h0 : ‖((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 0‖ ≤
        β * ((t₂ : ℝ) - (t₁ : ℝ)) := by
      have heq : ((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 0 =
          ((t₁ : ℝ) ^ β - (t₂ : ℝ) ^ β) * x 0 := by simp [p, γ]; ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg hrp]
      nlinarith [abs_nonneg (x 0)]
    have h1 : ‖((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 1‖ ≤
        β * ((t₂ : ℝ) - (t₁ : ℝ)) := by
      have heq : ((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 1 =
          ((t₁ : ℝ) ^ β - (t₂ : ℝ) ^ β) * x 1 := by simp [p, γ]; ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg hrp]
      nlinarith [abs_nonneg (x 1)]
    have h2 : ‖((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 2‖ ≤
        (t₂ : ℝ) - (t₁ : ℝ) := by
      have heq : ((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 2 =
          ((t₁ : ℝ) - (t₂ : ℝ)) * x 2 := by simp [p, γ]; ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle)), abs_of_nonneg hz]
      nlinarith [sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle)]
    calc ‖(p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))‖
        ≤ ∑ i : Fin 3, ‖((p t₁ : EuclideanSpace ℝ (Fin 3)) -
            (p t₂ : EuclideanSpace ℝ (Fin 3))) i‖ := by
          rw [EuclideanSpace.norm_eq]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            nlinarith [norm_nonneg (((p t₁ : EuclideanSpace ℝ (Fin 3)) -
              (p t₂ : EuclideanSpace ℝ (Fin 3))) 0),
              norm_nonneg (((p t₁ : EuclideanSpace ℝ (Fin 3)) -
              (p t₂ : EuclideanSpace ℝ (Fin 3))) 1),
              norm_nonneg (((p t₁ : EuclideanSpace ℝ (Fin 3)) -
              (p t₂ : EuclideanSpace ℝ (Fin 3))) 2)]⟩
      _ = ‖((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 0‖ +
          ‖((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 1‖ +
          ‖((p t₁ : EuclideanSpace ℝ (Fin 3)) - (p t₂ : EuclideanSpace ℝ (Fin 3))) 2‖ := by
          simp only [Fin.sum_univ_three]
      _ ≤ (K : ℝ) * ((t₂ : ℝ) - (t₁ : ℝ)) := by change _ ≤ (2 * β + 1) * _; linarith
  rw [innerEDistOn_of_mem h0B hx]
  refine p.intrinsicEDist_le_eVariationOn.trans ?_
  have hv := eVariationOn_unitInterval_le_of_lipschitzWith hlip
  rwa [← ENNReal.ofReal_coe_nnreal] at hv

private lemma innerEDistOn_betaHorn_meridian_le {β δ : ℝ} (hδ : 0 < δ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ betaHorn β) (hp2 : p 2 = δ) :
    innerEDistOn (betaHorn β) (WithLp.toLp 2 ![δ ^ β, 0, δ]) p ≤
      ENNReal.ofReal (4 * Real.pi * δ ^ β) := by
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 = δ ^ (2 * β) := hp2 ▸ (mem_betaHorn_iff.mp hp).1
  have hmer_mem : WithLp.toLp 2 ![δ ^ β, 0, δ] ∈ betaHorn β :=
    (betaHorn_meridian_pt hδ.le).1
  have hdb_pos : 0 < δ ^ β := Real.rpow_pos_of_pos hδ β
  have h2β : (δ ^ β) ^ 2 = δ ^ (2 * β) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hδ.le, mul_comm β 2]
  let sgn : ℝ := if 0 ≤ p 1 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : 0 ≤ p 1 <;> simp [sgn, h]
  have hsgn_abs : |sgn| = 1 := by by_cases h : 0 ≤ p 1 <;> simp [sgn, h]
  have hsgn_mul : sgn * |p 1| = p 1 := by
    by_cases h : 0 ≤ p 1
    · simp [sgn, h, abs_of_nonneg h]
    · simp [sgn, h, abs_of_neg (not_le.mp h)]
  let θ₀ : ℝ := Real.arccos (p 0 / δ ^ β)
  have hθ₀_nonneg : 0 ≤ θ₀ := Real.arccos_nonneg _
  have hθ₀_le : θ₀ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ₀ = p 0 / δ ^ β := Real.cos_arccos (by
    rw [le_div_iff₀ hdb_pos, neg_one_mul]
    nlinarith [sq_nonneg (p 0 + δ ^ β), sq_nonneg (p 1)]) (by
    rw [div_le_one hdb_pos]
    nlinarith [sq_nonneg (p 0 - δ ^ β), sq_nonneg (p 1)])
  have hsin : Real.sin θ₀ = |p 1| / δ ^ β := by
    rw [Real.sin_arccos]
    have hsq : 1 - (p 0 / δ ^ β) ^ 2 = (|p 1| / δ ^ β) ^ 2 := by
      rw [div_pow, div_pow, sq_abs, one_sub_div (pow_pos hdb_pos 2).ne', h2β]
      congr 1; linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  let γ : unitInterval → betaHorn β := fun t ↦
    ⟨WithLp.toLp 2 ![δ ^ β * Real.cos ((t : ℝ) * θ₀),
      sgn * δ ^ β * Real.sin ((t : ℝ) * θ₀), δ], by
      rw [mem_betaHorn_iff]; refine ⟨?_, hδ.le⟩
      change (δ ^ β * Real.cos ((t : ℝ) * θ₀)) ^ 2 +
        (sgn * δ ^ β * Real.sin ((t : ℝ) * θ₀)) ^ 2 = δ ^ (2 * β)
      calc (δ ^ β * Real.cos ((t : ℝ) * θ₀)) ^ 2 +
            (sgn * δ ^ β * Real.sin ((t : ℝ) * θ₀)) ^ 2
          = (δ ^ β) ^ 2 * (Real.cos ((t : ℝ) * θ₀) ^ 2 +
              sgn ^ 2 * Real.sin ((t : ℝ) * θ₀) ^ 2) := by ring
        _ = (δ ^ β) ^ 2 * 1 := by
            rw [hsgn_sq, one_mul, Real.cos_sq_add_sin_sq]
        _ = δ ^ (2 * β) := by rw [mul_one, h2β]⟩
  have hcont : Continuous γ := ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.mul (Real.continuous_cos.comp
          (continuous_subtype_val.mul continuous_const))
      · exact continuous_const.mul (Real.continuous_sin.comp
          (continuous_subtype_val.mul continuous_const))
      · exact continuous_const)).subtype_mk _
  have hγ0 : γ 0 = ⟨WithLp.toLp 2 ![δ ^ β, 0, δ], hmer_mem⟩ := Subtype.ext <| by
    ext i; fin_cases i <;> simp [γ]
  have hγ1 : γ 1 = ⟨p, hp⟩ := Subtype.ext <| by
    ext i; fin_cases i
    · change δ ^ β * Real.cos (1 * θ₀) = p 0
      rw [one_mul, hcos, mul_div_cancel₀ _ hdb_pos.ne']
    · change sgn * δ ^ β * Real.sin (1 * θ₀) = p 1
      rw [one_mul, hsin]
      calc sgn * δ ^ β * (|p 1| / δ ^ β)
          = sgn * |p 1| := by rw [mul_assoc, mul_div_cancel₀ _ hdb_pos.ne']
        _ = p 1 := hsgn_mul
    · exact hp2.symm
  let path : Path (⟨WithLp.toLp 2 ![δ ^ β, 0, δ], hmer_mem⟩ : betaHorn β) ⟨p, hp⟩ :=
    ⟨⟨γ, hcont⟩, hγ0, hγ1⟩
  let K : ℝ≥0 := ⟨4 * Real.pi * δ ^ β, by positivity⟩
  have hlip : LipschitzWith K (⇑path) := fun t₁ t₂ ↦ by
    rw [Subtype.edist_eq, edist_dist, dist_eq_norm, Subtype.edist_eq, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcos_d : |Real.cos ((t₁ : ℝ) * θ₀) - Real.cos ((t₂ : ℝ) * θ₀)| ≤
        |(t₁ : ℝ) - (t₂ : ℝ)| * θ₀ := by
      have h := Real.abs_cos_sub_cos_le ((t₁ : ℝ) * θ₀) ((t₂ : ℝ) * θ₀)
      rwa [← sub_mul, abs_mul, abs_of_nonneg hθ₀_nonneg] at h
    have hsin_d : |Real.sin ((t₁ : ℝ) * θ₀) - Real.sin ((t₂ : ℝ) * θ₀)| ≤
        |(t₁ : ℝ) - (t₂ : ℝ)| * θ₀ := by
      have h := Real.abs_sin_sub_sin_le ((t₁ : ℝ) * θ₀) ((t₂ : ℝ) * θ₀)
      rwa [← sub_mul, abs_mul, abs_of_nonneg hθ₀_nonneg] at h
    have h0 : ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) -
        (path t₂ : EuclideanSpace ℝ (Fin 3))) 0‖ ≤ |(t₁ : ℝ) - (t₂ : ℝ)| * (Real.pi * δ ^ β) := by
      have heq : ((path t₁ : EuclideanSpace ℝ (Fin 3)) -
          (path t₂ : EuclideanSpace ℝ (Fin 3))) 0 =
          δ ^ β * (Real.cos ((t₁ : ℝ) * θ₀) - Real.cos ((t₂ : ℝ) * θ₀)) := by
        simp [path, γ]; ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hdb_pos]
      calc δ ^ β * |Real.cos ((t₁ : ℝ) * θ₀) - Real.cos ((t₂ : ℝ) * θ₀)|
          ≤ δ ^ β * (|(t₁ : ℝ) - (t₂ : ℝ)| * θ₀) :=
            mul_le_mul_of_nonneg_left hcos_d hdb_pos.le
        _ ≤ δ ^ β * (|(t₁ : ℝ) - (t₂ : ℝ)| * Real.pi) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hθ₀_le (abs_nonneg _)) hdb_pos.le
        _ = |(t₁ : ℝ) - (t₂ : ℝ)| * (Real.pi * δ ^ β) := by ring
    have h1 : ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) -
        (path t₂ : EuclideanSpace ℝ (Fin 3))) 1‖ ≤ |(t₁ : ℝ) - (t₂ : ℝ)| * (Real.pi * δ ^ β) := by
      have heq : ((path t₁ : EuclideanSpace ℝ (Fin 3)) -
          (path t₂ : EuclideanSpace ℝ (Fin 3))) 1 =
          sgn * δ ^ β * (Real.sin ((t₁ : ℝ) * θ₀) - Real.sin ((t₂ : ℝ) * θ₀)) := by
        simp [path, γ]; ring
      rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hdb_pos]
      calc δ ^ β * |Real.sin ((t₁ : ℝ) * θ₀) - Real.sin ((t₂ : ℝ) * θ₀)|
          ≤ δ ^ β * (|(t₁ : ℝ) - (t₂ : ℝ)| * θ₀) :=
            mul_le_mul_of_nonneg_left hsin_d hdb_pos.le
        _ ≤ δ ^ β * (|(t₁ : ℝ) - (t₂ : ℝ)| * Real.pi) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hθ₀_le (abs_nonneg _)) hdb_pos.le
        _ = |(t₁ : ℝ) - (t₂ : ℝ)| * (Real.pi * δ ^ β) := by ring
    have h2 : ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) -
        (path t₂ : EuclideanSpace ℝ (Fin 3))) 2‖ = 0 := by simp [path, γ]
    calc ‖(path t₁ : EuclideanSpace ℝ (Fin 3)) - (path t₂ : EuclideanSpace ℝ (Fin 3))‖
        ≤ ∑ i : Fin 3, ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) -
            (path t₂ : EuclideanSpace ℝ (Fin 3))) i‖ := by
          rw [EuclideanSpace.norm_eq]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            nlinarith [norm_nonneg (((path t₁ : EuclideanSpace ℝ (Fin 3)) -
              (path t₂ : EuclideanSpace ℝ (Fin 3))) 0),
              norm_nonneg (((path t₁ : EuclideanSpace ℝ (Fin 3)) -
              (path t₂ : EuclideanSpace ℝ (Fin 3))) 1),
              norm_nonneg (((path t₁ : EuclideanSpace ℝ (Fin 3)) -
              (path t₂ : EuclideanSpace ℝ (Fin 3))) 2)]⟩
      _ = ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) - (path t₂ : EuclideanSpace ℝ (Fin 3))) 0‖ +
          ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) - (path t₂ : EuclideanSpace ℝ (Fin 3))) 1‖ +
          ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) - (path t₂ : EuclideanSpace ℝ (Fin 3))) 2‖ := by
          simp only [Fin.sum_univ_three]
      _ ≤ (K : ℝ) * |(t₁ : ℝ) - (t₂ : ℝ)| := by
          change _ ≤ (4 * Real.pi * δ ^ β) * _
          calc ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) - (path t₂ : EuclideanSpace ℝ (Fin 3))) 0‖ +
                ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) - (path t₂ : EuclideanSpace ℝ (Fin 3))) 1‖ +
                ‖((path t₁ : EuclideanSpace ℝ (Fin 3)) -
                  (path t₂ : EuclideanSpace ℝ (Fin 3))) 2‖
              ≤ |(t₁ : ℝ) - (t₂ : ℝ)| * (Real.pi * δ ^ β) +
                  |(t₁ : ℝ) - (t₂ : ℝ)| * (Real.pi * δ ^ β) + 0 :=
                  add_le_add (add_le_add h0 h1) h2.le
            _ = 2 * (Real.pi * δ ^ β * |(t₁ : ℝ) - (t₂ : ℝ)|) := by ring
            _ ≤ 4 * (Real.pi * δ ^ β * |(t₁ : ℝ) - (t₂ : ℝ)|) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = (4 * Real.pi * δ ^ β) * |(t₁ : ℝ) - (t₂ : ℝ)| := by ring
  rw [innerEDistOn_of_mem hmer_mem hp]
  refine path.intrinsicEDist_le_eVariationOn.trans ?_
  have hv := eVariationOn_unitInterval_le_of_lipschitzWith hlip
  rwa [← ENNReal.ofReal_coe_nnreal] at hv

private lemma exists_ray_hit_of_innerBiLipschitz {N : ℕ} {β δ : ℝ} (hβ : 1 < β) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)}
    (h0B : (0 : EuclideanSpace ℝ (Fin 3)) ∈ betaHorn β)
    (e : betaHorn β ≃ₜ radialCone L)
    (he0 : ∀ x : betaHorn β,
      (e x : EuclideanSpace ℝ (Fin N)) = 0 ↔ (x : EuclideanSpace ℝ (Fin 3)) = 0)
    (C : ℝ≥0) (hC : 0 < C)
    (hup : ∀ x y : betaHorn β,
      innerEDistOn (radialCone L) (e x) (e y) ≤ (C : ENNReal) * innerEDistOn (betaHorn β) x y)
    (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hu : u ∈ L) :
    ∃ (p : betaHorn β) (s : ℝ),
      0 ≤ s ∧ p.1 2 = δ ∧ (e p).1 = s • (u : EuclideanSpace ℝ (Fin N)) := by
  have he0_eq : e ⟨0, h0B⟩ = ⟨0, zero_mem_radialCone ⟨u, hu⟩⟩ :=
    Subtype.ext ((he0 ⟨0, h0B⟩).mpr rfl)
  let rayPt : ℝ → radialCone L := fun s ↦
    ⟨max s 0 • (u : EuclideanSpace ℝ (Fin N)),
      mem_radialCone_iff.mpr ⟨u, hu, max s 0, le_max_right s 0, rfl⟩⟩
  have hray_cont : Continuous rayPt :=
    ((continuous_id.max continuous_const).smul continuous_const).subtype_mk _
  let g : ℝ → ℝ := fun s ↦ (e.symm (rayPt s)).1 2
  have hg_cont : Continuous g :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      (continuous_subtype_val.comp (e.symm.continuous.comp hray_cont))
  have hg0 : g 0 = 0 := by
    have hray0 : rayPt 0 = ⟨0, zero_mem_radialCone ⟨u, hu⟩⟩ := Subtype.ext (by simp [rayPt])
    simp only [g, hray0, ← he0_eq, e.symm_apply_apply]; rfl
  let S_hi : ℝ := (C : ℝ) * (2 * β + 2)
  have hS_pos : 0 ≤ S_hi := by positivity
  have hg_hi : δ < g S_hi := by
    by_contra hle
    have hle' : g S_hi ≤ δ := not_lt.mp hle
    let q : betaHorn β := e.symm (rayPt S_hi)
    have hq_mem : rayPt S_hi = e q := (e.apply_symm_apply _).symm
    have hray_eq :
        (rayPt S_hi : EuclideanSpace ℝ (Fin N)) = S_hi • (u : EuclideanSpace ℝ (Fin N)) := by
      simp [rayPt, max_eq_left hS_pos]
    have hup0 : innerEDistOn (radialCone L) 0 (S_hi • (u : EuclideanSpace ℝ (Fin N))) ≤
        ENNReal.ofReal ((C : ℝ) * (2 * β + 1)) := by
      have h2 := hup ⟨0, h0B⟩ q
      rw [he0_eq, ← hq_mem, hray_eq] at h2
      have hbh : innerEDistOn (betaHorn β) 0 q.1 ≤ ENNReal.ofReal (2 * β + 1) :=
        innerEDistOn_betaHorn_zero_le hβ q.2 (hle'.trans hδ1)
      calc innerEDistOn (radialCone L) 0 (S_hi • (u : EuclideanSpace ℝ (Fin N)))
          ≤ (C : ENNReal) * innerEDistOn (betaHorn β) 0 q.1 := h2
        _ ≤ (C : ENNReal) * ENNReal.ofReal (2 * β + 1) := mul_right_mono hbh
        _ = ENNReal.ofReal ((C : ℝ) * (2 * β + 1)) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    have hlo0 : ENNReal.ofReal S_hi ≤
        innerEDistOn (radialCone L) 0 (S_hi • (u : EuclideanSpace ℝ (Fin N))) := by
      refine le_trans ?_
        (edist_le_innerEDistOn (radialCone L) 0 (S_hi • (u : EuclideanSpace ℝ (Fin N))))
      rw [edist_dist, dist_eq_norm, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg hS_pos, norm_eq_of_mem_sphere u, mul_one]
    have hcomb := hlo0.trans hup0
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
    have hCpos : (0 : ℝ) < C := hC
    nlinarith [hCpos]
  obtain ⟨s, hs_mem, hgs⟩ := intermediate_value_Icc hS_pos hg_cont.continuousOn
    ⟨hg0.symm ▸ hδ.le, hg_hi.le⟩
  refine ⟨e.symm (rayPt s), s, hs_mem.1, hgs, ?_⟩
  have hval := congrArg Subtype.val (e.apply_symm_apply (rayPt s))
  simp [rayPt, max_eq_left hs_mem.1] at hval ⊢

private lemma not_isInnerMetricallyConical_of_two_dirs {N : ℕ} {β : ℝ} (hβ : 1 < β)
    {L : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)}
    (h0B : (0 : EuclideanSpace ℝ (Fin 3)) ∈ betaHorn β)
    (e : betaHorn β ≃ₜ radialCone L)
    (he0 : ∀ x : betaHorn β,
      (e x : EuclideanSpace ℝ (Fin N)) = 0 ↔ (x : EuclideanSpace ℝ (Fin 3)) = 0)
    (c C : ℝ≥0) (hc : 0 < c) (hC : 0 < C)
    (hbilip : ∀ x y : betaHorn β,
      (c : ENNReal) * innerEDistOn (betaHorn β) x y ≤ innerEDistOn (radialCone L) (e x) (e y) ∧
        innerEDistOn (radialCone L) (e x) (e y) ≤ (C : ENNReal) * innerEDistOn (betaHorn β) x y)
    {u₀ u₁ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1} (hu₀ : u₀ ∈ L) (hu₁ : u₁ ∈ L)
    (hne : u₀ ≠ u₁) : False := by
  let ε : ℝ := ‖(u₀ : EuclideanSpace ℝ (Fin N)) - (u₁ : EuclideanSpace ℝ (Fin N))‖ / 4
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)))
    (by norm_num)
  let ratio : ℝ := ε * (c : ℝ) / (16 * Real.pi * (C : ℝ))
  have hratio_pos : 0 < ratio := by positivity
  let δ : ℝ := min 1 (ratio ^ (1 / (β - 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos hratio_pos _)
  have hδ_le1 : δ ≤ 1 := min_le_left 1 _
  have hδ_rpow : δ ^ β ≤ ratio * δ := by
    have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
    have h1 : δ ^ (β - 1) ≤ ratio := by
      calc δ ^ (β - 1)
          ≤ (ratio ^ (1 / (β - 1))) ^ (β - 1) :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right 1 _) hβ1.le
        _ = ratio := by
            rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hβ1.ne', Real.rpow_one]
    have hadd : δ ^ β = δ * δ ^ (β - 1) := by
      calc δ ^ β = δ ^ (1 + (β - 1)) := by ring_nf
        _ = δ ^ 1 * δ ^ (β - 1) := Real.rpow_add hδ_pos 1 (β - 1)
        _ = δ * δ ^ (β - 1) := by rw [Real.rpow_one]
    rw [hadd]; nlinarith [hδ_pos]
  obtain ⟨p₀, s₀, hs₀_nonneg, hp₀2, hep₀⟩ := exists_ray_hit_of_innerBiLipschitz hβ hδ_pos hδ_le1
    h0B e he0 C hC (fun x y ↦ (hbilip x y).2) u₀ hu₀
  obtain ⟨p₁, s₁, hs₁_nonneg, hp₁2, hep₁⟩ := exists_ray_hit_of_innerBiLipschitz hβ hδ_pos hδ_le1
    h0B e he0 C hC (fun x y ↦ (hbilip x y).2) u₁ hu₁
  have hs₀_lo : (c : ℝ) * δ ≤ s₀ := by
    have h1 : ENNReal.ofReal δ ≤ innerEDistOn (betaHorn β) 0 p₀.1 := by
      refine le_trans ?_ (edist_le_innerEDistOn (betaHorn β) 0 p₀.1)
      rw [edist_dist, dist_eq_norm, zero_sub, norm_neg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcomp := PiLp.norm_apply_le p₀.1 2
      rw [hp₀2, Real.norm_of_nonneg hδ_pos.le] at hcomp
      exact hcomp
    have h2 := (hbilip ⟨0, h0B⟩ p₀).1
    have h3 : innerEDistOn (radialCone L) (e ⟨0, h0B⟩).1 (e p₀).1 ≤ ENNReal.ofReal s₀ := by
      rw [(he0 ⟨0, h0B⟩).mpr rfl, hep₀]
      exact innerEDistOn_radialCone_zero_smul u₀ hu₀ hs₀_nonneg
    have hcomb : ENNReal.ofReal ((c : ℝ) * δ) ≤ ENNReal.ofReal s₀ := by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]
      exact (mul_right_mono h1).trans (h2.trans h3)
    exact (ENNReal.ofReal_le_ofReal_iff hs₀_nonneg).mp hcomb
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by positivity) hs₀_lo
  have hdiff_s : ‖s₀ • (u₀ : EuclideanSpace ℝ (Fin N)) - s₁ • (u₁ : EuclideanSpace ℝ (Fin N))‖ ≤
      8 * Real.pi * (C : ℝ) * δ ^ β := by
    have h1 :
        edist (s₀ • (u₀ : EuclideanSpace ℝ (Fin N))) (s₁ • (u₁ : EuclideanSpace ℝ (Fin N))) ≤
          innerEDistOn (radialCone L) (e p₀).1 (e p₁).1 := by
      rw [← hep₀, ← hep₁]; exact edist_le_innerEDistOn (radialCone L) (e p₀).1 (e p₁).1
    have h2 := (hbilip p₀ p₁).2
    let pmer : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![δ ^ β, 0, δ]
    have h3 : innerEDistOn (betaHorn β) p₀.1 p₁.1 ≤ ENNReal.ofReal (8 * Real.pi * δ ^ β) := by
      refine (innerEDistOn_triangle (betaHorn β) p₀.1 pmer p₁.1).trans ?_
      rw [innerEDistOn_comm (betaHorn β) p₀.1 pmer]
      have ha := innerEDistOn_betaHorn_meridian_le hδ_pos p₀.2 hp₀2
      have hb := innerEDistOn_betaHorn_meridian_le hδ_pos p₁.2 hp₁2
      refine (add_le_add ha hb).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hcomb : edist (s₀ • (u₀ : EuclideanSpace ℝ (Fin N)))
        (s₁ • (u₁ : EuclideanSpace ℝ (Fin N))) ≤
          ENNReal.ofReal (8 * Real.pi * (C : ℝ) * δ ^ β) := by
      refine h1.trans (h2.trans ((mul_le_mul_right h3 (C : ENNReal)).trans ?_))
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
    exact hcomb
  have hdiff_small : ‖s₀ • (u₀ : EuclideanSpace ℝ (Fin N)) - s₁ • (u₁ : EuclideanSpace ℝ (Fin N))‖ ≤
      (ε / 2) * s₀ := by
    have hcalc : 8 * Real.pi * (C : ℝ) * δ ^ β ≤ (ε / 2) * ((c : ℝ) * δ) := by
      have hmul := mul_le_mul_of_nonneg_left hδ_rpow (by positivity : 0 ≤ 8 * Real.pi * (C : ℝ))
      have hid : 8 * Real.pi * (C : ℝ) * (ratio * δ) = (ε / 2) * ((c : ℝ) * δ) := by
        dsimp [ratio]; field_simp; ring
      exact hmul.trans_eq hid
    exact hdiff_s.trans (hcalc.trans (mul_le_mul_of_nonneg_left hs₀_lo (by positivity)))
  have hs_abs : |s₀ - s₁| ≤ (ε / 2) * s₀ := by
    have hnorm_sub := abs_norm_sub_norm_le
      (s₀ • (u₀ : EuclideanSpace ℝ (Fin N))) (s₁ • (u₁ : EuclideanSpace ℝ (Fin N)))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₀_nonneg, Real.norm_of_nonneg hs₁_nonneg,
      norm_eq_of_mem_sphere u₀, norm_eq_of_mem_sphere u₁, mul_one, mul_one] at hnorm_sub
    exact hnorm_sub.trans hdiff_small
  have hu_bound : 4 * ε * s₀ ≤ ε * s₀ := by
    calc 4 * ε * s₀
        = s₀ * ‖(u₀ : EuclideanSpace ℝ (Fin N)) - (u₁ : EuclideanSpace ℝ (Fin N))‖ := by
            dsimp [ε]; ring
      _ = ‖s₀ • ((u₀ : EuclideanSpace ℝ (Fin N)) - (u₁ : EuclideanSpace ℝ (Fin N)))‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs₀_nonneg]
      _ = ‖(s₀ • (u₀ : EuclideanSpace ℝ (Fin N)) - s₁ • (u₁ : EuclideanSpace ℝ (Fin N))) +
            (s₁ - s₀) • (u₁ : EuclideanSpace ℝ (Fin N))‖ := by
            congr 1; rw [smul_sub, sub_smul]; abel
      _ ≤ ‖s₀ • (u₀ : EuclideanSpace ℝ (Fin N)) - s₁ • (u₁ : EuclideanSpace ℝ (Fin N))‖ +
            ‖(s₁ - s₀) • (u₁ : EuclideanSpace ℝ (Fin N))‖ := norm_add_le _ _
      _ = ‖s₀ • (u₀ : EuclideanSpace ℝ (Fin N)) - s₁ • (u₁ : EuclideanSpace ℝ (Fin N))‖ +
            |s₀ - s₁| := by
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, norm_eq_of_mem_sphere u₁, mul_one]
      _ ≤ (ε / 2) * s₀ + (ε / 2) * s₀ := add_le_add hdiff_small hs_abs
      _ = ε * s₀ := by ring
  nlinarith [mul_pos hε hs₀_pos]

/-- Unconditional negative `IsInnerMetricallyConical` witness: for every `β > 1`, `betaHorn β` is
not inner-metrically conical onto any radial cone `radialCone L`. -/
theorem not_isInnerMetricallyConical_betaHorn {β : ℝ} (hβ : 1 < β) :
    ¬ IsInnerMetricallyConical (betaHorn β) := by
  rintro ⟨N, L, -, h0B, hL_ne, e, he0, c, C, hc, hC, hbilip⟩
  by_cases hsub : ∀ u ∈ L, ∀ v ∈ L, u = v
  · obtain ⟨u₀, hu₀⟩ := hL_ne
    have hL_eq : L = {u₀} := Set.ext fun u ↦ ⟨fun hu ↦ hsub u hu u₀ hu₀, fun hu ↦ hu ▸ hu₀⟩
    subst hL_eq
    exact not_isInnerMetricallyConicalTo_betaHorn_point hβ u₀ ⟨h0B, singleton_nonempty u₀,
      e, he0, c, C, hc, hC, hbilip⟩
  · push Not at hsub
    obtain ⟨u₀, hu₀, u₁, hu₁, hne⟩ := hsub
    exact not_isInnerMetricallyConical_of_two_dirs hβ h0B e he0 c C hc hC hbilip hu₀ hu₁ hne

end ConicalAndFlowWitnesses

end LipschitzSingularity
