module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundWeights
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProjection
public import PaperLib.Analysis.SeveralComplexVariablesDbar.SmoothExhaustion

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundApriori
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundMollifier
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Fixed-Threshold Three-Weight Twisted Compound Hörmander Solvability

Under standard Lean axioms, fixed-parameter three-weight Hörmander coercivity and Riesz
representation for the
compound-matrix weighted `L²` `∂̄`-problem on pseudoconvex domains `D ⊆ EuclideanSpace ℂ (Fin n)`.

## Main declarations

* `Complex.exists_weak_dbar_solution_three_weight`: fixed-threshold `k : ℕ` weighted `L²`
  distributional `∂̄`-solution on `U = piEquiv n '' D` for a smooth `(q + 1)`-compound positive
  plurisubharmonic weight `ρ`, matching `ρ` on `{Ψ ≤ k}` with weighted `L²` energy `≤ 2 I₀`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace Complex

private abbrev FormIdx (n k : ℕ) :=
  {I : Finset (Fin n) // I ∈ powersetCard k (Finset.univ : Finset (Fin n))}

/-- **Fixed-threshold three-weight Hörmander `∂̄`-solvability** for a smooth `(q + 1)`-compound
positive weight `ρ` on a pseudoconvex domain `D` equipped with a smooth strictly plurisubharmonic
exhaustion `Ψ`. For every `k : ℕ`, produces a modified weight `φ₁ ≥ ρ̃` agreeing with `ρ̃` on
`{Ψ̃ ≤ k}` and a distributional `∂̄`-solution `u_k` on `U = piEquiv n '' D` with weighted `L²(φ₁)`
energy at most `2 * ∫_D weightedCurvatureQuad ρ v * e^{-ρ}`. -/
theorem exists_weak_dbar_solution_three_weight {n q : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {Ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hΨ_sm : ContDiffOn ℝ ∞ Ψ D)
    (hΨ_levi : ∀ z ∈ D, ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ ^ 2 ≤ (leviForm Ψ z w w).re)
    (hΨ_cpt : ∀ c : ℝ, IsCompact {z ∈ D | Ψ z ≤ c})
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ : IsSmoothCompoundPosWeightOn (q + 1) D ρ)
    {v : DolbeaultForm n (q + 1)} (hv : IsClosedDolbeaultFormOn D v)
    (hv_int : IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) D volume)
    (k : ℕ) :
    let U : Set (Fin n → ℂ) := piEquiv n '' D
    let ρt : (Fin n → ℂ) → ℝ := ρ ∘ (piEquiv n).symm
    let Ψt : (Fin n → ℂ) → ℝ := Ψ ∘ (piEquiv n).symm
    ∃ (φ₁ : (Fin n → ℂ) → ℝ) (u : Finset (Fin n) → (Fin n → ℂ) → ℂ),
      ContinuousOn φ₁ U ∧
      (∀ z ∈ U, ρt z ≤ φ₁ z) ∧
      (∀ z ∈ U, Ψt z ≤ (k : ℝ) → φ₁ z = ρt z) ∧
      HasWeakDelBarFormOn (piMeasure n) U q u (liftDolbeaultForm v) ∧
      (∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-φ₁ z)) U (piMeasure n)) ∧
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂(piMeasure n) ≤
        2 * ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z) := by
  classical
  intro U ρt Ψt
  let μ := piMeasure n
  let vt : Finset (Fin n) → (Fin n → ℂ) → ℂ := liftDolbeaultForm v
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD
  have hmap_symm : MapsTo (piEquiv n).symm U D := by
    rintro z ⟨w, hw, rfl⟩; simpa using hw
  have hΨt_sm : ContDiffOn ℝ ∞ Ψt U :=
    hΨ_sm.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
      hmap_symm
  have hρt_c2 : ContDiffOn ℝ 2 ρt U :=
    hρ.1.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
      hmap_symm
  have hΨt_levi (z : Fin n → ℂ) (hz : z ∈ U) (w : Fin n → ℂ) :
      ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (leviForm Ψt z w w).re := by
    have hzD : (piEquiv n).symm z ∈ D := hmap_symm hz
    have hcomp := TauCeti.leviForm_comp_apply (f := Ψ) (g := (piEquiv n).symm) (b := z)
      ((hΨ_sm.contDiffAt (hD.mem_nhds hzD)).of_le (by simp))
      ((piEquiv n).symm.toContinuousLinearMap.contDiff.contDiffAt) w w
    rw [show fderiv ℂ (⇑(piEquiv n).symm) z = (piEquiv n).symm.toContinuousLinearMap from
      (piEquiv n).symm.toContinuousLinearMap.fderiv] at hcomp
    have hnorm : ‖(piEquiv n).symm w‖ ^ 2 = ∑ j : Fin n, ‖w j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hle := hΨ_levi ((piEquiv n).symm z) hzD ((piEquiv n).symm w)
    rw [hnorm] at hle
    change ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (leviForm (Ψ ∘ (piEquiv n).symm) z w w).re
    rw [hcomp]
    exact hle
  -- Sublevel compact exhaustion `K m = {Ψt ≤ m}` and open sublevels `O m = {Ψt < m}`.
  let Kset (m : ℕ) : Set (Fin n → ℂ) := {z ∈ U | Ψt z ≤ (m : ℝ)}
  let Oset (m : ℕ) : Set (Fin n → ℂ) := {z ∈ U | Ψt z < (m : ℝ)}
  have hK_cpt (m : ℕ) : IsCompact (Kset m) := by
    have heq : Kset m = piEquiv n '' {w ∈ D | Ψ w ≤ (m : ℝ)} := by
      ext z
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hle⟩
        exact ⟨w, ⟨hw, by simpa [Ψt] using hle⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hle⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by simpa [Ψt] using hle⟩
    rw [heq]
    exact (hΨ_cpt m).image (piEquiv n).continuous
  have hK_sub (m : ℕ) : Kset m ⊆ U := fun _ hz ↦ hz.1
  have hO_open (m : ℕ) : IsOpen (Oset m) :=
    hΨt_sm.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hO_sub (m : ℕ) : Oset m ⊆ U := fun _ hz ↦ hz.1
  have hK_sub_O (m : ℕ) : Kset m ⊆ Oset (m + 1) := fun z ⟨hzU, hle⟩ ↦
    ⟨hzU, by push_cast; linarith⟩
  have hO_sub_K (m : ℕ) : Oset m ⊆ Kset m := fun z ⟨hzU, hlt⟩ ↦ ⟨hzU, hlt.le⟩
  -- Choose smooth compactly supported cutoffs `η m` with `η m = 1` near `Kset m` and
  -- `tsupport (η m) ⊆ Oset (m + 1)`.
  have hη_ex (m : ℕ) : ∃ η : (Fin n → ℂ) → ℝ,
      ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ z ∈ Kset m, η =ᶠ[𝓝 z] 1) ∧ HasCompactSupport η ∧ tsupport η ⊆ Oset (m + 1) := by
    obtain ⟨η, hsm, h01, hone, hcpt, hts⟩ :=
      (hK_cpt m).exists_contDiff_cutoff_eventuallyEq_one (hO_open (m + 1)) (hK_sub_O m)
    exact ⟨η, hsm, fun z ↦ h01 (mem_range_self z), hone, hcpt, hts⟩
  choose η hη_sm hη_01 hη_one hη_cpt hη_ts using hη_ex
  let ηC (m : ℕ) (z : Fin n → ℂ) : ℂ := (η m z : ℂ)
  -- Bound gradient of `η m` globally.
  have hSη_ex (m : ℕ) : ∃ S : ℝ, 0 ≤ S ∧
      ∀ z : Fin n → ℂ,
        ∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2) ≤ S := by
    let F (z : Fin n → ℂ) : ℝ :=
      ∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)
    have hηC_sm : ContDiff ℝ ∞ (ηC m) := Complex.ofRealCLM.contDiff.comp (hη_sm m)
    have hF_cont : Continuous F := by
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have d := (hηC_sm.of_le (by simp)).continuous_fderiv one_ne_zero
      have hc1 : Continuous fun z ↦ dbarC (ηC m) j z := by
        simp only [dbarC_def, conjWirtingerDeriv_apply]
        exact (((d.clm_apply continuous_const).add
          ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
      have hc2 : Continuous fun z ↦ wderivC (ηC m) j z := by
        simp only [wderivC_def, wirtingerDeriv_apply]
        exact (((d.clm_apply continuous_const).sub
          ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
      exact (hc1.norm.pow 2).add (hc2.norm.pow 2)
    obtain ⟨B, hB⟩ := (hη_cpt m).exists_bound_of_continuousOn hF_cont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ tsupport (η m)
    · have hnn : 0 ≤ F z := Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact (Real.norm_of_nonneg hnn ▸ hB z hz).trans (le_max_left _ _)
    · have h0 : ηC m =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 hz).mono fun y hy ↦ by simp [ηC, hy]
      have hFz0 : F z = 0 := Finset.sum_eq_zero fun j _ ↦ by
        simp [dbarC_def, wderivC_def, h0.conjWirtingerDeriv_eq, h0.wirtingerDeriv_eq]
      change F z ≤ max B 0
      rw [hFz0]; exact le_max_right _ _
  choose Sη hSη_nn hSη_bound using hSη_ex
  -- Build first convex ramp `γ` at threshold `k + 1`.
  let Mγ (j : ℕ) : ℝ := Real.log ((Sη (k + j + 2) + 1) * (((k + j + 2 : ℕ) : ℝ) + 1))
  obtain ⟨γ, hγ_sm, hγ_zero, hγ_pos, hγ_ge⟩ :=
    exists_smooth_convex_ramp_ge ((k : ℝ) + 1) Mγ
  have hγ_mono : Monotone γ :=
    monotone_of_deriv_nonneg (hγ_sm.differentiable (by simp)) fun t ↦ (hγ_pos t).2.1
  have hdγ_mono : Monotone (deriv γ) := by
    have hdd : ∀ t, 0 ≤ deriv (deriv γ) t := fun t ↦ by
      have h2 := (hγ_pos t).2.2
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
    have hd_diff : Differentiable ℝ (deriv γ) := by
      have h1 := hγ_sm.differentiable_iteratedDeriv 1 (by simp)
      rwa [iteratedDeriv_one] at h1
    exact monotone_of_deriv_nonneg hd_diff hdd
  -- Bound `∑ ‖wderivC Ψt j‖²` and `∑ ‖vt I‖² * e^{-ρt}` on each compact `Kset m`.
  have hGΨ_ex (m : ℕ) : ∃ G : ℝ, 0 ≤ G ∧
      ∀ z ∈ Kset m, ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) j z‖ ^ 2 ≤ G := by
    have hc : ContinuousOn (fun z ↦ ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) j z‖ ^ 2) U := by
      refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
      have hdf := ((Complex.ofRealCLM.contDiff.comp_contDiffOn hΨt_sm).fderiv_of_isOpen hU
        (m := 0) (by simp)).continuousOn
      have hw : ContinuousOn (fun z ↦ wderivC (fun y ↦ (Ψt y : ℂ)) j z) U := by
        simp only [wderivC_def, wirtingerDeriv_apply]
        exact (((hdf.clm_apply continuousOn_const).sub
          ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
      exact hw.norm.pow 2
    obtain ⟨G, hG⟩ := (hK_cpt m).exists_bound_of_continuousOn (hc.mono (hK_sub m))
    refine ⟨max G 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have hnn : 0 ≤ ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) j z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (Real.norm_of_nonneg hnn ▸ hG z hz).trans (le_max_left _ _)
  choose GΨ hGΨ_nn hGΨ_bound using hGΨ_ex
  have hMv_ex (m : ℕ) : ∃ Mv : ℝ, 0 ≤ Mv ∧
      ∀ z ∈ Kset m,
        (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2) *
          Real.exp (-ρt z) ≤ Mv := by
    have hvt_cont (I : Finset (Fin n))
        (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
        ContinuousOn (vt I) U := by
      have hcard : I.card = q + 1 := (Finset.mem_powersetCard.1 hI).2
      have heq : vt I = fun w ↦ v (I.orderEmbOfFin hcard) ((piEquiv n).symm w) :=
        funext fun w ↦ liftDolbeaultForm_apply_of_card v hcard w
      rw [heq]
      exact (hv.1 _).continuousOn.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
    have hc : ContinuousOn (fun z ↦
        (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2) *
          Real.exp (-ρt z)) U :=
      (continuousOn_finsetSum _ fun I hI ↦ (hvt_cont I hI).norm.pow 2).mul
        (Real.continuous_exp.comp_continuousOn hρt_c2.continuousOn.neg)
    obtain ⟨Mv, hMv⟩ := (hK_cpt m).exists_bound_of_continuousOn (hc.mono (hK_sub m))
    refine ⟨max Mv 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have hnn : 0 ≤ (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2) *
        Real.exp (-ρt z) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
    exact (Real.norm_of_nonneg hnn ▸ hMv z hz).trans (le_max_left _ _)
  choose Mv hMv_nn hMv_bound using hMv_ex
  -- Build second convex ramp `r` at threshold `k` dominating `γ`, `4 * (deriv γ)² * GΨ`, and
  -- forcing `vt ∈ L²(U, ρt + r ∘ Ψt)`.
  let Mr (j : ℕ) : ℝ :=
    max (γ ((k + j + 2 : ℕ) : ℝ))
      (max (4 * (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 * GΨ (k + j + 2))
        (Real.log ((Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) *
          (2 : ℝ) ^ j + 1)))
  obtain ⟨r, hr_sm, hr_zero, hr_pos, hr_ge⟩ := exists_smooth_convex_ramp_ge (k : ℝ) Mr
  let ψk : (Fin n → ℂ) → ℝ := γ ∘ Ψt
  let χk : (Fin n → ℂ) → ℝ := r ∘ Ψt
  let φ₁ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + χk z - ψk z
  let φ₂ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + χk z
  let φ₃ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + χk z + ψk z
  have hψk_sm : ContDiffOn ℝ ∞ ψk U := hγ_sm.comp_contDiffOn hΨt_sm
  have hχk_sm : ContDiffOn ℝ ∞ χk U := hr_sm.comp_contDiffOn hΨt_sm
  have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ U :=
    (hρt_c2.add (hχk_sm.of_le (by simp))).sub (hψk_sm.of_le (by simp))
  have hφ₂_c2 : ContDiffOn ℝ 2 φ₂ U := hρt_c2.add (hχk_sm.of_le (by simp))
  have hφ₃_c2 : ContDiffOn ℝ 2 φ₃ U := hφ₂_c2.add (hψk_sm.of_le (by simp))
  -- Key pointwise properties of `γ`, `r`, `φ₁`, `φ₂`, `φ₃`.
  have hdγ_zero_le {t : ℝ} (ht : t ≤ (k : ℝ) + 1) : deriv γ t = 0 := by
    have hlt : t ≤ (k : ℝ) + 1 := ht
    have hle_zero : ∀ s ≤ (k : ℝ) + 1, γ s = 0 := hγ_zero
    have hneg : deriv γ t ≤ 0 := by
      have hhas := (hγ_sm.differentiable (by simp) t).hasDerivAt
      have hlim : Tendsto (fun s : ℝ ↦ (γ s - γ t) / (s - t)) (𝓝[<] t) (𝓝 (deriv γ t)) :=
        ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (lt_irrefl t)).1
          hhas.hasDerivWithinAt).congr fun s ↦ slope_def_field γ t s
      have hev : ∀ᶠ s in 𝓝[<] t, (γ s - γ t) / (s - t) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        rw [hle_zero s (hs.le.trans hlt), hle_zero t hlt, sub_self, zero_div]
      exact (tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (hev.mono fun _ hs ↦ hs.symm))).le
    exact le_antisymm hneg (hγ_pos t).2.1
  have hψk_le_χk (z : Fin n → ℂ) (hz : z ∈ U) : ψk z ≤ χk z := by
    by_cases hle : Ψt z ≤ (k : ℝ) + 1
    · rw [show ψk z = γ (Ψt z) from rfl, hγ_zero _ hle]
      exact (hr_pos (Ψt z)).1
    · push Not at hle
      let j : ℕ := Nat.floor (Ψt z - ((k : ℝ) + 1))
      have hj_lo : (k : ℝ) + (j : ℝ) + 1 ≤ Ψt z := by
        have hfl := Nat.floor_le (show 0 ≤ Ψt z - ((k : ℝ) + 1) by linarith)
        dsimp only [j]; linarith
      have hj_hi : Ψt z ≤ ((k + j + 2 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Ψt z - ((k : ℝ) + 1))
        dsimp only [j]; push_cast; linarith
      calc ψk z = γ (Ψt z) := rfl
        _ ≤ γ ((k + j + 2 : ℕ) : ℝ) := hγ_mono hj_hi
        _ ≤ Mr j := le_max_left _ _
        _ ≤ r (Ψt z) := (hr_ge j (Ψt z) hj_lo).1
  have hφ₁_ge (z : Fin n → ℂ) (hz : z ∈ U) : ρt z ≤ φ₁ z := by
    dsimp only [φ₁]; linarith [hψk_le_χk z hz]
  have hφ₁_eq_Kk (z : Fin n → ℂ) (hz : z ∈ U) (hle : Ψt z ≤ (k : ℝ)) : φ₁ z = ρt z := by
    have h1 : χk z = 0 := hr_zero (Ψt z) hle
    have h2 : ψk z = 0 := hγ_zero (Ψt z) (by linarith)
    simp [φ₁, h1, h2]
  have hgrad_dom (z : Fin n → ℂ) (hz : z ∈ U) :
      4 * ∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ ^ 2 ≤ deriv r (Ψt z) := by
    have hchain (j : Fin n) :
        wderivC (fun y ↦ (ψk y : ℂ)) j z =
          ((deriv γ (Ψt z) : ℝ) : ℂ) * wderivC (fun y ↦ (Ψt y : ℂ)) j z :=
      wderivC_ofReal_comp_real ((hγ_sm.differentiable (by simp)) (Ψt z))
        ((hΨt_sm.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) j
    have hsum_eq : ∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ ^ 2 =
        (deriv γ (Ψt z)) ^ 2 * ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) j z‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hchain j, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    by_cases hle : Ψt z ≤ (k : ℝ) + 1
    · rw [hdγ_zero_le hle]; simp [(hr_pos (Ψt z)).2.1]
    · push Not at hle
      let j : ℕ := Nat.floor (Ψt z - ((k : ℝ) + 1))
      have hj_lo : (k : ℝ) + (j : ℝ) + 1 ≤ Ψt z := by
        have hfl := Nat.floor_le (show 0 ≤ Ψt z - ((k : ℝ) + 1) by linarith)
        dsimp only [j]; linarith
      have hj_hi : Ψt z ≤ ((k + j + 2 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Ψt z - ((k : ℝ) + 1))
        dsimp only [j]; push_cast; linarith
      have hdg_le : (deriv γ (Ψt z)) ^ 2 ≤ (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (hγ_pos (Ψt z)).2.1 (hdγ_mono hj_hi) 2
      have hG_le := hGΨ_bound (k + j + 2) z ⟨hz, hj_hi⟩
      have h1 : 4 * ((deriv γ (Ψt z)) ^ 2 *
            ∑ i : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) i z‖ ^ 2) ≤
          4 * (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 * GΨ (k + j + 2) := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdg_le (by norm_num)) hG_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      exact h1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hr_ge j (Ψt z) hj_lo).2))
  -- Show `vt I ∈ L²(U, φ₂)` for every `(q + 1)`-multi-index `I`.
  let ν₁ : Measure (Fin n → ℂ) := expWeightMeasure (μ.restrict U) (U.indicator φ₁)
  let ν₂ : Measure (Fin n → ℂ) := expWeightMeasure (μ.restrict U) (U.indicator φ₂)
  have hφ₁_meas : Measurable (U.indicator φ₁) :=
    measurable_indicator_of_continuousOn_open hU hφ₁_c2.continuousOn
  have hφ₂_meas : Measurable (U.indicator φ₂) :=
    measurable_indicator_of_continuousOn_open hU hφ₂_c2.continuousOn
  have hvt_cont (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      ContinuousOn (vt I) U := by
    have hcard : I.card = q + 1 := (Finset.mem_powersetCard.1 hI).2
    have heq : vt I = fun w ↦ v (I.orderEmbOfFin hcard) ((piEquiv n).symm w) :=
      funext fun w ↦ liftDolbeaultForm_apply_of_card v hcard w
    rw [heq]
    exact (hv.1 _).continuousOn.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
  have hvt_mem₂ (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) : MemLp (vt I) 2 ν₂ := by
    rw [memLp_two_expWeightMeasure_iff hφ₂_meas, ← integrableOn_exp_neg_iff_indicator_open hU]
    have hmeas : AEStronglyMeasurable (fun z ↦ ‖vt I z‖ ^ 2 * Real.exp (-φ₂ z)) (μ.restrict U) :=
      ((hvt_cont I hI).aestronglyMeasurable hU.measurableSet).norm.pow 2 |>.mul
        (Real.continuous_exp.comp_continuousOn hφ₂_c2.continuousOn.neg |>.aestronglyMeasurable
          hU.measurableSet)
    refine ⟨(hvt_cont I hI).aestronglyMeasurable hU.measurableSet, hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let f (z : Fin n → ℂ) : ℝ := ‖vt I z‖ ^ 2 * Real.exp (-φ₂ z)
    have hf_nn (z : Fin n → ℂ) : 0 ≤ f z := mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    let A (j : ℕ) : Set (Fin n → ℂ) :=
      {z ∈ U | (k : ℝ) + (j : ℝ) + 1 ≤ Ψt z ∧ Ψt z ≤ ((k + j + 2 : ℕ) : ℝ)}
    have hU_cov : U ⊆ Kset (k + 1) ∪ ⋃ j : ℕ, A j := fun z hz ↦ by
      by_cases hle : Ψt z ≤ ((k + 1 : ℕ) : ℝ)
      · exact Or.inl ⟨hz, hle⟩
      · push Not at hle
        right
        let j : ℕ := Nat.floor (Ψt z - ((k : ℝ) + 1))
        refine mem_iUnion.2 ⟨j, hz, ?_, ?_⟩
        · have hfl := Nat.floor_le (show 0 ≤ Ψt z - ((k : ℝ) + 1) by push_cast at hle; linarith)
          dsimp only [j]; linarith
        · have hlt := Nat.lt_floor_add_one (Ψt z - ((k : ℝ) + 1))
          dsimp only [j]; push_cast; linarith
    have hbase_lt : ∫⁻ z in Kset (k + 1), ‖f z‖ₑ ∂μ < ⊤ := by
      have hcont_f : ContinuousOn f (Kset (k + 1)) :=
        (((hvt_cont I hI).norm.pow 2).mul
          (Real.continuous_exp.comp_continuousOn hφ₂_c2.continuousOn.neg)).mono (hK_sub (k + 1))
      exact (hcont_f.integrableOn_compact (hK_cpt (k + 1))).2
    have hA_le (j : ℕ) : ∫⁻ z in A j, ‖f z‖ₑ ∂μ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
      have hA_sub : A j ⊆ Kset (k + j + 2) := fun z hz ↦ ⟨hz.1, hz.2.2⟩
      have hpt (z : Fin n → ℂ) (hz : z ∈ A j) :
          f z ≤ (((μ (Kset (k + j + 2))).toReal + 1)⁻¹) * (2 : ℝ)⁻¹ ^ j := by
        have hsum_ge : ‖vt I z‖ ^ 2 ≤
            ∑ I' ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I' z‖ ^ 2 :=
          Finset.single_le_sum (f := fun I' ↦ ‖vt I' z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hI
        have h1 : ‖vt I z‖ ^ 2 * Real.exp (-ρt z) ≤ Mv (k + j + 2) :=
          (mul_le_mul_of_nonneg_right hsum_ge (Real.exp_nonneg _)).trans
            (hMv_bound (k + j + 2) z (hA_sub hz))
        have hr_lo : Real.log ((Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) *
              (2 : ℝ) ^ j + 1) ≤ χk z :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (hr_ge j (Ψt z) hz.2.1).1)
        have hpos_arg : 0 < (Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) *
            (2 : ℝ) ^ j + 1 := by
          have := hMv_nn (k + j + 2); positivity
        have hexp_le : Real.exp (-χk z) ≤
            ((Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) * (2 : ℝ) ^ j + 1)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hpos_arg (by rw [← Real.exp_log hpos_arg]; exact Real.exp_le_exp.2 hr_lo)
        have h2 : f z = (‖vt I z‖ ^ 2 * Real.exp (-ρt z)) * Real.exp (-χk z) := by
          simp only [f, φ₂, neg_add, Real.exp_add]; ring
        rw [h2]
        have hM_lt : Mv (k + j + 2) ≤ Mv (k + j + 2) + 1 := by linarith
        have hden_le : (Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) * (2 : ℝ) ^ j ≤
            (Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) * (2 : ℝ) ^ j + 1 := by
          linarith
        have hden_pos : 0 < (Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) *
            (2 : ℝ) ^ j := by have := hMv_nn (k + j + 2); positivity
        calc (‖vt I z‖ ^ 2 * Real.exp (-ρt z)) * Real.exp (-χk z)
            ≤ Mv (k + j + 2) *
                ((Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) *
                  (2 : ℝ) ^ j + 1)⁻¹ :=
              mul_le_mul h1 hexp_le (Real.exp_nonneg _) (hMv_nn (k + j + 2))
          _ ≤ (Mv (k + j + 2) + 1) *
                ((Mv (k + j + 2) + 1) * ((μ (Kset (k + j + 2))).toReal + 1) *
                  (2 : ℝ) ^ j)⁻¹ :=
              mul_le_mul hM_lt (inv_anti₀ hden_pos hden_le) (by positivity) (by
                have := hMv_nn (k + j + 2); positivity)
          _ = (((μ (Kset (k + j + 2))).toReal + 1)⁻¹) * (2 : ℝ)⁻¹ ^ j := by
              have hne1 : Mv (k + j + 2) + 1 ≠ 0 := by have := hMv_nn (k + j + 2); positivity
              have hne2 : (μ (Kset (k + j + 2))).toReal + 1 ≠ 0 := by positivity
              rw [inv_pow]; field_simp [hne1, hne2]
      have hA_meas : MeasurableSet (A j) := by
        have heq : A j = Kset (k + j + 2) \ Oset (k + j + 1) := by
          ext z; simp only [A, Kset, Oset, Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
          constructor
          · rintro ⟨hzU, hlo, hhi⟩
            exact ⟨⟨hzU, hhi⟩, fun _ ↦ by push_cast; linarith⟩
          · rintro ⟨⟨hzU, hhi⟩, hlo⟩
            exact ⟨hzU, by have := hlo hzU; push_cast at this; linarith, hhi⟩
        rw [heq]
        exact (hK_cpt (k + j + 2)).isClosed.measurableSet.diff
          (hO_open (k + j + 1)).measurableSet
      let cj : ℝ := ((μ (Kset (k + j + 2))).toReal + 1)⁻¹ * (2 : ℝ)⁻¹ ^ j
      have hcj_nn : 0 ≤ cj := by positivity
      calc ∫⁻ z in A j, ‖f z‖ₑ ∂μ
          ≤ ∫⁻ _ in A j, ENNReal.ofReal cj ∂μ := by
            refine setLIntegral_mono_ae' hA_meas (.of_forall fun z hz ↦ ?_)
            rw [Real.eNorm_eq_ofReal (hf_nn z)]
            exact ENNReal.ofReal_le_ofReal (hpt z hz)
        _ = ENNReal.ofReal cj * μ (A j) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal cj * μ (Kset (k + j + 2)) := by
            gcongr
        _ = ENNReal.ofReal (cj * (μ (Kset (k + j + 2))).toReal) := by
            rw [ENNReal.ofReal_mul hcj_nn,
              ENNReal.ofReal_toReal (hK_cpt (k + j + 2)).measure_lt_top.ne]
        _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [cj]
            have hden : 0 < (μ (Kset (k + j + 2))).toReal + 1 := by positivity
            have hle1 : ((μ (Kset (k + j + 2))).toReal + 1)⁻¹ *
                (μ (Kset (k + j + 2))).toReal ≤ 1 := by
              rw [inv_mul_le_iff₀ hden]; linarith
            calc ((μ (Kset (k + j + 2))).toReal + 1)⁻¹ * (2 : ℝ)⁻¹ ^ j *
                  (μ (Kset (k + j + 2))).toReal
                = (((μ (Kset (k + j + 2))).toReal + 1)⁻¹ * (μ (Kset (k + j + 2))).toReal) *
                    (2 : ℝ)⁻¹ ^ j := by ring
              _ ≤ 1 * (2 : ℝ)⁻¹ ^ j :=
                  mul_le_mul_of_nonneg_right hle1 (by positivity)
              _ = (2 : ℝ)⁻¹ ^ j := one_mul _
    have hsum_lt : ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) < ⊤ := by
      have heq (j : ℕ) : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) = ((2 : ℝ≥0∞)⁻¹) ^ j := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two]
        simp
      simp_rw [heq, ENNReal.tsum_geometric]
      have hne : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ ≠ 0 := by
        intro h
        have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ := tsub_eq_zero_iff_le.1 h
        have h2 : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
        exact not_le_of_gt h2 h1
      exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hne)
    calc ∫⁻ z in U, ‖f z‖ₑ ∂μ
        ≤ ∫⁻ z in Kset (k + 1) ∪ ⋃ j : ℕ, A j, ‖f z‖ₑ ∂μ :=
          lintegral_mono_set hU_cov
      _ ≤ (∫⁻ z in Kset (k + 1), ‖f z‖ₑ ∂μ) + ∫⁻ z in ⋃ j : ℕ, A j, ‖f z‖ₑ ∂μ :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ z in Kset (k + 1), ‖f z‖ₑ ∂μ) + ∑' j : ℕ, ∫⁻ z in A j, ‖f z‖ₑ ∂μ :=
          add_le_add le_rfl (lintegral_iUnion_le _ _)
      _ ≤ (∫⁻ z in Kset (k + 1), ‖f z‖ₑ ∂μ) + ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) :=
          add_le_add le_rfl (tsum_le_tsum hA_le)
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hbase_lt, hsum_lt⟩
  -- Weak `∂̄`-closedness of `vt` on `U`.
  have hvt_cl : HasWeakDelBarFormOn μ U (q + 1) vt 0 := by
    have hvt_c1 (I : Finset (Fin n))
        (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
        ContDiffOn ℝ 1 (vt I) U := by
      have hcard : I.card = q + 1 := (Finset.mem_powersetCard.1 hI).2
      have heq : vt I = fun w ↦ v (I.orderEmbOfFin hcard) ((piEquiv n).symm w) :=
        funext fun w ↦ liftDolbeaultForm_apply_of_card v hcard w
      rw [heq]
      exact (hv.1 _).comp
        ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn hmap_symm
    refine (HasWeakDelBarFormOn.of_contDiffOn (μ := μ) hU hvt_c1).congr_ae hU
      (fun _ _ ↦ EventuallyEq.rfl) fun M hM ↦ ?_
    refine (ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z hz ↦ ?_)
    let J : Fin (q + 2) ↪o Fin n := (orderEmbEquivPowersetCard n (q + 2)).symm ⟨M, hM⟩
    have hJ : orderEmbToFinset J = M := by
      have h := (orderEmbEquivPowersetCard n (q + 2)).apply_symm_apply ⟨M, hM⟩
      exact congrArg Subtype.val h
    have hz_eq : z = piEquiv n ((piEquiv n).symm z) := ((piEquiv n).apply_symm_apply z).symm
    rw [← hJ, hz_eq]
    change delBarCoeff (liftDolbeaultForm v) (orderEmbToFinset J)
      (piEquiv n ((piEquiv n).symm z)) = 0
    rw [delBarCoeff_liftDolbeaultForm]
    exact hv.2 J ((piEquiv n).symm z) (hmap_symm hz)
  -- Pull `I₀` to `U` under `piMeasEquiv`.
  let I₀ : ℝ := ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z)
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg hD.measurableSet fun z hz ↦
    mul_nonneg (weightedCurvatureQuad_nonneg (hρ.2.2 z hz) v) (Real.exp_nonneg _)
  have hpre_U : (piMeasEquiv n).symm ⁻¹' D = U := by
    ext z
    constructor
    · intro hz; exact ⟨(piEquiv n).symm z, hz, (piEquiv n).apply_symm_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      change (piEquiv n).symm (piEquiv n w) ∈ D
      rwa [(piEquiv n).symm_apply_apply]
  have hF_intU : IntegrableOn
      (fun z ↦ weightedCurvatureQuad ρ v ((piEquiv n).symm z) * Real.exp (-ρt z)) U μ := by
    have hmp := measurePreserving_piMeasEquiv_symm n
    have h1 := (hmp.integrableOn_comp_preimage (piMeasEquiv n).symm.measurableEmbedding
      (s := D) (f := fun w ↦ weightedCurvatureQuad ρ v w * Real.exp (-ρ w))).2 hv_int
    rwa [hpre_U] at h1
  have hI₀_eq : I₀ =
      ∫ z in U, weightedCurvatureQuad ρ v ((piEquiv n).symm z) * Real.exp (-ρt z) ∂μ := by
    have hmp := measurePreserving_piMeasEquiv_symm n
    have h1 := hmp.setIntegral_preimage_emb (piMeasEquiv n).symm.measurableEmbedding
      (fun w ↦ weightedCurvatureQuad ρ v w * Real.exp (-ρ w)) D
    rw [hpre_U] at h1
    exact h1.symm
  -- Helper: `θ₁ ψ K = e^{-ψk} * weightedDelBarAdj φ₂ ψ K` is continuous, compactly supported,
  -- hence in `L²(U, φ₁)`.
  let θ₁ (ψ : Finset (Fin n) → (Fin n → ℂ) → ℂ) (K : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
    (Real.exp (-ψk z) : ℂ) * weightedDelBarAdj φ₂ ψ K z
  have hθ₁_prop (ψ : c2CompactFormsOn U (q + 1)) (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      Continuous (θ₁ ψ.1 K) ∧ HasCompactSupport (θ₁ ψ.1 K) ∧ tsupport (θ₁ ψ.1 K) ⊆ U ∧
        MemLp (θ₁ ψ.1 K) 2 ν₁ := by
    let S : Set (Fin n → ℂ) :=
      ⋃ j ∈ Finset.univ \ K, tsupport (ψ.1 (insert j K))
    have hS_cpt : IsCompact S := (Finset.univ \ K).isCompact_biUnion fun j hj ↦ by
      have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact (ψ.2 _ hI).2.1
    have hS_sub : S ⊆ U := iUnion₂_subset fun j hj ↦ by
      have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact (ψ.2 _ hI).2.2
    have hts : tsupport (θ₁ ψ.1 K) ⊆ S :=
      closure_minimal (fun z hz ↦ by
        by_contra hnot
        have hadj0 : weightedDelBarAdj φ₂ ψ.1 K z = 0 := by
          rw [weightedDelBarAdj_def, neg_eq_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjnot : z ∉ tsupport (ψ.1 (insert j K)) := fun hm ↦
            hnot (mem_iUnion₂.2 ⟨j, hj, hm⟩)
          have h0 : ψ.1 (insert j K) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hjnot
          rw [twistedWirtingerDeriv_def, h0.wirtingerDeriv_eq, h0.self_of_nhds,
            wirtingerDeriv_apply]; simp
        exact hz (by simp [θ₁, hadj0])) hS_cpt.isClosed
    have hcpt : HasCompactSupport (θ₁ ψ.1 K) := hS_cpt.of_isClosed_subset (isClosed_tsupport _) hts
    have hcontOn : ContinuousOn (θ₁ ψ.1 K) U := by
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hψk_sm.continuousOn.neg)).mul ?_
      rw [funext (weightedDelBarAdj_def φ₂ ψ.1 K)]
      refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
      have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact continuousOn_const.mul
        ((contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hφ₂_c2
          ((ψ.2 _ hI).1.contDiffOn.of_le (by norm_num)) (by norm_num) j).continuousOn)
    have hcont : Continuous (θ₁ ψ.1 K) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ S
      · exact hcontOn.continuousAt (hU.mem_nhds (hS_sub hz))
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun hm ↦ hz (hts hm))] with y hy
        exact hy.symm
    exact ⟨hcont, hcpt, hts.trans hS_sub,
      memLp_two_open_of_continuous_compact hU hφ₁_c2.continuousOn hcont hcpt (hts.trans hS_sub)⟩
  -- Core a priori duality estimate for every `ψ : c2CompactFormsOn U (q + 1)`.
  have hduality (ψ : c2CompactFormsOn U (q + 1)) :
      ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ.1 I z * Real.exp (-φ₂ z) ∂μ‖ ≤
        √(2 * I₀) * √(∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖θ₁ ψ.1 K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ) := by
    obtain ⟨g, hg_mem₂, hpair_eq, hg_cl, hg_adj₂⟩ :=
      exists_projected_closed_form hU hφ₂_c2 hvt_mem₂ hvt_cl ψ
    let Eθ : ℝ := ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      ∫ z in U, ‖θ₁ ψ.1 K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ
    have hEθ_nn : 0 ≤ Eθ := Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg hU.measurableSet fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    let Q (z : Fin n → ℂ) : ℝ :=
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re
    have hQ_eq (z : Fin n → ℂ) (hz : z ∈ U) :
        Q z = (star (fun I : Fin (q + 1) ↪o Fin n ↦ g (orderEmbToFinset I) z) ⬝ᵥ
          (compoundCurvatureMatrix (q := q + 1) ρ ((piEquiv n).symm z) *ᵥ
            fun I : Fin (q + 1) ↪o Fin n ↦ g (orderEmbToFinset I) z)).re := by
      let gf : DolbeaultForm n (q + 1) := unliftDolbeaultForm g
      have hslice (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
          signedFormSlice (liftDolbeaultForm gf) K z = signedFormSlice g K z := by
        ext j
        by_cases hj : j ∈ K
        · simp [hj]
        · simp only [signedFormSlice_of_notMem _ _ hj]
          congr 1
          have hcard : (insert j K).card = q + 1 := by
            rw [Finset.card_insert_of_notMem hj, (Finset.mem_powersetCard.1 hK).2]
          rw [liftDolbeaultForm_apply_of_card gf hcard]
          dsimp only [gf]
          rw [unliftDolbeaultForm_apply]
          have hord : orderEmbToFinset ((insert j K).orderEmbOfFin hcard) = insert j K := by
            ext x; simp [orderEmbToFinset_def]
          rw [hord, (piEquiv n).apply_symm_apply]
      have hz_eq : z = piEquiv n ((piEquiv n).symm z) := ((piEquiv n).apply_symm_apply z).symm
      have hsum := congrArg Complex.re
        (sum_leviForm_signedFormSlice_eq_compoundCurvature (q := q)
          (hρ.1.contDiffAt (hD.mem_nhds (hmap_symm hz))) gf)
      rw [Complex.re_sum] at hsum
      have hLHS : Q z = ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          (leviForm ρt (piEquiv n ((piEquiv n).symm z))
            (signedFormSlice (liftDolbeaultForm gf) K (piEquiv n ((piEquiv n).symm z)))
            (signedFormSlice (liftDolbeaultForm gf) K (piEquiv n ((piEquiv n).symm z)))).re := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        rw [← hz_eq, hslice K hK]
      rw [hLHS, hsum]
      congr 2
    have hlevi_ρt_nn (z : Fin n → ℂ) (hz : z ∈ U) (w : Fin n → ℂ) :
        0 ≤ (leviForm ρt z w w).re := by
      have hz_eq : z = piEquiv n ((piEquiv n).symm z) := ((piEquiv n).apply_symm_apply z).symm
      rw [hz_eq, leviForm_comp_piEquiv_symm (hρ.1.contDiffAt (hD.mem_nhds (hmap_symm hz)))]
      exact (posSemidef_leviMatrix_of_isPlurisubharmonicOn hD hρ.1 hρ.2.1
        (hmap_symm hz)).re_dotProduct_nonneg w
    have hQ_nn (z : Fin n → ℂ) (hz : z ∈ U) : 0 ≤ Q z :=
      Finset.sum_nonneg fun K _ ↦ hlevi_ρt_nn z hz _
    obtain ⟨hQ_intU, hQ_bound⟩ := compound_three_weight_curvature_est hU hΨt_sm hΨt_levi
      hK_cpt hρt_c2 hlevi_ρt_nn hη_sm hη_01 hη_one hη_cpt hη_ts hSη_nn hSη_bound k
      hγ_sm hγ_pos (fun j t ht ↦ (hγ_ge j t ht).1) hr_sm hr_pos hgrad_dom
      hg_mem₂ hg_cl hg_adj₂ (hθ₁_prop ψ)
    -- Step C: Pointwise Hermitian PD Cauchy–Schwarz + `L²` Cauchy–Schwarz!
    rw [hpair_eq]
    have hpair_int (I : Finset (Fin n))
        (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
        IntegrableOn (fun z ↦ conj (vt I z) * g I z * Real.exp (-φ₂ z)) U μ := by
      have hi := L2.integrable_inner (𝕜 := ℂ) ((hvt_mem₂ I hI).toLp (vt I))
        ((hg_mem₂ I hI).toLp (g I))
      have hi_eq : Integrable (fun z ↦ conj (vt I z) * g I z) ν₂ :=
        hi.congr ((hvt_mem₂ I hI).coeFn_toLp.and (hg_mem₂ I hI).coeFn_toLp |>.mono
          fun z ⟨h1, h2⟩ ↦ by
            dsimp only; rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm])
      have hi' : Integrable (fun z ↦ conj (vt I z) * g I z * Real.exp (-U.indicator φ₂ z))
          (μ.restrict U) := by
        have h1 := (integrable_expWeightMeasure_iff hφ₂_meas).1 hi_eq
        refine h1.congr (.of_forall fun z ↦ ?_)
        change (Real.exp (-U.indicator φ₂ z) : ℝ) • (conj (vt I z) * g I z) = _
        rw [Complex.real_smul]; ring
      exact hi'.congr ((ae_restrict_iff' hU.measurableSet).2
        (.of_forall fun z hz ↦ by simp [Set.indicator_of_mem hz]))
    rw [← integral_finsetSum _ hpair_int]
    let f1 (z : Fin n → ℂ) : ℝ :=
      if z ∈ U then weightedCurvatureQuad ρ v ((piEquiv n).symm z) * Real.exp (-ρt z) else 0
    let f2 (z : Fin n → ℂ) : ℝ :=
      if z ∈ U then Q z * Real.exp (-φ₃ z) else 0
    have hf1_nn (z : Fin n → ℂ) : 0 ≤ f1 z := by
      dsimp only [f1]; split_ifs with hz
      · exact mul_nonneg (weightedCurvatureQuad_nonneg (hρ.2.2 _ (hmap_symm hz)) v)
          (Real.exp_nonneg _)
      · exact le_rfl
    have hf2_nn (z : Fin n → ℂ) : 0 ≤ f2 z := by
      dsimp only [f2]; split_ifs with hz
      · exact mul_nonneg (hQ_nn z hz) (Real.exp_nonneg _)
      · exact le_rfl
    have hf1_int : IntegrableOn f1 U μ :=
      hF_intU.congr_fun (fun z hz ↦ by simp [f1, hz]) hU.measurableSet
    have hf2_int : IntegrableOn f2 U μ :=
      hQ_intU.congr_fun (fun z hz ↦ by
        dsimp only [f2, Q, φ₃, χk, ψk, Function.comp_apply]; simp only [hz, ↓reduceIte])
        hU.measurableSet
    have hcs_int := integral_sqrt_mul_sqrt_le (μ := μ.restrict U) hf1_nn hf2_nn hf1_int hf2_int
    have hpt_norm (z : Fin n → ℂ) (hz : z ∈ U) :
        ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z * Real.exp (-φ₂ z)‖ ≤ √(f1 z) * √(f2 z) := by
      rw [← Finset.sum_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hdot : ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z =
          star (fun J : Fin (q + 1) ↪o Fin n ↦ v J ((piEquiv n).symm z)) ⬝ᵥ
            fun J : Fin (q + 1) ↪o Fin n ↦ g (orderEmbToFinset J) z := by
        rw [← Finset.sum_attach (powersetCard (q + 1) Finset.univ)]
        symm
        refine Fintype.sum_equiv (orderEmbEquivPowersetCard n (q + 1)) _ _ fun J ↦ ?_
        change conj (v J ((piEquiv n).symm z)) * g (orderEmbToFinset J) z =
          conj (vt (orderEmbToFinset J) z) * g (orderEmbToFinset J) z
        rw [show vt (orderEmbToFinset J) z = v J ((piEquiv n).symm z) from
          liftDolbeaultForm_orderEmbToFinset v J z]
      rw [hdot]
      have hA_pd := isCompoundPosDef_iff.1 (hρ.2.2 ((piEquiv n).symm z) (hmap_symm hz))
      have hpd_cs := norm_dotProduct_sq_le_quad_inv_mul_quad hA_pd
        (fun J : Fin (q + 1) ↪o Fin n ↦ v J ((piEquiv n).symm z))
        (fun J : Fin (q + 1) ↪o Fin n ↦ g (orderEmbToFinset J) z)
      rw [← weightedCurvatureQuad_apply, ← hQ_eq z hz] at hpd_cs
      have hexp_le : (Real.exp (-φ₂ z)) ^ 2 ≤ Real.exp (-ρt z) * Real.exp (-φ₃ z) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := hφ₁_ge z hz
        dsimp only [φ₁, φ₂, φ₃] at h1 ⊢
        linarith
      have hsq : (‖star (fun J : Fin (q + 1) ↪o Fin n ↦ v J ((piEquiv n).symm z)) ⬝ᵥ
            fun J : Fin (q + 1) ↪o Fin n ↦ g (orderEmbToFinset J) z‖ *
            Real.exp (-φ₂ z)) ^ 2 ≤ f1 z * f2 z := by
        rw [mul_pow]
        simp only [f1, f2, hz, ↓reduceIte]
        calc _ ≤ (weightedCurvatureQuad ρ v ((piEquiv n).symm z) * Q z) *
              (Real.exp (-ρt z) * Real.exp (-φ₃ z)) :=
            mul_le_mul hpd_cs hexp_le (sq_nonneg _)
              (mul_nonneg (weightedCurvatureQuad_nonneg (hρ.2.2 _ (hmap_symm hz)) v) (hQ_nn z hz))
          _ = weightedCurvatureQuad ρ v ((piEquiv n).symm z) * Real.exp (-ρt z) *
              (Q z * Real.exp (-φ₃ z)) := by ring
      rw [← Real.sqrt_mul (hf1_nn z)]
      exact (Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hf1_eq : ∫ z in U, f1 z ∂μ = I₀ := by
      rw [hI₀_eq]
      exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [f1, hz]
    have hf2_eq : ∫ z in U, f2 z ∂μ = ∫ z in U, Q z * Real.exp (-φ₃ z) ∂μ :=
      setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [f2, hz]
    calc ‖∫ z in U, ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z * Real.exp (-φ₂ z) ∂μ‖
        ≤ ∫ z in U, ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z * Real.exp (-φ₂ z)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in U, √(f1 z) * √(f2 z) ∂μ :=
          setIntegral_mono_on (integrable_finsetSum _ hpair_int).norm hcs_int.1 hU.measurableSet
            hpt_norm
      _ ≤ √(∫ z in U, f1 z ∂μ) * √(∫ z in U, f2 z ∂μ) := hcs_int.2
      _ ≤ √I₀ * √(2 * Eθ) := by
          rw [hf1_eq, hf2_eq]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ_bound) (Real.sqrt_nonneg _)
      _ = √(2 * I₀) * √Eθ := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]; ring
  -- Riesz representation on `PiLp 2 (fun _ : FormIdx n q ↦ Lp ℂ 2 ν₁)`.
  let T : c2CompactFormsOn U (q + 1) →ₗ[ℂ] PiLp 2 (fun _ : FormIdx n q ↦ Lp ℂ 2 ν₁) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun K : FormIdx n q ↦
        (hθ₁_prop ψ K.1 K.2).2.2.2.toLp (θ₁ ψ.1 K.1)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext1 K
        refine Lp.ext ?_
        filter_upwards [(hθ₁_prop (ψ₁ + ψ₂) K.1 K.2).2.2.2.coeFn_toLp,
          Lp.coeFn_add ((hθ₁_prop ψ₁ K.1 K.2).2.2.2.toLp (θ₁ ψ₁.1 K.1))
            ((hθ₁_prop ψ₂ K.1 K.2).2.2.2.toLp (θ₁ ψ₂.1 K.1)),
          (hθ₁_prop ψ₁ K.1 K.2).2.2.2.coeFn_toLp,
          (hθ₁_prop ψ₂ K.1 K.2).2.2.2.coeFn_toLp] with z hz had h1 h2
        rw [hz, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
          had, Pi.add_apply, h1, h2]
        dsimp only [θ₁]
        rw [← mul_add]
        congr 1
        rw [weightedDelBarAdj_def, weightedDelBarAdj_def, weightedDelBarAdj_def, ← neg_add,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hI : insert j K.1 ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
              (Finset.mem_powersetCard.1 K.2).2]⟩
        rw [← mul_add]
        congr 1
        exact twistedWirtingerDeriv_add (φ := φ₂) ((ψ₁.2 _ hI).1.differentiable (by norm_num) z)
          ((ψ₂.2 _ hI).1.differentiable (by norm_num) z) j
      map_smul' := fun c ψ ↦ by
        ext1 K
        refine Lp.ext ?_
        filter_upwards [(hθ₁_prop (c • ψ) K.1 K.2).2.2.2.coeFn_toLp,
          Lp.coeFn_smul c ((hθ₁_prop ψ K.1 K.2).2.2.2.toLp (θ₁ ψ.1 K.1)),
          (hθ₁_prop ψ K.1 K.2).2.2.2.coeFn_toLp] with z hz hsm h1
        rw [hz, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp,
          hsm, Pi.smul_apply, h1, smul_eq_mul]
        dsimp only [θ₁]
        have htw : weightedDelBarAdj φ₂ (c • ψ).1 K.1 z = c * weightedDelBarAdj φ₂ ψ.1 K.1 z := by
          rw [weightedDelBarAdj_def, weightedDelBarAdj_def, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1' : twistedWirtingerDeriv φ₂ j (fun y ↦ c * ψ.1 (insert j K.1) y) z =
              c * twistedWirtingerDeriv φ₂ j (ψ.1 (insert j K.1)) z :=
            twistedWirtingerDeriv_const_mul φ₂ j c (ψ.1 (insert j K.1)) z
          change (-1 : ℂ) ^ #{i ∈ K.1 | i < j} *
              twistedWirtingerDeriv φ₂ j (fun y ↦ c * ψ.1 (insert j K.1) y) z = _
          rw [h1']; ring
        rw [htw]; ring }
  have hψ_mem₂ (ψ : c2CompactFormsOn U (q + 1)) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) : MemLp (ψ.1 I) 2 ν₂ :=
    memLp_two_open_of_continuous_compact hU hφ₂_c2.continuousOn (ψ.2 I hI).1.continuous
      (ψ.2 I hI).2.1 (ψ.2 I hI).2.2
  let L : c2CompactFormsOn U (q + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
        ∫ z in U, conj (vt I z) * ψ.1 I z * Real.exp (-φ₂ z) ∂μ
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hi (ψ : c2CompactFormsOn U (q + 1)) :
            IntegrableOn (fun z ↦ conj (vt I z) * ψ.1 I z * Real.exp (-φ₂ z)) U μ := by
          have hi_eq : Integrable (fun z ↦ conj (vt I z) * ψ.1 I z) ν₂ :=
            (L2.integrable_inner (𝕜 := ℂ) ((hvt_mem₂ I hI).toLp (vt I))
              ((hψ_mem₂ ψ I hI).toLp (ψ.1 I))).congr
              ((hvt_mem₂ I hI).coeFn_toLp.and (hψ_mem₂ ψ I hI).coeFn_toLp |>.mono
                fun z ⟨h1, h2⟩ ↦ by
                  dsimp only; rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm])
          have h' : Integrable (fun z ↦ conj (vt I z) * ψ.1 I z * Real.exp (-U.indicator φ₂ z))
              (μ.restrict U) :=
            ((integrable_expWeightMeasure_iff hφ₂_meas).1 hi_eq).congr (.of_forall fun z ↦ by
              change (Real.exp (-U.indicator φ₂ z) : ℝ) • (conj (vt I z) * ψ.1 I z) = _
              rw [Complex.real_smul]; ring)
          exact h'.congr ((ae_restrict_iff' hU.measurableSet).2
            (.of_forall fun z hz ↦ by simp [Set.indicator_of_mem hz]))
        rw [← integral_add (hi ψ₁) (hi ψ₂)]
        exact setIntegral_congr_fun hU.measurableSet fun z _ ↦ by
          change conj (vt I z) * (ψ₁.1 I z + ψ₂.1 I z) * _ = _; ring
      map_smul' := fun c ψ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hU.measurableSet fun z _ ↦ by
          change conj (vt I z) * (c * ψ.1 I z) * _ = _; ring }
  let V := LinearMap.range T
  let Vbar := V.topologicalClosure
  let e : c2CompactFormsOn U (q + 1) →ₗ[ℂ] Vbar :=
    T.codRestrict Vbar fun ψ ↦ V.le_topologicalClosure (LinearMap.mem_range_self T ψ)
  have he_dense : DenseRange e := fun y ↦ mem_closure_iff_nhds.2 fun W hW ↦ by
    rw [nhds_induced] at hW
    obtain ⟨W', hW'_nhds, hW'W⟩ := hW
    obtain ⟨_, hw', ψ, rfl⟩ := mem_closure_iff_nhds.1 y.2 W' hW'_nhds
    exact ⟨e ψ, hW'W hw', ⟨ψ, rfl⟩⟩
  have he_norm_sq (ψ : c2CompactFormsOn U (q + 1)) :
      ‖e ψ‖ ^ 2 = ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∫ z in U, ‖θ₁ ψ.1 K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ := by
    change ‖T ψ‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach (powersetCard q Finset.univ)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    change ‖(hθ₁_prop ψ K.1 K.2).2.2.2.toLp (θ₁ ψ.1 K.1)‖ ^ 2 = _
    rw [norm_toLp_expWeightMeasure_sq hφ₁_meas (hθ₁_prop ψ K.1 K.2).2.2.2]
    exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [Set.indicator_of_mem hz]
  have hL_bound (ψ : c2CompactFormsOn U (q + 1)) : ‖L ψ‖ ≤ √(2 * I₀) * ‖e ψ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (e ψ)), he_norm_sq ψ]
    exact hduality ψ
  let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
  have hℓ_norm : ‖ℓ‖ ≤ √(2 * I₀) :=
    LinearMap.opNorm_extendOfNorm_le he_dense (Real.sqrt_nonneg _) hL_bound
  let U_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
  let U_H₁ : PiLp 2 (fun _ : FormIdx n q ↦ Lp ℂ 2 ν₁) := U_sub.1
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
    fun K ↦ if h : K ∈ powersetCard q (Finset.univ : Finset (Fin n)) then
      (U_H₁ ⟨K, h⟩ : (Fin n → ℂ) → ℂ) else 0
  have hu_mem₁ (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) : MemLp (u K) 2 ν₁ := by
    simp only [u, hK, ↓reduceDIte]; exact Lp.memLp (U_H₁ ⟨K, hK⟩)
  have hu_int (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-φ₁ z)) U μ :=
    (integrableOn_exp_neg_iff_indicator_open hU).2
      ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K hK)).2
  have hu_norm_sq :
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ ≤ 2 * I₀ := by
    have heq : ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ = ‖U_H₁‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach (powersetCard q Finset.univ)]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have hK_eq : U_H₁ K = (hu_mem₁ K.1 K.2).toLp (u K.1) := by
        rcases K with ⟨K, hK⟩
        refine Lp.ext ?_
        filter_upwards [(hu_mem₁ K hK).coeFn_toLp] with z hz
        simpa only [u, hK, ↓reduceDIte] using hz.symm
      rw [hK_eq, norm_toLp_expWeightMeasure_sq hφ₁_meas (hu_mem₁ K.1 K.2)]
      exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [Set.indicator_of_mem hz]
    rw [heq]
    have hnorm : ‖U_H₁‖ ≤ √(2 * I₀) :=
      (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ Vbar).symm ℓ).trans_le hℓ_norm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt (by linarith))
  -- Pairing identity for `u`:
  have hpair_u (ψ : c2CompactFormsOn U (q + 1)) :
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ.1 K z * Real.exp (-φ₂ z) ∂μ =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ.1 I z * Real.exp (-φ₂ z) ∂μ := by
    have h1 : ⟪U_sub, e ψ⟫_ℂ = L ψ :=
      (InnerProductSpace.toDual_symm_apply.trans
        (LinearMap.extendOfNorm_eq he_dense ⟨√(2 * I₀), hL_bound⟩ ψ))
    have hLHS : ⟪U_sub, e ψ⟫_ℂ =
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ.1 K z * Real.exp (-φ₂ z) ∂μ := by
      change ⟪U_H₁, T ψ⟫_ℂ = _
      rw [PiLp.inner_apply, ← Finset.sum_attach (powersetCard q Finset.univ)]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have hK_eq : U_H₁ K = (hu_mem₁ K.1 K.2).toLp (u K.1) := by
        rcases K with ⟨K, hK⟩
        refine Lp.ext ?_
        filter_upwards [(hu_mem₁ K hK).coeFn_toLp] with z hz
        simpa only [u, hK, ↓reduceDIte] using hz.symm
      change ⟪U_H₁ K, (hθ₁_prop ψ K.1 K.2).2.2.2.toLp (θ₁ ψ.1 K.1)⟫_ℂ = _
      rw [hK_eq, inner_toLp_expWeightMeasure hφ₁_meas]
      refine setIntegral_congr_fun hU.measurableSet fun z hz ↦ ?_
      simp only [Set.indicator_of_mem hz, θ₁]
      have he : (Real.exp (-ψk z) : ℂ) * (Real.exp (-φ₁ z) : ℂ) = (Real.exp (-φ₂ z) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; simp only [φ₁, φ₂]; ring
      linear_combination conj (u K.1 z) * weightedDelBarAdj φ₂ ψ.1 K.1 z * he
    exact hLHS.symm.trans h1
  -- Deduce `HasWeakDelBarFormOn μ U q u vt`.
  have hu_weak : HasWeakDelBarFormOn μ U q u vt := by
    refine ⟨fun K hK ↦ locallyIntegrableOn_of_weighted_l2_open hU hφ₁_c2.continuousOn
      ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K hK)).1 (hu_int K hK),
      fun I hI ↦ (hvt_cont I hI).locallyIntegrableOn hU.measurableSet,
      fun η hη hηc hηs I₀ hI₀ ↦ ?_⟩
    let ψ_fn : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
      fun I y ↦ if I = I₀ then (Real.exp (φ₂ y) : ℂ) * conj (η y) else 0
    have hψ_mem : ψ_fn ∈ c2CompactFormsOn U (q + 1) := fun I _ ↦ by
      by_cases hI : I = I₀
      · subst hI
        simp only [ψ_fn, ↓reduceIte]
        have he_c2 : ContDiffOn ℝ 2 (fun y ↦ (Real.exp (φ₂ y) : ℂ)) U :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hφ₂_c2)
        have hη_conj_c2 : ContDiff ℝ 2 (fun y ↦ conj (η y)) :=
          conjCLE.contDiff.comp (hη.of_le (by simp))
        have hc2 : ContDiff ℝ 2 (fun y ↦ (Real.exp (φ₂ y) : ℂ) * conj (η y)) := by
          rw [contDiff_iff_contDiffAt]
          intro y
          by_cases hy : y ∈ U
          · exact (he_c2.contDiffAt (hU.mem_nhds hy)).mul hη_conj_c2.contDiffAt
          · have h0 : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hy (hηs hm)
            exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
              (h0.mono fun w hw ↦ by simp [hw])
        have hts : tsupport (fun y ↦ (Real.exp (φ₂ y) : ℂ) * conj (η y)) ⊆ tsupport η :=
          closure_minimal (fun y hy ↦ by
            by_contra hnot
            exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport η)
        exact ⟨hc2, hηc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hηs⟩
      · simp only [ψ_fn, hI, ↓reduceIte]
        exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
    have hid := congrArg conj (hpair_u ⟨ψ_fn, hψ_mem⟩)
    have hR_conj :
        conj (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ_fn I z * Real.exp (-φ₂ z) ∂μ) =
        ∫ z, vt I₀ z * η z ∂μ := by
      rw [Finset.sum_eq_single I₀ (fun I _ hne ↦ by simp [ψ_fn, hne]) (fun h ↦ absurd hI₀ h),
        ← integral_conj]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun z ↦ vt I₀ z * η z)
        fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hηs hm)]]
      refine setIntegral_congr_fun hU.measurableSet fun z _ ↦ ?_
      simp only [ψ_fn, ↓reduceIte, map_mul, conj_conj, conj_ofReal]
      have hexp : (Real.exp (φ₂ z) : ℂ) * (Real.exp (-φ₂ z) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      linear_combination vt I₀ z * η z * hexp
    have hL_conj :
        conj (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ_fn K z * Real.exp (-φ₂ z) ∂μ) =
        -∑ j ∈ I₀, (-1 : ℂ) ^ #{i ∈ I₀ | i < j} *
          ∫ z, u (I₀.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
      rw [map_sum]
      have hK_eval (K : Finset (Fin n))
          (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
          conj (∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ_fn K z * Real.exp (-φ₂ z) ∂μ) =
            -∑ j ∈ I₀, if I₀.erase j = K then
              (-1 : ℂ) ^ #{i ∈ I₀ | i < j} *
                ∫ z, u K z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ
            else 0 := by
        rw [← integral_conj]
        have hpt (z : Fin n → ℂ) (hz : z ∈ U) :
            conj (conj (u K z) * weightedDelBarAdj φ₂ ψ_fn K z * Real.exp (-φ₂ z)) =
              -∑ j ∈ I₀, if I₀.erase j = K then
                (-1 : ℂ) ^ #{i ∈ I₀ | i < j} *
                  (u K z * conjWirtingerDeriv η z (Pi.single j 1))
              else 0 := by
          have hw := weightedDelBarAdj_single_exp_mul_conj_of_mem hU hφ₂_c2 hη hI₀ hK hz
          dsimp only at hw
          simp only [map_mul, conj_conj, conj_ofReal]
          rw [mul_assoc, hw, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        rw [setIntegral_congr_fun hU.measurableSet hpt, integral_neg]
        congr 1
        have hint_j (j : Fin n) :
            IntegrableOn (fun z ↦ if I₀.erase j = K then
              (-1 : ℂ) ^ #{i ∈ I₀ | i < j} * (u K z * conjWirtingerDeriv η z (Pi.single j 1))
            else 0) U μ := by
          split_ifs
          · have hd_c : Continuous fun z ↦ conjWirtingerDeriv η z (Pi.single j 1) := by
              have d := (hη.of_le (by simp)).continuous_fderiv one_ne_zero
              simp only [conjWirtingerDeriv_apply]
              exact (((d.clm_apply continuous_const).add
                ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
            have hd_ts : tsupport (fun z ↦ conjWirtingerDeriv η z (Pi.single j 1)) ⊆ tsupport η :=
              closure_minimal (fun z hz ↦ by
                by_contra hnot
                have h0 := notMem_tsupport_iff_eventuallyEq.1 hnot
                exact hz (by simp [h0.conjWirtingerDeriv_eq]))
                (isClosed_tsupport η)
            have hd_cpt := hηc.of_isClosed_subset (isClosed_tsupport _) hd_ts
            have hu_loc := locallyIntegrableOn_of_weighted_l2_open hU hφ₁_c2.continuousOn
              ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K hK)).1 (hu_int K hK)
            exact ((locallyIntegrableOn_integrable_mul_right hu_loc hd_c hd_cpt
              (hd_ts.trans hηs)).const_mul _).integrableOn
          · exact integrableOn_zero
        rw [integral_finsetSum _ fun j _ ↦ hint_j j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [integral_const_mul]
          congr 1
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
            have h0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hηs hm)
            simp [h0.conjWirtingerDeriv_eq]
        · exact integral_zero _ _
      rw [Finset.sum_congr rfl hK_eval, Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hKm : I₀.erase j ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hI₀).2]; rfl⟩
      rw [Finset.sum_eq_single (I₀.erase j) (fun K _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd hKm h)]
      simp
    rw [hL_conj, hR_conj] at hid
    exact hid.symm
  exact ⟨φ₁, u, hφ₁_c2.continuousOn, hφ₁_ge, hφ₁_eq_Kk, hu_weak, hu_int, hu_norm_sq⟩


end Complex
