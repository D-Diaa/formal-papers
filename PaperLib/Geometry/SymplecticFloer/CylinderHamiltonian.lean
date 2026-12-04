module

public import PaperLib.Geometry.SymplecticFloer.ComplexCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Modified Hamiltonian and smooth quadratic cutoff profiles on the symplectic cylinder. -/

open scoped Topology ContDiff
open Set Filter MeasureTheory

namespace TauCeti

public section

section ConvexHinge

theorem exists_smooth_convex_hinge {a b slope base : ℝ} (hab : a < b) (hslope : 0 < slope) :
    ∃ β : ℝ → ℝ,
      ContDiff ℝ ∞ β ∧
      (∀ s ≤ a, β s = base) ∧
      (∀ s ≤ a, deriv β s = 0) ∧
      (∀ s, b ≤ s → deriv β s = slope) ∧
      (∀ s, b ≤ s → β s = base + slope * (s - (a + b) / 2)) ∧
      (∀ s, 0 ≤ deriv β s ∧ deriv β s ≤ slope) ∧
      (∀ s, 0 ≤ deriv (deriv β) s) ∧
      (∀ s, base ≤ β s) ∧
      (∀ s, base + slope * (s - (a + b) / 2) ≤ β s) ∧
      (∀ s, 0 ≤ a → 0 ≤ s → β s ≤ base + slope * s) ∧
      (∀ s, 0 ≤ s → 0 ≤ b → deriv β s * s - β s ≤ slope * ((a + b) / 2) - base) := by
  let c : ℝ := (a + b) / 2
  let rIn : ℝ := (b - a) / 4
  let rOut : ℝ := (b - a) / 2
  have hrOut_pos : 0 < rOut := by dsimp [rOut]; linarith
  let ψ : ContDiffBump c :=
    { rIn := rIn
      rOut := rOut
      rIn_pos := by dsimp [rIn]; linarith
      rIn_lt_rOut := by dsimp [rIn, rOut]; linarith }
  have hI_pos : 0 < ∫ t in a..b, ψ t := by
    refine intervalIntegral.integral_pos hab ψ.continuous.continuousOn (fun _ _ ↦ ψ.nonneg) ?_
    refine ⟨c, ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩, ?_⟩
    exact ψ.pos_of_mem_ball (Metric.mem_ball_self ψ.rOut_pos)
  let ρ : ℝ → ℝ := fun t ↦ (slope / ∫ u in a..b, ψ u) * ψ t
  have hρ_smooth : ContDiff ℝ ∞ ρ := contDiff_const.mul ψ.contDiff
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  have hρ_nonneg : ∀ t, 0 ≤ ρ t := fun t ↦ mul_nonneg (by positivity) ψ.nonneg
  have hρ_le_a : ∀ t ≤ a, ρ t = 0 := by
    intro t ht
    have hdist : ψ.rOut ≤ dist t c := by
      rw [Real.dist_eq]
      have h1 : c - t ≥ rOut := by dsimp [c, rOut]; linarith
      have h2 : |t - c| = c - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hrOut_pos])]
      simpa [ψ, h2] using h1
    simp [ρ, ψ.zero_of_le_dist hdist]
  have hρ_ge_b : ∀ t, b ≤ t → ρ t = 0 := by
    intro t ht
    have hdist : ψ.rOut ≤ dist t c := by
      rw [Real.dist_eq]
      have h1 : t - c ≥ rOut := by dsimp [c, rOut]; linarith
      have h2 : |t - c| = t - c := abs_of_nonneg (by linarith [hrOut_pos])
      simpa [ψ, h2] using h1
    simp [ρ, ψ.zero_of_le_dist hdist]
  have hρ_symm : ∀ x, ρ (c - x) = ρ (c + x) := fun x ↦ by
    dsimp [ρ]
    rw [ψ.sub x]
  have hρ_int : ∫ t in a..b, ρ t = slope := by
    change ∫ t in a..b, (slope / ∫ u in a..b, ψ u) * ψ t = slope
    rw [intervalIntegral.integral_const_mul, div_mul_cancel₀ _ hI_pos.ne']
  let ϕ : ℝ → ℝ := fun t ↦ ∫ u in a..t, ρ u
  have hϕ_hasDeriv : ∀ t, HasDerivAt ϕ (ρ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable a t)
      (hρ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hρ_cont.continuousAt
  have hϕ_deriv : deriv ϕ = ρ := funext fun t ↦ (hϕ_hasDeriv t).deriv
  have hϕ_diff : Differentiable ℝ ϕ := fun t ↦ (hϕ_hasDeriv t).differentiableAt
  have hϕ_smooth : ContDiff ℝ ∞ ϕ :=
    contDiff_infty_iff_deriv.mpr ⟨hϕ_diff, hϕ_deriv.symm ▸ hρ_smooth⟩
  have hϕ_cont : Continuous ϕ := hϕ_smooth.continuous
  have hϕ_le_a : ∀ t ≤ a, ϕ t = 0 := by
    intro t ht
    calc
      ϕ t = ∫ _ in a..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_ge ht] at hu
        exact hρ_le_a u hu.2
      _ = 0 := intervalIntegral.integral_zero
  have hϕ_b : ϕ b = slope := hρ_int
  have hϕ_ge_b : ∀ t, b ≤ t → ϕ t = slope := by
    intro t ht
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hρ_cont.intervalIntegrable (μ := volume) a b) (hρ_cont.intervalIntegrable (μ := volume) b t)
    have hzero : ∫ u in b..t, ρ u = 0 := by
      calc
        ∫ u in b..t, ρ u = ∫ _ in b..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le ht] at hu
          exact hρ_ge_b u hu.1
        _ = 0 := intervalIntegral.integral_zero
    dsimp [ϕ]
    linarith
  have hϕ_mono : Monotone ϕ :=
    monotone_of_deriv_nonneg hϕ_diff (fun t ↦ by rw [hϕ_deriv]; exact hρ_nonneg t)
  have hϕ_bounds : ∀ t, 0 ≤ ϕ t ∧ ϕ t ≤ slope := by
    intro t
    constructor
    · by_cases hta : t ≤ a
      · rw [hϕ_le_a t hta]
      · have := hϕ_mono (le_of_not_ge hta)
        rwa [hϕ_le_a a le_rfl] at this
    · by_cases htb : b ≤ t
      · rw [hϕ_ge_b t htb]
      · have := hϕ_mono (le_of_not_ge htb)
        rwa [hϕ_b] at this
  have hϕ_symm : ∀ x, ϕ (c + x) + ϕ (c - x) = slope := by
    let h : ℝ → ℝ := fun x ↦ ϕ (c + x) + ϕ (c - x)
    have hh_deriv : ∀ x, HasDerivAt h 0 x := by
      intro x
      have h1 : HasDerivAt (fun y ↦ ϕ (c + y)) (ρ (c + x) * 1) x :=
        (hϕ_hasDeriv (c + x)).comp x ((hasDerivAt_id x).const_add c)
      have h2 : HasDerivAt (fun y ↦ ϕ (c - y)) (ρ (c - x) * (-1)) x :=
        (hϕ_hasDeriv (c - x)).comp x ((hasDerivAt_id x).const_sub c)
      have hsum := h1.add h2
      have hzero : ρ (c + x) * 1 + ρ (c - x) * (-1) = 0 := by rw [hρ_symm x]; ring
      rwa [hzero] at hsum
    have hh_const : ∀ x, h x = h rOut := fun x ↦
      is_const_of_deriv_eq_zero (fun y ↦ (hh_deriv y).differentiableAt)
        (fun y ↦ (hh_deriv y).deriv) x rOut
    intro x
    have hcr : c + rOut = b := by dsimp [c, rOut]; ring
    have hcmr : c - rOut = a := by dsimp [c, rOut]; ring
    have hval : h rOut = slope := by
      dsimp [h]
      rw [hcr, hcmr, hϕ_b, hϕ_le_a a le_rfl, add_zero]
    exact (hh_const x).trans hval
  let β : ℝ → ℝ := fun s ↦ base + ∫ t in a..s, ϕ t
  have hβ_hasDeriv : ∀ s, HasDerivAt β (ϕ s) s := fun s ↦ by
    have h := intervalIntegral.integral_hasDerivAt_right (hϕ_cont.intervalIntegrable a s)
      (hϕ_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hϕ_cont.continuousAt
    simpa [β] using h.const_add base
  have hβ_deriv : deriv β = ϕ := funext fun s ↦ (hβ_hasDeriv s).deriv
  have hβ_diff : Differentiable ℝ β := fun s ↦ (hβ_hasDeriv s).differentiableAt
  have hβ_smooth : ContDiff ℝ ∞ β :=
    contDiff_infty_iff_deriv.mpr ⟨hβ_diff, hβ_deriv.symm ▸ hϕ_smooth⟩
  have hβ_le_a : ∀ s ≤ a, β s = base := by
    intro s hs
    have hzero : ∫ t in a..s, ϕ t = 0 := by
      calc
        ∫ t in a..s, ϕ t = ∫ _ in a..s, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_ge hs] at ht
          exact hϕ_le_a t ht.2
        _ = 0 := intervalIntegral.integral_zero
    simp [β, hzero]
  have hβ_b : β b = base + slope * rOut := by
    let G : ℝ → ℝ := fun x ↦ β (c + x) - β (c - x) - slope * x
    have hG_deriv : ∀ x, HasDerivAt G 0 x := by
      intro x
      have h1 : HasDerivAt (fun y ↦ β (c + y)) (ϕ (c + x) * 1) x :=
        (hβ_hasDeriv (c + x)).comp x ((hasDerivAt_id x).const_add c)
      have h2 : HasDerivAt (fun y ↦ β (c - y)) (ϕ (c - x) * (-1)) x :=
        (hβ_hasDeriv (c - x)).comp x ((hasDerivAt_id x).const_sub c)
      have h3 : HasDerivAt (fun y ↦ slope * y) slope x := by
        simpa using (hasDerivAt_id x).const_mul slope
      have hsub := (h1.sub h2).sub h3
      have hzero : ϕ (c + x) * 1 - ϕ (c - x) * (-1) - slope = 0 := by
        linarith [hϕ_symm x]
      rwa [hzero] at hsub
    have hG_eq : G rOut = G 0 :=
      is_const_of_deriv_eq_zero (fun y ↦ (hG_deriv y).differentiableAt)
        (fun y ↦ (hG_deriv y).deriv) rOut 0
    have hcr : c + rOut = b := by dsimp [c, rOut]; ring
    have hcmr : c - rOut = a := by dsimp [c, rOut]; ring
    have hG0 : G 0 = 0 := by simp [G]
    have hGr : G rOut = β b - base - slope * rOut := by
      dsimp [G]
      rw [hcr, hcmr, hβ_le_a a le_rfl]
    linarith
  have hβ_ge_b : ∀ s, b ≤ s → β s = base + slope * (s - c) := by
    intro s hs
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hϕ_cont.intervalIntegrable (μ := volume) a b) (hϕ_cont.intervalIntegrable (μ := volume) b s)
    have hconst : ∫ t in b..s, ϕ t = slope * (s - b) := by
      have hcongr : ∫ t in b..s, ϕ t = ∫ _ in b..s, slope :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hs] at ht
          exact hϕ_ge_b t ht.1
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hβb_int : ∫ t in a..b, ϕ t = slope * rOut := by
      dsimp [β] at hβ_b
      linarith
    have hbc : b - c = rOut := by dsimp [c, rOut]; ring
    dsimp [β]
    rw [← hadd, hβb_int, hconst, ← hbc]
    ring
  have hβ_mono : Monotone β :=
    monotone_of_deriv_nonneg hβ_diff (fun s ↦ by rw [hβ_deriv]; exact (hϕ_bounds s).1)
  have hβ_ge_base : ∀ s, base ≤ β s := by
    intro s
    by_cases hsa : s ≤ a
    · rw [hβ_le_a s hsa]
    · have := hβ_mono (le_of_not_ge hsa)
      rwa [hβ_le_a a le_rfl] at this
  have hsub_anti : Antitone (fun s ↦ β s - slope * s) := by
    refine antitone_of_deriv_nonpos (hβ_diff.sub (differentiable_id.const_mul slope)) fun s ↦ ?_
    have h1 := hβ_hasDeriv s
    have h2 : HasDerivAt (fun y ↦ slope * y) slope s := by
      simpa using (hasDerivAt_id s).const_mul slope
    have hsub : HasDerivAt (fun y ↦ β y - slope * y) (ϕ s - slope) s := h1.sub h2
    rw [hsub.deriv]
    linarith [(hϕ_bounds s).2]
  have hβ_ge_lin : ∀ s, base + slope * (s - c) ≤ β s := by
    intro s
    by_cases hsb : b ≤ s
    · rw [hβ_ge_b s hsb]
    · have hle := hsub_anti (le_of_not_ge hsb)
      have hb_eq : β b - slope * b = base - slope * c := by
        rw [hβ_ge_b b le_rfl]; ring
      linarith
  have hβ_le_lin : ∀ s, 0 ≤ a → 0 ≤ s → β s ≤ base + slope * s := by
    intro s ha hs
    have hle := hsub_anti hs
    have h0 : β 0 = base := hβ_le_a 0 ha
    linarith
  have hβ_legendre : ∀ s, 0 ≤ s → 0 ≤ b →
      deriv β s * s - β s ≤ slope * c - base := by
    intro s hs hb0
    let L : ℝ → ℝ := fun u ↦ ϕ u * u - β u
    have hL_hasDeriv : ∀ u, HasDerivAt L (ρ u * u) u := fun u ↦ by
      have h1 : HasDerivAt (fun y ↦ ϕ y * y) (ρ u * u + ϕ u * 1) u :=
        (hϕ_hasDeriv u).mul (hasDerivAt_id u)
      have h2 := hβ_hasDeriv u
      have hsub : HasDerivAt L (ρ u * u + ϕ u * 1 - ϕ u) u := h1.sub h2
      convert hsub using 1
      ring
    have hL_mono : MonotoneOn L (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hL_hasDeriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hL_hasDeriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hL_hasDeriv u).deriv]
          exact mul_nonneg (hρ_nonneg u) (interior_subset hu))
    have hL_ge_b : ∀ u, b ≤ u → L u = slope * c - base := fun u hu ↦ by
      dsimp [L]
      rw [hϕ_ge_b u hu, hβ_ge_b u hu]
      ring
    rw [hβ_deriv]
    change L s ≤ slope * c - base
    by_cases hsb : b ≤ s
    · rw [hL_ge_b s hsb]
    · exact (hL_mono hs hb0 (le_of_not_ge hsb)).trans_eq (hL_ge_b b le_rfl)
  refine ⟨β, hβ_smooth, hβ_le_a, fun s hs ↦ by rw [hβ_deriv]; exact hϕ_le_a s hs,
    fun s hs ↦ by rw [hβ_deriv]; exact hϕ_ge_b s hs, hβ_ge_b,
    fun s ↦ by rw [hβ_deriv]; exact hϕ_bounds s,
    fun s ↦ by rw [hβ_deriv, hϕ_deriv]; exact hρ_nonneg s,
    hβ_ge_base, hβ_ge_lin, hβ_le_lin, hβ_legendre⟩

end ConvexHinge

section CoordinateSplitting

/-- Orthogonal projection onto the first complex coordinate of `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def firstProjCLM (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun j : Fin n ↦ if j = 0 then z 0 else 0)
      map_add' := fun u v ↦ by ext j; by_cases hj : j = 0 <;> simp [hj]
      map_smul' := fun a u ↦ by ext j; by_cases hj : j = 0 <;> simp [hj] }

/-- Orthogonal projection onto the remaining $n - 1$ complex coordinates. -/
noncomputable def restProjCLM (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) - firstProjCLM n

variable {n : ℕ} [NeZero n]

/-- Squared norm of the first complex coordinate $|z_0|^2$. -/
noncomputable def firstSq (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖z 0‖ ^ 2

/-- Squared norm of the remaining $n - 1$ complex coordinates $\sum_{j \neq 0} |z_j|^2$. -/
noncomputable def restSq (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∑ j : Fin n, if j = 0 then (0 : ℝ) else ‖z j‖ ^ 2

lemma firstSq_def (z : EuclideanSpace ℂ (Fin n)) :
    firstSq z = ‖z 0‖ ^ 2 := by rfl

lemma restSq_def (z : EuclideanSpace ℂ (Fin n)) :
    restSq z = ∑ j : Fin n, if j = 0 then (0 : ℝ) else ‖z j‖ ^ 2 := by rfl

@[simp]
lemma firstProjCLM_apply (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    firstProjCLM n z j = if j = 0 then z 0 else 0 := by
  simp [firstProjCLM]

@[simp]
lemma restProjCLM_apply (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    restProjCLM n z j = if j = 0 then 0 else z j := by
  by_cases hj : j = 0 <;> simp [restProjCLM, hj]

@[simp]
lemma firstProjCLM_add_restProjCLM (z : EuclideanSpace ℂ (Fin n)) :
    firstProjCLM n z + restProjCLM n z = z := by
  ext j
  by_cases hj : j = 0 <;> simp [hj]

lemma norm_sq_firstProjCLM (z : EuclideanSpace ℂ (Fin n)) :
    ‖firstProjCLM n z‖ ^ 2 = firstSq z := by
  rw [EuclideanSpace.norm_sq_eq, firstSq]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ 0) h

lemma norm_sq_restProjCLM (z : EuclideanSpace ℂ (Fin n)) :
    ‖restProjCLM n z‖ ^ 2 = restSq z := by
  rw [EuclideanSpace.norm_sq_eq, restSq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = 0 <;> simp [hj]

@[simp]
lemma firstSq_add_restSq (z : EuclideanSpace ℂ (Fin n)) :
    firstSq z + restSq z = ‖z‖ ^ 2 := by
  rw [firstSq, restSq, EuclideanSpace.norm_sq_eq]
  have h0 : (0 : Fin n) ∈ Finset.univ := Finset.mem_univ 0
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ ‖z j‖ ^ 2) h0]
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ if j = 0 then (0 : ℝ) else ‖z j‖ ^ 2) h0]
  simp only [↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
  simp [hne]

lemma firstSq_nonneg (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ firstSq z :=
  sq_nonneg _

lemma restSq_nonneg (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ restSq z :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity

lemma norm_firstProjCLM_le (z : EuclideanSpace ℂ (Fin n)) :
    ‖firstProjCLM n z‖ ≤ ‖z‖ := by
  have hsq : ‖firstProjCLM n z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_firstProjCLM, ← firstSq_add_restSq z]
    linarith [restSq_nonneg z]
  exact le_of_sq_le_sq hsq (norm_nonneg z)

lemma norm_restProjCLM_le (z : EuclideanSpace ℂ (Fin n)) :
    ‖restProjCLM n z‖ ≤ ‖z‖ := by
  have hsq : ‖restProjCLM n z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_restProjCLM, ← firstSq_add_restSq z]
    linarith [firstSq_nonneg z]
  exact le_of_sq_le_sq hsq (norm_nonneg z)

lemma realInnerC_firstProjCLM_right (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (firstProjCLM n u) (firstProjCLM n v) = realInnerC (firstProjCLM n u) v := by
  simp only [realInnerC_eq_sum, firstProjCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = 0 <;> simp [hj]

lemma realInnerC_restProjCLM_right (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (restProjCLM n u) (restProjCLM n v) = realInnerC (restProjCLM n u) v := by
  simp only [realInnerC_eq_sum, restProjCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = 0 <;> simp [hj]

omit [NeZero n] in
lemma hasFDerivAt_norm_sq_complex (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2)
      (realInnerCLM ((2 : ℝ) • z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : EuclideanSpace ℂ (Fin n),
      ‖z + h‖ ^ 2 - ‖z‖ ^ 2 - realInnerCLM ((2 : ℝ) • z) h = ‖h‖ ^ 2 := by
    intro h
    rw [← realInnerC_self (z + h), ← realInnerC_self z, realInnerC_add_left, realInnerC_add_right,
      realInnerC_add_right, realInnerC_comm h z, realInnerC_self, realInnerC_self,
      realInnerCLM_apply, realInnerC_real_smul_left]
    ring
  simp_rw [hdiff]
  have ho : (fun h : EuclideanSpace ℂ (Fin n) ↦ ‖h‖ ^ 2) =o[𝓝 0]
      (fun h : EuclideanSpace ℂ (Fin n) ↦ ‖h‖) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℂ (Fin n)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (norm_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact Asymptotics.isLittleO_norm_right.mp ho

omit [NeZero n] in
lemma contDiff_norm_sq_complex :
    ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) := by
  have heq : (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) =
      fun w ↦ ∑ j : Fin n, ((w j).re ^ 2 + (w j).im ^ 2) := by
    ext w
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [heq]
  refine ContDiff.sum fun j _ ↦ ?_
  let projJ : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ w j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hj : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦ w j) := projJ.contDiff
  exact ((Complex.reCLM.contDiff.comp hj).pow 2).add ((Complex.imCLM.contDiff.comp hj).pow 2)

lemma hasFDerivAt_firstSq (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (firstSq (n := n)) (realInnerCLM ((2 : ℝ) • firstProjCLM n z)) z := by
  have heq : (firstSq (n := n)) = (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) ∘ firstProjCLM n :=
    funext fun w ↦ (norm_sq_firstProjCLM w).symm
  rw [heq]
  have hcomp := (hasFDerivAt_norm_sq_complex (firstProjCLM n z)).comp z (firstProjCLM n).hasFDerivAt
  convert hcomp using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, realInnerCLM_apply, realInnerC_real_smul_left,
    realInnerC_firstProjCLM_right]

lemma hasFDerivAt_restSq (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (restSq (n := n)) (realInnerCLM ((2 : ℝ) • restProjCLM n z)) z := by
  have heq : (restSq (n := n)) = (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) ∘ restProjCLM n :=
    funext fun w ↦ (norm_sq_restProjCLM w).symm
  rw [heq]
  have hcomp := (hasFDerivAt_norm_sq_complex (restProjCLM n z)).comp z (restProjCLM n).hasFDerivAt
  convert hcomp using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, realInnerCLM_apply, realInnerC_real_smul_left,
    realInnerC_restProjCLM_right]

lemma contDiff_firstSq : ContDiff ℝ ∞ (firstSq (n := n)) := by
  have heq : (firstSq (n := n)) = (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) ∘ firstProjCLM n :=
    funext fun w ↦ (norm_sq_firstProjCLM w).symm
  rw [heq]
  exact contDiff_norm_sq_complex.comp (firstProjCLM n).contDiff

lemma contDiff_restSq : ContDiff ℝ ∞ (restSq (n := n)) := by
  have heq : (restSq (n := n)) = (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) ∘ restProjCLM n :=
    funext fun w ↦ (norm_sq_restProjCLM w).symm
  rw [heq]
  exact contDiff_norm_sq_complex.comp (restProjCLM n).contDiff

end CoordinateSplitting

section ModifiedHamiltonian

private lemma exists_global_bounds_of_eq_zero_outside_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {R : ℝ}
    (hg : ContDiff ℝ (1 : ℕ∞) g)
    (hzero : ∀ x, R < ‖x‖ → g x = 0) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ (∀ x, ‖g x‖ ≤ K) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ L) := by
  have hcomp : IsCompact (Metric.closedBall (0 : E) (R + 1)) := isCompact_closedBall 0 (R + 1)
  obtain ⟨K₀, hK₀⟩ := hcomp.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hfderiv_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨L₀, hL₀⟩ := hcomp.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  refine ⟨max K₀ 0, max L₀ 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x
    by_cases hx : ‖x‖ ≤ R + 1
    · have hmem : x ∈ Metric.closedBall (0 : E) (R + 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact (hK₀ x hmem).trans (le_max_left _ _)
    · have hgt : R < ‖x‖ := by linarith
      rw [hzero x hgt, norm_zero]
      exact le_max_right _ _
  · intro x
    by_cases hx : ‖x‖ ≤ R + 1
    · have hmem : x ∈ Metric.closedBall (0 : E) (R + 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact (hL₀ x hmem).trans (le_max_left _ _)
    · have hgt : R < ‖x‖ := by linarith
      have hopen : IsOpen {y : E | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hev : g =ᶠ[𝓝 x] (fun _ ↦ (0 : F)) := by
        filter_upwards [hopen.mem_nhds hgt] with y hy
        exact hzero y hy
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right _ _

/-- Bundled data and analytic bounds for the modified cylinder Hamiltonian. -/
structure ModifiedCylinderHam (n : ℕ) [NeZero n] (r₁ M m : ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (H : EuclideanSpace ℂ (Fin n) → ℝ) where
  /-- Slope of $\beta_1$ at infinity, chosen in $(\pi, 2\pi)$ with $r_1^2 < m / \alpha$. -/
  α : ℝ
  /-- Slope of $\beta_2$ at infinity, equal to $\pi / 2$. -/
  ε : ℝ
  /-- Smooth convex hinge on the first complex coordinate $|z_0|^2$. -/
  β₁ : ℝ → ℝ
  /-- Smooth convex hinge on the remaining coordinates $\sum_{j \neq 0} |z_j|^2$. -/
  β₂ : ℝ → ℝ
  /-- The modified cylinder Hamiltonian $\overline{H}$. -/
  Hbar : EuclideanSpace ℂ (Fin n) → ℝ
  /-- Additive constant in the quadratic lower bound for $\overline{H}$. -/
  C₀ : ℝ
  /-- Coefficient in the global quartic upper bound $\overline{H}(z) \le C_4 \|z - z_0\|^4$. -/
  C₄ : ℝ
  /-- Global bound on the nonlinear gradient perturbation $\nabla \overline{H}(z) - A z$. -/
  K₀ : ℝ
  /-- Global bound on the Fréchet derivative of $\nabla \overline{H}$. -/
  L : ℝ
  hα_lo : Real.pi < α
  hα_hi : α < 2 * Real.pi
  hε_eq : ε = Real.pi / 2
  hβ₁_smooth : ContDiff ℝ ∞ β₁
  hβ₂_smooth : ContDiff ℝ ∞ β₂
  hβ₁_const : ∀ s ≤ r₁ ^ 2, β₁ s = m ∧ deriv β₁ s = 0
  hβ₂_const : ∀ s ≤ M ^ 2, β₂ s = 0 ∧ deriv β₂ s = 0
  hβ₁_deriv_bounds : ∀ s, 0 ≤ deriv β₁ s ∧ deriv β₁ s ≤ α
  hβ₂_deriv_bounds : ∀ s, 0 ≤ deriv β₂ s ∧ deriv β₂ s ≤ ε
  hβ₁_nonneg : ∀ s, 0 ≤ β₁ s
  hβ₂_nonneg : ∀ s, 0 ≤ β₂ s
  hβ₁_legendre : ∀ s ≥ 0, deriv β₁ s * s - β₁ s ≤ 0
  hHbar_def : ∀ z, Hbar z = β₁ (firstSq z) + β₂ (restSq z) - H z
  hHbar_contDiff : ContDiff ℝ (2 : ℕ∞) Hbar
  hHbar_nonneg : ∀ z, 0 ≤ Hbar z
  hC₀_nonneg : 0 ≤ C₀
  hHbar_quad_lower : ∀ z, α * firstSq z + ε * restSq z - C₀ ≤ Hbar z
  hC₄_pos : 0 < C₄
  hHbar_quartic_upper : ∀ z, Hbar z ≤ C₄ * ‖z - z₀‖ ^ 4
  hgrad_eq : ∀ z, gradC Hbar z =
    (2 * deriv β₁ (firstSq z)) • firstProjCLM n z +
      (2 * deriv β₂ (restSq z)) • restProjCLM n z - gradC H z
  hK₀_nonneg : 0 ≤ K₀
  hgrad_linear_err : ∀ z,
    ‖gradC Hbar z - ((2 * α) • firstProjCLM n z + (2 * ε) • restProjCLM n z)‖ ≤ K₀
  hL_nonneg : 0 ≤ L
  hfderiv_grad_le : ∀ z, ‖fderiv ℝ (gradC Hbar) z‖ ≤ L

/-- Constructs the modified cylinder Hamiltonian $\overline{H}$ for any $C^2$. -/
theorem exists_modified_cylinder_hamiltonian {n : ℕ} [NeZero n]
    {r₁ M m δ₀ : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr₁ : 0 < r₁) (hM : 0 < M) (hm : Real.pi * r₁ ^ 2 < m) (hδ₀ : 0 < δ₀)
    (hH_smooth : ContDiff ℝ (2 : ℕ∞) H)
    (hH_bounds : ∀ z, 0 ≤ H z ∧ H z ≤ m)
    (hH_supp : ∀ z, r₁ ^ 2 < firstSq z ∨ M ^ 2 < restSq z → H z = 0)
    (hH_peak : ∀ z, ‖z - z₀‖ < δ₀ → H z = m) :
    Nonempty (ModifiedCylinderHam n r₁ M m z₀ H) := by
  have hm_pos : 0 < m := lt_trans (by positivity) hm
  have hpi_lt_ratio : Real.pi < m / r₁ ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hr₁)).mpr hm
  let α : ℝ := min (3 / 2 * Real.pi) ((Real.pi + m / r₁ ^ 2) / 2)
  have hα_lo : Real.pi < α := by
    dsimp [α]
    exact lt_min (by linarith [Real.pi_pos]) (by linarith)
  have hα_hi : α < 2 * Real.pi := by
    have h1 : α ≤ 3 / 2 * Real.pi := min_le_left _ _
    linarith [Real.pi_pos]
  have hα_pos : 0 < α := Real.pi_pos.trans hα_lo
  have hα_lt_ratio : α < m / r₁ ^ 2 := by
    have h2 : α ≤ (Real.pi + m / r₁ ^ 2) / 2 := min_le_right _ _
    linarith
  have hr₁_lt_c₁ : r₁ ^ 2 < m / α := by
    rw [lt_div_iff₀ hα_pos]
    have hmul : α * r₁ ^ 2 < m := (lt_div_iff₀ (sq_pos_of_pos hr₁)).mp hα_lt_ratio
    linarith
  let c₁ : ℝ := m / α
  let δ₁ : ℝ := (c₁ - r₁ ^ 2) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁, c₁]; linarith
  let a₁ : ℝ := c₁ - δ₁
  let b₁ : ℝ := c₁ + δ₁
  have ha₁_gt : r₁ ^ 2 < a₁ := by dsimp [a₁, δ₁]; linarith
  have ha₁_pos : 0 < a₁ := (sq_pos_of_pos hr₁).trans ha₁_gt
  have hab₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hmid₁ : (a₁ + b₁) / 2 = c₁ := by dsimp [a₁, b₁]; ring
  have hαc₁ : α * c₁ = m := mul_div_cancel₀ m hα_pos.ne'
  obtain ⟨β₁, hβ₁_smooth, hβ₁_le_a, hβ₁_d0, hβ₁_dα, hβ₁_ge_b, hβ₁_dbounds, _,
      hβ₁_ge_m, hβ₁_ge_lin, hβ₁_le_lin, hβ₁_leg⟩ :=
    exists_smooth_convex_hinge (a := a₁) (b := b₁) (slope := α) (base := m) hab₁ hα_pos
  let ε : ℝ := Real.pi / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hab₂ : M ^ 2 < M ^ 2 + 1 := by linarith
  obtain ⟨β₂, hβ₂_smooth, hβ₂_le_a, hβ₂_d0, hβ₂_dε, hβ₂_ge_b, hβ₂_dbounds, _,
      hβ₂_nonneg, hβ₂_ge_lin, hβ₂_le_lin, _⟩ :=
    exists_smooth_convex_hinge (a := M ^ 2) (b := M ^ 2 + 1) (slope := ε) (base := 0) hab₂ hε_pos
  let Hbar : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ β₁ (firstSq z) + β₂ (restSq z) - H z
  have hHbar_contDiff : ContDiff ℝ (2 : ℕ∞) Hbar := by
    have h1 : ContDiff ℝ (2 : ℕ∞) (fun z : EuclideanSpace ℂ (Fin n) ↦ β₁ (firstSq z)) :=
      (hβ₁_smooth.comp contDiff_firstSq).of_le (by simp)
    have h2 : ContDiff ℝ (2 : ℕ∞) (fun z : EuclideanSpace ℂ (Fin n) ↦ β₂ (restSq z)) :=
      (hβ₂_smooth.comp contDiff_restSq).of_le (by simp)
    exact (h1.add h2).sub hH_smooth
  have hHbar_nonneg : ∀ z, 0 ≤ Hbar z := fun z ↦ by
    dsimp [Hbar]
    linarith [hβ₁_ge_m (firstSq z), hβ₂_nonneg (restSq z), (hH_bounds z).2]
  let C₀ : ℝ := m + ε * (M ^ 2 + 1 / 2)
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hHbar_quad_lower : ∀ z, α * firstSq z + ε * restSq z - C₀ ≤ Hbar z := by
    intro z
    have h1 : α * firstSq z ≤ β₁ (firstSq z) := by
      have h := hβ₁_ge_lin (firstSq z)
      rw [hmid₁] at h
      linarith [hαc₁]
    have h2 : ε * (restSq z - (M ^ 2 + 1 / 2)) ≤ β₂ (restSq z) := by
      have h := hβ₂_ge_lin (restSq z)
      have hmid₂ : (M ^ 2 + (M ^ 2 + 1)) / 2 = M ^ 2 + 1 / 2 := by ring
      rw [hmid₂, zero_add] at h
      exact h
    dsimp [Hbar, C₀]
    linarith [(hH_bounds z).2]
  let C₄ : ℝ := (m + 2 * α * ‖z₀‖ ^ 2) / δ₀ ^ 4 + 2 * α / δ₀ ^ 2
  have hC₄_pos : 0 < C₄ := by dsimp [C₄]; positivity
  have hHbar_quartic_upper : ∀ z, Hbar z ≤ C₄ * ‖z - z₀‖ ^ 4 := by
    intro z
    by_cases hz : ‖z - z₀‖ < δ₀
    · have hHm : H z = m := hH_peak z hz
      have hnot_out : ¬(r₁ ^ 2 < firstSq z ∨ M ^ 2 < restSq z) := by
        intro hout
        have h0 := hH_supp z hout
        linarith
      have hfs : firstSq z ≤ r₁ ^ 2 := le_of_not_gt fun h ↦ hnot_out (Or.inl h)
      have hrs : restSq z ≤ M ^ 2 := le_of_not_gt fun h ↦ hnot_out (Or.inr h)
      have hHbar0 : Hbar z = 0 := by
        dsimp [Hbar]
        rw [hβ₁_le_a _ (hfs.trans ha₁_gt.le), hβ₂_le_a _ hrs, hHm]
        ring
      rw [hHbar0]
      positivity
    · have hge : δ₀ ≤ ‖z - z₀‖ := le_of_not_gt hz
      have hβ₁_ub : β₁ (firstSq z) ≤ m + α * firstSq z :=
        hβ₁_le_lin (firstSq z) ha₁_pos.le (firstSq_nonneg z)
      have hβ₂_ub : β₂ (restSq z) ≤ ε * restSq z := by
        simpa using hβ₂_le_lin (restSq z) (sq_nonneg M) (restSq_nonneg z)
      have hε_le_α : ε ≤ α := by dsimp [ε]; linarith [Real.pi_pos]
      have hnorm_sq : ‖z‖ ^ 2 ≤ 2 * ‖z - z₀‖ ^ 2 + 2 * ‖z₀‖ ^ 2 := by
        have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          have : z = (z - z₀) + z₀ := by abel
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [← this]
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        have hsq := sq_le_sq' (by linarith [norm_nonneg z, norm_nonneg (z - z₀), norm_nonneg z₀])
          htri
        nlinarith [sq_nonneg (‖z - z₀‖ - ‖z₀‖)]
      have hHbar_ub : Hbar z ≤ (m + 2 * α * ‖z₀‖ ^ 2) + 2 * α * ‖z - z₀‖ ^ 2 := by
        dsimp [Hbar]
        have h1 : α * firstSq z + ε * restSq z ≤ α * ‖z‖ ^ 2 := by
          rw [← firstSq_add_restSq z]
          nlinarith [restSq_nonneg z]
        nlinarith [(hH_bounds z).1]
      have h1_le : 1 ≤ ‖z - z₀‖ ^ 4 / δ₀ ^ 4 := by
        rw [one_le_div (pow_pos hδ₀ 4)]
        exact pow_le_pow_left₀ hδ₀.le hge 4
      have h2_le : ‖z - z₀‖ ^ 2 ≤ ‖z - z₀‖ ^ 4 / δ₀ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hδ₀)]
        have hsq : δ₀ ^ 2 ≤ ‖z - z₀‖ ^ 2 := pow_le_pow_left₀ hδ₀.le hge 2
        have hpow : ‖z - z₀‖ ^ 4 = ‖z - z₀‖ ^ 2 * ‖z - z₀‖ ^ 2 := by ring
        rw [hpow]
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      have hC4_expand : C₄ * ‖z - z₀‖ ^ 4 =
          (m + 2 * α * ‖z₀‖ ^ 2) * (‖z - z₀‖ ^ 4 / δ₀ ^ 4) +
            (2 * α) * (‖z - z₀‖ ^ 4 / δ₀ ^ 2) := by
        dsimp [C₄]; ring
      rw [hC4_expand]
      have hA : (m + 2 * α * ‖z₀‖ ^ 2) * 1 ≤
          (m + 2 * α * ‖z₀‖ ^ 2) * (‖z - z₀‖ ^ 4 / δ₀ ^ 4) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
      have hB : (2 * α) * ‖z - z₀‖ ^ 2 ≤ (2 * α) * (‖z - z₀‖ ^ 4 / δ₀ ^ 2) :=
        mul_le_mul_of_nonneg_left h2_le (by positivity)
      linarith
  have hgrad_eq : ∀ z, gradC Hbar z =
      (2 * deriv β₁ (firstSq z)) • firstProjCLM n z +
        (2 * deriv β₂ (restSq z)) • restProjCLM n z - gradC H z := by
    intro z
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ β₁ (firstSq w))
        (realInnerCLM ((2 * deriv β₁ (firstSq z)) • firstProjCLM n z)) z := by
      have hcomp := (hβ₁_smooth.differentiable (by simp) (firstSq z)).hasDerivAt.comp_hasFDerivAt z
        (hasFDerivAt_firstSq z)
      have heq : realInnerCLM ((2 * deriv β₁ (firstSq z)) • firstProjCLM n z) =
          deriv β₁ (firstSq z) • realInnerCLM ((2 : ℝ) • firstProjCLM n z) := by
        ext v
        simp [smul_eq_mul]
        ring
      rw [heq]
      exact hcomp
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ β₂ (restSq w))
        (realInnerCLM ((2 * deriv β₂ (restSq z)) • restProjCLM n z)) z := by
      have hcomp := (hβ₂_smooth.differentiable (by simp) (restSq z)).hasDerivAt.comp_hasFDerivAt z
        (hasFDerivAt_restSq z)
      have heq : realInnerCLM ((2 * deriv β₂ (restSq z)) • restProjCLM n z) =
          deriv β₂ (restSq z) • realInnerCLM ((2 : ℝ) • restProjCLM n z) := by
        ext v
        simp [smul_eq_mul]
        ring
      rw [heq]
      exact hcomp
    have h3 : HasFDerivAt H (realInnerCLM (gradC H z)) z :=
      hasFDerivAt_gradC (hH_smooth.differentiable (by simp) z)
    have htot := (h1.add h2).sub h3
    have hCLM :
        realInnerCLM ((2 * deriv β₁ (firstSq z)) • firstProjCLM n z) +
          realInnerCLM ((2 * deriv β₂ (restSq z)) • restProjCLM n z) -
          realInnerCLM (gradC H z) =
        realInnerCLM ((2 * deriv β₁ (firstSq z)) • firstProjCLM n z +
          (2 * deriv β₂ (restSq z)) • restProjCLM n z - gradC H z) := by
      ext v
      simp only [sub_apply, add_apply, realInnerCLM_apply, realInnerC_sub_left, realInnerC_add_left]
    rw [hCLM] at htot
    exact gradC_eq_of_hasFDerivAt htot
  let φ₁ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun w ↦ (2 * (deriv β₁ (‖w‖ ^ 2) - α)) • w
  have hφ₁_cd : ContDiff ℝ (1 : ℕ∞) φ₁ := by
    have hdβ₁ : ContDiff ℝ ∞ (deriv β₁) := (contDiff_infty_iff_deriv.mp hβ₁_smooth).2
    have hsc : ContDiff ℝ (1 : ℕ∞) (fun w : EuclideanSpace ℂ (Fin n) ↦
        2 * (deriv β₁ (‖w‖ ^ 2) - α)) :=
      (contDiff_const.mul ((hdβ₁.comp contDiff_norm_sq_complex).sub contDiff_const)).of_le (by simp)
    exact hsc.smul contDiff_id
  have hφ₁_zero : ∀ w, Real.sqrt b₁ < ‖w‖ → φ₁ w = 0 := by
    intro w hw
    have hb₁_le : b₁ ≤ ‖w‖ ^ 2 := by
      have hsq : (Real.sqrt b₁) ^ 2 ≤ ‖w‖ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg b₁) hw.le 2
      rwa [Real.sq_sqrt (by linarith)] at hsq
    simp [φ₁, hβ₁_dα _ hb₁_le]
  obtain ⟨K₁, L₁, hK₁, hL₁, hφ₁_K, hφ₁_L⟩ :=
    exists_global_bounds_of_eq_zero_outside_ball hφ₁_cd hφ₁_zero
  let φ₂ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun w ↦ (2 * (deriv β₂ (‖w‖ ^ 2) - ε)) • w
  have hφ₂_cd : ContDiff ℝ (1 : ℕ∞) φ₂ := by
    have hdβ₂ : ContDiff ℝ ∞ (deriv β₂) := (contDiff_infty_iff_deriv.mp hβ₂_smooth).2
    have hsc : ContDiff ℝ (1 : ℕ∞) (fun w : EuclideanSpace ℂ (Fin n) ↦
        2 * (deriv β₂ (‖w‖ ^ 2) - ε)) :=
      (contDiff_const.mul ((hdβ₂.comp contDiff_norm_sq_complex).sub contDiff_const)).of_le (by simp)
    exact hsc.smul contDiff_id
  have hφ₂_zero : ∀ w, Real.sqrt (M ^ 2 + 1) < ‖w‖ → φ₂ w = 0 := by
    intro w hw
    have hb₂_le : M ^ 2 + 1 ≤ ‖w‖ ^ 2 := by
      have hsq : (Real.sqrt (M ^ 2 + 1)) ^ 2 ≤ ‖w‖ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hw.le 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    simp [φ₂, hβ₂_dε _ hb₂_le]
  obtain ⟨K₂, L₂, hK₂, hL₂, hφ₂_K, hφ₂_L⟩ :=
    exists_global_bounds_of_eq_zero_outside_ball hφ₂_cd hφ₂_zero
  have hgradH_cd : ContDiff ℝ (1 : ℕ∞) (gradC H) :=
    contDiff_gradC (k := (1 : ℕ∞)) hH_smooth
  have hgradH_zero : ∀ z, Real.sqrt (r₁ ^ 2 + M ^ 2) < ‖z‖ → gradC H z = 0 := by
    intro z hz
    have hopen : IsOpen {w : EuclideanSpace ℂ (Fin n) | Real.sqrt (r₁ ^ 2 + M ^ 2) < ‖w‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : H =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      have hsq : r₁ ^ 2 + M ^ 2 < ‖w‖ ^ 2 := by
        have hlt : (Real.sqrt (r₁ ^ 2 + M ^ 2)) ^ 2 < ‖w‖ ^ 2 :=
          pow_lt_pow_left₀ hw (Real.sqrt_nonneg _) (by decide)
        rwa [Real.sq_sqrt (by positivity)] at hlt
      have hout : r₁ ^ 2 < firstSq w ∨ M ^ 2 < restSq w := by
        by_contra hnot
        push Not at hnot
        linarith [firstSq_add_restSq w]
      exact hH_supp w hout
    have hf0 : HasFDerivAt H (realInnerCLM (0 : EuclideanSpace ℂ (Fin n))) z := by
      have hconst : HasFDerivAt (fun _ : EuclideanSpace ℂ (Fin n) ↦ (0 : ℝ)) 0 z :=
        hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z
      have h0 : realInnerCLM (0 : EuclideanSpace ℂ (Fin n)) = 0 := by ext v; simp
      rw [h0]
      exact hconst.congr_of_eventuallyEq hev
    exact gradC_eq_of_hasFDerivAt hf0
  obtain ⟨K₃, L₃, hK₃, hL₃, hgradH_K, hgradH_L⟩ :=
    exists_global_bounds_of_eq_zero_outside_ball hgradH_cd hgradH_zero
  let A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (2 * α) • firstProjCLM n + (2 * ε) • restProjCLM n
  have hdecomp : ∀ z, gradC Hbar z =
      A z + φ₁ (firstProjCLM n z) + φ₂ (restProjCLM n z) - gradC H z := by
    intro z
    rw [hgrad_eq z]
    dsimp [A, φ₁, φ₂]
    rw [norm_sq_firstProjCLM, norm_sq_restProjCLM]
    simp only [add_apply, smul_apply]
    module
  have hK₀_bound : ∀ z, ‖gradC Hbar z - A z‖ ≤ K₁ + K₂ + K₃ := by
    intro z
    have hdiff : gradC Hbar z - A z =
        φ₁ (firstProjCLM n z) + φ₂ (restProjCLM n z) - gradC H z := by
      rw [hdecomp z]; abel
    rw [hdiff]
    calc
      ‖φ₁ (firstProjCLM n z) + φ₂ (restProjCLM n z) - gradC H z‖
        ≤ ‖φ₁ (firstProjCLM n z) + φ₂ (restProjCLM n z)‖ + ‖gradC H z‖ := norm_sub_le _ _
      _ ≤ ‖φ₁ (firstProjCLM n z)‖ + ‖φ₂ (restProjCLM n z)‖ + ‖gradC H z‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ K₁ + K₂ + K₃ := add_le_add (add_le_add (hφ₁_K _) (hφ₂_K _)) (hgradH_K _)
  have hnorm_p1 : ‖firstProjCLM n‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [one_mul] using norm_firstProjCLM_le z
  have hnorm_p2 : ‖restProjCLM n‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [one_mul] using norm_restProjCLM_le z
  have hL_bound : ∀ z, ‖fderiv ℝ (gradC Hbar) z‖ ≤ ‖A‖ + L₁ + L₂ + L₃ := by
    intro z
    have h1 : HasFDerivAt (fun w ↦ φ₁ (firstProjCLM n w))
        ((fderiv ℝ φ₁ (firstProjCLM n z)).comp (firstProjCLM n)) z :=
      (hφ₁_cd.differentiable (by simp) (firstProjCLM n z)).hasFDerivAt.comp z
        (firstProjCLM n).hasFDerivAt
    have h2 : HasFDerivAt (fun w ↦ φ₂ (restProjCLM n w))
        ((fderiv ℝ φ₂ (restProjCLM n z)).comp (restProjCLM n)) z :=
      (hφ₂_cd.differentiable (by simp) (restProjCLM n z)).hasFDerivAt.comp z
        (restProjCLM n).hasFDerivAt
    have h3 : HasFDerivAt (gradC H) (fderiv ℝ (gradC H) z) z :=
      (hgradH_cd.differentiable (by simp) z).hasFDerivAt
    have hsum : HasFDerivAt (gradC Hbar)
        (A + (fderiv ℝ φ₁ (firstProjCLM n z)).comp (firstProjCLM n) +
          (fderiv ℝ φ₂ (restProjCLM n z)).comp (restProjCLM n) - fderiv ℝ (gradC H) z) z := by
      have heq : gradC Hbar = fun w ↦
          A w + φ₁ (firstProjCLM n w) + φ₂ (restProjCLM n w) - gradC H w := funext hdecomp
      rw [heq]
      exact ((A.hasFDerivAt.add h1).add h2).sub h3
    rw [hsum.fderiv]
    have hb1 : ‖(fderiv ℝ φ₁ (firstProjCLM n z)).comp (firstProjCLM n)‖ ≤ L₁ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (hφ₁_L _) hnorm_p1 (norm_nonneg _) hL₁).trans_eq (mul_one L₁)
    have hb2 : ‖(fderiv ℝ φ₂ (restProjCLM n z)).comp (restProjCLM n)‖ ≤ L₂ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (hφ₂_L _) hnorm_p2 (norm_nonneg _) hL₂).trans_eq (mul_one L₂)
    calc
      ‖A + (fderiv ℝ φ₁ (firstProjCLM n z)).comp (firstProjCLM n) +
          (fderiv ℝ φ₂ (restProjCLM n z)).comp (restProjCLM n) - fderiv ℝ (gradC H) z‖
        ≤ ‖A + (fderiv ℝ φ₁ (firstProjCLM n z)).comp (firstProjCLM n) +
            (fderiv ℝ φ₂ (restProjCLM n z)).comp (restProjCLM n)‖ +
          ‖fderiv ℝ (gradC H) z‖ := norm_sub_le _ _
      _ ≤ ‖A + (fderiv ℝ φ₁ (firstProjCLM n z)).comp (firstProjCLM n)‖ +
          ‖(fderiv ℝ φ₂ (restProjCLM n z)).comp (restProjCLM n)‖ +
          ‖fderiv ℝ (gradC H) z‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖A‖ + ‖(fderiv ℝ φ₁ (firstProjCLM n z)).comp (firstProjCLM n)‖ +
          ‖(fderiv ℝ φ₂ (restProjCLM n z)).comp (restProjCLM n)‖ +
          ‖fderiv ℝ (gradC H) z‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖A‖ + L₁ + L₂ + L₃ := by linarith [hgradH_L z]
  exact ⟨{
    α := α
    ε := ε
    β₁ := β₁
    β₂ := β₂
    Hbar := Hbar
    C₀ := C₀
    C₄ := C₄
    K₀ := K₁ + K₂ + K₃
    L := ‖A‖ + L₁ + L₂ + L₃
    hα_lo := hα_lo
    hα_hi := hα_hi
    hε_eq := rfl
    hβ₁_smooth := hβ₁_smooth
    hβ₂_smooth := hβ₂_smooth
    hβ₁_const := fun s hs ↦ ⟨hβ₁_le_a s (hs.trans ha₁_gt.le), hβ₁_d0 s (hs.trans ha₁_gt.le)⟩
    hβ₂_const := fun s hs ↦ ⟨hβ₂_le_a s hs, hβ₂_d0 s hs⟩
    hβ₁_deriv_bounds := hβ₁_dbounds
    hβ₂_deriv_bounds := hβ₂_dbounds
    hβ₁_nonneg := fun s ↦ le_trans hm_pos.le (hβ₁_ge_m s)
    hβ₂_nonneg := hβ₂_nonneg
    hβ₁_legendre := fun s hs ↦ by
      have h := hβ₁_leg s hs (by linarith)
      rw [hmid₁, hαc₁, sub_self] at h
      exact h
    hHbar_def := fun _ ↦ rfl
    hHbar_contDiff := hHbar_contDiff
    hHbar_nonneg := hHbar_nonneg
    hC₀_nonneg := hC₀_nonneg
    hHbar_quad_lower := hHbar_quad_lower
    hC₄_pos := hC₄_pos
    hHbar_quartic_upper := hHbar_quartic_upper
    hgrad_eq := hgrad_eq
    hK₀_nonneg := by positivity
    hgrad_linear_err := fun z ↦ by
      simpa [A, add_apply, smul_apply] using hK₀_bound z
    hL_nonneg := by positivity
    hfderiv_grad_le := hL_bound }⟩

end ModifiedHamiltonian

end

end TauCeti
