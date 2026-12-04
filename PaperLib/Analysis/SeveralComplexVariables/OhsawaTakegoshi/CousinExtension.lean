module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem

/-!
# Global Holomorphic Hyperplane Extension on Pseudoconvex Domains via Cousin's First Problem

On any pseudoconvex open subset `Ω ⊆ Fin (n + 1) → ℂ`, every holomorphic function `f` defined on
the coordinate hyperplane slice `Ω' = {z' : Fin n → ℂ | Fin.cons 0 z' ∈ Ω}` admits a global
holomorphic extension `F` on `Ω` (without $L^2$ bounds). The proof covers `Ω` by two open sets
`U₀ = {z ∈ Ω | z 0 ≠ 0}` and a tubular neighborhood `U₁` of `{0} × Ω'` inside `Ω`, forms the
meromorphic division cocycle `g₀₁(z) = f(z') / z₀` on `U₀ ∩ U₁`, splits it holomorphically via
Cousin's first problem on pseudoconvex domains
(`Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_isPseudoconvex`), and glues
`f(z') - z₀ h₁(z) = -z₀ h₀(z)`.

## Main results

* `PaperLib.SeveralComplexVariables.exists_differentiableOn_slice_extension_of_isPseudoconvex`:
  every holomorphic function on `{z' : Fin n → ℂ | Fin.cons 0 z' ∈ Ω}` for a pseudoconvex open set
  `Ω ⊆ Fin (n + 1) → ℂ` extends to a holomorphic function on all of `Ω`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV (Cousin's first problem on pseudoconvex domains) and
  Chapter VII (Cartan extension from analytic subvarieties).
-/

public section

noncomputable section

open Metric Set
open scoped Topology

namespace PaperLib.SeveralComplexVariables

private def tailCLM (n : ℕ) : (Fin (n + 1) → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i : Fin n ↦
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) i.succ

private lemma tailCLM_apply {n : ℕ} (z : Fin (n + 1) → ℂ) :
    tailCLM n z = Fin.tail z := by
  ext i
  rfl

private lemma dist_cons_zero_tail_le {n : ℕ} (z : Fin (n + 1) → ℂ) (x : Fin n → ℂ) :
    dist (Fin.cons (0 : ℂ) (Fin.tail z)) (Fin.cons (0 : ℂ) x) ≤
      dist z (Fin.cons (0 : ℂ) x) := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simpa [Fin.tail] using dist_le_pi_dist z (Fin.cons (0 : ℂ) x) j.succ

/-- **Global holomorphic extension from a coordinate hyperplane on a pseudoconvex domain**:
for every pseudoconvex open set `Ω ⊆ Fin (n + 1) → ℂ` and every holomorphic function
`f : (Fin n → ℂ) → ℂ` on the slice `Ω' = {z' : Fin n → ℂ | Fin.cons 0 z' ∈ Ω}`, there exists a
holomorphic function `F : (Fin (n + 1) → ℂ) → ℂ` on `Ω` satisfying `F (Fin.cons 0 z') = f z'`
for every `z' ∈ Ω'`. -/
theorem exists_differentiableOn_slice_extension_of_isPseudoconvex {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℂ)} (hΩ : Complex.IsPseudoconvex Ω)
    {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω}) :
    ∃ F : (Fin (n + 1) → ℂ) → ℂ,
      DifferentiableOn ℂ F Ω ∧
      ∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ Ω → F (Fin.cons 0 z') = f z' := by
  classical
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  let Ω' : Set (Fin n → ℂ) := {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω}
  have hr_ex : ∀ x : Ω', ∃ r : ℝ, 0 < r ∧ ball (Fin.cons (0 : ℂ) x.1) r ⊆ Ω := fun x ↦
    Metric.isOpen_iff.mp hΩ_open (Fin.cons (0 : ℂ) x.1) x.2
  choose r hr_pos hr_sub using hr_ex
  let U : Bool → Set (Fin (n + 1) → ℂ)
    | false => {z ∈ Ω | z 0 ≠ 0}
    | true => ⋃ x : Ω', ball (Fin.cons (0 : ℂ) x.1) (r x)
  have hU_open : ∀ b : Bool, IsOpen (U b) := fun b ↦ by
    cases b
    · exact hΩ_open.inter (isOpen_ne.preimage (continuous_apply 0))
    · exact isOpen_iUnion fun _ ↦ isOpen_ball
  have hU_sub : ∀ b : Bool, U b ⊆ Ω := fun b ↦ by
    cases b
    · exact fun _ hz ↦ hz.1
    · exact iUnion_subset hr_sub
  have hU_true_tail : ∀ z ∈ U true, Fin.tail z ∈ Ω' := by
    intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hz
    have hdist : dist (Fin.cons (0 : ℂ) (Fin.tail z)) (Fin.cons (0 : ℂ) x.1) < r x :=
      (dist_cons_zero_tail_le z x.1).trans_lt (mem_ball.mp hx)
    exact hr_sub x (mem_ball.mpr hdist)
  have hmem_U_true : ∀ z' : Fin n → ℂ, Fin.cons (0 : ℂ) z' ∈ Ω →
      Fin.cons (0 : ℂ) z' ∈ U true := fun z' hz' ↦
    mem_iUnion.mpr ⟨⟨z', hz'⟩, mem_ball_self (hr_pos ⟨z', hz'⟩)⟩
  have hcover : Ω ⊆ ⋃ b : Bool, U b := fun z hz ↦ by
    by_cases hz0 : z 0 = 0
    · refine mem_iUnion.mpr ⟨true, ?_⟩
      have hzeq : z = Fin.cons (0 : ℂ) (Fin.tail z) := by
        ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact hz0
      rw [hzeq] at hz ⊢
      exact hmem_U_true (Fin.tail z) hz
    · exact mem_iUnion.mpr ⟨false, hz, hz0⟩
  let m : Bool → (Fin (n + 1) → ℂ) → ℂ
    | false => fun _ ↦ 0
    | true => fun z ↦ -(f (Fin.tail z) / z 0)
  have hftail_diff : DifferentiableOn ℂ (fun z : Fin (n + 1) → ℂ ↦ f (Fin.tail z)) (U true) := by
    have heq : (fun z : Fin (n + 1) → ℂ ↦ f (Fin.tail z)) = f ∘ tailCLM n :=
      funext fun z ↦ by rw [Function.comp_apply, tailCLM_apply]
    rw [heq]
    exact hf.comp (tailCLM n).differentiable.differentiableOn fun z hz ↦ by
      rw [tailCLM_apply]
      exact hU_true_tail z hz
  have hz0_diff : DifferentiableOn ℂ (fun z : Fin (n + 1) → ℂ ↦ z 0) (U false ∩ U true) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1)))
      |>.differentiable.differentiableOn
  have hdiv_diff :
      DifferentiableOn ℂ (fun z : Fin (n + 1) → ℂ ↦ f (Fin.tail z) / z 0) (U false ∩ U true) :=
    ((hftail_diff.mono inter_subset_right).mul fun z (hz : z ∈ U false ∩ U true) ↦
      (differentiableAt_inv hz.1.2).comp_differentiableWithinAt z (hz0_diff z hz)).congr
      fun _ _ ↦ div_eq_mul_inv _ _
  have hcocycle : Complex.IsAdditiveCousinCocycle U (fun α β ↦ m α - m β) := by
    refine Complex.isAdditiveCousinCocycle_of_principalParts fun α β ↦ ?_
    cases α <;> cases β
    · simp [m]
    · simpa [m, Pi.sub_def] using hdiv_diff
    · rw [inter_comm]
      simpa [m, Pi.sub_def] using hdiv_diff.neg
    · simp [m]
  obtain ⟨h, hh_diff, hh_split⟩ :=
    hcocycle.exists_differentiableOn_sub_eq_of_isPseudoconvex hΩ hU_open hU_sub hcover
  let F : (Fin (n + 1) → ℂ) → ℂ := fun z ↦
    if z ∈ U true then f (Fin.tail z) - z 0 * h true z else -z 0 * h false z
  have hF_eq_true : EqOn F (fun z ↦ f (Fin.tail z) - z 0 * h true z) (U true) := fun z hz ↦ by
    simp [F, hz]
  have hF_eq_false : EqOn F (fun z ↦ -z 0 * h false z) (U false) := fun z hz ↦ by
    dsimp only [F]
    split_ifs with hzt
    · have hrel := hh_split false true z ⟨hz, hzt⟩
      have hrel' : h true z - h false z = f (Fin.tail z) / z 0 := by
        simpa [m, Pi.sub_def] using hrel
      have hz0 : z 0 ≠ 0 := hz.2
      have hmul := congrArg (z 0 * ·) hrel'
      rw [mul_div_cancel₀ _ hz0] at hmul
      linear_combination -hmul
    · rfl
  have hproj0_diff : Differentiable ℂ (fun z : Fin (n + 1) → ℂ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1)))
      |>.differentiable
  have hF_diff_true : DifferentiableOn ℂ F (U true) :=
    (hftail_diff.sub (hproj0_diff.differentiableOn.mul (hh_diff true))).congr hF_eq_true
  have hF_diff_false : DifferentiableOn ℂ F (U false) :=
    (hproj0_diff.neg.differentiableOn.mul (hh_diff false)).congr hF_eq_false
  refine ⟨F, fun z hz ↦ ?_, fun z' hz' ↦ ?_⟩
  · obtain ⟨b, hzb⟩ := mem_iUnion.mp (hcover hz)
    cases b
    · exact (hF_diff_false.differentiableAt ((hU_open false).mem_nhds hzb)).differentiableWithinAt
    · exact (hF_diff_true.differentiableAt ((hU_open true).mem_nhds hzb)).differentiableWithinAt
  · simp [F, hmem_U_true z' hz']

end PaperLib.SeveralComplexVariables
