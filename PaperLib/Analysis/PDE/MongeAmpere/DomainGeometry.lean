module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Uniform Geometry of Uniformly Convex `C³` Domains and Boundary Taylor Expansions

Elementary (under standard Lean axioms) domain geometry for bounded uniformly convex `C³` domains `Ω
⊆ ℝⁿ`:
1D segment Taylor remainder identities of orders 2 and 3, compact-neighborhood derivative bounds
for a defining function `ρ`, global quadratic domain convexity, uniform interior ball condition,
1D intermediate-value-theorem boundary graph representation `ψ(x')` with cubic error bound (no
implicit function theorem required), and third-order Taylor extension of `C³(Ω) ∩ C(closure Ω)`
boundary data `φ` to `closure Ω`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1D and segment Taylor remainder lemmas -/

/-- Rolle's theorem specialized to `HasDerivAt`. -/
private lemma exists_hasDerivAt_eq_zero_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (heq : f a = f b)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) :
    ∃ c ∈ Ioo a b, f' c = 0 := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hf hderiv
  refine ⟨c, hc, ?_⟩
  rw [heq, sub_self, zero_div] at hslope
  exact hslope

/-- Second-order Lagrange remainder on `[0, 1]` from interior first and second derivatives. -/
theorem exists_eq_half_deriv_two {g g' g'' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hg'_cont : ContinuousOn g' (Icc 0 1))
    (hg_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt g (g' t) t)
    (hg'_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt g' (g'' t) t) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, g 1 - g 0 - g' 0 = (1 / 2) * g'' ξ := by
  let R : ℝ := g 1 - g 0 - g' 0
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - R * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ g' t - g' 0 - 2 * R * t
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    ((hg_cont.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have h1 := ((hg_deriv t ht).sub_const (g 0)).fun_sub ((hasDerivAt_id t).const_mul (g' 0))
    have h2 := (hasDerivAt_pow 2 t).const_mul R
    exact (h1.fun_sub h2).congr_deriv (by dsimp only [h']; ring)
  have hh0 : h 0 = 0 := by dsimp only [h]; ring
  have hh1 : h 1 = 0 := by dsimp only [h, R]; ring
  obtain ⟨c₁, hc₁, h'c₁⟩ := exists_hasDerivAt_eq_zero_Ioo zero_lt_one hh_cont (hh0.trans hh1.symm)
    hh_deriv
  have hh'_cont : ContinuousOn h' (Icc 0 c₁) :=
    ((hg'_cont.mono (Icc_subset_Icc_right hc₁.2.le)).sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)
  have hh'_deriv : ∀ t ∈ Ioo (0 : ℝ) c₁, HasDerivAt h' (g'' t - 2 * R) t := fun t ht ↦ by
    have h1 := (hg'_deriv t ⟨ht.1, ht.2.trans hc₁.2⟩).sub_const (g' 0)
    have h2 := (hasDerivAt_id t).const_mul (2 * R)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hh'0 : h' 0 = 0 := by dsimp only [h']; ring
  obtain ⟨ξ, hξ, h''ξ⟩ := exists_hasDerivAt_eq_zero_Ioo hc₁.1 hh'_cont (hh'0.trans h'c₁.symm)
    hh'_deriv
  exact ⟨ξ, ⟨hξ.1, hξ.2.trans hc₁.2⟩, by dsimp only [R] at h''ξ; linarith⟩

/-- Third-order Lagrange remainder on `[0, 1]` from interior derivatives up to order 3. -/
theorem exists_eq_sixth_deriv_three {g g' g'' g''' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hg'_cont : ContinuousOn g' (Icc 0 1))
    (hg''_cont : ContinuousOn g'' (Icc 0 1))
    (hg_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt g (g' t) t)
    (hg'_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt g' (g'' t) t)
    (hg''_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt g'' (g''' t) t) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1, g 1 - g 0 - g' 0 - (1 / 2) * g'' 0 = (1 / 6) * g''' ξ := by
  let R : ℝ := g 1 - g 0 - g' 0 - (1 / 2) * g'' 0
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - (1 / 2) * g'' 0 * t ^ 2 - R * t ^ 3
  let h' : ℝ → ℝ := fun t ↦ g' t - g' 0 - g'' 0 * t - 3 * R * t ^ 2
  let h'' : ℝ → ℝ := fun t ↦ g'' t - g'' 0 - 6 * R * t
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    (((hg_cont.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))).sub
      (continuousOn_const.mul (continuousOn_id.pow 3))
  have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have h1 := ((hg_deriv t ht).sub_const (g 0)).fun_sub ((hasDerivAt_id t).const_mul (g' 0))
    have h2 := (hasDerivAt_pow 2 t).const_mul ((1 / 2) * g'' 0)
    have h3 := (hasDerivAt_pow 3 t).const_mul R
    exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by dsimp only [h']; ring)
  have hh0 : h 0 = 0 := by dsimp only [h]; ring
  have hh1 : h 1 = 0 := by dsimp only [h, R]; ring
  obtain ⟨c₁, hc₁, h'c₁⟩ := exists_hasDerivAt_eq_zero_Ioo zero_lt_one hh_cont (hh0.trans hh1.symm)
    hh_deriv
  have hh'_cont : ContinuousOn h' (Icc 0 c₁) :=
    (((hg'_cont.mono (Icc_subset_Icc_right hc₁.2.le)).sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hh'_deriv : ∀ t ∈ Ioo (0 : ℝ) c₁, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have h1 := ((hg'_deriv t ⟨ht.1, ht.2.trans hc₁.2⟩).sub_const (g' 0)).fun_sub
      ((hasDerivAt_id t).const_mul (g'' 0))
    have h2 := (hasDerivAt_pow 2 t).const_mul (3 * R)
    exact (h1.fun_sub h2).congr_deriv (by dsimp only [h'']; ring)
  have hh'0 : h' 0 = 0 := by dsimp only [h']; ring
  obtain ⟨c₂, hc₂, h''c₂⟩ := exists_hasDerivAt_eq_zero_Ioo hc₁.1 hh'_cont (hh'0.trans h'c₁.symm)
    hh'_deriv
  have hh''_cont : ContinuousOn h'' (Icc 0 c₂) :=
    ((hg''_cont.mono (Icc_subset_Icc_right (hc₂.2.trans hc₁.2).le)).sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)
  have hh''_deriv : ∀ t ∈ Ioo (0 : ℝ) c₂, HasDerivAt h'' (g''' t - 6 * R) t := fun t ht ↦ by
    have h1 := (hg''_deriv t ⟨ht.1, ht.2.trans (hc₂.2.trans hc₁.2)⟩).sub_const (g'' 0)
    have h2 := (hasDerivAt_id t).const_mul (6 * R)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hh''0 : h'' 0 = 0 := by dsimp only [h'']; ring
  obtain ⟨ξ, hξ, h'''ξ⟩ := exists_hasDerivAt_eq_zero_Ioo hc₂.1 hh''_cont (hh''0.trans h''c₂.symm)
    hh''_deriv
  exact ⟨ξ, ⟨hξ.1, hξ.2.trans (hc₂.2.trans hc₁.2)⟩, by dsimp only [R] at h'''ξ; linarith⟩

/-- Post-composition by a linear isometry equivalence preserves operator norm. -/
private lemma norm_linearIsometryEquiv_comp_clm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃ₗᵢ[ℝ] G) (T : E →L[ℝ] F) :
    ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ by
      simpa [ContinuousLinearMap.comp_apply, e.norm_map] using T.le_opNorm v
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      have h := (e.toContinuousLinearEquiv.toContinuousLinearMap.comp T).le_opNorm v
      simpa [ContinuousLinearMap.comp_apply, e.norm_map] using h

/-- Norm equality `‖∇ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖`. -/
private lemma norm_gradient_eq_norm_iteratedFDeriv_one {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one, gradient, LinearIsometryEquiv.norm_map]

/-- Norm equality `‖fderiv ℝ (∇ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖`. -/
theorem norm_fderiv_gradient_eq_norm_iteratedFDeriv_two {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (∇ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hgrad : ∇ f = (e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) → _) ∘ fderiv ℝ f := rfl
  have h1 : fderiv ℝ (∇ f) x =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hgrad]
    exact e.toContinuousLinearEquiv.comp_fderiv (f := fderiv ℝ f) (x := x)
  rw [h1, norm_linearIsometryEquiv_comp_clm e]
  have h2 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := f) (x := x)
  rw [norm_iteratedFDeriv_one] at h2
  exact h2

/-- Norm equality `‖fderiv ℝ (fderiv ℝ (∇ f)) x‖ = ‖iteratedFDeriv ℝ 3 f x‖`. -/
theorem norm_fderiv_fderiv_gradient_eq_norm_iteratedFDeriv_three {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (∇ f)) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hgrad : ∇ f = (e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) → _) ∘ fderiv ℝ f := rfl
  let post : (EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toLinearEquiv :=
        { toFun := fun T ↦ e.toContinuousLinearEquiv.toContinuousLinearMap.comp T
          invFun := fun T ↦ e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp T
          map_add' := fun _ _ ↦ ContinuousLinearMap.comp_add _ _ _
          map_smul' := fun _ _ ↦ ContinuousLinearMap.comp_smul _ _ _
          left_inv := fun T ↦ by ext v; simp [e]
          right_inv := fun T ↦ by ext v; simp [e] }
      norm_map' := fun T ↦ norm_linearIsometryEquiv_comp_clm e T }
  have h1 : fderiv ℝ (∇ f) = (post : _ → _) ∘ fderiv ℝ (fderiv ℝ f) := by
    funext y
    change fderiv ℝ (∇ f) y =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) y)
    rw [hgrad]
    exact e.toContinuousLinearEquiv.comp_fderiv (f := fderiv ℝ f) (x := y)
  have h2 : fderiv ℝ (fderiv ℝ (∇ f)) x =
      post.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) := by
    rw [h1]
    exact post.toContinuousLinearEquiv.comp_fderiv (f := fderiv ℝ (fderiv ℝ f)) (x := x)
  rw [h2, norm_linearIsometryEquiv_comp_clm post]
  have h3 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := fderiv ℝ f) (x := x)
  have h4 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2) (f := f) (x := x)
  rw [norm_iteratedFDeriv_one] at h3
  rw [h3, h4]

/-- Second-order Taylor expansion along a segment inside an open set where `f` is `C²`. -/
theorem segment_taylor_two {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    (hW : IsOpen W) (hf : ContDiffOn ℝ 2 f W) (hseg : segment ℝ x₀ x ⊆ W) :
    ∃ ξ ∈ segment ℝ x₀ x,
      f x - f x₀ - ⟪∇ f x₀, x - x₀⟫_ℝ =
        (1 / 2) * ⟪fderiv ℝ (∇ f) ξ (x - x₀), x - x₀⟫_ℝ := by
  let v := x - x₀
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • v
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x₀ x := fun t ht ↦ by
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
    simp only [γ, v, sub_smul, one_smul, smul_sub]; abel
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) ⟪v, ∇ f (γ t)⟫_ℝ t := fun t ht ↦ by
    have hft : DifferentiableAt ℝ f (γ t) :=
      (hf.contDiffAt (hW.mem_nhds (hseg (hγ_mem t ht)))).differentiableAt (by norm_num)
    simpa [real_inner_comm] using
      (hasGradientAt_iff_hasFDerivAt.mp hft.hasGradientAt).comp_hasDerivAt t (hγ_deriv t)
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ⟪v, ∇ f (γ s)⟫_ℝ) ⟪v, fderiv ℝ (∇ f) (γ t) v⟫_ℝ t := fun t ht ↦ by
    have hcd : ContDiffAt ℝ 2 f (γ t) := hf.contDiffAt (hW.mem_nhds (hseg (hγ_mem t ht)))
    have hgd : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) (γ t)) (γ t) := by
      have hd : DifferentiableAt ℝ (∇ f) (γ t) := by
        have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (γ t) := hcd.fderiv_right (m := 1) (by norm_num)
        exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffAt
          (γ t) hfd).differentiableAt one_ne_zero
      exact hd.hasFDerivAt
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (hgd.comp_hasDerivAt t (hγ_deriv t))
  have hg_cont : ContinuousOn (f ∘ γ) (Icc 0 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn (fun s ↦ ⟪v, ∇ f (γ s)⟫_ℝ) (Icc 0 1) :=
    fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, heq⟩ := exists_eq_half_deriv_two hg_cont hg'_cont
    (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hg'_deriv t (Ioo_subset_Icc_self ht))
  refine ⟨γ ξ, hγ_mem ξ (Ioo_subset_Icc_self hξ), ?_⟩
  simpa [γ, v, real_inner_comm] using heq

/-- Third-order Taylor remainder bound along a segment inside an open set where `f` is `C³`. -/
theorem segment_taylor_three {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    (hW : IsOpen W) (hf : ContDiffOn ℝ 3 f W) (hseg : segment ℝ x₀ x ⊆ W) :
    ∃ ξ ∈ segment ℝ x₀ x,
      |f x - f x₀ - ⟪∇ f x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪fderiv ℝ (∇ f) x₀ (x - x₀), x - x₀⟫_ℝ| ≤
        (1 / 6) * ‖iteratedFDeriv ℝ 3 f ξ‖ * ‖x - x₀‖ ^ 3 := by
  let v := x - x₀
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • v
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x₀ x := fun t ht ↦ by
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
    simp only [γ, v, sub_smul, one_smul, smul_sub]; abel
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hcd_grad : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (∇ f) (γ t) := fun t ht ↦ by
    have hcd : ContDiffAt ℝ (2 + 1 : ℕ) f (γ t) := by
      simpa using hf.contDiffAt (hW.mem_nhds (hseg (hγ_mem t ht)))
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffAt
      (γ t) (hcd.fderiv_right (m := 2) le_rfl)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) ⟪v, ∇ f (γ t)⟫_ℝ t := fun t ht ↦ by
    have hft : DifferentiableAt ℝ f (γ t) :=
      (hf.contDiffAt (hW.mem_nhds (hseg (hγ_mem t ht)))).differentiableAt (by norm_num)
    simpa [real_inner_comm] using
      (hasGradientAt_iff_hasFDerivAt.mp hft.hasGradientAt).comp_hasDerivAt t (hγ_deriv t)
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ⟪v, ∇ f (γ s)⟫_ℝ) ⟪v, fderiv ℝ (∇ f) (γ t) v⟫_ℝ t := fun t ht ↦ by
    have hgd : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) (γ t)) (γ t) :=
      ((hcd_grad t ht).differentiableAt (by norm_num)).hasFDerivAt
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (hgd.comp_hasDerivAt t (hγ_deriv t))
  have hg''_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ⟪v, fderiv ℝ (∇ f) (γ s) v⟫_ℝ)
        ⟪v, fderiv ℝ (fderiv ℝ (∇ f)) (γ t) v v⟫_ℝ t := fun t ht ↦ by
    have hhd : DifferentiableAt ℝ (fderiv ℝ (∇ f)) (γ t) :=
      ((hcd_grad t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 := hhd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h2 : HasDerivAt (fun s ↦ fderiv ℝ (∇ f) (γ s) v)
        (fderiv ℝ (fderiv ℝ (∇ f)) (γ t) v v) t :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).hasFDerivAt.comp_hasDerivAt t h1
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t h2
  obtain ⟨ξ, hξ, heq⟩ := exists_eq_sixth_deriv_three
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg''_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hg'_deriv t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hg''_deriv t (Ioo_subset_Icc_self ht))
  refine ⟨γ ξ, hγ_mem ξ (Ioo_subset_Icc_self hξ), ?_⟩
  have hval : f x - f x₀ - ⟪∇ f x₀, v⟫_ℝ - (1 / 2) * ⟪fderiv ℝ (∇ f) x₀ v, v⟫_ℝ =
      (1 / 6) * ⟪v, fderiv ℝ (fderiv ℝ (∇ f)) (γ ξ) v v⟫_ℝ := by
    simpa [γ, v, real_inner_comm] using heq
  rw [hval, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 6)]
  have hb1 : |⟪v, fderiv ℝ (fderiv ℝ (∇ f)) (γ ξ) v v⟫_ℝ| ≤
      ‖v‖ * ‖fderiv ℝ (fderiv ℝ (∇ f)) (γ ξ) v v‖ := abs_real_inner_le_norm _ _
  have hb2 : ‖fderiv ℝ (fderiv ℝ (∇ f)) (γ ξ) v v‖ ≤
      ‖fderiv ℝ (fderiv ℝ (∇ f)) (γ ξ)‖ * ‖v‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v))
  rw [norm_fderiv_fderiv_gradient_eq_norm_iteratedFDeriv_three] at hb2
  have hb3 : ‖v‖ * ‖fderiv ℝ (fderiv ℝ (∇ f)) (γ ξ) v v‖ ≤
      ‖iteratedFDeriv ℝ 3 f (γ ξ)‖ * ‖v‖ ^ 3 := by
    calc ‖v‖ * ‖fderiv ℝ (fderiv ℝ (∇ f)) (γ ξ) v v‖
        ≤ ‖v‖ * (‖iteratedFDeriv ℝ 3 f (γ ξ)‖ * ‖v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hb2 (norm_nonneg v)
      _ = ‖iteratedFDeriv ℝ 3 f (γ ξ)‖ * ‖v‖ ^ 3 := by ring
  have hfinal := hb1.trans hb3
  nlinarith

/-! ### Inner unit normal and uniform defining-function geometry -/

/-- The inward unit normal `ν(x₀) = -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)` of `{ρ < 0}` at `x₀`. -/
def innerNormal {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)

/-- Unit-norm identity for `innerNormal` whenever `∇ ρ x₀ ≠ 0`. -/
theorem norm_innerNormal {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ ρ x₀ ≠ 0) :
    ‖innerNormal ρ x₀‖ = 1 := by
  have hpos : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr hgrad
  simp [innerNormal, norm_smul, hpos.ne']

/-- Pairing of `∇ ρ x₀` with `innerNormal ρ x₀`. -/
theorem inner_gradient_innerNormal {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ ρ x₀ ≠ 0) :
    ⟪∇ ρ x₀, innerNormal ρ x₀⟫_ℝ = -‖∇ ρ x₀‖ := by
  have hpos : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr hgrad
  simp only [innerNormal, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hpos.ne']

/-- Pairing of `∇ ρ x₀` with an arbitrary vector `v` in terms of `innerNormal ρ x₀`. -/
theorem inner_gradient_eq_neg_norm_mul_innerNormal {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ v : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ ρ x₀ ≠ 0) :
    ⟪∇ ρ x₀, v⟫_ℝ = -(‖∇ ρ x₀‖ * ⟪v, innerNormal ρ x₀⟫_ℝ) := by
  have hpos : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr hgrad
  simp only [innerNormal, inner_neg_right, real_inner_smul_right, real_inner_comm v (∇ ρ x₀)]
  field_simp [hpos.ne']

/-- A nonempty bounded open set in `ℝⁿ` (`n ≥ 1`) has nonempty frontier. -/
theorem frontier_nonempty_of_bounded_open_nonempty {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  by_contra hfr
  rw [Set.not_nonempty_iff_eq_empty] at hfr
  have hclosed : IsClosed Ω := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun x hx ↦ ?_) subset_closure
    by_contra hxΩ
    have hmem : x ∈ frontier Ω := by rw [frontier, hopen.interior_eq]; exact ⟨hx, hxΩ⟩
    rw [hfr] at hmem
    exact hmem
  have huniv : Ω = Set.univ := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let x : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hx : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR (by rw [huniv]; trivial)
  have hnx : ‖x‖ = max R 0 + 1 := by
    simp [x, norm_smul, PiLp.norm_single,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)]
  linarith [le_max_left R 0]

/-- Compact thickening margin: a compact subset of an open set admits a uniform positive radius. -/
private lemma exists_closedBall_subset_of_isCompact_subset_isOpen {n : ℕ}
    {K W : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ δ > 0, ∀ x ∈ K, closedBall x δ ⊆ W := by
  have hrad : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, x ∈ K → ball x r ⊆ W := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW x (hKW hx)
      exact ⟨r, hr, fun _ ↦ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (hrad x).choose
  have hr_pos : ∀ x, 0 < r x := fun x ↦ (hrad x).choose_spec.1
  have hr_sub : ∀ x ∈ K, ball x (r x) ⊆ W := fun x hx ↦ (hrad x).choose_spec.2 hx
  obtain ⟨t, htK, htfin, hcov⟩ := hK.elim_finite_subcover_image
    (c := fun x ↦ ball x (r x / 2)) (fun _ _ ↦ isOpen_ball) (fun x hx ↦
      mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (half_pos (hr_pos x))⟩)
  let tf : Finset (EuclideanSpace ℝ (Fin n)) := htfin.toFinset
  by_cases ht : tf.Nonempty
  · let δ : ℝ := (tf.image (fun x ↦ r x / 4)).min' (ht.image _)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      linarith [hr_pos x]
    refine ⟨δ, hδ_pos, fun x hx z hz ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    have hyf : y ∈ tf := htfin.mem_toFinset.mpr hy
    have hδ_le : δ ≤ r y / 4 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hyf)
    have hzy : dist z y < r y := calc
      dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ ≤ δ + dist x y := add_le_add_left (mem_closedBall.mp hz) _
      _ < r y / 4 + r y / 2 := add_lt_add_of_le_of_lt hδ_le (mem_ball.mp hxy)
      _ < r y := by linarith [hr_pos y]
    exact hr_sub y (htK hy) (mem_ball.mpr hzy)
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hcov hx)
    have hyf : y ∈ tf := htfin.mem_toFinset.mpr hy
    rw [ht] at hyf
    exact absurd hyf (Finset.notMem_empty y)

/-- Compact convex thickening and uniform derivative bounds for a defining function `ρ` on a
compact closure `closure Ω ⊆ W`. -/
theorem exists_domain_bounds {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) :
    ∃ δ_W D_Ω m_ρ M₁ M₂ M₃ : ℝ,
      0 < δ_W ∧ 0 < D_Ω ∧ 0 < m_ρ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧
      (∀ x ∈ closure Ω, closedBall x δ_W ⊆ W) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) ∧
      (∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
        ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃) := by
  have hcomp_cl : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hcomp_fr : IsCompact (frontier Ω) := hcomp_cl.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_bounded_open_nonempty hn hopen hbdd hne
  obtain ⟨δ_W, hδ_W, hballW⟩ := exists_closedBall_subset_of_isCompact_subset_isOpen hcomp_cl hW hclW
  obtain ⟨R₀, hR₀⟩ := hbdd.closure.subset_closedBall 0
  let D_Ω : ℝ := 2 * max R₀ 0 + 1
  have hD_Ω : 0 < D_Ω := by positivity
  have hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω := fun x hx y hy ↦ by
    have hx' : ‖x‖ ≤ max R₀ 0 := (by simpa [mem_closedBall, dist_zero_right] using hR₀ hx :
      ‖x‖ ≤ R₀).trans (le_max_left R₀ 0)
    have hy' : ‖y‖ ≤ max R₀ 0 := (by simpa [mem_closedBall, dist_zero_right] using hR₀ hy :
      ‖y‖ ≤ R₀).trans (le_max_left R₀ 0)
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ D_Ω := by dsimp [D_Ω]; linarith
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) ''
      (closure Ω ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) δ_W)
  have hK_comp : IsCompact K :=
    (hcomp_cl.prod (isCompact_closedBall 0 δ_W)).image continuous_add
  have hK_sub : K ⊆ W := by
    rintro z ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩
    apply hballW x hx
    simpa [mem_closedBall, dist_eq_norm] using hw
  have hρ_cd1 : ContinuousOn (fun y ↦ ‖∇ ρ y‖) W := by
    have hfd1 : ContinuousOn (fderiv ℝ ρ) W :=
      (hρ3.fderiv_of_isOpen hW (m := 2) (by norm_num)).continuousOn
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hfd1).norm
  have hρ_cd2 : ContinuousOn (fun y ↦ ‖fderiv ℝ (∇ ρ) y‖) W := by
    have hfd2 : ContinuousOn (iteratedFDeriv ℝ 2 ρ) W := fun y hy ↦ by
      have hcd : ContDiffAt ℝ (0 + 2 : ℕ) ρ y :=
        (hρ3.contDiffAt (hW.mem_nhds hy)).of_le (by norm_num)
      exact (hcd.iteratedFDeriv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
    exact (hfd2.norm).congr fun y _ ↦ norm_fderiv_gradient_eq_norm_iteratedFDeriv_two ρ y
  have hρ_cd3 : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ 3 ρ y‖) W := by
    have hfd3 : ContinuousOn (iteratedFDeriv ℝ 3 ρ) W := fun y hy ↦ by
      have hcd : ContDiffAt ℝ (0 + 3 : ℕ) ρ y := by simpa using hρ3.contDiffAt (hW.mem_nhds hy)
      exact (hcd.iteratedFDeriv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
    exact hfd3.norm
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hcomp_fr.exists_isMinOn hfr_ne
    (hρ_cd1.mono (frontier_subset_closure.trans hclW))
  let m_ρ : ℝ := ‖∇ ρ x_min‖
  have hm_ρ : 0 < m_ρ := norm_pos_iff.mpr (hfr x_min hx_min_mem).2
  obtain ⟨B₁, hB₁⟩ := hK_comp.exists_bound_of_continuousOn (hρ_cd1.mono hK_sub)
  obtain ⟨B₂, hB₂⟩ := hK_comp.exists_bound_of_continuousOn (hρ_cd2.mono hK_sub)
  obtain ⟨B₃, hB₃⟩ := hK_comp.exists_bound_of_continuousOn (hρ_cd3.mono hK_sub)
  refine ⟨δ_W, D_Ω, m_ρ, max B₁ 0 + 1, max B₂ 0 + 1, max B₃ 0 + 1,
    hδ_W, hD_Ω, hm_ρ, by positivity, by positivity, by positivity,
    hballW, hdiam, fun x hx ↦ hx_min hx, fun x hx y hy ↦ ?_⟩
  have hyK : y ∈ K := ⟨⟨x, y - x⟩, ⟨hx, by simpa [mem_closedBall, dist_eq_norm] using hy⟩,
    add_sub_cancel x y⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := hB₁ y hyK
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    linarith [le_max_left B₁ 0]
  · have h := hB₂ y hyK
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    linarith [le_max_left B₂ 0]
  · have h := hB₃ y hyK
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    linarith [le_max_left B₃ 0]

/-- `ρ x ≤ 0` everywhere on `closure Ω`. -/
theorem defining_nonpos_on_closure {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) :
    ∀ x ∈ closure Ω, ρ x ≤ 0 := by
  intro x hx
  obtain ⟨seq, hseqΩ, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  have hcont : ContinuousAt ρ x := (hρ2.contDiffAt (hW.mem_nhds (hclW hx))).continuousAt
  exact le_of_tendsto (hcont.tendsto.comp hlim)
    (Eventually.of_forall fun k ↦
      ((hsign (seq k) (hclW (subset_closure (hseqΩ k)))).mp (hseqΩ k)).le)

/-- Global quadratic convexity of `Ω` and linear lower bound on `ρ` at every boundary point `x₀`:
`(c / (2 M₁)) ‖x - x₀‖² ≤ ⟪x - x₀, ν(x₀)⟫` and `-M₁ ⟪x - x₀, ν(x₀)⟫ ≤ ρ x` on `closure Ω`. -/
theorem domain_quadratic_convexity {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c M₁ : ℝ}
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hc : 0 < c) (hM₁ : 0 < M₁)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) (hx : x ∈ closure Ω) :
    (c / (2 * M₁)) * ‖x - x₀‖ ^ 2 ≤ ⟪x - x₀, innerNormal ρ x₀⟫_ℝ ∧
      -M₁ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ ≤ ρ x := by
  have hseg : segment ℝ x₀ x ⊆ W :=
    (hconv.closure.segment_subset (frontier_subset_closure hx₀) hx).trans hclW
  obtain ⟨ξ, hξ, htay⟩ := segment_taylor_two hW hρ2 hseg
  have hρx₀ : ρ x₀ = 0 := (hfr x₀ hx₀).1
  have hgrad0 : ∇ ρ x₀ ≠ 0 := (hfr x₀ hx₀).2
  have hρx : ρ x ≤ 0 := defining_nonpos_on_closure hW hclW hρ2 hsign x hx
  have hlb : (1 / 2) * (c * ‖x - x₀‖ ^ 2) ≤ (1 / 2) * ⟪fderiv ℝ (∇ ρ) ξ (x - x₀), x - x₀⟫_ℝ :=
    mul_le_mul_of_nonneg_left (hhess ξ (hseg hξ) (x - x₀)) (by positivity)
  have hlin : ⟪∇ ρ x₀, x - x₀⟫_ℝ = -(‖∇ ρ x₀‖ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ) :=
    inner_gradient_eq_neg_norm_mul_innerNormal hgrad0
  have hkey : (1 / 2) * (c * ‖x - x₀‖ ^ 2) ≤ ρ x + ‖∇ ρ x₀‖ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ := by
    linarith
  have hinner_nonneg : 0 ≤ ⟪x - x₀, innerNormal ρ x₀⟫_ℝ := by
    have hgn : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr hgrad0
    have h1 : 0 ≤ ‖∇ ρ x₀‖ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ := by
      have hc0 : 0 ≤ c * ‖x - x₀‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      linarith
    exact nonneg_of_mul_nonneg_right h1 hgn
  have hg_le : ‖∇ ρ x₀‖ ≤ M₁ := hgrad_le x₀ hx₀
  refine ⟨?_, ?_⟩
  · have h1 : (1 / 2) * (c * ‖x - x₀‖ ^ 2) ≤ M₁ * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M₁)]
    linarith
  · have h2 : 0 ≤ (1 / 2) * ⟪fderiv ℝ (∇ ρ) ξ (x - x₀), x - x₀⟫_ℝ := by
      have hc0 : 0 ≤ c * ‖x - x₀‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      linarith
    nlinarith

/-- Uniform interior ball condition: for `x₀ ∈ frontier Ω` and `0 < t ≤ min (δ_W/2) (m_ρ/(2 M₂))`,
`ball (x₀ + t • ν(x₀)) t ⊆ Ω`. -/
theorem domain_inner_ball {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {δ_W m_ρ M₂ t : ℝ}
    (hW : IsOpen W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hm_ρ : 0 < m_ρ) (hM₂ : 0 < M₂)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hhess_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W, ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (ht_pos : 0 < t) (ht_δ : t ≤ δ_W / 2) (ht_M : t ≤ m_ρ / (2 * M₂)) :
    ball (x₀ + t • innerNormal ρ x₀) t ⊆ Ω := by
  intro x hx
  have hgrad0 : ∇ ρ x₀ ≠ 0 := (hfr x₀ hx₀).2
  have hν_norm : ‖innerNormal ρ x₀‖ = 1 := norm_innerNormal hgrad0
  have hball_lt : ‖x - (x₀ + t • innerNormal ρ x₀)‖ < t := by
    simpa [mem_ball, dist_eq_norm] using hx
  have hnorm_x : ‖x - x₀‖ < 2 * t := by
    have hsplit : x - x₀ = (x - (x₀ + t • innerNormal ρ x₀)) + t • innerNormal ρ x₀ := by abel
    have htri : ‖x - x₀‖ ≤ ‖x - (x₀ + t • innerNormal ρ x₀)‖ + ‖t • innerNormal ρ x₀‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hsm : ‖t • innerNormal ρ x₀‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hν_norm, mul_one]
    linarith
  have hseg_cb : segment ℝ x₀ x ⊆ closedBall x₀ δ_W := by
    have hcl_x : x ∈ closedBall x₀ δ_W := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    exact (convex_closedBall x₀ δ_W).segment_subset
      (mem_closedBall_self (by linarith : (0 : ℝ) ≤ δ_W)) hcl_x
  have hsegW : segment ℝ x₀ x ⊆ W :=
    hseg_cb.trans (hballW x₀ (frontier_subset_closure hx₀))
  obtain ⟨ξ, hξ, htay⟩ := segment_taylor_two hW hρ2 hsegW
  have hsq : ‖x - x₀‖ ^ 2 < 2 * t * ⟪x - x₀, innerNormal ρ x₀⟫_ℝ := by
    have h1 : ‖(x - x₀) - t • innerNormal ρ x₀‖ ^ 2 < t ^ 2 := by
      have hre : (x - x₀) - t • innerNormal ρ x₀ = x - (x₀ + t • innerNormal ρ x₀) := by abel
      rw [hre]
      exact sq_lt_sq' (by linarith [norm_nonneg (x - (x₀ + t • innerNormal ρ x₀))]) hball_lt
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      hν_norm, mul_one] at h1
    linarith
  have hinner_pos : 0 < ⟪x - x₀, innerNormal ρ x₀⟫_ℝ := by
    have : 0 ≤ ‖x - x₀‖ ^ 2 := sq_nonneg _
    nlinarith
  have hhess_b : ⟪fderiv ℝ (∇ ρ) ξ (x - x₀), x - x₀⟫_ℝ ≤ M₂ * ‖x - x₀‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (fderiv ℝ (∇ ρ) ξ (x - x₀)) (x - x₀)
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (∇ ρ) ξ) (x - x₀)
    have h3 : ‖fderiv ℝ (∇ ρ) ξ‖ ≤ M₂ :=
      hhess_le x₀ (frontier_subset_closure hx₀) ξ (hseg_cb hξ)
    have h4 : ‖fderiv ℝ (∇ ρ) ξ (x - x₀)‖ ≤ M₂ * ‖x - x₀‖ :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    exact (le_abs_self _).trans (h1.trans (by nlinarith [norm_nonneg (x - x₀)]))
  have hρ_neg : ρ x < 0 := by
    have hlin := inner_gradient_eq_neg_norm_mul_innerNormal (v := x - x₀) hgrad0
    have hρx₀ : ρ x₀ = 0 := (hfr x₀ hx₀).1
    have hg_ge : m_ρ ≤ ‖∇ ρ x₀‖ := hgrad_ge x₀ hx₀
    have hMt : M₂ * t ≤ m_ρ / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M₂)).mp ht_M
      linarith
    nlinarith
  exact (hsign x (hsegW (right_mem_segment ℝ x₀ x))).mpr hρ_neg

/-- Cubic Taylor remainder bound for a boundary height `tstar` solving
`ρ(x₀ + x' + tstar • ν) = 0`. -/
private lemma boundary_graph_cubic_error {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {δ_W m_ρ M₂ M₃ C_Ω tstar : ℝ}
    {x₀ x' : EuclideanSpace ℝ (Fin n)}
    (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃) (hC_Ω : 0 < C_Ω)
    (hx₀ : x₀ ∈ frontier Ω) (hρx₀ : ρ x₀ = 0) (hgrad0 : ∇ ρ x₀ ≠ 0) (hg_ge : m_ρ ≤ ‖∇ ρ x₀‖)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (horth : ⟪x', innerNormal ρ x₀⟫_ℝ = 0) (hx'_le1 : ‖x'‖ ≤ 1)
    (ht_nonneg : 0 ≤ tstar) (ht_ub : tstar ≤ C_Ω * ‖x'‖ ^ 2)
    (hcb : x₀ + x' + tstar • innerNormal ρ x₀ ∈ closedBall x₀ δ_W)
    (hzero : ρ (x₀ + x' + tstar • innerNormal ρ x₀) = 0) :
    |tstar - (2 * ‖∇ ρ x₀‖)⁻¹ * ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ| ≤
      m_ρ⁻¹ * ((1 / 6) * M₃ * (1 + C_Ω) ^ 3 + M₂ * C_Ω + (1 / 2) * M₂ * C_Ω ^ 2) * ‖x'‖ ^ 3 := by
  let z := x₀ + x' + tstar • innerNormal ρ x₀
  let v := z - x₀
  have hv_eq : v = x' + tstar • innerNormal ρ x₀ := by simp [v, z]; abel
  have hν_norm : ‖innerNormal ρ x₀‖ = 1 := norm_innerNormal hgrad0
  have hseg_cb : segment ℝ x₀ z ⊆ closedBall x₀ δ_W :=
    (convex_closedBall x₀ δ_W).segment_subset (mem_closedBall_self hδ_W.le) hcb
  have hsegW : segment ℝ x₀ z ⊆ W :=
    hseg_cb.trans (hballW x₀ (frontier_subset_closure hx₀))
  obtain ⟨ξ, hξ, htay3⟩ := segment_taylor_three hW hρ3 hsegW
  have hM₃_ξ : ‖iteratedFDeriv ℝ 3 ρ ξ‖ ≤ M₃ :=
    (hderiv_le x₀ (frontier_subset_closure hx₀) ξ (hseg_cb hξ)).2
  have hM₂_x₀ : ‖fderiv ℝ (∇ ρ) x₀‖ ≤ M₂ :=
    (hderiv_le x₀ (frontier_subset_closure hx₀) x₀ (mem_closedBall_self hδ_W.le)).1
  have hv_norm : ‖v‖ ≤ (1 + C_Ω) * ‖x'‖ := by
    have hsq_le : ‖x'‖ ^ 2 ≤ ‖x'‖ := by nlinarith [norm_nonneg x', hx'_le1]
    rw [hv_eq]
    calc ‖x' + tstar • innerNormal ρ x₀‖
        ≤ ‖x'‖ + ‖tstar • innerNormal ρ x₀‖ := norm_add_le _ _
      _ = ‖x'‖ + tstar := by rw [norm_smul, Real.norm_of_nonneg ht_nonneg, hν_norm, mul_one]
      _ ≤ ‖x'‖ + C_Ω * ‖x'‖ ^ 2 := by linarith
      _ ≤ ‖x'‖ + C_Ω * ‖x'‖ := by nlinarith
      _ = (1 + C_Ω) * ‖x'‖ := by ring
  have hv_cube : ‖v‖ ^ 3 ≤ (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg v) hv_norm 3
  have hlin : ⟪∇ ρ x₀, v⟫_ℝ = -(‖∇ ρ x₀‖ * tstar) := by
    rw [inner_gradient_eq_neg_norm_mul_innerNormal hgrad0, hv_eq, inner_add_left, horth,
      zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]; ring
  have hsymm : ⟪fderiv ℝ (∇ ρ) x₀ (innerNormal ρ x₀), x'⟫_ℝ =
      ⟪fderiv ℝ (∇ ρ) x₀ x', innerNormal ρ x₀⟫_ℝ := by
    have hcd : ContDiffAt ℝ 2 ρ x₀ :=
      (hρ3.of_le (by norm_num)).contDiffAt (hW.mem_nhds (hclW (frontier_subset_closure hx₀)))
    simp only [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
    exact hcd.isSymmSndFDerivAt (by norm_num) (innerNormal ρ x₀) x'
  have hquad_exp : ⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ =
      2 * tstar * ⟪fderiv ℝ (∇ ρ) x₀ x', innerNormal ρ x₀⟫_ℝ +
      tstar ^ 2 * ⟪fderiv ℝ (∇ ρ) x₀ (innerNormal ρ x₀), innerNormal ρ x₀⟫_ℝ := by
    rw [hv_eq, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsymm]
    ring
  have hq1 : |⟪fderiv ℝ (∇ ρ) x₀ x', innerNormal ρ x₀⟫_ℝ| ≤ M₂ * ‖x'‖ := by
    calc |⟪fderiv ℝ (∇ ρ) x₀ x', innerNormal ρ x₀⟫_ℝ|
        ≤ ‖fderiv ℝ (∇ ρ) x₀ x'‖ * ‖innerNormal ρ x₀‖ := abs_real_inner_le_norm _ _
      _ = ‖fderiv ℝ (∇ ρ) x₀ x'‖ := by rw [hν_norm, mul_one]
      _ ≤ ‖fderiv ℝ (∇ ρ) x₀‖ * ‖x'‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₂ * ‖x'‖ := mul_le_mul_of_nonneg_right hM₂_x₀ (norm_nonneg _)
  have hq2 : |⟪fderiv ℝ (∇ ρ) x₀ (innerNormal ρ x₀), innerNormal ρ x₀⟫_ℝ| ≤ M₂ := by
    calc |⟪fderiv ℝ (∇ ρ) x₀ (innerNormal ρ x₀), innerNormal ρ x₀⟫_ℝ|
        ≤ ‖fderiv ℝ (∇ ρ) x₀ (innerNormal ρ x₀)‖ * ‖innerNormal ρ x₀‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (∇ ρ) x₀‖ * ‖innerNormal ρ x₀‖) * ‖innerNormal ρ x₀‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ M₂ := by rw [hν_norm]; linarith
  have ht_x : tstar * ‖x'‖ ≤ C_Ω * ‖x'‖ ^ 3 := by
    calc tstar * ‖x'‖ ≤ (C_Ω * ‖x'‖ ^ 2) * ‖x'‖ := mul_le_mul_of_nonneg_right ht_ub (norm_nonneg _)
      _ = C_Ω * ‖x'‖ ^ 3 := by ring
  have ht_sq : tstar ^ 2 ≤ C_Ω ^ 2 * ‖x'‖ ^ 3 := by
    have h1 : tstar ^ 2 ≤ (C_Ω * ‖x'‖ ^ 2) ^ 2 := pow_le_pow_left₀ ht_nonneg ht_ub 2
    have h2 : ‖x'‖ ^ 4 ≤ ‖x'‖ ^ 3 := by
      calc ‖x'‖ ^ 4 = ‖x'‖ ^ 3 * ‖x'‖ := by ring
        _ ≤ ‖x'‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hx'_le1 (pow_nonneg (norm_nonneg _) 3)
        _ = ‖x'‖ ^ 3 := mul_one _
    calc tstar ^ 2 ≤ C_Ω ^ 2 * ‖x'‖ ^ 4 := by
          linarith [h1, show (C_Ω * ‖x'‖ ^ 2) ^ 2 = C_Ω ^ 2 * ‖x'‖ ^ 4 by ring]
      _ ≤ C_Ω ^ 2 * ‖x'‖ ^ 3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C_Ω)
  have hquad_err : |(1 / 2) * (⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ)| ≤
      (M₂ * C_Ω + (1 / 2) * M₂ * C_Ω ^ 2) * ‖x'‖ ^ 3 := by
    rw [hquad_exp, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have htr := abs_add_le (2 * tstar * ⟪fderiv ℝ (∇ ρ) x₀ x', innerNormal ρ x₀⟫_ℝ)
      (tstar ^ 2 * ⟪fderiv ℝ (∇ ρ) x₀ (innerNormal ρ x₀), innerNormal ρ x₀⟫_ℝ)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg ht_nonneg, abs_of_nonneg (sq_nonneg tstar)] at htr
    have hp1 : 2 * tstar * |⟪fderiv ℝ (∇ ρ) x₀ x', innerNormal ρ x₀⟫_ℝ| ≤
        2 * M₂ * C_Ω * ‖x'‖ ^ 3 := by
      calc 2 * tstar * |⟪fderiv ℝ (∇ ρ) x₀ x', innerNormal ρ x₀⟫_ℝ|
          ≤ 2 * tstar * (M₂ * ‖x'‖) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * M₂ * (tstar * ‖x'‖) := by ring
        _ ≤ 2 * M₂ * (C_Ω * ‖x'‖ ^ 3) := mul_le_mul_of_nonneg_left ht_x (by positivity)
        _ = 2 * M₂ * C_Ω * ‖x'‖ ^ 3 := by ring
    have hp2 : tstar ^ 2 * |⟪fderiv ℝ (∇ ρ) x₀ (innerNormal ρ x₀), innerNormal ρ x₀⟫_ℝ| ≤
        M₂ * C_Ω ^ 2 * ‖x'‖ ^ 3 := by
      calc tstar ^ 2 * |⟪fderiv ℝ (∇ ρ) x₀ (innerNormal ρ x₀), innerNormal ρ x₀⟫_ℝ|
          ≤ tstar ^ 2 * M₂ := mul_le_mul_of_nonneg_left hq2 (sq_nonneg tstar)
        _ = M₂ * tstar ^ 2 := by ring
        _ ≤ M₂ * (C_Ω ^ 2 * ‖x'‖ ^ 3) := mul_le_mul_of_nonneg_left ht_sq hM₂.le
        _ = M₂ * C_Ω ^ 2 * ‖x'‖ ^ 3 := by ring
    linarith
  have htay_err : |ρ z - ρ x₀ - ⟪∇ ρ x₀, v⟫_ℝ - (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ| ≤
      (1 / 6) * M₃ * (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by
    have hstep1 : ‖iteratedFDeriv ℝ 3 ρ ξ‖ * ‖v‖ ^ 3 ≤ M₃ * ((1 + C_Ω) ^ 3 * ‖x'‖ ^ 3) :=
      mul_le_mul hM₃_ξ hv_cube (pow_nonneg (norm_nonneg _) 3) hM₃.le
    calc |ρ z - ρ x₀ - ⟪∇ ρ x₀, v⟫_ℝ - (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ|
        ≤ (1 / 6) * ‖iteratedFDeriv ℝ 3 ρ ξ‖ * ‖v‖ ^ 3 := htay3
      _ = (1 / 6) * (‖iteratedFDeriv ℝ 3 ρ ξ‖ * ‖v‖ ^ 3) := by ring
      _ ≤ (1 / 6) * (M₃ * ((1 + C_Ω) ^ 3 * ‖x'‖ ^ 3)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (1 / 6) * M₃ * (1 + C_Ω) ^ 3 * ‖x'‖ ^ 3 := by ring
  have hmain : |‖∇ ρ x₀‖ * tstar - (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ| ≤
      ((1 / 6) * M₃ * (1 + C_Ω) ^ 3 + M₂ * C_Ω + (1 / 2) * M₂ * C_Ω ^ 2) * ‖x'‖ ^ 3 := by
    have hid : ‖∇ ρ x₀‖ * tstar - (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ =
        (ρ z - ρ x₀ - ⟪∇ ρ x₀, v⟫_ℝ - (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ) +
        (1 / 2) * (⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ) := by
      rw [hzero, hρx₀, hlin]; ring
    rw [hid]
    linarith [abs_add_le
      (ρ z - ρ x₀ - ⟪∇ ρ x₀, v⟫_ℝ - (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ)
      ((1 / 2) * (⟪fderiv ℝ (∇ ρ) x₀ v, v⟫_ℝ - ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ))]
  have hgn : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr hgrad0
  have hinv_le : ‖∇ ρ x₀‖⁻¹ ≤ m_ρ⁻¹ := inv_anti₀ hm_ρ hg_ge
  have hrew : tstar - (2 * ‖∇ ρ x₀‖)⁻¹ * ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ =
      ‖∇ ρ x₀‖⁻¹ * (‖∇ ρ x₀‖ * tstar - (1 / 2) * ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ) := by
    field_simp [hgn.ne']
  rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hgn.le)]
  have h2 := mul_le_mul hinv_le hmain (abs_nonneg _) (inv_nonneg.mpr hm_ρ.le)
  simpa [mul_assoc] using h2

/-- Elementary 1D-IVT boundary graph representation: near any `x₀ ∈ frontier Ω`, every tangential
vector `x' ⊥ ν(x₀)` with `‖x'‖ ≤ r_Ω` lifts uniquely to `x₀ + x' + tstar • ν(x₀) ∈ frontier Ω`
with quadratic bounds and a cubic Taylor remainder bound. -/
theorem domain_boundary_graph {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c δ_W m_ρ M₁ M₂ M₃ : ℝ}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W)
    (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ frontier Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃) :
    ∃ r_Ω C_Ω M_ψ : ℝ, 0 < r_Ω ∧ 0 < C_Ω ∧ 0 < M_ψ ∧
      ∀ {x₀ x' : EuclideanSpace ℝ (Fin n)}, x₀ ∈ frontier Ω →
        ⟪x', innerNormal ρ x₀⟫_ℝ = 0 → ‖x'‖ ≤ r_Ω →
        ∃ tstar : ℝ,
          x₀ + x' + tstar • innerNormal ρ x₀ ∈ frontier Ω ∧
          (c / (2 * M₁)) * ‖x'‖ ^ 2 ≤ tstar ∧ tstar ≤ C_Ω * ‖x'‖ ^ 2 ∧
          |tstar - (2 * ‖∇ ρ x₀‖)⁻¹ * ⟪fderiv ℝ (∇ ρ) x₀ x', x'⟫_ℝ| ≤ M_ψ * ‖x'‖ ^ 3 := by
  let C_Ω : ℝ := M₂ / m_ρ
  have hC_Ω : 0 < C_Ω := div_pos hM₂ hm_ρ
  let r_Ω : ℝ := min 1 (min (δ_W / (2 * (1 + 2 * C_Ω))) (m_ρ / (4 * M₂ * (1 + 2 * C_Ω))))
  have hr_Ω : 0 < r_Ω := by positivity
  let M_ψ : ℝ := m_ρ⁻¹ * ((1 / 6) * M₃ * (1 + C_Ω) ^ 3 + M₂ * C_Ω + (1 / 2) * M₂ * C_Ω ^ 2)
  have hM_ψ : 0 < M_ψ := by positivity
  refine ⟨r_Ω, C_Ω, M_ψ, hr_Ω, hC_Ω, hM_ψ, fun {x₀ x'} hx₀ horth hx'_le ↦ ?_⟩
  have hgrad0 : ∇ ρ x₀ ≠ 0 := (hfr x₀ hx₀).2
  have hρx₀ : ρ x₀ = 0 := (hfr x₀ hx₀).1
  have hν_norm : ‖innerNormal ρ x₀‖ = 1 := norm_innerNormal hgrad0
  have hρ2 : ContDiffOn ℝ 2 ρ W := hρ3.of_le (by norm_num)
  by_cases hx'0 : x' = 0
  · refine ⟨0, by simpa [hx'0] using hx₀, by simp [hx'0], by simp [hx'0], by simp [hx'0]⟩
  have hx'_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx'0
  have hx'_le1 : ‖x'‖ ≤ 1 := hx'_le.trans (min_le_left _ _)
  have hr_δ : r_Ω ≤ δ_W / (2 * (1 + 2 * C_Ω)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_m : r_Ω ≤ m_ρ / (4 * M₂ * (1 + 2 * C_Ω)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let T : ℝ := 2 * C_Ω * ‖x'‖ ^ 2
  have hT_pos : 0 < T := by positivity
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + x' + t • innerNormal ρ x₀
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) T, ‖γ t - x₀‖ ≤ (1 + 2 * C_Ω) * ‖x'‖ := fun t ht ↦ by
    have hsub : γ t - x₀ = x' + t • innerNormal ρ x₀ := by simp [γ]; abel
    rw [hsub]
    calc ‖x' + t • innerNormal ρ x₀‖
        ≤ ‖x'‖ + ‖t • innerNormal ρ x₀‖ := norm_add_le _ _
      _ = ‖x'‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht.1, hν_norm, mul_one]
      _ ≤ ‖x'‖ + 2 * C_Ω * ‖x'‖ ^ 2 := by linarith [ht.2]
      _ ≤ ‖x'‖ + 2 * C_Ω * ‖x'‖ := by nlinarith [sq_nonneg ‖x'‖]
      _ = (1 + 2 * C_Ω) * ‖x'‖ := by ring
  have hγ_cb : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ closedBall x₀ δ_W := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖γ t - x₀‖ ≤ (1 + 2 * C_Ω) * r_Ω :=
      (hγ_norm t ht).trans (mul_le_mul_of_nonneg_left hx'_le (by positivity))
    have h2 : (1 + 2 * C_Ω) * r_Ω ≤ δ_W / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + 2 * C_Ω))).mp hr_δ
      linarith
    linarith
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (ρ ∘ γ) ⟪∇ ρ (γ t), innerNormal ρ x₀⟫_ℝ t := fun t ht ↦ by
    have hγW : γ t ∈ W := hballW x₀ (frontier_subset_closure hx₀) (hγ_cb t ht)
    have hdt : DifferentiableAt ℝ ρ (γ t) := (hρ2.contDiffAt (hW.mem_nhds hγW)).differentiableAt
      (by norm_num)
    have hγd : HasDerivAt γ (innerNormal ρ x₀) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (innerNormal ρ x₀)).const_add (x₀ + x')
    simpa [real_inner_comm] using
      (hasGradientAt_iff_hasFDerivAt.mp hdt.hasGradientAt).comp_hasDerivAt t hγd
  have hg'_le : ∀ t ∈ Icc (0 : ℝ) T, ⟪∇ ρ (γ t), innerNormal ρ x₀⟫_ℝ ≤ -(m_ρ / 2) := fun t ht ↦ by
    have hlip : ‖∇ ρ (γ t) - ∇ ρ x₀‖ ≤ M₂ * ‖γ t - x₀‖ := by
      have hdiff : ∀ z ∈ closedBall x₀ δ_W, DifferentiableAt ℝ (∇ ρ) z := fun z hz ↦ by
        have hcd : ContDiffAt ℝ 2 ρ z :=
          hρ2.contDiffAt (hW.mem_nhds (hballW x₀ (frontier_subset_closure hx₀) hz))
        exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffAt
          z (hcd.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      have hbd : ∀ z ∈ closedBall x₀ δ_W, ‖fderiv ℝ (∇ ρ) z‖ ≤ M₂ :=
        fun z hz ↦ (hderiv_le x₀ (frontier_subset_closure hx₀) z hz).2.1
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_closedBall x₀ δ_W)
        (mem_closedBall_self hδ_W.le) (hγ_cb t ht)
    have hdiff_le : ‖∇ ρ (γ t) - ∇ ρ x₀‖ ≤ m_ρ / 2 := by
      have h1 : ‖γ t - x₀‖ ≤ (1 + 2 * C_Ω) * r_Ω :=
        (hγ_norm t ht).trans (mul_le_mul_of_nonneg_left hx'_le (by positivity))
      have h2 : M₂ * ((1 + 2 * C_Ω) * r_Ω) ≤ m_ρ / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M₂ * (1 + 2 * C_Ω))).mp hr_m
        linarith
      calc ‖∇ ρ (γ t) - ∇ ρ x₀‖ ≤ M₂ * ‖γ t - x₀‖ := hlip
        _ ≤ M₂ * ((1 + 2 * C_Ω) * r_Ω) := mul_le_mul_of_nonneg_left h1 hM₂.le
        _ ≤ m_ρ / 2 := by linarith
    have hinner_diff : |⟪∇ ρ (γ t) - ∇ ρ x₀, innerNormal ρ x₀⟫_ℝ| ≤ m_ρ / 2 := by
      calc |⟪∇ ρ (γ t) - ∇ ρ x₀, innerNormal ρ x₀⟫_ℝ|
          ≤ ‖∇ ρ (γ t) - ∇ ρ x₀‖ * ‖innerNormal ρ x₀‖ := abs_real_inner_le_norm _ _
        _ = ‖∇ ρ (γ t) - ∇ ρ x₀‖ := by rw [hν_norm, mul_one]
        _ ≤ m_ρ / 2 := hdiff_le
    have h0 : ⟪∇ ρ x₀, innerNormal ρ x₀⟫_ℝ = -‖∇ ρ x₀‖ := inner_gradient_innerNormal hgrad0
    have hge : m_ρ ≤ ‖∇ ρ x₀‖ := hgrad_ge x₀ hx₀
    rw [inner_sub_left] at hinner_diff
    linarith [(abs_le.mp hinner_diff).2]
  have hg0_bounds : (c / 2) * ‖x'‖ ^ 2 ≤ ρ (γ 0) ∧ ρ (γ 0) ≤ (M₂ / 2) * ‖x'‖ ^ 2 := by
    have hseg_cb : segment ℝ x₀ (γ 0) ⊆ closedBall x₀ δ_W :=
      (convex_closedBall x₀ δ_W).segment_subset (mem_closedBall_self hδ_W.le)
        (hγ_cb 0 ⟨le_rfl, hT_pos.le⟩)
    have hsegW : segment ℝ x₀ (γ 0) ⊆ W :=
      hseg_cb.trans (hballW x₀ (frontier_subset_closure hx₀))
    obtain ⟨ξ, hξ, htay⟩ := segment_taylor_two hW hρ2 hsegW
    have hγ0_sub : γ 0 - x₀ = x' := by simp [γ]
    rw [hγ0_sub, hρx₀, inner_gradient_eq_neg_norm_mul_innerNormal hgrad0, horth] at htay
    have hlb := hhess ξ (hsegW hξ) x'
    have hub : ⟪fderiv ℝ (∇ ρ) ξ x', x'⟫_ℝ ≤ M₂ * ‖x'‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (fderiv ℝ (∇ ρ) ξ x') x'
      have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (∇ ρ) ξ) x'
      have h3 : ‖fderiv ℝ (∇ ρ) ξ‖ ≤ M₂ :=
        (hderiv_le x₀ (frontier_subset_closure hx₀) ξ (hseg_cb hξ)).2.1
      have h4 : ‖fderiv ℝ (∇ ρ) ξ x'‖ ≤ M₂ * ‖x'‖ :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      exact (le_abs_self _).trans (h1.trans (by nlinarith [norm_nonneg x']))
    constructor <;> linarith
  have hg_dec : ∀ a b, 0 ≤ a → a < b → b ≤ T →
      ρ (γ b) - ρ (γ a) ≤ -(m_ρ / 2) * (b - a) := fun a b ha hab hb ↦ by
    have hcont : ContinuousOn (ρ ∘ γ) (Icc a b) :=
      fun t ht ↦ (hg_deriv t ⟨ha.trans ht.1, ht.2.trans hb⟩).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (ρ ∘ γ)
      (fun t ↦ ⟪∇ ρ (γ t), innerNormal ρ x₀⟫_ℝ) hab hcont
      (fun t ht ↦ hg_deriv t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩)
    have hle := hg'_le s ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    have hmul : (ρ (γ b) - ρ (γ a)) / (b - a) ≤ -(m_ρ / 2) := by
      simpa [Function.comp_apply, hslope] using hle
    exact (div_le_iff₀ hba).mp hmul
  have hgT_neg : ρ (γ T) < 0 := by
    have h1 := hg_dec 0 T le_rfl hT_pos le_rfl
    have h2 : (m_ρ / 2) * T = M₂ * ‖x'‖ ^ 2 := by
      simp only [T, C_Ω]; field_simp [hm_ρ.ne']
    nlinarith [hg0_bounds.2, sq_pos_of_pos hx'_pos]
  have hg0_pos : 0 < ρ (γ 0) := by nlinarith [hg0_bounds.1, sq_pos_of_pos hx'_pos]
  have hcont_g : ContinuousOn (ρ ∘ γ) (Icc 0 T) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨tstar, htstar_mem, htstar_zero⟩ := intermediate_value_Icc' hT_pos.le hcont_g
    ⟨hgT_neg.le, hg0_pos.le⟩
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1 (by
    intro heq; rw [← heq] at htstar_zero; exact hg0_pos.ne' htstar_zero)
  have htstar_ub : tstar ≤ C_Ω * ‖x'‖ ^ 2 := by
    have h1 := hg_dec 0 tstar le_rfl htstar_pos htstar_mem.2
    have hzero : ρ (γ tstar) = 0 := htstar_zero
    have h2 : (m_ρ / 2) * tstar ≤ (M₂ / 2) * ‖x'‖ ^ 2 := by linarith [hg0_bounds.2]
    dsimp [C_Ω]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_ρ]
    linarith
  have htstar_lt_T : tstar < T := by
    have : C_Ω * ‖x'‖ ^ 2 < 2 * C_Ω * ‖x'‖ ^ 2 := by nlinarith [sq_pos_of_pos hx'_pos]
    exact lt_of_le_of_lt htstar_ub this
  have hfr_mem : γ tstar ∈ frontier Ω := by
    have hW_mem : γ tstar ∈ W := hballW x₀ (frontier_subset_closure hx₀) (hγ_cb tstar htstar_mem)
    have hnotΩ : γ tstar ∉ Ω := by
      rw [hsign (γ tstar) hW_mem]; exact not_lt.mpr htstar_zero.ge
    have hcl_mem : γ tstar ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min ((T - tstar) / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr htstar_lt_T)) (half_pos hε)
      have htδ_le : tstar + δ ≤ T := by
        have : δ ≤ (T - tstar) / 2 := min_le_left _ _
        linarith
      have hneg : ρ (γ (tstar + δ)) < 0 := by
        have h1 := hg_dec tstar (tstar + δ) htstar_mem.1 (by linarith) htδ_le
        have hzero : ρ (γ tstar) = 0 := htstar_zero
        nlinarith
      have hΩ_mem : γ (tstar + δ) ∈ Ω :=
        (hsign _ (hballW x₀ (frontier_subset_closure hx₀)
          (hγ_cb (tstar + δ) ⟨by linarith, htδ_le⟩))).mpr hneg
      refine ⟨γ (tstar + δ), hΩ_mem, ?_⟩
      rw [dist_eq_norm, show γ tstar - γ (tstar + δ) = -(δ • innerNormal ρ x₀) by
        simp [γ, add_smul], norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le,
        hν_norm, mul_one]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    rw [frontier, hopen.interior_eq]
    exact ⟨hcl_mem, hnotΩ⟩
  have htstar_lb : (c / (2 * M₁)) * ‖x'‖ ^ 2 ≤ tstar := by
    have hqc := (domain_quadratic_convexity hconv hW hclW hρ2 hc hM₁ hsign hfr hhess hgrad_le hx₀
      (frontier_subset_closure hfr_mem)).1
    have hsub : γ tstar - x₀ = x' + tstar • innerNormal ρ x₀ := by simp [γ]; abel
    have hinn : ⟪γ tstar - x₀, innerNormal ρ x₀⟫_ℝ = tstar := by
      rw [hsub, inner_add_left, horth, zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν_norm]; ring
    have hnsq : ‖x'‖ ^ 2 ≤ ‖γ tstar - x₀‖ ^ 2 := by
      rw [hsub, norm_add_sq_real, real_inner_smul_right, horth]
      nlinarith [norm_nonneg (tstar • innerNormal ρ x₀)]
    rw [hinn] at hqc
    exact (mul_le_mul_of_nonneg_left hnsq (by positivity : (0 : ℝ) ≤ c / (2 * M₁))).trans hqc
  have hcubic := boundary_graph_cubic_error hW hclW hρ3 hballW hδ_W hm_ρ hM₂ hM₃ hC_Ω
    hx₀ hρx₀ hgrad0 (hgrad_ge x₀ hx₀)
    (fun x hx y hy ↦ ⟨(hderiv_le x hx y hy).2.1, (hderiv_le x hx y hy).2.2⟩)
    horth hx'_le1 htstar_pos.le htstar_ub (hγ_cb tstar htstar_mem) htstar_zero
  exact ⟨tstar, hfr_mem, htstar_lb, htstar_ub, hcubic⟩

/-! ### Third-order Taylor extension of boundary data `φ` to `closure Ω` -/

/-- If `Ω` is open and convex, `x ∈ closure Ω`, `y₀ ∈ Ω`, and `t ∈ (0, 1]`, then
`(1 - t) • x + t • y₀ ∈ Ω`. -/
theorem combo_mem_open_convex_of_mem_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) {x y₀ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) (hy₀ : y₀ ∈ Ω) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y₀ ∈ Ω := by
  by_cases hteq : t = 1
  · simp [hteq, hy₀]
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 hteq
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hy₀
  obtain ⟨x', hx', hdist⟩ := Metric.mem_closure_iff.mp hx ((t / (1 - t)) * r) (by positivity)
  let z : EuclideanSpace ℝ (Fin n) := y₀ + ((1 - t) / t) • (x - x')
  have hzΩ : z ∈ Ω := by
    apply hball
    rw [mem_ball, dist_eq_norm, show z - y₀ = ((1 - t) / t) • (x - x') by simp [z],
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 - t) / t)]
    have hxx' : ‖x - x'‖ < (t / (1 - t)) * r := by simpa [dist_eq_norm] using hdist
    calc ((1 - t) / t) * ‖x - x'‖
        < ((1 - t) / t) * ((t / (1 - t)) * r) :=
          mul_lt_mul_of_pos_left hxx' (by positivity)
      _ = r := by field_simp [ht0.ne', h1t_pos.ne']
  have heq : (1 - t) • x' + t • z = (1 - t) • x + t • y₀ := by
    dsimp only [z]
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ht0.ne', smul_sub]
    abel
  rw [← heq]
  exact hconv hx' hzΩ h1t_pos.le ht0.le (sub_add_cancel 1 t)

/-- A Lipschitz function on a ray `(0, 1] → F` into a complete space has a right limit at `0`. -/
private lemma exists_tendsto_of_lipschitz_ray {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {f : ℝ → F} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ‖f s - f t‖ ≤ L * |s - t|) :
    ∃ y : F, Tendsto f (𝓝[>] 0) (𝓝 y) := by
  let seq : ℕ → F := fun k ↦ f (1 / (k + 1 : ℝ))
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((L + 1) / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm_mem : 1 / ((m : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).mpr (by linarith)⟩
    have hn_mem : 1 / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩
    have hdiff : |1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)| ≤ 1 / ((N : ℝ) + 1) := by
      have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      rw [abs_le]
      constructor <;> linarith [hm_mem.1, hn_mem.1]
    have hdist : dist (seq m) (seq n) ≤ L * (1 / ((N : ℝ) + 1)) := by
      rw [dist_eq_norm]
      exact (hlip _ hm_mem _ hn_mem).trans (mul_le_mul_of_nonneg_left hdiff hL)
    have hlt : L * (1 / ((N : ℝ) + 1)) < ε := by
      have hN1 : (L + 1) / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      have h2 : L + 1 < ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hN1
      have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [mul_one_div, div_lt_iff₀ hposN]
      linarith
    exact lt_of_le_of_lt hdist hlt
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hy) (ε / 2) (half_pos hε)
  let δ : ℝ := min 1 (min (1 / ((N : ℝ) + 1)) (ε / (2 * (L + 1))))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun t ht_pos ht_dist ↦ ?_⟩
  have ht_pos' : 0 < t := Set.mem_Ioi.mp ht_pos
  have ht_lt : t < δ := by
    simpa [Real.dist_eq, abs_of_pos ht_pos'] using ht_dist
  have ht_le1 : t ≤ 1 := ht_lt.le.trans (min_le_left _ _)
  have ht_leε : t < ε / (2 * (L + 1)) :=
    lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (2 * (L + 1) / ε))
  have hkN : N ≤ k := by
    have : (N : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
    exact Nat.le_of_lt (by exact_mod_cast this)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_mem : 1 / ((k : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hk_pos).mpr (by linarith)⟩
  have hk_lt : 1 / ((k : ℝ) + 1) < ε / (2 * (L + 1)) := by
    have h1 : 2 * (L + 1) / ε < (k : ℝ) + 1 :=
      lt_trans (lt_of_le_of_lt (le_max_right _ _) hk) (by linarith)
    have h2 : 2 * (L + 1) < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_div_iff₀ hk_pos (by positivity : (0 : ℝ) < 2 * (L + 1))]
    linarith
  have hdiff : |t - 1 / ((k : ℝ) + 1)| ≤ ε / (2 * (L + 1)) := by
    rw [abs_le]
    constructor <;> linarith [ht_pos', hk_mem.1]
  have h1 : dist (f t) (seq k) < ε / 2 := by
    rw [dist_eq_norm]
    calc ‖f t - f (1 / ((k : ℝ) + 1))‖
        ≤ L * |t - 1 / ((k : ℝ) + 1)| := hlip t ⟨ht_pos', ht_le1⟩ _ hk_mem
      _ ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hdiff hL
      _ < (L + 1) * (ε / (2 * (L + 1))) := by
          have : 0 < ε / (2 * (L + 1)) := by positivity
          nlinarith
      _ = ε / 2 := by field_simp [show L + 1 ≠ 0 by linarith]
  have h2 : dist (seq k) y < ε / 2 := hN k hkN
  linarith [dist_triangle (f t) (seq k) y]

/-- Any `φ ∈ C(closure Ω) ∩ C³(Ω)` with `‖D^m φ‖ ≤ Mφ` (`m ≤ 3`) on a nonempty open convex set `Ω`
admits gradient and Hessian extensions `G, H` on `closure Ω` satisfying uniform 2nd- and 3rd-order
Taylor remainder bounds on all of `closure Ω`. -/
theorem exists_boundary_taylor_data_of_contDiffOn_three {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ : ℝ}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω) (hMφ : 0 ≤ Mφ)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 3 φ Ω)
    (hφ_b : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) :
    (∀ x ∈ closure Ω, |φ x| ≤ Mφ) ∧
      ∃ (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (H : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
        (∀ x ∈ Ω, G x = ∇ φ x ∧ H x = fderiv ℝ (∇ φ) x) ∧
        (∀ x ∈ closure Ω, ‖G x‖ ≤ Mφ ∧ ‖H x‖ ≤ Mφ) ∧
        (∀ x ∈ closure Ω, ∀ v w, ⟪H x v, w⟫_ℝ = ⟪H x w, v⟫_ℝ) ∧
        (∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
          |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ| ≤ (Mφ / 2) * ‖x - x₀‖ ^ 2) ∧
        (∀ x ∈ closure Ω, ∀ x₀ ∈ closure Ω,
          |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ| ≤
            (Mφ / 6) * ‖x - x₀‖ ^ 3) := by
  have hφ_abs_cl : ∀ x ∈ closure Ω, |φ x| ≤ Mφ := by
    intro x hx
    obtain ⟨seq, hseqΩ, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    have hlim' : Tendsto seq atTop (𝓝[closure Ω] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun k ↦ subset_closure (hseqΩ k))
    exact le_of_tendsto (((hφ_c x hx).tendsto.comp hlim').abs)
      (Eventually.of_forall fun k ↦ by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hφ_b 0 (by norm_num) _ (hseqΩ k))
  have hgrad_cd : ∀ y ∈ Ω, ContDiffAt ℝ 2 (∇ φ) y := fun y hy ↦ by
    have hcd : ContDiffAt ℝ (2 + 1 : ℕ) φ y := by simpa using hφ_cd.contDiffAt (hopen.mem_nhds hy)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffAt
      y (hcd.fderiv_right (m := 2) le_rfl)
  have hG_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ φ x - ∇ φ y‖ ≤ Mφ * ‖x - y‖ := fun x hx y hy ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hgrad_cd z hz).differentiableAt (by norm_num))
      (fun z hz ↦ by
        rw [norm_fderiv_gradient_eq_norm_iteratedFDeriv_two]; exact hφ_b 2 (by norm_num) z hz)
      hconv hy hx
  have hH_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ (∇ φ) x - fderiv ℝ (∇ φ) y‖ ≤ Mφ * ‖x - y‖ :=
    fun x hx y hy ↦ Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦
        ((hgrad_cd z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (fun z hz ↦ by
        rw [norm_fderiv_fderiv_gradient_eq_norm_iteratedFDeriv_three]
        exact hφ_b 3 le_rfl z hz)
      hconv hy hx
  obtain ⟨y₀, hy₀⟩ := hne
  let ray : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun x t ↦ (1 - t) • x + t • y₀
  have hray_mem : ∀ x ∈ closure Ω, ∀ t ∈ Ioc (0 : ℝ) 1, ray x t ∈ Ω :=
    fun x hx t ht ↦ combo_mem_open_convex_of_mem_closure hopen hconv hx hy₀ ht.1 ht.2
  have hray_sub : ∀ x s t, ray x s - ray x t = (s - t) • (y₀ - x) := fun x s t ↦ by
    simp only [ray, sub_smul, one_smul, smul_sub]; abel
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ ∇ φ (ray x t))
  let H : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ fderiv ℝ (∇ φ) (ray x t))
  have hG_lim : ∀ x ∈ closure Ω, Tendsto (fun t ↦ ∇ φ (ray x t)) (𝓝[>] 0) (𝓝 (G x)) := fun x hx ↦ by
    apply tendsto_nhds_limUnder
    exact exists_tendsto_of_lipschitz_ray (mul_nonneg hMφ (norm_nonneg (y₀ - x))) fun s hs t ht ↦ by
      have h1 := hG_lip (ray x s) (hray_mem x hx s hs) (ray x t) (hray_mem x hx t ht)
      rw [hray_sub, norm_smul, Real.norm_eq_abs] at h1
      linarith [show Mφ * (|s - t| * ‖y₀ - x‖) = Mφ * ‖y₀ - x‖ * |s - t| by ring]
  have hH_lim : ∀ x ∈ closure Ω,
      Tendsto (fun t ↦ fderiv ℝ (∇ φ) (ray x t)) (𝓝[>] 0) (𝓝 (H x)) := fun x hx ↦ by
    apply tendsto_nhds_limUnder
    exact exists_tendsto_of_lipschitz_ray (mul_nonneg hMφ (norm_nonneg (y₀ - x))) fun s hs t ht ↦ by
      have h1 := hH_lip (ray x s) (hray_mem x hx s hs) (ray x t) (hray_mem x hx t ht)
      rw [hray_sub, norm_smul, Real.norm_eq_abs] at h1
      linarith [show Mφ * (|s - t| * ‖y₀ - x‖) = Mφ * ‖y₀ - x‖ * |s - t| by ring]
  have hray_cont : ∀ x : EuclideanSpace ℝ (Fin n), Tendsto (ray x) (𝓝[>] 0) (𝓝 x) := fun x ↦ by
    have hc : Continuous (ray x) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa [ray] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hray_within : ∀ x ∈ closure Ω, Tendsto (ray x) (𝓝[>] 0) (𝓝[closure Ω] x) := fun x hx ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hray_cont x)
      (eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds zero_lt_one)
        fun t ht hpos ↦ subset_closure (hray_mem x hx t ⟨hpos, (Set.mem_Iio.mp ht).le⟩)))
  refine ⟨hφ_abs_cl, G, H, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hG_at : Tendsto (fun t ↦ ∇ φ (ray x t)) (𝓝[>] 0) (𝓝 (∇ φ x)) :=
      ((hgrad_cd x hx).continuousAt.tendsto).comp (hray_cont x)
    have hH_at : Tendsto (fun t ↦ fderiv ℝ (∇ φ) (ray x t)) (𝓝[>] 0) (𝓝 (fderiv ℝ (∇ φ) x)) :=
      (((hgrad_cd x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.tendsto).comp
        (hray_cont x)
    exact ⟨tendsto_nhds_unique (hG_lim x (subset_closure hx)) hG_at,
      tendsto_nhds_unique (hH_lim x (subset_closure hx)) hH_at⟩
  · intro x hx
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ray x t ∈ Ω :=
      eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds zero_lt_one)
        fun t ht hpos ↦ hray_mem x hx t ⟨hpos, (Set.mem_Iio.mp ht).le⟩)
    refine ⟨le_of_tendsto (hG_lim x hx).norm (hev.mono fun t ht ↦ ?_),
      le_of_tendsto (hH_lim x hx).norm (hev.mono fun t ht ↦ ?_)⟩
    · rw [norm_gradient_eq_norm_iteratedFDeriv_one]; exact hφ_b 1 (by norm_num) _ ht
    · rw [norm_fderiv_gradient_eq_norm_iteratedFDeriv_two]; exact hφ_b 2 (by norm_num) _ ht
  · intro x hx v w
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ray x t ∈ Ω :=
      eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds zero_lt_one)
        fun t ht hpos ↦ hray_mem x hx t ⟨hpos, (Set.mem_Iio.mp ht).le⟩)
    have h1 : Tendsto (fun t ↦ ⟪fderiv ℝ (∇ φ) (ray x t) v, w⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪H x v, w⟫_ℝ) :=
      (((ContinuousLinearMap.apply ℝ _ v).continuous.tendsto (H x)).comp (hH_lim x hx)).inner
        tendsto_const_nhds
    have h2 : Tendsto (fun t ↦ ⟪fderiv ℝ (∇ φ) (ray x t) w, v⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪H x w, v⟫_ℝ) :=
      (((ContinuousLinearMap.apply ℝ _ w).continuous.tendsto (H x)).comp (hH_lim x hx)).inner
        tendsto_const_nhds
    have heq : (fun t ↦ ⟪fderiv ℝ (∇ φ) (ray x t) v, w⟫_ℝ) =ᶠ[𝓝[>] 0]
        (fun t ↦ ⟪fderiv ℝ (∇ φ) (ray x t) w, v⟫_ℝ) :=
      hev.mono fun t ht ↦ by
        have hcd : ContDiffAt ℝ 2 φ (ray x t) :=
          (hφ_cd.of_le (by norm_num)).contDiffAt (hopen.mem_nhds ht)
        simp only [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
        exact hcd.isSymmSndFDerivAt (by norm_num) v w
    exact tendsto_nhds_unique h1 (h2.congr' heq.symm)
  · intro x hx x₀ hx₀
    have hdiff_lim : Tendsto (fun t ↦ ray x t - ray x₀ t) (𝓝[>] 0) (𝓝 (x - x₀)) :=
      (hray_cont x).sub (hray_cont x₀)
    have hlhs : Tendsto
        (fun t ↦ |φ (ray x t) - φ (ray x₀ t) - ⟪∇ φ (ray x₀ t), ray x t - ray x₀ t⟫_ℝ|)
        (𝓝[>] 0) (𝓝 |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ|) :=
      ((((hφ_c x hx).tendsto.comp (hray_within x hx)).sub
        ((hφ_c x₀ hx₀).tendsto.comp (hray_within x₀ hx₀))).sub
        ((hG_lim x₀ hx₀).inner hdiff_lim)).abs
    have hrhs : Tendsto (fun t ↦ (Mφ / 2) * ‖ray x t - ray x₀ t‖ ^ 2) (𝓝[>] 0)
        (𝓝 ((Mφ / 2) * ‖x - x₀‖ ^ 2)) :=
      tendsto_const_nhds.mul ((hdiff_lim.norm).pow 2)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    refine eventually_nhdsWithin_iff.mpr
      (Eventually.mono (Iio_mem_nhds zero_lt_one) fun t ht hpos ↦ ?_)
    have hseg : segment ℝ (ray x₀ t) (ray x t) ⊆ Ω :=
      hconv.segment_subset (hray_mem x₀ hx₀ t ⟨hpos, (Set.mem_Iio.mp ht).le⟩)
        (hray_mem x hx t ⟨hpos, (Set.mem_Iio.mp ht).le⟩)
    obtain ⟨ξ, hξ, htay⟩ := segment_taylor_two hopen (hφ_cd.of_le (by norm_num)) hseg
    dsimp only
    rw [htay, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have h1 := abs_real_inner_le_norm (fderiv ℝ (∇ φ) ξ (ray x t - ray x₀ t)) (ray x t - ray x₀ t)
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (∇ φ) ξ) (ray x t - ray x₀ t)
    have h3 : ‖fderiv ℝ (∇ φ) ξ‖ ≤ Mφ := by
      rw [norm_fderiv_gradient_eq_norm_iteratedFDeriv_two]
      exact hφ_b 2 (by norm_num) ξ (hseg hξ)
    have h4 : ‖fderiv ℝ (∇ φ) ξ (ray x t - ray x₀ t)‖ ≤ Mφ * ‖ray x t - ray x₀ t‖ :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    nlinarith [norm_nonneg (ray x t - ray x₀ t)]
  · intro x hx x₀ hx₀
    have hdiff_lim : Tendsto (fun t ↦ ray x t - ray x₀ t) (𝓝[>] 0) (𝓝 (x - x₀)) :=
      (hray_cont x).sub (hray_cont x₀)
    have hquad_lim : Tendsto
        (fun t ↦ ⟪fderiv ℝ (∇ φ) (ray x₀ t) (ray x t - ray x₀ t), ray x t - ray x₀ t⟫_ℝ) (𝓝[>] 0)
        (𝓝 ⟪H x₀ (x - x₀), x - x₀⟫_ℝ) := by
      have happ : Tendsto (fun t ↦ fderiv ℝ (∇ φ) (ray x₀ t) (ray x t - ray x₀ t)) (𝓝[>] 0)
          (𝓝 (H x₀ (x - x₀))) :=
        (isBoundedBilinearMap_apply.continuous.tendsto (H x₀, x - x₀)).comp
          ((hH_lim x₀ hx₀).prodMk_nhds hdiff_lim)
      exact happ.inner hdiff_lim
    have hlhs : Tendsto (fun t ↦
        |φ (ray x t) - φ (ray x₀ t) - ⟪∇ φ (ray x₀ t), ray x t - ray x₀ t⟫_ℝ -
          (1 / 2) * ⟪fderiv ℝ (∇ φ) (ray x₀ t) (ray x t - ray x₀ t), ray x t - ray x₀ t⟫_ℝ|)
        (𝓝[>] 0)
        (𝓝 |φ x - φ x₀ - ⟪G x₀, x - x₀⟫_ℝ - (1 / 2) * ⟪H x₀ (x - x₀), x - x₀⟫_ℝ|) :=
      (((((hφ_c x hx).tendsto.comp (hray_within x hx)).sub
        ((hφ_c x₀ hx₀).tendsto.comp (hray_within x₀ hx₀))).sub
        ((hG_lim x₀ hx₀).inner hdiff_lim)).sub (tendsto_const_nhds.mul hquad_lim)).abs
    have hrhs : Tendsto (fun t ↦ (Mφ / 6) * ‖ray x t - ray x₀ t‖ ^ 3) (𝓝[>] 0)
        (𝓝 ((Mφ / 6) * ‖x - x₀‖ ^ 3)) :=
      tendsto_const_nhds.mul ((hdiff_lim.norm).pow 3)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    refine eventually_nhdsWithin_iff.mpr
      (Eventually.mono (Iio_mem_nhds zero_lt_one) fun t ht hpos ↦ ?_)
    have hseg : segment ℝ (ray x₀ t) (ray x t) ⊆ Ω :=
      hconv.segment_subset (hray_mem x₀ hx₀ t ⟨hpos, (Set.mem_Iio.mp ht).le⟩)
        (hray_mem x hx t ⟨hpos, (Set.mem_Iio.mp ht).le⟩)
    obtain ⟨ξ, hξ, htay3⟩ := segment_taylor_three hopen hφ_cd hseg
    have h3 : ‖iteratedFDeriv ℝ 3 φ ξ‖ ≤ Mφ := hφ_b 3 le_rfl ξ (hseg hξ)
    have hpow : 0 ≤ ‖ray x t - ray x₀ t‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
    dsimp only
    calc |φ (ray x t) - φ (ray x₀ t) - ⟪∇ φ (ray x₀ t), ray x t - ray x₀ t⟫_ℝ -
            (1 / 2) * ⟪fderiv ℝ (∇ φ) (ray x₀ t) (ray x t - ray x₀ t), ray x t - ray x₀ t⟫_ℝ|
        ≤ (1 / 6) * ‖iteratedFDeriv ℝ 3 φ ξ‖ * ‖ray x t - ray x₀ t‖ ^ 3 := htay3
      _ ≤ (1 / 6) * Mφ * ‖ray x t - ray x₀ t‖ ^ 3 := by nlinarith
      _ = (Mφ / 6) * ‖ray x t - ray x₀ t‖ ^ 3 := by ring

end TauCeti.PDE
