module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeFluctMom
public import PaperLib.Probability.RandomMatrixUniversality.EdgeLocalLaw
public import PaperLib.Probability.RandomMatrixUniversality.EdgeMinorDecouple

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Minor Resolvent Bounds and Row/Column Fluctuation Operators (`EdgeMinorRes`)

Provides deterministic minor-resolvent algebra, Ward trace-minor bounds, uniform `z.re`-scaled
minor stability, and the row/column conditional expectation `rowCondExp` / fluctuation `rowFluct`
operators used by `EdgeFluctAvg` and `EdgeRigidity`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

/-! ### Section 1: Minor Resolvent Algebra and Deterministic Bounds -/

/-- Minor resolvent `G^{(V)}(g, z)` extended by `0` on `V`. -/
def gMinRes {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) (z : ℂ)
    (V : Finset (Fin N)) (x y : Fin N) : ℂ :=
  if hx : x ∉ V then
    if hy : y ∉ V then
      ((E.mat g).submatrix (Subtype.val : {k // k ∉ V} → Fin N)
        (Subtype.val : {k // k ∉ V} → Fin N) - z • 1)⁻¹ ⟨x, hx⟩ ⟨y, hy⟩
    else 0
  else 0

/-- Definitional expansion of `gMinRes`. -/
theorem gMinRes_def {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) (z : ℂ)
    (V : Finset (Fin N)) (x y : Fin N) :
    gMinRes E g z V x y =
      if hx : x ∉ V then
        if hy : y ∉ V then
          ((E.mat g).submatrix (Subtype.val : {k // k ∉ V} → Fin N)
            (Subtype.val : {k // k ∉ V} → Fin N) - z • 1)⁻¹ ⟨x, hx⟩ ⟨y, hy⟩
        else 0
      else 0 := by rfl

/-- Evaluation of `gMinRes` off `V`. -/
theorem minorRes_of_notMem {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) (z : ℂ)
    {V : Finset (Fin N)} {x y : Fin N} (hx : x ∉ V) (hy : y ∉ V) :
    gMinRes E g z V x y =
      ((E.mat g).submatrix (Subtype.val : {k // k ∉ V} → Fin N)
        (Subtype.val : {k // k ∉ V} → Fin N) - z • 1)⁻¹ ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [gMinRes_def, dite_eq_left hx, dite_eq_left hy]

/-- `gMinRes` on the empty set equals `E.res`. -/
theorem minorRes_empty {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ) (z : ℂ)
    (x y : Fin N) : gMinRes E g z ∅ x y = E.res g z x y := by
  rw [minorRes_of_notMem E g z (Finset.notMem_empty x) (Finset.notMem_empty y), E.res_def]
  let e : {k : Fin N // k ∉ (∅ : Finset (Fin N))} ≃ Fin N :=
    ⟨Subtype.val, fun k ↦ ⟨k, Finset.notMem_empty k⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : ((E.mat g).submatrix (Subtype.val : {k // k ∉ (∅ : Finset (Fin N))} → Fin N)
      (Subtype.val : {k // k ∉ (∅ : Finset (Fin N))} → Fin N) - z • 1) =
      (E.mat g - z • 1).submatrix e e := by
    ext a b; simp [e, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
  rw [hsub, Matrix.inv_submatrix_equiv]
  rfl

/-- Continuity of `g ↦ gMinRes E g z V x y` when `z.im ≠ 0`. -/
theorem continuous_minorRes {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : z.im ≠ 0)
    (V : Finset (Fin N)) (x y : Fin N) : Continuous (fun g ↦ gMinRes E g z V x y) := by
  by_cases hx : x ∉ V
  · by_cases hy : y ∉ V
    · simpa only [minorRes_of_notMem E _ z hx hy] using
        continuous_minorResolvent_apply E hz V ⟨x, hx⟩ ⟨y, hy⟩
    · simp only [gMinRes_def, dite_eq_left hx, dite_eq_right hy]; exact continuous_const
  · simp only [gMinRes_def, dite_eq_right hx]; exact continuous_const

/-- Positive imaginary part of diagonal `gMinRes` entries when `0 < z.im`. -/
theorem im_minorRes_diag_pos {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) {V : Finset (Fin N)} {x : Fin N} (hx : x ∉ V) :
    0 < (gMinRes E g z V x x).im := by
  rw [minorRes_of_notMem E g z hx hx]
  have hA := (E.isHermitian_mat g).submatrix (Subtype.val : {k // k ∉ V} → Fin N)
  exact hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) ⟨x, hx⟩

/-- Diagonal `gMinRes` entries are nonzero when `0 < z.im`. -/
theorem minorRes_diag_ne_zero {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) {V : Finset (Fin N)} {x : Fin N} (hx : x ∉ V) :
    gMinRes E g z V x x ≠ 0 := fun h0 ↦ by
  have hp := im_minorRes_diag_pos E g hz hx
  rw [h0, Complex.zero_im] at hp
  exact lt_irrefl 0 hp

/-- `gMinRes` entries satisfy `‖gMinRes E g z V x y‖ ≤ (z.im)⁻¹`. -/
theorem norm_minorRes_le_inv_im {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) (V : Finset (Fin N)) (x y : Fin N) :
    ‖gMinRes E g z V x y‖ ≤ z.im⁻¹ := by
  by_cases hx : x ∉ V
  · by_cases hy : y ∉ V
    · rw [minorRes_of_notMem E g z hx hy]
      let A_V : Matrix {k // k ∉ V} {k // k ∉ V} ℂ :=
        (E.mat g).submatrix Subtype.val Subtype.val
      have hA : A_V.IsHermitian := (E.isHermitian_mat g).submatrix Subtype.val
      have hop : ‖(A_V - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
        simpa [abs_of_pos hz] using hA.l2_opNorm_inv_sub_smul_one_le (z := z) hz.ne'
      exact (Matrix.norm_apply_le_l2_opNorm (A_V - z • 1)⁻¹ ⟨x, hx⟩ ⟨y, hy⟩).trans hop
    · rw [gMinRes_def, dite_eq_left hx, dite_eq_right hy, norm_zero]; positivity
  · rw [gMinRes_def, dite_eq_right hx, norm_zero]; positivity

/-- Deterministic bound on `(gMinRes E g z V x x)⁻¹` given `‖E.mat g‖ ≤ M`. -/
theorem norm_inv_minorRes_le_of_opNorm {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ} {M : ℝ}
    (hM_nn : 0 ≤ M) (hfull : ‖E.mat g‖ ≤ M)
    {z : ℂ} (hz : 0 < z.im) {V : Finset (Fin N)} {x : Fin N} (hx : x ∉ V) :
    ‖(gMinRes E g z V x x)⁻¹‖ ≤ M + ‖z‖ + M ^ 2 / z.im := by
  let A_V : Matrix {k // k ∉ V} {k // k ∉ V} ℂ :=
    (E.mat g).submatrix Subtype.val Subtype.val
  have hA_V : A_V.IsHermitian := (E.isHermitian_mat g).submatrix Subtype.val
  have hA_op : ‖A_V‖ ≤ M := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := {k // k ∉ V}) (𝕜 := ℂ) A_V).opNorm_le_bound
      hM_nn fun v ↦ ?_
    let w : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (fun k : Fin N ↦ if hk : k ∉ V then v.ofLp ⟨k, hk⟩ else 0)
    have hw_norm : ‖w‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin N, ‖w.ofLp k‖ ^ 2
          = ∑ k ∈ Vᶜ, ‖w.ofLp k‖ ^ 2 + ∑ k ∈ V, ‖w.ofLp k‖ ^ 2 :=
            (Finset.sum_compl_add_sum V _).symm
        _ = ∑ k ∈ Vᶜ, ‖w.ofLp k‖ ^ 2 := by
            have h0 : ∑ k ∈ V, ‖w.ofLp k‖ ^ 2 = 0 := Finset.sum_eq_zero fun k hk ↦ by
              simp [w, hk]
            rw [h0, add_zero]
        _ = ∑ k : {k // k ∉ V}, ‖v.ofLp k‖ ^ 2 := by
            rw [← Finset.sum_coe_sort Vᶜ]
            refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ by
              simp [w, Finset.mem_compl.mp k.2]
    have hAv_le : ‖Matrix.toEuclideanCLM (n := {k // k ∉ V}) (𝕜 := ℂ) A_V v‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (E.mat g) w‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsub_sum : ∑ k : {k // k ∉ V},
            ‖(Matrix.toEuclideanCLM (n := {k // k ∉ V}) (𝕜 := ℂ) A_V v).ofLp k‖ ^ 2 =
          ∑ k ∈ Vᶜ, ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (E.mat g) w).ofLp k‖ ^ 2 := by
        rw [← Finset.sum_coe_sort Vᶜ]
        refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mpr k.2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
        congr 2
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, A_V,
          Matrix.submatrix_apply]
        calc ∑ l : {l // l ∉ V}, E.mat g k.1 l.1 * v.ofLp l
            = ∑ l ∈ Vᶜ, E.mat g k.1 l * w.ofLp l := by
              rw [← Finset.sum_coe_sort Vᶜ]
              refine Finset.sum_bij (fun l _ ↦ ⟨l.1, Finset.mem_compl.mpr l.2⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
                (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun l _ ↦ by
                simp [w, l.2]
          _ = ∑ l : Fin N, E.mat g k.1 l * w.ofLp l := by
              rw [← Finset.sum_compl_add_sum V]
              have h0 : ∑ l ∈ V, E.mat g k.1 l * w.ofLp l = 0 := Finset.sum_eq_zero fun l hl ↦ by
                simp [w, hl]
              rw [h0, add_zero]
      rw [hsub_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    calc _ ≤ ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (E.mat g) w‖ := hAv_le
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (E.mat g)‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖E.mat g‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hw_norm]
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hfull (norm_nonneg _)
  let Cx : Finset {k // k ∉ V} := {⟨x, hx⟩}
  let x_sub : {a : {k // k ∉ V} // a ∈ Cx} := ⟨⟨x, hx⟩, Finset.mem_singleton_self _⟩
  have huniq : ∀ a : {a : {k // k ∉ V} // a ∈ Cx}, a = x_sub := fun a ↦
    Subtype.ext (Finset.mem_singleton.mp a.2)
  have hinv_1x1 : (((A_V - z • 1)⁻¹.submatrix (Subtype.val : {a // a ∈ Cx} → {k // k ∉ V})
      Subtype.val)⁻¹) x_sub x_sub = (gMinRes E g z V x x)⁻¹ := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_submatrix_inv_sub_smul_one hA_V hz.ne' Cx)
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv _ hu) x_sub) x_sub
    rw [Matrix.mul_apply, Finset.sum_eq_single x_sub (fun b _ hb ↦ (hb (huniq b)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hmul
    simp only [Matrix.one_apply_eq, Matrix.submatrix_apply, x_sub] at hmul
    rw [minorRes_of_notMem E g z hx hx]
    exact eq_inv_of_mul_eq_one_right hmul
  have hblk := congrFun (congrFun (block_schur_inv_eq hA_V hz.ne' Cx) x_sub) x_sub
  rw [hinv_1x1] at hblk
  rw [hblk, Matrix.sub_apply, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  let r : {u : {k // k ∉ V} // u ∉ Cx} → ℂ := fun u ↦ A_V u.1 ⟨x, hx⟩
  have hr_star (u : {u : {k // k ∉ V} // u ∉ Cx}) : star (r u) = A_V ⟨x, hx⟩ u.1 := by
    have h := congrFun (congrFun hA_V.eq ⟨x, hx⟩) u.1
    rw [Matrix.conjTranspose_apply] at h; exact h
  have hr_sq : ∑ u : {u : {k // k ∉ V} // u ∉ Cx}, ‖r u‖ ^ 2 ≤ M ^ 2 := by
    let e_x : EuclideanSpace ℂ {k // k ∉ V} := WithLp.toLp 2 (Pi.single ⟨x, hx⟩ 1)
    have he_norm : ‖e_x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ u : {k // k ∉ V}, ‖e_x.ofLp u‖ ^ 2 =
          ∑ u : {k // k ∉ V}, if u = ⟨x, hx⟩ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases hu : u = ⟨x, hx⟩ <;> simp [e_x, hu]
      rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), one_pow]
    have hcol_sq : ∑ u : {k // k ∉ V}, ‖A_V u ⟨x, hx⟩‖ ^ 2 ≤ ‖A_V‖ ^ 2 := by
      have h1 := (Matrix.toEuclideanCLM (n := {k // k ∉ V}) (𝕜 := ℂ) A_V).le_opNorm e_x
      rw [Matrix.l2_opNorm_toEuclideanCLM, he_norm, mul_one] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [EuclideanSpace.norm_sq_eq] at h2
      refine le_trans ?_ h2
      refine Finset.sum_le_sum fun u _ ↦ le_of_eq ?_
      congr 2
      simp [e_x, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have hsub : ∑ u : {u : {k // k ∉ V} // u ∉ Cx}, ‖r u‖ ^ 2 ≤
        ∑ u : {k // k ∉ V}, ‖A_V u ⟨x, hx⟩‖ ^ 2 := by
      have heq_sub : ∑ u : {u : {k // k ∉ V} // u ∉ Cx}, ‖r u‖ ^ 2 =
          ∑ u ∈ Cxᶜ, ‖A_V u ⟨x, hx⟩‖ ^ 2 := by
        rw [← Finset.sum_coe_sort Cxᶜ]
        refine Finset.sum_bij (fun u _ ↦ ⟨u.1, Finset.mem_compl.mpr u.2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mp y.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
      rw [heq_sub]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact hsub.trans (hcol_sq.trans (pow_le_pow_left₀ (norm_nonneg _) hA_op 2))
  let A_22 : Matrix {u : {k // k ∉ V} // u ∉ Cx} {u : {k // k ∉ V} // u ∉ Cx} ℂ :=
    A_V.submatrix Subtype.val Subtype.val
  have hA22 : A_22.IsHermitian := hA_V.submatrix _
  have hquad_eq : (A_V.submatrix (Subtype.val : {a // a ∈ Cx} → {k // k ∉ V})
        (Subtype.val : {u // u ∉ Cx} → {k // k ∉ V}) * (A_22 - z • 1)⁻¹ *
        A_V.submatrix (Subtype.val : {u // u ∉ Cx} → {k // k ∉ V})
          (Subtype.val : {a // a ∈ Cx} → {k // k ∉ V})) x_sub x_sub =
      star r ⬝ᵥ ((A_22 - z • 1)⁻¹ *ᵥ r) := by
    rw [Matrix.mul_apply, dotProduct]
    simp_rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.star_apply,
      hr_star, x_sub, r, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hquad_le : ‖star r ⬝ᵥ ((A_22 - z • 1)⁻¹ *ᵥ r)‖ ≤ M ^ 2 / z.im := by
    let xr : EuclideanSpace ℂ {u : {k // k ∉ V} // u ∉ Cx} := WithLp.toLp 2 r
    have hxr_sq : ‖xr‖ ^ 2 = ∑ u, ‖r u‖ ^ 2 := EuclideanSpace.norm_sq_eq xr
    have hop : ‖(A_22 - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
      simpa [abs_of_pos hz] using hA22.l2_opNorm_inv_sub_smul_one_le (z := z) hz.ne'
    have hdot : star r ⬝ᵥ ((A_22 - z • 1)⁻¹ *ᵥ r) =
        inner ℂ xr (Matrix.toEuclideanCLM (n := {u // u ∉ Cx}) (𝕜 := ℂ) (A_22 - z • 1)⁻¹ xr) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [xr, dotProduct, mul_comm]
    rw [hdot]
    calc ‖inner ℂ xr (Matrix.toEuclideanCLM (n := {u // u ∉ Cx}) (𝕜 := ℂ) (A_22 - z • 1)⁻¹ xr)‖
        ≤ ‖xr‖ * ‖Matrix.toEuclideanCLM (n := {u // u ∉ Cx}) (𝕜 := ℂ) (A_22 - z • 1)⁻¹ xr‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖xr‖ * (z.im⁻¹ * ‖xr‖) := mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans (by
            rw [Matrix.l2_opNorm_toEuclideanCLM]
            exact mul_le_mul_of_nonneg_right hop (norm_nonneg _))) (norm_nonneg _)
      _ = ‖xr‖ ^ 2 / z.im := by ring
      _ ≤ M ^ 2 / z.im := by
          rw [hxr_sq]; exact div_le_div_of_nonneg_right hr_sq hz.le
  rw [hquad_eq]
  have hAxx : ‖A_V x_sub.1 x_sub.1‖ ≤ M :=
    (Matrix.norm_apply_le_l2_opNorm A_V x_sub.1 x_sub.1).trans hA_op
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hAxx le_rfl))
    hquad_le)

/-- Single-vertex minor resolvent difference identity:
`G^{(V)}_{x y} - G^{(V ∪ {w})}_{x y} = G^{(V)}_{x w} * G^{(V)}_{w y} * (G^{(V)}_{w w})⁻¹`. -/
theorem minorRes_sub_insert_eq {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) {V : Finset (Fin N)} {w x y : Fin N}
    (hw : w ∉ V) (hx : x ∉ insert w V) (hy : y ∉ insert w V) :
    gMinRes E g z V x y - gMinRes E g z (insert w V) x y =
      gMinRes E g z V x w * gMinRes E g z V w y * (gMinRes E g z V w w)⁻¹ := by
  have hxV : x ∉ V := fun h ↦ hx (Finset.mem_insert_of_mem h)
  have hyV : y ∉ V := fun h ↦ hy (Finset.mem_insert_of_mem h)
  have hxw : x ≠ w := fun h ↦ hx (h ▸ Finset.mem_insert_self w V)
  have hyw : y ≠ w := fun h ↦ hy (h ▸ Finset.mem_insert_self w V)
  let A_V : Matrix {k // k ∉ V} {k // k ∉ V} ℂ :=
    (E.mat g).submatrix Subtype.val Subtype.val
  have hA_V : A_V.IsHermitian := (E.isHermitian_mat g).submatrix Subtype.val
  let Cw : Finset {k // k ∉ V} := {⟨w, hw⟩}
  let e : {u : {k // k ∉ V} // u ∉ Cw} ≃ {k // k ∉ insert w V} :=
    { toFun := fun u ↦ ⟨u.1.1, by
        intro hmem
        rcases Finset.mem_insert.mp hmem with h1 | hV
        · exact u.2 (Finset.mem_singleton.mpr (Subtype.ext h1))
        · exact u.1.2 hV⟩
      invFun := fun k ↦ ⟨⟨k.1, fun hV ↦ k.2 (Finset.mem_insert_of_mem hV)⟩, by
        intro hmem
        have h1 : k.1 = w := congrArg Subtype.val (Finset.mem_singleton.mp hmem)
        exact k.2 (Finset.mem_insert.mpr (Or.inl h1))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub_eq : (A_V.submatrix (Subtype.val : {u : {k // k ∉ V} // u ∉ Cw} → {k // k ∉ V})
      Subtype.val - z • 1)⁻¹ =
      (((E.mat g).submatrix (Subtype.val : {k // k ∉ insert w V} → Fin N) Subtype.val -
        z • 1)⁻¹).submatrix e e := by
    have hmat : A_V.submatrix (Subtype.val : {u : {k // k ∉ V} // u ∉ Cw} → {k // k ∉ V})
        Subtype.val - z • 1 =
        ((E.mat g).submatrix (Subtype.val : {k // k ∉ insert w V} → Fin N) Subtype.val -
          z • 1).submatrix e e := by
      ext a b
      simp [A_V, e, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
    rw [hmat, Matrix.inv_submatrix_equiv]
  have hx' : (⟨x, hxV⟩ : {k // k ∉ V}) ∉ Cw :=
    fun h ↦ hxw (congrArg Subtype.val (Finset.mem_singleton.mp h))
  have hy' : (⟨y, hyV⟩ : {k // k ∉ V}) ∉ Cw :=
    fun h ↦ hyw (congrArg Subtype.val (Finset.mem_singleton.mp h))
  let ux : {u : {k // k ∉ V} // u ∉ Cw} := ⟨⟨x, hxV⟩, hx'⟩
  let uy : {u : {k // k ∉ V} // u ∉ Cw} := ⟨⟨y, hyV⟩, hy'⟩
  have hsch := congrFun (congrFun (submatrix_inv_sub_smul_one_sub_minor hA_V hz Cw) ux) uy
  rw [Matrix.sub_apply, hsub_eq] at hsch
  have hlhs : ((A_V - z • 1)⁻¹.submatrix (Subtype.val : {u // u ∉ Cw} → {k // k ∉ V})
      Subtype.val ux uy) -
      ((((E.mat g).submatrix (Subtype.val : {k // k ∉ insert w V} → Fin N) Subtype.val -
        z • 1)⁻¹).submatrix e e ux uy) =
      gMinRes E g z V x y - gMinRes E g z (insert w V) x y := by
    rw [minorRes_of_notMem E g z hxV hyV, minorRes_of_notMem E g z hx hy]; rfl
  rw [hlhs] at hsch
  rw [hsch]
  let w_sub : {a : {k // k ∉ V} // a ∈ Cw} := ⟨⟨w, hw⟩, Finset.mem_singleton_self _⟩
  have huniq : ∀ a : {a : {k // k ∉ V} // a ∈ Cw}, a = w_sub := fun a ↦
    Subtype.ext (Finset.mem_singleton.mp a.2)
  have hinv_1x1 : (((A_V - z • 1)⁻¹.submatrix (Subtype.val : {a // a ∈ Cw} → {k // k ∉ V})
      Subtype.val)⁻¹) w_sub w_sub = ((A_V - z • 1)⁻¹ ⟨w, hw⟩ ⟨w, hw⟩)⁻¹ := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_submatrix_inv_sub_smul_one hA_V hz Cw)
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv _ hu) w_sub) w_sub
    rw [Matrix.mul_apply, Finset.sum_eq_single w_sub (fun b _ hb ↦ (hb (huniq b)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hmul
    simp only [Matrix.one_apply_eq, Matrix.submatrix_apply, w_sub] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [Matrix.mul_apply, Finset.sum_eq_single w_sub (fun b _ hb ↦ (hb (huniq b)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim), Matrix.mul_apply,
    Finset.sum_eq_single w_sub (fun b _ hb ↦ (hb (huniq b)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim), hinv_1x1]
  simp only [Matrix.submatrix_apply, w_sub, ux, uy, minorRes_of_notMem E g z hxV hw,
    minorRes_of_notMem E g z hw hyV, minorRes_of_notMem E g z hw hw]
  ring

/-- Inverse diagonal minor resolvent difference identity. -/
theorem inv_minorRes_sub_insert_eq {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) {V : Finset (Fin N)} {w x : Fin N}
    (hw : w ∉ V) (hx : x ∉ insert w V) :
    (gMinRes E g z V x x)⁻¹ - (gMinRes E g z (insert w V) x x)⁻¹ =
      - gMinRes E g z V x w * gMinRes E g z V w x *
        (gMinRes E g z V x x)⁻¹ * (gMinRes E g z (insert w V) x x)⁻¹ *
        (gMinRes E g z V w w)⁻¹ := by
  have hxV : x ∉ V := fun h ↦ hx (Finset.mem_insert_of_mem h)
  have h1 : gMinRes E g z V x x ≠ 0 := minorRes_diag_ne_zero E g hz hxV
  have h2 : gMinRes E g z (insert w V) x x ≠ 0 := minorRes_diag_ne_zero E g hz hx
  have hdiff := minorRes_sub_insert_eq E g hz.ne' hw hx hx
  have hsub : (gMinRes E g z V x x)⁻¹ - (gMinRes E g z (insert w V) x x)⁻¹ =
      -(gMinRes E g z V x x - gMinRes E g z (insert w V) x x) *
        (gMinRes E g z V x x)⁻¹ * (gMinRes E g z (insert w V) x x)⁻¹ := by
    field_simp [h1, h2]; ring
  rw [hsub, hdiff]; ring

/-- Deterministic Ward-identity trace-minor difference bound:
`∑_{k ∉ insert w V} ‖G^{(V)}_{kk} - G^{(V ∪ {w})}_{kk}‖ ≤ (z.im)⁻¹`. -/
theorem sum_norm_diag_sub_minor_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) {V : Finset (Fin N)} {w : Fin N} (hw : w ∉ V) :
    ∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V k k - gMinRes E g z (insert w V) k k‖ ≤ z.im⁻¹ := by
  let A_V : Matrix {k // k ∉ V} {k // k ∉ V} ℂ :=
    (E.mat g).submatrix Subtype.val Subtype.val
  have hA_V : A_V.IsHermitian := (E.isHermitian_mat g).submatrix Subtype.val
  have hww_im : 0 < (gMinRes E g z V w w).im := im_minorRes_diag_pos E g hz hw
  have hww_le : (gMinRes E g z V w w).im ≤ ‖gMinRes E g z V w w‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hww_pos : 0 < ‖gMinRes E g z V w w‖ := hww_im.trans_le hww_le
  have hsum_term : ∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V k k - gMinRes E g z (insert w V) k k‖ =
      ‖gMinRes E g z V w w‖⁻¹ * ∑ k ∈ (insert w V)ᶜ,
        ‖gMinRes E g z V k w‖ * ‖gMinRes E g z V w k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ∉ insert w V := Finset.mem_compl.mp hk
    rw [minorRes_sub_insert_eq E g hz.ne' hw hk' hk', norm_mul, norm_mul, norm_inv]
    ring
  have hcs : (∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V k w‖ * ‖gMinRes E g z V w k‖) ^ 2 ≤
      (∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V k w‖ ^ 2) *
      (∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V w k‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hcol_le : ∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V k w‖ ^ 2 ≤
      (gMinRes E g z V w w).im / z.im := by
    have hward := sum_norm_inv_sub_smul_one_col_sq hA_V hz.ne' ⟨w, hw⟩
    rw [← minorRes_of_notMem E g z hw hw] at hward
    rw [← hward]
    have hsub : ∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V k w‖ ^ 2 ≤
        ∑ k ∈ Vᶜ, ‖gMinRes E g z V k w‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.compl_subset_compl.mpr (Finset.subset_insert w V)) (fun _ _ _ ↦ sq_nonneg _)
    refine hsub.trans_eq ?_
    rw [← Finset.sum_coe_sort Vᶜ]
    refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
    rw [minorRes_of_notMem E g z (Finset.mem_compl.mp k.2) hw]
  have hrow_le : ∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V w k‖ ^ 2 ≤
      (gMinRes E g z V w w).im / z.im := by
    have hward := sum_norm_inv_sub_smul_one_row_sq hA_V hz.ne' ⟨w, hw⟩
    rw [← minorRes_of_notMem E g z hw hw] at hward
    rw [← hward]
    have hsub : ∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V w k‖ ^ 2 ≤
        ∑ k ∈ Vᶜ, ‖gMinRes E g z V w k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.compl_subset_compl.mpr (Finset.subset_insert w V)) (fun _ _ _ ↦ sq_nonneg _)
    refine hsub.trans_eq ?_
    rw [← Finset.sum_coe_sort Vᶜ]
    refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, Finset.mem_compl.mpr y.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
    rw [minorRes_of_notMem E g z hw (Finset.mem_compl.mp k.2)]
  have hprod_le : ∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V k w‖ * ‖gMinRes E g z V w k‖ ≤
      (gMinRes E g z V w w).im / z.im := by
    have hsq : (∑ k ∈ (insert w V)ᶜ, ‖gMinRes E g z V k w‖ * ‖gMinRes E g z V w k‖) ^ 2 ≤
        ((gMinRes E g z V w w).im / z.im) ^ 2 := by
      rw [sq ((gMinRes E g z V w w).im / z.im)]
      exact hcs.trans (mul_le_mul hcol_le hrow_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (div_nonneg hww_im.le hz.le))
    exact nonneg_le_nonneg_of_sq_le_sq (div_nonneg hww_im.le hz.le) (by simpa only [sq] using hsq)
  rw [hsum_term]
  calc ‖gMinRes E g z V w w‖⁻¹ * ∑ k ∈ (insert w V)ᶜ,
          ‖gMinRes E g z V k w‖ * ‖gMinRes E g z V w k‖
      ≤ ‖gMinRes E g z V w w‖⁻¹ * ((gMinRes E g z V w w).im / z.im) :=
        mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hww_pos.le)
    _ ≤ (gMinRes E g z V w w).im⁻¹ * ((gMinRes E g z V w w).im / z.im) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hww_im hww_le) (div_nonneg hww_im.le hz.le)
    _ = z.im⁻¹ := by field_simp [hww_im.ne', hz.ne']

/-- Multi-vertex trace-minor difference bound: removing a set `U` changes diagonal entries in
`(U ∪ V)ᶜ` by at most `U.card / z.im` in `ℓ¹`. -/
theorem sum_norm_diag_sub_minor_union_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {z : ℂ} (hz : 0 < z.im) (V : Finset (Fin N)) :
    ∀ U : Finset (Fin N),
      ∑ k ∈ (U ∪ V)ᶜ, ‖gMinRes E g z V k k - gMinRes E g z (U ∪ V) k k‖ ≤
        (U.card : ℝ) / z.im := by
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert w U hwU ih =>
    by_cases hwV : w ∈ V
    · have hunion : insert w U ∪ V = U ∪ V := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | hx) | hx)
          · exact Or.inr hwV
          · exact Or.inl hx
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl (Or.inr hx)
          · exact Or.inr hx
      rw [hunion, Finset.card_insert_of_notMem hwU, Nat.cast_add, Nat.cast_one]
      exact ih.trans (div_le_div_of_nonneg_right (by linarith) hz.le)
    · have hwUV : w ∉ U ∪ V := by simp [hwU, hwV]
      have hunion : insert w U ∪ V = insert w (U ∪ V) := Finset.insert_union w U V
      rw [hunion, Finset.card_insert_of_notMem hwU, Nat.cast_add, Nat.cast_one, add_div]
      have htri : ∑ k ∈ (insert w (U ∪ V))ᶜ,
            ‖gMinRes E g z V k k - gMinRes E g z (insert w (U ∪ V)) k k‖ ≤
          ∑ k ∈ (insert w (U ∪ V))ᶜ,
            ‖gMinRes E g z V k k - gMinRes E g z (U ∪ V) k k‖ +
          ∑ k ∈ (insert w (U ∪ V))ᶜ,
            ‖gMinRes E g z (U ∪ V) k k - gMinRes E g z (insert w (U ∪ V)) k k‖ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ by
          simpa only [sub_add_sub_cancel] using norm_add_le
            (gMinRes E g z V k k - gMinRes E g z (U ∪ V) k k)
            (gMinRes E g z (U ∪ V) k k - gMinRes E g z (insert w (U ∪ V)) k k)
      have hsub1 : ∑ k ∈ (insert w (U ∪ V))ᶜ,
            ‖gMinRes E g z V k k - gMinRes E g z (U ∪ V) k k‖ ≤ (U.card : ℝ) / z.im :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.compl_subset_compl.mpr (Finset.subset_insert w (U ∪ V)))
          (fun _ _ _ ↦ norm_nonneg _)).trans ih
      have hsub2 := sum_norm_diag_sub_minor_le E g hz hwUV
      rw [one_div]
      exact htri.trans (add_le_add hsub1 hsub2)

/-- For `3 / 2 ≤ z.re` and `0 < z.im ≤ 2`, `z.im ≤ 9 * z.re ^ 2 * (m_sc(z)).im`. -/
theorem im_le_mul_im_resolventTransform_semicircleReal {z : ℂ} (hre : 3 / 2 ≤ z.re)
    (hz : 0 < z.im) (hz2 : z.im ≤ 2) :
    z.im ≤ 9 * z.re ^ 2 * (resolventTransform (semicircleReal 0 1) z).im := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im :=
    im_resolventTransform_pos (μ := semicircleReal 0 1) (IsProbabilityMeasure.ne_zero _) hz
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hm_im; exact lt_irrefl 0 hm_im
  have hq : m * (z + m) = -1 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, one_mul] at h
    linear_combination h
  have hz_eq : z = -m - m⁻¹ := by
    have h1 : z + m = -m⁻¹ := by
      have h2 := congrArg (m⁻¹ * ·) hq
      rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul, mul_neg, mul_one] at h2
      exact h2
    linear_combination h1
  have him_eq : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have := congrArg Complex.im hz_eq
    simp only [Complex.sub_im, Complex.neg_im, Complex.inv_im] at this
    rw [this]; ring
  have hge := norm_resTrans_scReal_ge hz
  have hznorm : ‖z‖ ≤ z.re + z.im := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rwa [abs_of_nonneg (by linarith), abs_of_pos hz] at h
  have hinv_le : (Complex.normSq m)⁻¹ ≤ 9 * z.re ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    have h1 : 1 / (3 * z.re) ≤ ‖m‖ := by
      have : ‖z‖ + 1 ≤ 3 * z.re := by linarith
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) this).trans hge
    have hsq : (1 / (3 * z.re)) ^ 2 ≤ ‖m‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hinv := inv_anti₀ (by positivity) hsq
    calc (‖m‖ ^ 2)⁻¹ ≤ ((1 / (3 * z.re)) ^ 2)⁻¹ := hinv
      _ = 9 * z.re ^ 2 := by field_simp [show z.re ≠ 0 by linarith]; ring
  rw [him_eq]
  nlinarith [hm_im, hinv_le]

/-- Diagonal imaginary part of `blockResolvent B z` is uniformly bounded by `90 * (m_sc(z)).im`
for Hermitian `B` with `‖B‖ ≤ 1 / 8`, `3 / 2 ≤ z.re`, and `0 < z.im ≤ 2`. -/
theorem im_blockResolvent_diag_le {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 8)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2) (i : n) :
    (blockResolvent B z i i).im ≤ 90 * (resolventTransform (semicircleReal 0 1) z).im := by
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  set m : ℂ := resolventTransform (semicircleReal 0 1) z
  set w : ℂ := z + m
  have hm_im : 0 < m.im :=
    im_resolventTransform_pos (μ := semicircleReal 0 1) (IsProbabilityMeasure.ne_zero _) hz
  have hw_lo : z.re / 2 ≤ w.re := (re_add_resolventTransform_bounds (by linarith) hz).1
  have hw_im_pos : 0 < w.im := by rw [Complex.add_im]; linarith
  have hM_s : blockResolvent B z =
      U * Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ := by
    simpa only [U, blockResolvent_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hB.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
        (hB.notMem_spectrum_of_im_ne_zero hw_im_pos.ne')
  have hdiag : blockResolvent B z i i =
      ∑ k : n, ((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹ := by
    rw [hM_s, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm,
      Complex.mul_conj', Complex.ofReal_pow]
  have hsum_U : ∑ k : n, ‖U i k‖ ^ 2 = 1 := by
    have hUU := congrFun (congrFun (Unitary.coe_mul_star_self hB.eigenvectorUnitary) i) i
    simp only [Matrix.one_apply_eq, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Unitary.coe_star, Matrix.conjTranspose_apply] at hUU
    have hre_eq := congrArg Complex.re hUU
    rw [Complex.re_sum, Complex.one_re] at hre_eq
    rw [← hre_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hterm (k : n) : (((hB.eigenvalues k : ℂ) - w)⁻¹).im ≤ 9 * w.im / z.re ^ 2 := by
    have hlam : |hB.eigenvalues k| ≤ 1 / 8 := by
      have hv := hB.mulVec_eigenvectorBasis k
      have h1 := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B).le_opNorm (hB.eigenvectorBasis k)
      rw [Matrix.l2_opNorm_toEuclideanCLM, hB.eigenvectorBasis.orthonormal.1 k, mul_one] at h1
      have h2 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B (hB.eigenvectorBasis k)‖ =
          |hB.eigenvalues k| := by
        have heq : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B (hB.eigenvectorBasis k) =
            (hB.eigenvalues k : ℂ) • hB.eigenvectorBasis k := by
          ext j; simpa [Matrix.ofLp_toEuclideanCLM] using congrFun hv j
        rw [heq, norm_smul, hB.eigenvectorBasis.orthonormal.1 k, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      exact (h2 ▸ h1).trans hB_norm
    have hdist : z.re / 3 ≤ ‖(hB.eigenvalues k : ℂ) - w‖ := by
      have hdiff : z.re / 3 ≤ (w - (hB.eigenvalues k : ℂ)).re := by
        simp only [sub_re, ofReal_re]; linarith [(abs_le.mp hlam).2]
      rw [norm_sub_rev]
      exact hdiff.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
      Complex.normSq_eq_norm_sq]
    have hsq : (z.re / 3) ^ 2 ≤ ‖(hB.eigenvalues k : ℂ) - w‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hdist 2
    calc w.im / ‖(hB.eigenvalues k : ℂ) - w‖ ^ 2
        ≤ w.im / (z.re / 3) ^ 2 := div_le_div_of_nonneg_left hw_im_pos.le (by positivity) hsq
      _ = 9 * w.im / z.re ^ 2 := by field_simp [show z.re ≠ 0 by linarith]; ring
  have him_eq : (blockResolvent B z i i).im =
      ∑ k : n, ‖U i k‖ ^ 2 * (((hB.eigenvalues k : ℂ) - w)⁻¹).im := by
    rw [hdiag, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.im_ofReal_mul]
  have him_le : (blockResolvent B z i i).im ≤ 9 * w.im / z.re ^ 2 := by
    rw [him_eq]
    calc ∑ k : n, ‖U i k‖ ^ 2 * (((hB.eigenvalues k : ℂ) - w)⁻¹).im
        ≤ ∑ k : n, ‖U i k‖ ^ 2 * (9 * w.im / z.re ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) (sq_nonneg _)
      _ = (∑ k : n, ‖U i k‖ ^ 2) * (9 * w.im / z.re ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = 9 * w.im / z.re ^ 2 := by rw [hsum_U, one_mul]
  have hzim := im_le_mul_im_resolventTransform_semicircleReal hre hz hz2
  have hw_le : 9 * w.im / z.re ^ 2 ≤ 90 * m.im := by
    have h1 : w.im ≤ (9 * z.re ^ 2 + 1) * m.im := by
      have : w.im = z.im + m.im := Complex.add_im z m
      linarith
    have h2 : 1 ≤ z.re ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hm_im, h1, h2]
  exact him_le.trans hw_le

/-- Inductive `z.re`-scaled bounds on `gMinRes E g z V` for `V ⊆ (blockVerts E.T)ᶜ` with
`V.card ≤ K`, lifted from `V = ∅` entrywise closeness and off-diagonal `X`-separation. -/
theorem minorRes_scaled_bounds {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg_supp : g ∈ supportEvent E) (hB_op : ‖E.blockTotal g‖ ≤ 1 / 8)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50)
    {Φ_rem : ℝ} (hΦ_nn : 0 ≤ Φ_rem)
    (hoff : ∀ a b : Fin N, a ∉ blockVerts E.T → b ∉ blockVerts E.T → a ≠ b →
      ‖E.res g z a b‖ ≤ (16 / z.re ^ 2) * (Φ_rem + ‖hermOfCoord g a b‖))
    {K : ℕ}
    (hsmall : ((K : ℝ) + 1) ^ 2 * (4096 * (Φ_rem + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300)
    (hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ_rem) :
    ∀ V : Finset (Fin N), V ⊆ (blockVerts E.T)ᶜ → V.card ≤ K →
      (∀ x : Fin N, x ∉ blockVerts E.T → x ∉ V →
        ‖gMinRes E g z V x x‖ ≤ 4 / z.re ∧
        ‖(gMinRes E g z V x x)⁻¹‖ ≤ 60 * z.re) ∧
      (∀ x y : Fin N, x ∉ blockVerts E.T → y ∉ blockVerts E.T → x ≠ y → x ∉ V → y ∉ V →
        ‖gMinRes E g z V x y‖ ≤
          (16 / z.re ^ 2) * ((((V.card : ℝ) + 1) * Φ_rem) + ‖hermOfCoord g x y‖)) := by
  set b : ℝ := 3 * (N : ℝ) ^ (-stage2OffExp ε)
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have hzre_pos : 0 < z.re := by linarith
  have hK1_ge1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hsmall_lin : ((K : ℝ) + 1) * (2000 * (Φ_rem + b)) ≤ 1 / 300 := by
    have hsq : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith [hK1_ge1]
    nlinarith [hsmall, hsq, hΦ_nn, hb_nn]
  have hinv_add_le {a₁ a₂ c : ℝ} (h : a₁ + a₂ ≤ c) :
      a₁ / z.re + a₂ / z.re ≤ c / z.re := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h hzre_pos.le
  have hbase_diag (x : Fin N) :
      ‖E.res g z x x‖ ≤ 31 / (10 * z.re) ∧ 1 / (50 * z.re) ≤ ‖E.res g z x x‖ := by
    have hM_op := l2_opNorm_blockResolvent_le_div_re (E.isHermitian_blockTotal g) hB_op hre hz
    have hM_xx : ‖blockResolvent (E.blockTotal g) z x x‖ ≤ 3 / z.re :=
      (Matrix.norm_apply_le_l2_opNorm _ x x).trans hM_op
    have hcl : ‖E.res g z x x - blockResolvent (E.blockTotal g) z x x‖ ≤ (1 / 50) / z.re := by
      rw [le_div_iff₀ hzre_pos]; linarith [hclose x x]
    have hre_M := re_blockResolvent_diag_le_neg_div_re (E.isHermitian_blockTotal g) hB_op
      hre hz hz2 x
    have hre_diff : |(E.res g z x x - blockResolvent (E.blockTotal g) z x x).re| ≤
        (1 / 50) / z.re := (Complex.abs_re_le_norm _).trans hcl
    have hre_G : (E.res g z x x).re ≤ -(1 / (50 * z.re)) := by
      have h1 := (abs_le.mp hre_diff).2
      rw [Complex.sub_re] at h1
      have hstep : (1 / 50) / z.re + (1 / 50) / z.re ≤ (1 / 24) / z.re :=
        hinv_add_le (by norm_num)
      have h24 : 1 / (24 * z.re) = (1 / 24) / z.re := by ring
      have h50 : 1 / (50 * z.re) = (1 / 50) / z.re := by ring
      linarith
    refine ⟨?_, ?_⟩
    · have htri := norm_add_le (E.res g z x x - blockResolvent (E.blockTotal g) z x x)
        (blockResolvent (E.blockTotal g) z x x)
      rw [sub_add_cancel] at htri
      have hstep : (1 / 50) / z.re + 3 / z.re ≤ (31 / 10) / z.re := hinv_add_le (by norm_num)
      have h31 : 31 / (10 * z.re) = (31 / 10) / z.re := by ring
      linarith
    · exact (by linarith : 1 / (50 * z.re) ≤ -(E.res g z x x).re).trans
        ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hX_le {x y : Fin N} (hxy : x ≠ y) : ‖hermOfCoord g x y‖ ≤ b :=
    norm_hermOfCoord_off_le_of_support hg_supp hxy
  suffices hstrong : ∀ V : Finset (Fin N), V ⊆ (blockVerts E.T)ᶜ → V.card ≤ K →
      (∀ x : Fin N, x ∉ blockVerts E.T → x ∉ V →
        ‖gMinRes E g z V x x - E.res g z x x‖ ≤
          (V.card : ℝ) * (2000 * (Φ_rem + b)) / z.re) ∧
      (∀ x y : Fin N, x ∉ blockVerts E.T → y ∉ blockVerts E.T → x ≠ y → x ∉ V → y ∉ V →
        ‖gMinRes E g z V x y‖ ≤
          (16 / z.re ^ 2) * ((((V.card : ℝ) + 1) * Φ_rem) + ‖hermOfCoord g x y‖)) by
    intro V hV hVK
    obtain ⟨hd, ho⟩ := hstrong V hV hVK
    refine ⟨fun x hx hxV ↦ ?_, ho⟩
    obtain ⟨hG_up, hG_lo⟩ := hbase_diag x
    have hstep : ‖gMinRes E g z V x x - E.res g z x x‖ ≤ (1 / 300) / z.re := by
      have hVc : (V.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (hVK.trans (Nat.le_succ K))
      have h1 : (V.card : ℝ) * (2000 * (Φ_rem + b)) ≤ 1 / 300 :=
        (mul_le_mul_of_nonneg_right hVc (by positivity)).trans hsmall_lin
      exact (hd x hx hxV).trans (div_le_div_of_nonneg_right h1 hzre_pos.le)
    refine ⟨?_, ?_⟩
    · have htri := norm_add_le (gMinRes E g z V x x - E.res g z x x) (E.res g z x x)
      rw [sub_add_cancel] at htri
      have h31 : 31 / (10 * z.re) = (31 / 10) / z.re := by ring
      have hsum : (1 / 300) / z.re + (31 / 10) / z.re ≤ 4 / z.re := hinv_add_le (by norm_num)
      linarith
    · have hlow : 1 / (60 * z.re) ≤ ‖gMinRes E g z V x x‖ := by
        have hrew : ‖E.res g z x x‖ - ‖gMinRes E g z V x x - E.res g z x x‖ ≤
            ‖gMinRes E g z V x x‖ := by
          have := norm_sub_norm_le (E.res g z x x) (gMinRes E g z V x x)
          rw [norm_sub_rev] at this; linarith
        have h50 : 1 / (50 * z.re) = (1 / 50) / z.re := by ring
        have h60 : 1 / (60 * z.re) = (1 / 60) / z.re := by ring
        have hsum : (1 / 60) / z.re + (1 / 300) / z.re ≤ (1 / 50) / z.re :=
          hinv_add_le (by norm_num)
        linarith
      rw [norm_inv]
      exact (inv_anti₀ (by positivity) hlow).trans_eq (by rw [one_div, inv_inv])
  intro V
  induction V using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨fun x _ _ ↦ by simp [minorRes_empty], fun x y hx hy hxy _ _ ↦ ?_⟩
    simpa [minorRes_empty] using hoff x y hx hy hxy
  | @insert w V hwV ih =>
    intro hsub hcard
    have hw_notB : w ∉ blockVerts E.T := Finset.mem_compl.mp (hsub (Finset.mem_insert_self w V))
    have hV_sub : V ⊆ (blockVerts E.T)ᶜ := fun u hu ↦ hsub (Finset.mem_insert_of_mem hu)
    have hV_card_ins : V.card + 1 ≤ K := by rwa [Finset.card_insert_of_notMem hwV] at hcard
    have hV_card : V.card ≤ K := Nat.le_of_succ_le hV_card_ins
    have hVc_le : (V.card : ℝ) + 1 ≤ (K : ℝ) + 1 := by
      exact_mod_cast (Nat.le_succ_of_le hV_card_ins)
    obtain ⟨ih_d, ih_o⟩ := ih hV_sub hV_card
    have hww_inv : ‖(gMinRes E g z V w w)⁻¹‖ ≤ 60 * z.re := by
      obtain ⟨_, hlo⟩ := hbase_diag w
      have h1 : (V.card : ℝ) * (2000 * (Φ_rem + b)) ≤ 1 / 300 :=
        (mul_le_mul_of_nonneg_right (by linarith : (V.card : ℝ) ≤ (K : ℝ) + 1)
          (by positivity)).trans hsmall_lin
      have hd := (ih_d w hw_notB hwV).trans (div_le_div_of_nonneg_right h1 hzre_pos.le)
      have hlow : 1 / (60 * z.re) ≤ ‖gMinRes E g z V w w‖ := by
        have htri := norm_sub_norm_le (E.res g z w w) (gMinRes E g z V w w)
        rw [norm_sub_rev] at htri
        have h50 : 1 / (50 * z.re) = (1 / 50) / z.re := by ring
        have h60 : 1 / (60 * z.re) = (1 / 60) / z.re := by ring
        have hsum : (1 / 60) / z.re + (1 / 300) / z.re ≤ (1 / 50) / z.re :=
          hinv_add_le (by norm_num)
        linarith
      rw [norm_inv]
      exact (inv_anti₀ (by positivity) hlow).trans_eq (by rw [one_div, inv_inv])
    have hstep_prod {x y : Fin N} (hx : x ∉ blockVerts E.T) (hy : y ∉ blockVerts E.T)
        (hx' : x ∉ insert w V) (hy' : y ∉ insert w V) :
        ‖gMinRes E g z V x y - gMinRes E g z (insert w V) x y‖ ≤
          (16 / z.re ^ 2) * Φ_rem := by
      have hxV : x ∉ V := fun h ↦ hx' (Finset.mem_insert_of_mem h)
      have hyV : y ∉ V := fun h ↦ hy' (Finset.mem_insert_of_mem h)
      have hxw : x ≠ w := fun h ↦ hx' (h ▸ Finset.mem_insert_self w V)
      have hyw : y ≠ w := fun h ↦ hy' (h ▸ Finset.mem_insert_self w V)
      rw [minorRes_sub_insert_eq E g hz.ne' hwV hx' hy', norm_mul, norm_mul]
      have h1 := (ih_o x w hx hw_notB hxw hxV hwV).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hX_le hxw)) (by positivity))
      have h2 := (ih_o w y hw_notB hy hyw.symm hwV hyV).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hX_le hyw.symm)) (by positivity))
      set α : ℝ := ((V.card : ℝ) + 1) * Φ_rem + b
      have hα_sq : 640 * α ^ 2 ≤ Φ_rem := by
        have hsq_exp : α ^ 2 ≤ 2 * (((V.card : ℝ) + 1) * Φ_rem) ^ 2 + 2 * b ^ 2 := by
          dsimp only [α]; nlinarith [sq_nonneg (((V.card : ℝ) + 1) * Φ_rem - b)]
        have hsq_K : ((V.card : ℝ) + 1) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hVc_le 2
        have hpart1 : 1280 * (((V.card : ℝ) + 1) * Φ_rem) ^ 2 ≤ (1 / 2) * Φ_rem := by
          have hcoef : ((V.card : ℝ) + 1) ^ 2 * (1280 * Φ_rem) ≤ 1 / 2 := by
            have : ((K : ℝ) + 1) ^ 2 * (4096 * Φ_rem) ≤ 1 / 300 := by
              nlinarith [hsmall, hb_nn, sq_nonneg ((K : ℝ) + 1)]
            nlinarith [hsq_K, hΦ_nn]
          calc 1280 * (((V.card : ℝ) + 1) * Φ_rem) ^ 2
              = (((V.card : ℝ) + 1) ^ 2 * (1280 * Φ_rem)) * Φ_rem := by ring
            _ ≤ (1 / 2) * Φ_rem := mul_le_mul_of_nonneg_right hcoef hΦ_nn
        have hpart2 : 1280 * b ^ 2 ≤ (1 / 2) * Φ_rem := by linarith [hb2]
        nlinarith [hsq_exp, hpart1, hpart2]
      have hz_inv : 960 / z.re ≤ 640 := by
        rw [div_le_iff₀ hzre_pos]; linarith
      calc ‖gMinRes E g z V x w‖ * ‖gMinRes E g z V w y‖ * ‖(gMinRes E g z V w w)⁻¹‖
          ≤ ((16 / z.re ^ 2) * α) * ((16 / z.re ^ 2) * α) * (60 * z.re) :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hww_inv
              (norm_nonneg _) (by positivity)
        _ = (16 / z.re ^ 2) * ((960 / z.re) * α ^ 2) := by
            field_simp [hzre_pos.ne']; ring
        _ ≤ (16 / z.re ^ 2) * (640 * α ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz_inv (sq_nonneg _))
              (by positivity)
        _ ≤ (16 / z.re ^ 2) * Φ_rem :=
            mul_le_mul_of_nonneg_left hα_sq (by positivity)
    rw [Finset.card_insert_of_notMem hwV, Nat.cast_add, Nat.cast_one]
    refine ⟨fun x hx hx' ↦ ?_, fun x y hx hy hxy hx' hy' ↦ ?_⟩
    · have hxV : x ∉ V := fun h ↦ hx' (Finset.mem_insert_of_mem h)
      have htri := norm_add_le (gMinRes E g z (insert w V) x x - gMinRes E g z V x x)
        (gMinRes E g z V x x - E.res g z x x)
      rw [sub_add_sub_cancel] at htri
      have hdiff : ‖gMinRes E g z (insert w V) x x - gMinRes E g z V x x‖ ≤
          2000 * (Φ_rem + b) / z.re := by
        rw [norm_sub_rev]
        have h1 := hstep_prod hx hx hx' hx'
        have h2 : 16 / z.re ^ 2 * Φ_rem ≤ 2000 * (Φ_rem + b) / z.re := by
          have : 16 / z.re ≤ 2000 := by rw [div_le_iff₀ hzre_pos]; linarith
          calc 16 / z.re ^ 2 * Φ_rem = (16 / z.re) * (Φ_rem / z.re) := by ring
            _ ≤ 2000 * ((Φ_rem + b) / z.re) :=
                mul_le_mul this (div_le_div_of_nonneg_right (by linarith [hb_nn]) hzre_pos.le)
                  (div_nonneg hΦ_nn hzre_pos.le) (by norm_num)
            _ = 2000 * (Φ_rem + b) / z.re := by ring
        exact h1.trans h2
      have hsum : (2000 * (Φ_rem + b) / z.re) + (V.card : ℝ) * (2000 * (Φ_rem + b)) / z.re =
          ((V.card : ℝ) + 1) * (2000 * (Φ_rem + b)) / z.re := by ring
      linarith [htri, hdiff, ih_d x hx hxV, hsum]
    · have hxV : x ∉ V := fun h ↦ hx' (Finset.mem_insert_of_mem h)
      have hyV : y ∉ V := fun h ↦ hy' (Finset.mem_insert_of_mem h)
      have htri := norm_add_le (gMinRes E g z (insert w V) x y - gMinRes E g z V x y)
        (gMinRes E g z V x y)
      rw [sub_add_cancel] at htri
      have hdiff := hstep_prod hx hy hx' hy'
      rw [norm_sub_rev] at htri
      have hprev := ih_o x y hx hy hxy hxV hyV
      have heq : (16 / z.re ^ 2) * Φ_rem +
          (16 / z.re ^ 2) * (((V.card : ℝ) + 1) * Φ_rem + ‖hermOfCoord g x y‖) =
          (16 / z.re ^ 2) * (((V.card : ℝ) + 1 + 1) * Φ_rem + ‖hermOfCoord g x y‖) := by ring
      linarith

/-! ### Section 2: Row/Column Conditional Expectation and Fluctuation Operator -/

/-- All real coordinate indices touching vertex `i` (row `i`, column `i`, and `(i, i)`). -/
def vertexCoords {N : ℕ} (i : Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i

/-- Definitional expansion of `vertexCoords`. -/
theorem vertexCoords_def {N : ℕ} (i : Fin N) :
    vertexCoords i = Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = i ∨ p.2 = i := by rfl

/-- Membership characterization for `vertexCoords`. -/
@[simp] theorem mem_vertexCoords_iff {N : ℕ} (i : Fin N) (p : Fin N × Fin N) :
    p ∈ vertexCoords i ↔ p.1 = i ∨ p.2 = i := by
  rw [vertexCoords_def, Finset.mem_filter]; simp

/-- Conditional expectation `E_i[f]` integrating out all coordinates in `vertexCoords i`. -/
def rowCondExp {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) : ℂ :=
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ vertexCoords i)
  ∫ g₁ : {p // p ∈ vertexCoords i} → ℝ,
    f (e.symm (g₁, (e g).2)) ∂(Measure.pi fun p : {p // p ∈ vertexCoords i} ↦ E.ν p.1)

/-- Definitional expansion of `rowCondExp`. -/
theorem rowCondExp_def {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) :
    rowCondExp E i f g =
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ vertexCoords i)
      ∫ g₁ : {p // p ∈ vertexCoords i} → ℝ,
        f (e.symm (g₁, (e g).2)) ∂(Measure.pi fun p : {p // p ∈ vertexCoords i} ↦ E.ν p.1) := by rfl

/-- Fluctuation operator `Q_i[f] = f - E_i[f]`. -/
def rowFluct {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) : ℂ :=
  f g - rowCondExp E i f g

/-- Definitional expansion of `rowFluct`. -/
theorem rowFluct_def {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) :
    rowFluct E i f g = f g - rowCondExp E i f g := by rfl

/-- A function `f` is independent of vertex `k` if its value depends only on coordinates outside
`vertexCoords k`. -/
def IndepOfVertex {N : ℕ} {α : Type*} (k : Fin N) (f : (Fin N × Fin N → ℝ) → α) : Prop :=
  ∀ g g' : Fin N × Fin N → ℝ, (∀ p ∉ vertexCoords k, g p = g' p) → f g = f g'

/-- Unfolding characterization of `IndepOfVertex`. -/
theorem indepOfVertex_def {N : ℕ} {α : Type*} (k : Fin N) (f : (Fin N × Fin N → ℝ) → α) :
    IndepOfVertex k f ↔
      ∀ g g' : Fin N × Fin N → ℝ, (∀ p ∉ vertexCoords k, g p = g' p) → f g = f g' :=
  Iff.rfl

/-- `gMinRes E _ z V x y` is independent of every vertex `k ∈ V`. -/
theorem indepOfVertex_minorRes {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) {V : Finset (Fin N)}
    {k : Fin N} (hk : k ∈ V) (x y : Fin N) :
    IndepOfVertex k (fun g ↦ gMinRes E g z V x y) := by
  intro g g' heq
  simp only [gMinRes_def]
  by_cases hx : x ∉ V
  · by_cases hy : y ∉ V
    · simp only [dite_eq_left hx, dite_eq_left hy]
      have hmat : ((E.mat g).submatrix (Subtype.val : {u // u ∉ V} → Fin N)
          (Subtype.val : {u // u ∉ V} → Fin N) - z • 1) =
          ((E.mat g').submatrix (Subtype.val : {u // u ∉ V} → Fin N)
            (Subtype.val : {u // u ∉ V} → Fin N) - z • 1) := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, E.mat_def,
          Matrix.add_apply]
        congr 2
        have h1 : (a.1, b.1) ∉ vertexCoords k := by
          rw [mem_vertexCoords_iff]; push Not
          exact ⟨fun h ↦ a.2 (by dsimp at h; rwa [h]), fun h ↦ b.2 (by dsimp at h; rwa [h])⟩
        have h2 : (b.1, a.1) ∉ vertexCoords k := by
          rw [mem_vertexCoords_iff]; push Not
          exact ⟨fun h ↦ b.2 (by dsimp at h; rwa [h]), fun h ↦ a.2 (by dsimp at h; rwa [h])⟩
        have h3 : (a.1, a.1) ∉ vertexCoords k := by
          rw [mem_vertexCoords_iff]; push Not
          exact ⟨fun h ↦ a.2 (by dsimp at h; rwa [h]), fun h ↦ a.2 (by dsimp at h; rwa [h])⟩
        rw [hermOfCoord_def, hermOfCoord_def]
        split_ifs <;> simp [heq _ h1, heq _ h2, heq _ h3]
      rw [hmat]
    · simp only [dite_eq_left hx, dite_eq_right hy]
  · simp only [dite_eq_right hx]

/-- `rowCondExp E i f` is independent of vertex `i`. -/
theorem indepOfVertex_rowCondExp_self {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) : IndepOfVertex i (rowCondExp E i f) := by
  intro g g' heq
  simp only [rowCondExp_def]
  have h2 : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ)
      (· ∈ vertexCoords i) g).2 =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ)
        (· ∈ vertexCoords i) g').2 := by
    ext p; exact heq p.1 p.2
  rw [h2]

/-- `rowCondExp E j` preserves `IndepOfVertex k`. -/
theorem indepOfVertex_rowCondExp_of {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (j k : Fin N)
    {f : (Fin N × Fin N → ℝ) → ℂ} (hf : IndepOfVertex k f) :
    IndepOfVertex k (rowCondExp E j f) := by
  intro g g' heq
  simp only [rowCondExp_def]
  refine integral_congr_ae (.of_forall fun g₁ ↦ hf _ _ fun p hp ↦ ?_)
  by_cases hpj : p ∈ vertexCoords j
  · simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hpj]
  · simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hpj, heq p hp]

/-- `rowFluct E j` preserves `IndepOfVertex k`. -/
theorem indepOfVertex_rowFluct_of {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (j k : Fin N)
    {f : (Fin N × Fin N → ℝ) → ℂ} (hf : IndepOfVertex k f) :
    IndepOfVertex k (rowFluct E j f) := by
  intro g g' heq
  rw [rowFluct_def, rowFluct_def, hf g g' heq, indepOfVertex_rowCondExp_of E j k hf g g' heq]

/-- `rowCondExp` commutes with `star` (complex conjugation). -/
theorem rowCondExp_conj {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) :
    rowCondExp E i (fun g' ↦ star (f g')) g = star (rowCondExp E i f g) := by
  simp only [rowCondExp_def, Complex.star_def, integral_conj]

/-- `rowFluct` commutes with `star` (complex conjugation). -/
theorem rowFluct_conj {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) :
    rowFluct E i (fun g' ↦ star (f g')) g = star (rowFluct E i f g) := by
  rw [rowFluct_def, rowFluct_def, rowCondExp_conj, star_sub]

/-- Measurability of `rowCondExp E i f` for measurable `f`. -/
theorem measurable_rowCondExp {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {f : (Fin N × Fin N → ℝ) → ℂ} (hf : Measurable f) :
    Measurable (rowCondExp E i f) := by
  let _ := E.hν_prob
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ vertexCoords i)
  let P₁ := Measure.pi (fun p : {p // p ∈ vertexCoords i} ↦ E.ν p.1)
  have hcomp : Measurable (fun q : ({p // p ∉ vertexCoords i} → ℝ) ×
      ({p // p ∈ vertexCoords i} → ℝ) ↦ f (e.symm (q.2, q.1))) :=
    hf.comp (e.symm.measurable.comp (measurable_snd.prodMk measurable_fst))
  have hint_m : Measurable (fun g₂ : {p // p ∉ vertexCoords i} → ℝ ↦
      ∫ g₁ : {p // p ∈ vertexCoords i} → ℝ, f (e.symm (g₁, g₂)) ∂P₁) :=
    hcomp.stronglyMeasurable.integral_prod_right.measurable
  exact hint_m.comp (measurable_snd.comp e.measurable)

/-- Orthogonality of `rowFluct E i f` against any function `h` independent of vertex `i`. -/
theorem integral_rowFluct_mul_eq_zero {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {f h : (Fin N × Fin N → ℝ) → ℂ}
    (hf_h_int : Integrable (fun g ↦ f g * h g) (Measure.pi E.ν))
    (hE_h_int : Integrable (fun g ↦ rowCondExp E i f g * h g) (Measure.pi E.ν))
    (hh : IndepOfVertex i h) :
    ∫ g, rowFluct E i f g * h g ∂(Measure.pi E.ν) = 0 := by
  let _ := E.hν_prob
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ vertexCoords i)
  have hmp := (measurePreserving_piEquivPiSubtypeProd E.ν (· ∈ vertexCoords i)).symm
  have hsub : (fun g ↦ rowFluct E i f g * h g) =
      fun g ↦ f g * h g - rowCondExp E i f g * h g := funext fun g ↦ by
    rw [rowFluct_def, sub_mul]
  rw [hsub, integral_sub hf_h_int hE_h_int]
  suffices heq : ∫ g, f g * h g ∂(Measure.pi E.ν) =
      ∫ g, rowCondExp E i f g * h g ∂(Measure.pi E.ν) by rw [heq, sub_self]
  rw [← hmp.integral_comp' (g := fun g ↦ f g * h g),
    ← hmp.integral_comp' (g := fun g ↦ rowCondExp E i f g * h g)]
  have h1_int := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hf_h_int
  have h2_int := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hE_h_int
  have h1_eq := integral_prod_symm (fun q ↦ f (e.symm q) * h (e.symm q)) h1_int
  have h2_eq := integral_prod_symm (fun q ↦ rowCondExp E i f (e.symm q) * h (e.symm q)) h2_int
  rw [h1_eq, h2_eq]
  refine integral_congr_ae (.of_forall fun g₂ ↦ ?_)
  have hh_const (g₁ : {p // p ∈ vertexCoords i} → ℝ) :
      h (e.symm (g₁, g₂)) = h (e.symm (0, g₂)) :=
    hh _ _ fun p hp ↦ by simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hp]
  have hE_const (g₁ : {p // p ∈ vertexCoords i} → ℝ) :
      rowCondExp E i f (e.symm (g₁, g₂)) =
        ∫ u, f (e.symm (u, g₂)) ∂(Measure.pi fun p : {p // p ∈ vertexCoords i} ↦ E.ν p.1) := by
    simp only [rowCondExp_def, e, MeasurableEquiv.apply_symm_apply]
  simp_rw [hh_const, hE_const, integral_mul_const, integral_const, probReal_univ, one_smul]
  exact congrArg (· * h (e.symm (0, g₂)))
    (congrArg (fun inst ↦ ∫ a, f (e.symm (a, g₂)) ∂(@Measure.pi _ _ inst _ fun p ↦ E.ν p.1))
      (Subsingleton.elim _ _))

end

end

end ProbabilityTheory

namespace PaperLib.Probability.RandomMatrixUniversality

public section

noncomputable section

/-! ### Section 3: Real Conditional Expectation, Support Slices, and Moment Factorization -/

/-- Private bridge equating `rowCondExp` and `sliceCondExp` across the module boundary. -/
private lemma rowCondExp_eq_sliceCondExp {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) :
    rowCondExp E i f =
      PaperLib.Probability.RandomMatrixUniversality.sliceCondExp E.ν (vertexCoords i) f :=
  funext fun g ↦ by
    rw [rowCondExp_def, PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_def]

/-- Real-valued conditional expectation `E_i[φ]` integrating out coordinates in
`vertexCoords i`. -/
def rowCondExpReal {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (φ : (Fin N × Fin N → ℝ) → ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  PaperLib.Probability.RandomMatrixUniversality.sliceCondExp E.ν (vertexCoords i) φ g

/-- Definitional expansion of `rowCondExpReal`. -/
theorem rowCondExpReal_def {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (φ : (Fin N × Fin N → ℝ) → ℝ) (g : Fin N × Fin N → ℝ) :
    rowCondExpReal E i φ g =
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ)
        (· ∈ vertexCoords i)
      ∫ g₁ : {p // p ∈ vertexCoords i} → ℝ,
        φ (e.symm (g₁, (e g).2)) ∂(Measure.pi fun p : {p // p ∈ vertexCoords i} ↦ E.ν p.1) := by
  rw [rowCondExpReal, PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_def]

/-- Continuity of `g ↦ (gMinRes E g z V x x)⁻¹` when `0 < z.im` and `x ∉ V`. -/
theorem continuous_inv_minorRes {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {V : Finset (Fin N)} {x : Fin N} (hx : x ∉ V) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ (gMinRes E g z V x x)⁻¹) :=
  (continuous_minorRes E hz.ne' V x x).inv₀ fun g ↦ minorRes_diag_ne_zero E g hz hx

/-- Strong measurability of `rowCondExp E i f` for strongly measurable `f`. -/
theorem stronglyMeasurable_rowCondExp {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {f : (Fin N × Fin N → ℝ) → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (rowCondExp E i f) := by
  let _ := E.hν_prob
  rw [rowCondExp_eq_sliceCondExp]
  exact PaperLib.Probability.RandomMatrixUniversality.stronglyMeasurable_sliceCondExp
    E.ν (vertexCoords i) hf

/-- Strong measurability of `rowCondExpReal E i φ` for strongly measurable `φ`. -/
theorem stronglyMeasurable_rowCondExpReal {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {φ : (Fin N × Fin N → ℝ) → ℝ} (hφ : StronglyMeasurable φ) :
    StronglyMeasurable (rowCondExpReal E i φ) := by
  let _ := E.hν_prob
  exact PaperLib.Probability.RandomMatrixUniversality.stronglyMeasurable_sliceCondExp
    E.ν (vertexCoords i) hφ

/-- Strong measurability of `rowFluct E i f` for strongly measurable `f`. -/
theorem stronglyMeasurable_rowFluct {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {f : (Fin N × Fin N → ℝ) → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (rowFluct E i f) :=
  hf.sub (stronglyMeasurable_rowCondExp E i hf)

/-- Fubini tower law for `rowCondExpReal`:
`∫ g, rowCondExpReal E i φ g ∂(Measure.pi E.ν) = ∫ g, φ g ∂(Measure.pi E.ν)`. -/
theorem integral_rowCondExpReal_eq {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {φ : (Fin N × Fin N → ℝ) → ℝ} (hφ : Integrable φ (Measure.pi E.ν)) :
    ∫ g, rowCondExpReal E i φ g ∂(Measure.pi E.ν) = ∫ g, φ g ∂(Measure.pi E.ν) := by
  let _ := E.hν_prob
  exact PaperLib.Probability.RandomMatrixUniversality.integral_sliceCondExp_eq
    E.ν (vertexCoords i) hφ

/-- Resampling coordinates in `vertexCoords i` preserves `supportEvent E` almost surely when
`g ∈ supportEvent E`. -/
theorem ae_supportEvent_slice {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ vertexCoords i)
    ∀ᵐ g₁ ∂(Measure.pi fun p : {p // p ∈ vertexCoords i} ↦ E.ν p.1),
      e.symm (g₁, (e g).2) ∈ supportEvent E := by
  let _ := E.hν_prob
  let P (p : Fin N × Fin N) (x : ℝ) : Prop :=
    if p ∈ blockCoords E.T then x = 0 else |x| ≤ 2 * stage2Cutoff N ε p
  have hS : ∀ p ∈ vertexCoords i, ∀ᵐ x ∂(E.ν p), P p x := fun p _ ↦ by
    by_cases hp : p ∈ blockCoords E.T
    · simpa [P, hp] using E.hν_block p hp
    · simpa [P, hp] using E.hν_bdd p hp
  have hSc : ∀ p ∉ vertexCoords i, P p (g p) := fun p _ ↦ by
    obtain ⟨hb, ho⟩ := (mem_supportEvent_iff E g).mp hg
    by_cases hp : p ∈ blockCoords E.T
    · simp [P, hp, hb p hp]
    · simp [P, hp, ho p hp]
  refine (PaperLib.Probability.RandomMatrixUniversality.ae_pi_slice_of_ae_coord
    E.ν (vertexCoords i) P hS hSc).mono fun g₁ h ↦ ?_
  rw [mem_supportEvent_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simpa [P, hp] using h p
  · simpa [P, hp] using h p

/-- Norm bound `‖rowCondExp E i f g‖ ≤ rowCondExpReal E i (fun g' ↦ ‖f g'‖) g`. -/
theorem norm_rowCondExp_le_rowCondExpReal {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (f : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) :
    ‖rowCondExp E i f g‖ ≤ rowCondExpReal E i (fun g' ↦ ‖f g'‖) g := by
  rw [rowCondExp_eq_sliceCondExp, rowCondExpReal]
  exact PaperLib.Probability.RandomMatrixUniversality.norm_sliceCondExp_le
    E.ν (vertexCoords i) f g

/-- Monotonicity of `rowCondExpReal` from pointwise inequality on `supportEvent E`. -/
theorem rowCondExpReal_le_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {φ ψ : (Fin N × Fin N → ℝ) → ℝ} {B : ℝ}
    (hφ_m : StronglyMeasurable φ) (hψ_m : StronglyMeasurable ψ)
    (hφ_bd : ∀ g ∈ supportEvent E, |φ g| ≤ B)
    (hψ_bd : ∀ g ∈ supportEvent E, |ψ g| ≤ B)
    (hle : ∀ g ∈ supportEvent E, φ g ≤ ψ g)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) :
    rowCondExpReal E i φ g ≤ rowCondExpReal E i ψ g := by
  let _ := E.hν_prob
  exact PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_mono_of_ae_slice
    E.ν (vertexCoords i) hφ_m hψ_m hφ_bd hψ_bd hle (ae_supportEvent_slice E i hg)

/-- Constant upper bound for `rowCondExpReal` on `supportEvent E`. -/
theorem rowCondExpReal_le_const_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {φ : (Fin N × Fin N → ℝ) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ_m : StronglyMeasurable φ) (hφ_bd : ∀ g ∈ supportEvent E, |φ g| ≤ B)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) :
    rowCondExpReal E i φ g ≤ B := by
  let _ := E.hν_prob
  exact PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_le_const_of_ae_slice
    E.ν (vertexCoords i) hB hφ_m hφ_bd (ae_supportEvent_slice E i hg)

/-- Linearity of `rowCondExpReal` over a finite sum of strongly measurable functions uniformly
bounded on `supportEvent E`. -/
theorem rowCondExpReal_finset_sum {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ} {ι : Type*}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N) (s : Finset ι)
    (φ : ι → (Fin N × Fin N → ℝ) → ℝ) (B : ℝ)
    (hφ_m : ∀ k ∈ s, StronglyMeasurable (φ k))
    (hφ_bd : ∀ k ∈ s, ∀ g ∈ supportEvent E, |φ k g| ≤ B)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) :
    rowCondExpReal E i (fun g' ↦ ∑ k ∈ s, φ k g') g =
      ∑ k ∈ s, rowCondExpReal E i (φ k) g := by
  let _ := E.hν_prob
  exact PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_finset_sum_of_ae_slice
    E.ν (vertexCoords i) s φ B hφ_m
    (fun k hk g' hg' ↦ by simpa [Real.norm_eq_abs] using hφ_bd k hk g' hg')
    (ae_supportEvent_slice E i hg)

/-- `rowCondExpReal` preserves nonnegativity for real-valued functions: pointwise nonnegativity
suffices, with no measurability, boundedness, or support-event assumptions required. -/
theorem rowCondExpReal_nonneg {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    {φ : (Fin N × Fin N → ℝ) → ℝ} (hφ : ∀ g, 0 ≤ φ g) (g : Fin N × Fin N → ℝ) :
    0 ≤ rowCondExpReal E i φ g :=
  PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_nonneg E.ν (vertexCoords i) hφ g

/-- Coarse deterministic operator norm bound `‖E.mat g‖ ≤ 3 * N + C_B + C_M` on
`supportEvent E`. -/
theorem l2_opNorm_mat_le_det {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) :
    ‖E.mat g‖ ≤ 3 * (N : ℝ) + C_B + C_M := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
  have h1 : (N : ℝ) ^ ((5 : ℝ) / 6) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (show (5 : ℝ) / 6 ≤ 1 by norm_num)
  have h2 : C_B * (N : ℝ) ^ (-stage1OffExp ε) ≤ C_B := by
    have hpos : 0 ≤ stage1OffExp ε := by
      rw [stage1OffExp_def]
      exact div_nonneg (le_min E.hε.le zero_le_one) (by linarith [le_min E.hε.le zero_le_one])
    have hr : (N : ℝ) ^ (-stage1OffExp ε) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hN1 (neg_nonpos.mpr hpos)
    exact mul_le_of_le_one_right E.hC_B.le hr
  have h3 : C_M / Real.sqrt N ≤ C_M :=
    div_le_self E.hC_M.le (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN1)
  have hbase := l2_opNorm_mat_le_of_support hg
  linarith

/-- Factorization of `rowCondExpReal E i` on a list product of coordinate entry norms
`‖hermOfCoord g' p.1 p.2‖`. -/
theorem rowCondExpReal_prod_hermNorm_eq {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (i : Fin N)
    (L : List (Fin N × Fin N)) (g : Fin N × Fin N → ℝ) :
    rowCondExpReal E i (fun g' ↦ (L.map fun p ↦ ‖hermOfCoord g' p.1 p.2‖).prod) g =
      ((L.filter fun p ↦ !(p.1 = i ∨ p.2 = i)).map fun p ↦ ‖hermOfCoord g p.1 p.2‖).prod *
      ∫ g', ((L.filter fun p ↦ p.1 = i ∨ p.2 = i).map fun p ↦ ‖hermOfCoord g' p.1 p.2‖).prod
        ∂(Measure.pi E.ν) := by
  let _ := E.hν_prob
  let F : (Fin N × Fin N) → (Fin N × Fin N → ℝ) → ℝ := fun b g' ↦ ‖hermOfCoord g' b.1 b.2‖
  let inc : (Fin N × Fin N) → Bool := fun b ↦ decide (b.1 = i ∨ b.2 = i)
  let supp : (Fin N × Fin N) → Finset (Fin N × Fin N) := fun b ↦ {b, (b.2, b.1)}
  have hdep : ∀ b ∈ L, ∀ g₁ g₂, (∀ p ∈ supp b, g₁ p = g₂ p) → F b g₁ = F b g₂ := by
    intro b _ g₁ g₂ h
    have h1 : g₁ (b.1, b.2) = g₂ (b.1, b.2) := h (b.1, b.2) (Finset.mem_insert_self _ _)
    have h2 : g₁ (b.2, b.1) = g₂ (b.2, b.1) :=
      h (b.2, b.1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have heq : hermOfCoord g₁ b.1 b.2 = hermOfCoord g₂ b.1 b.2 := by
      rw [hermOfCoord_def, hermOfCoord_def]
      split_ifs with hlt heq'
      · simp [h1, h2]
      · rw [← heq'] at h1; simp [h1]
      · simp [h1, h2]
    simp [F, heq]
  have hinc : ∀ b ∈ L, inc b = true → supp b ⊆ vertexCoords i := by
    intro b _ hb p hp
    have hbi : b.1 = i ∨ b.2 = i := by simpa [inc] using hb
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [mem_vertexCoords_iff, hbi, or_comm]
  have hdisj : ∀ b ∈ L, inc b = false → Disjoint (supp b) (vertexCoords i) := by
    intro b _ hb
    have hbi : ¬ (b.1 = i ∨ b.2 = i) := by simpa [inc] using hb
    rw [Finset.disjoint_left]
    intro p hp hmem
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      exact hbi (by simpa [mem_vertexCoords_iff, or_comm] using hmem)
  have hcont_fac (b : Fin N × Fin N) : Continuous (F b) :=
    ((continuous_apply b.2).comp ((continuous_apply b.1).comp (continuous_hermOfCoord N))).norm
  have hcont : Continuous (fun g' ↦ ((L.filter inc).map fun b ↦ F b g').prod) := by
    have haux : ∀ M : List (Fin N × Fin N),
        Continuous (fun g' ↦ (M.map fun b ↦ F b g').prod) := fun M ↦ by
      induction M with
      | nil => simp only [List.map_nil, List.prod_nil]; exact continuous_const
      | cons b M ih => simp only [List.map_cons, List.prod_cons]; exact (hcont_fac b).mul ih
    exact haux (L.filter inc)
  have hint : Integrable (fun g' ↦ ((L.filter inc).map fun b ↦ F b g').prod) (Measure.pi E.ν) := by
    let B : ℝ := 3 * (N : ℝ) ^ (-stage2OffExp ε)
    have hB : 0 ≤ B := by positivity
    refine Integrable.of_bound hcont.aestronglyMeasurable (B ^ (L.filter inc).length) ?_
    refine (ae_supportEvent E).mono fun g' hg' ↦ ?_
    have haux : ∀ M : List (Fin N × Fin N),
        ‖(M.map fun b ↦ F b g').prod‖ ≤ B ^ M.length := fun M ↦ by
      induction M with
      | nil => simp
      | cons b M ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
        have hb_bd : ‖F b g'‖ ≤ B := by
          simpa [F, B, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
            norm_hermOfCoord_le_of_support hg' b.1 b.2
        exact mul_le_mul hb_bd ih (norm_nonneg _) hB
    exact haux (L.filter inc)
  simpa [rowCondExpReal, F, inc] using
    PaperLib.Probability.RandomMatrixUniversality.sliceCondExp_prod_eq_mul_integral
      E.ν (vertexCoords i) L F inc supp hdep hinc hdisj hint g

/-- Product-moment upper bound for off-diagonal Hermitian entry norms under `Measure.pi E.ν`. -/
theorem integral_prod_hermNorm_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (L : List (Fin N × Fin N)) (hL : ∀ p ∈ L, p.1 ≠ p.2) :
    let U : Finset (Fin N × Fin N) :=
      (L.map PaperLib.Probability.RandomMatrixUniversality.canonEdge).toFinset
    let mult (u : Fin N × Fin N) : ℕ :=
      (L.map PaperLib.Probability.RandomMatrixUniversality.canonEdge).count u
    ∫ g, (L.map fun p ↦ ‖hermOfCoord g p.1 p.2‖).prod ∂(Measure.pi E.ν) ≤
      (max 1 (max (2 * C_v) (4 * C_4))) ^ U.card *
        ∏ u ∈ U, (((1 / Real.sqrt N) ^ min (mult u) 4) *
          ((3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ (mult u - min (mult u) 4))) := by
  let _ := E.hν_prob
  let canon := (PaperLib.Probability.RandomMatrixUniversality.canonEdge :
    Fin N × Fin N → Fin N × Fin N)
  let F : (Fin N × Fin N) → (Fin N × Fin N → ℝ) → ℝ := fun p g ↦ ‖hermOfCoord g p.1 p.2‖
  let G : (Fin N × Fin N) → (Fin N × Fin N → ℝ) → ℝ := fun u g ↦ ‖hermOfCoord g u.1 u.2‖
  let supp : (Fin N × Fin N) → Finset (Fin N × Fin N) := fun u ↦ {u, (u.2, u.1)}
  let C : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  let r : ℝ := 1 / Real.sqrt N
  let B : ℝ := 3 * (N : ℝ) ^ (-stage2OffExp ε)
  have hFG : ∀ b ∈ L, ∀ g, F b g = G (canon b) g := fun b _ g ↦ by
    dsimp [F, G, canon]
    rw [PaperLib.Probability.RandomMatrixUniversality.canonEdge_def]
    split_ifs
    · rfl
    · have hh : star (hermOfCoord g b.2 b.1) = hermOfCoord g b.1 b.2 := by
        simpa using congrFun (congrFun (isHermitian_hermOfCoord g).eq b.1) b.2
      rw [← hh, norm_star]
  have hG_m : ∀ u ∈ (L.map canon).toFinset, Measurable (G u) := fun u _ ↦
    ((continuous_apply u.2).comp
      ((continuous_apply u.1).comp (continuous_hermOfCoord N))).norm.measurable
  have hG_nn : ∀ u ∈ (L.map canon).toFinset, ∀ g, 0 ≤ G u g := fun u _ g ↦ norm_nonneg _
  have hG_dep : ∀ u ∈ (L.map canon).toFinset, ∀ g₁ g₂,
      (∀ p ∈ supp u, g₁ p = g₂ p) → G u g₁ = G u g₂ := fun u _ g₁ g₂ h ↦ by
    have h1 : g₁ (u.1, u.2) = g₂ (u.1, u.2) := h (u.1, u.2) (Finset.mem_insert_self _ _)
    have h2 : g₁ (u.2, u.1) = g₂ (u.2, u.1) :=
      h (u.2, u.1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have heq : hermOfCoord g₁ u.1 u.2 = hermOfCoord g₂ u.1 u.2 := by
      rw [hermOfCoord_def, hermOfCoord_def]
      split_ifs with hlt heq'
      · simp [h1, h2]
      · rw [← heq'] at h1; simp [h1]
      · simp [h1, h2]
    simp [G, heq]
  have hU_lt : ∀ u ∈ (L.map canon).toFinset, u.1 < u.2 := fun u hu ↦ by
    rw [List.mem_toFinset, List.mem_map] at hu
    rcases hu with ⟨b, hbL, rfl⟩
    exact PaperLib.Probability.RandomMatrixUniversality.canonEdge_lt (hL b hbL)
  have hsupp : Set.PairwiseDisjoint ((L.map canon).toFinset : Set (Fin N × Fin N)) supp := by
    intro u hu v hv huv
    have hu_lt := hU_lt u (by simpa using hu)
    have hv_lt := hU_lt v (by simpa using hv)
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpu hpv
    rw [Finset.mem_insert, Finset.mem_singleton] at hpu hpv
    rcases hpu with rfl | rfl <;> rcases hpv with h | h
    · exact huv h
    · rw [h] at hu_lt; exact lt_asymm hu_lt hv_lt
    · rw [← h] at hv_lt; exact lt_asymm hu_lt hv_lt
    · exact huv (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hG_bd : ∀ u ∈ (L.map canon).toFinset, G u ≤ᵐ[Measure.pi E.ν] fun _ ↦ B := fun u _ ↦
    (ae_supportEvent E).mono fun g hg ↦ norm_hermOfCoord_le_of_support hg u.1 u.2
  have hG_mom (u : Fin N × Fin N) (hu : u ∈ (L.map canon).toFinset) (m : ℕ) :
      ∫ g, G u g ^ m ∂(Measure.pi E.ν) ≤ C * r ^ min m 4 * B ^ (m - min m 4) := by
    have hune : u.1 ≠ u.2 := (hU_lt u hu).ne
    have hG_eq : ∀ g, G u g = Real.sqrt (g (u.1, u.2) ^ 2 + g (u.2, u.1) ^ 2) := fun g ↦ by
      have hsq := norm_sq_hermOfCoord_apply g u.1 u.2
      rw [ite_eq_right hune] at hsq
      dsimp [G]
      rw [← Real.sqrt_sq (norm_nonneg (hermOfCoord g u.1 u.2)), hsq]
    simp_rw [hG_eq]
    let b : ℝ := 2 * (N : ℝ) ^ (-stage2OffExp ε)
    have hX_m : AEStronglyMeasurable (fun g : Fin N × Fin N → ℝ ↦ g (u.1, u.2))
        (Measure.pi E.ν) := (measurable_pi_apply (u.1, u.2)).aestronglyMeasurable
    have hY_m : AEStronglyMeasurable (fun g : Fin N × Fin N → ℝ ↦ g (u.2, u.1))
        (Measure.pi E.ν) := (measurable_pi_apply (u.2, u.1)).aestronglyMeasurable
    have hX_bd : ∀ᵐ g ∂(Measure.pi E.ν), |g (u.1, u.2)| ≤ b :=
      (ae_supportEvent E).mono fun g hg ↦ by
        simpa [stage2Cutoff_def, hune, b] using abs_coord_le_of_supportEvent hg (u.1, u.2)
    have hY_bd : ∀ᵐ g ∂(Measure.pi E.ν), |g (u.2, u.1)| ≤ b :=
      (ae_supportEvent E).mono fun g hg ↦ by
        simpa [stage2Cutoff_def, hune.symm, b] using abs_coord_le_of_supportEvent hg (u.2, u.1)
    have hbB : 2 * b ^ 2 ≤ B ^ 2 := by
      have hnn : 0 ≤ (N : ℝ) ^ (-stage2OffExp ε) := by positivity
      dsimp [b, B]; nlinarith [sq_nonneg ((N : ℝ) ^ (-stage2OffExp ε))]
    have hmap_pow (p : Fin N × Fin N) (k : ℕ) :
        ∫ g, g p ^ k ∂(Measure.pi E.ν) = ∫ x, x ^ k ∂(E.ν p) := by
      have hmp := measurePreserving_eval E.ν p
      exact (integral_map (measurable_pi_apply p).aemeasurable
        (continuous_pow k).aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])
    have hr2 : r ^ 2 = (N : ℝ)⁻¹ := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
      dsimp [r]; rw [one_div, inv_pow, Real.sq_sqrt hNpos.le]
    have hr4 : r ^ 4 = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2, inv_pow]
    have hm2X : ∫ g, g (u.1, u.2) ^ 2 ∂(Measure.pi E.ν) ≤ C_v * r ^ 2 := by
      rw [hmap_pow, hr2, ← div_eq_mul_inv]; exact E.hν_var (u.1, u.2)
    have hm2Y : ∫ g, g (u.2, u.1) ^ 2 ∂(Measure.pi E.ν) ≤ C_v * r ^ 2 := by
      rw [hmap_pow, hr2, ← div_eq_mul_inv]; exact E.hν_var (u.2, u.1)
    have hm4X : ∫ g, g (u.1, u.2) ^ 4 ∂(Measure.pi E.ν) ≤ C_4 * r ^ 4 := by
      rw [hmap_pow, hr4, ← div_eq_mul_inv]; exact E.hν_fourth (u.1, u.2)
    have hm4Y : ∫ g, g (u.2, u.1) ^ 4 ∂(Measure.pi E.ν) ≤ C_4 * r ^ 4 := by
      rw [hmap_pow, hr4, ← div_eq_mul_inv]; exact E.hν_fourth (u.2, u.1)
    exact PaperLib.Probability.RandomMatrixUniversality.integral_sqrt_sq_add_sq_pow_le
      hX_m hY_m hX_bd hY_bd (by positivity) (by positivity) hbB hm2X hm2Y hm4X hm4Y m
  have hG_m2 : ∀ u ∈ (L.map canon).toFinset, ∫ g, G u g ^ 2 ∂(Measure.pi E.ν) ≤ C * r ^ 2 :=
    fun u hu ↦ by simpa using hG_mom u hu 2
  have hG_m4 : ∀ u ∈ (L.map canon).toFinset, ∫ g, G u g ^ 4 ∂(Measure.pi E.ν) ≤ C * r ^ 4 :=
    fun u hu ↦ by simpa using hG_mom u hu 4
  exact PaperLib.Probability.RandomMatrixUniversality.integral_list_prod_pi_le_of_canon_moments
    E.ν L canon F G supp hFG hG_m hG_nn hG_dep hsupp (le_max_left _ _) (by positivity)
    (by positivity) hG_bd hG_m2 hG_m4

end

end

end PaperLib.Probability.RandomMatrixUniversality
