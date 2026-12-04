module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Virtual Element DOF Stabilization Forms and Scaling-Based Stability Transfer

Abstract Virtual Element Method (VEM) degree-of-freedom stabilization forms (`S_D` and `S_curl`
type) and mesh-independent stability transfer theorems: finite-family scaled DOF inner products,
exact mesh-size and coefficient scaling, interior/boundary DOF splitting, `H^1`-interpolation
inequalities, kernel spectral equivalence for `S_D` in the `H^2`-like seminorm, and kernel
spectral equivalence for `S_curl` in the `H^1`-like seminorm, together with concrete witnesses on
`EuclideanSpace ℝ (Fin 2)`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.VirtualElement.dofStabForm`: scaled finite-family DOF bilinear stabilization form
  `w * ∑ i, D i u * D i v`.
* `PaperLib.VirtualElement.planeDof`: coordinate-evaluation DOF family on
  `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.VirtualElement.planeNormSqBilin`: unit-weight Euclidean DOF stabilization bilinear
  form on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* Algebraic, Cauchy–Schwarz, scaling, and splitting laws:
  `PaperLib.VirtualElement.dofStabForm_def`, `PaperLib.VirtualElement.dofStabForm_apply`,
  `PaperLib.VirtualElement.dofStabForm_symm`, `PaperLib.VirtualElement.dofStabForm_self_nonneg`,
  `PaperLib.VirtualElement.abs_dofStabForm_le_sqrt`,
  `PaperLib.VirtualElement.dofStabForm_scale`, `PaperLib.VirtualElement.dofStabForm_sum`,
  `PaperLib.VirtualElement.dofStabForm_add`, `PaperLib.VirtualElement.dofStabForm_mono_weight`.
* DOF-unisolvence lower stability bounds:
  `PaperLib.VirtualElement.exists_pos_mul_seminorm_sq_le_dofStab`,
  `PaperLib.VirtualElement.exists_pos_mul_seminorm_sq_le_dofStab_scaling`.
* `H^1`-interpolation & `S_D` stability:
  `PaperLib.VirtualElement.seminorm_mid_sq_le_interp_bounds`,
  `PaperLib.VirtualElement.dofStab_high_upper_bound`,
  `PaperLib.VirtualElement.dofStab_high_equiv`.
* `S_curl` stability transfer:
  `PaperLib.VirtualElement.dofStab_curl_upper_bound`,
  `PaperLib.VirtualElement.dofStab_curl_lower_bound`,
  `PaperLib.VirtualElement.dofStab_curl_equiv`.
* Concrete witnesses and Poincaré sharpness on `EuclideanSpace ℝ (Fin 2)`:
  `PaperLib.VirtualElement.planeDof_def`, `PaperLib.VirtualElement.planeDof_apply`,
  `PaperLib.VirtualElement.planeDofStab_apply`, `PaperLib.VirtualElement.planeDofStab_scale`,
  `PaperLib.VirtualElement.planeNormSqBilin_def`, `PaperLib.VirtualElement.planeNormSqBilin_self`,
  `PaperLib.VirtualElement.planeStabD_equiv`, `PaperLib.VirtualElement.planeStabCurl_equiv`,
  `PaperLib.VirtualElement.not_dofStab_high_upper_without_poincare`.

## Implementation notes

`PaperLib.VirtualElement.dofStabForm` is represented directly as a `V →ₗ[ℝ] V →ₗ[ℝ] ℝ`
bilinear form over an arbitrary real module `V` and finite DOF index type `ι`, avoiding coordinate
matrix embeddings. In `PaperLib.VirtualElement.exists_pos_mul_seminorm_sq_le_dofStab`,
unisolvence modulo `ker L` lets `L` factor through the finite-dimensional range of the DOF
evaluation map into `EuclideanSpace ℝ ι`, yielding continuity without `[FiniteDimensional ℝ V]`.

## References

* L. Beirão da Veiga, F. Brezzi, A. Cangiani, G. Manzini, L. D. Marini, and A. Russo,
  *Basic principles of virtual element methods*, Math. Models Methods Appl. Sci. 23 (2013),
  no. 1, 199–214. `doi:10.1142/s0218202512500492`.
* B. Ahmad, A. Alsaedi, F. Brezzi, L. D. Marini, and A. Russo,
  *Equivalent projectors for virtual element methods*, Comput. Math. Appl. 66 (2013), no. 3,
  376–391. `doi:10.1016/j.camwa.2013.05.015`.
* L. Beirão da Veiga, F. Brezzi, L. D. Marini, and A. Russo,
  *The Hitchhiker's Guide to the Virtual Element Method*, Math. Models Methods Appl. Sci. 24
  (2014), no. 8, 1541–1573. `doi:10.1142/s021820251440003x`.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Texts in Applied Mathematics 15, Springer, 2007. `doi:10.1007/978-0-387-75934-0`.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003.
  `doi:10.1137/1.9780898718003`.
-/

public section
noncomputable section

namespace PaperLib.VirtualElement

/-! ### 1. Scaled Degree-of-Freedom Stabilization Form -/

section DofStabForm

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- **Scaled degree-of-freedom (DOF) stabilization bilinear form**
`S(u, v) = w * ∑ i : ι, D i u * D i v` induced by a finite family of linear functionals
`D : ι → (V →ₗ[ℝ] ℝ)` and a scalar weight `w : ℝ`. -/
def dofStabForm (w : ℝ) (D : ι → (V →ₗ[ℝ] ℝ)) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  w • ∑ i : ι, (D i).smulRight (D i)

/-- Definitional unfolding of `PaperLib.VirtualElement.dofStabForm`. -/
theorem dofStabForm_def (w : ℝ) (D : ι → (V →ₗ[ℝ] ℝ)) :
    dofStabForm w D = w • ∑ i : ι, (D i).smulRight (D i) := by
  rfl

@[simp, grind =]
theorem dofStabForm_apply (w : ℝ) (D : ι → (V →ₗ[ℝ] ℝ)) (u v : V) :
    dofStabForm w D u v = w * ∑ i : ι, D i u * D i v := by
  simp [dofStabForm, Finset.mul_sum]

/-- Symmetry of `PaperLib.VirtualElement.dofStabForm`. -/
theorem dofStabForm_symm (w : ℝ) (D : ι → (V →ₗ[ℝ] ℝ)) (u v : V) :
    dofStabForm w D u v = dofStabForm w D v u := by
  simp only [dofStabForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Positive semidefiniteness of `PaperLib.VirtualElement.dofStabForm` for `0 ≤ w`. -/
theorem dofStabForm_self_nonneg {w : ℝ} (hw : 0 ≤ w) (D : ι → (V →ₗ[ℝ] ℝ)) (u : V) :
    0 ≤ dofStabForm w D u u := by
  rw [dofStabForm_apply]
  exact mul_nonneg hw (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (D i u))

/-- **Cauchy–Schwarz inequality for `PaperLib.VirtualElement.dofStabForm`** when `0 ≤ w`. -/
theorem abs_dofStabForm_le_sqrt {w : ℝ} (hw : 0 ≤ w) (D : ι → (V →ₗ[ℝ] ℝ)) (u v : V) :
    |dofStabForm w D u v| ≤
      Real.sqrt (dofStabForm w D u u) * Real.sqrt (dofStabForm w D v v) := by
  have hcs : (∑ i : ι, D i u * D i v) ^ 2 ≤
      (∑ i : ι, D i u * D i u) * (∑ i : ι, D i v * D i v) := by
    simpa only [← sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ D i u) (fun i ↦ D i v)
  have hsq : (dofStabForm w D u v) ^ 2 ≤ dofStabForm w D u u * dofStabForm w D v v := by
    rw [dofStabForm_apply, dofStabForm_apply, dofStabForm_apply, mul_pow]
    calc
      w ^ 2 * (∑ i : ι, D i u * D i v) ^ 2
        ≤ w ^ 2 * ((∑ i : ι, D i u * D i u) * (∑ i : ι, D i v * D i v)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg w)
      _ = (w * ∑ i : ι, D i u * D i u) * (w * ∑ i : ι, D i v * D i v) := by ring
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
    Real.sq_sqrt (dofStabForm_self_nonneg hw D u),
    Real.sq_sqrt (dofStabForm_self_nonneg hw D v)]
  exact hsq

/-- **Exact scaling relation** for `PaperLib.VirtualElement.dofStabForm`: multiplying the weight
by `ρ * h ^ 2` scales the bilinear form by `ρ * h ^ 2`. -/
theorem dofStabForm_scale (ρ h w : ℝ) (D : ι → (V →ₗ[ℝ] ℝ)) (u v : V) :
    dofStabForm (ρ * h ^ 2 * w) D u v = (ρ * h ^ 2) * dofStabForm w D u v := by
  simp only [dofStabForm_apply]
  ring

/-- **Sum-index splitting** of `PaperLib.VirtualElement.dofStabForm` over `ι₁ ⊕ ι₂` (e.g.,
boundary vs. interior DOFs). -/
theorem dofStabForm_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (w : ℝ)
    (D₁ : ι₁ → (V →ₗ[ℝ] ℝ)) (D₂ : ι₂ → (V →ₗ[ℝ] ℝ)) (u v : V) :
    dofStabForm w (Sum.elim D₁ D₂) u v = dofStabForm w D₁ u v + dofStabForm w D₂ u v := by
  simp only [dofStabForm_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **Additive weight property** of `PaperLib.VirtualElement.dofStabForm`. -/
theorem dofStabForm_add (w₁ w₂ : ℝ) (D : ι → (V →ₗ[ℝ] ℝ)) (u v : V) :
    dofStabForm (w₁ + w₂) D u v = dofStabForm w₁ D u v + dofStabForm w₂ D u v := by
  simp only [dofStabForm_apply]
  ring

/-- **Weight monotonicity** of `PaperLib.VirtualElement.dofStabForm` on the diagonal. -/
theorem dofStabForm_mono_weight {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) (D : ι → (V →ₗ[ℝ] ℝ)) (u : V) :
    dofStabForm w₁ D u u ≤ dofStabForm w₂ D u u := by
  simp only [dofStabForm_apply]
  exact mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (D i u))

end DofStabForm

section DofUnisolvenceLowerBound

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- **DOF-unisolvence lower stability bound**: for any real vector space `V` (including any
finite-dimensional local VEM space), finite family of linear functionals `d : ι → (V →ₗ[ℝ] ℝ)`,
positive weight `0 < c`, and seminorm induced by a linear map `L : V →ₗ[ℝ] W` into a seminormed
space `W`, if `d` controls `ker L` (`∀ v, (∀ i, d i v = 0) → L v = 0`), then there exists
`0 < c_lo` such that `c_lo * ‖L v‖ ^ 2 ≤ PaperLib.VirtualElement.dofStabForm c d v v` for all
`v : V`. -/
theorem exists_pos_mul_seminorm_sq_le_dofStab {c : ℝ} (hc : 0 < c)
    (d : ι → (V →ₗ[ℝ] ℝ)) (L : V →ₗ[ℝ] W)
    (hUnisolv : ∀ v : V, (∀ i : ι, d i v = 0) → L v = 0) :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ v : V, c_lo * ‖L v‖ ^ 2 ≤ dofStabForm c d v v := by
  let D : V →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toLinearMap.comp (LinearMap.pi d)
  have hD_norm (v : V) : ‖D v‖ ^ 2 = ∑ i : ι, d i v * d i v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ sq (d i v)
  have hker : LinearMap.ker D ≤ LinearMap.ker L := fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    exact hUnisolv v fun i ↦ congr_fun (congrArg WithLp.ofLp hv) i
  let T : LinearMap.range D →ₗ[ℝ] W :=
    ((LinearMap.ker D).liftQ L hker).comp D.quotKerEquivRange.symm.toLinearMap
  have hT_apply (v : V) : T (D.rangeRestrict v) = L v := by
    change (LinearMap.ker D).liftQ L hker
      (D.quotKerEquivRange.symm ⟨D v, D.mem_range_self v⟩) = L v
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  let Tclm : LinearMap.range D →L[ℝ] W := T.toContinuousLinearMap
  refine ⟨c / (‖Tclm‖ + 1) ^ 2, div_pos hc (sq_pos_of_pos (by positivity)), fun v ↦ ?_⟩
  have hLv : ‖L v‖ ≤ (‖Tclm‖ + 1) * ‖D v‖ := by
    have h1 : ‖L v‖ ≤ ‖Tclm‖ * ‖D v‖ := by
      have hop := Tclm.le_opNorm (D.rangeRestrict v)
      change ‖T (D.rangeRestrict v)‖ ≤ ‖Tclm‖ * ‖D v‖ at hop
      rwa [hT_apply] at hop
    nlinarith [norm_nonneg (D v)]
  have hsq : ‖L v‖ ^ 2 ≤ (‖Tclm‖ + 1) ^ 2 * ‖D v‖ ^ 2 := by
    calc
      ‖L v‖ ^ 2 ≤ ((‖Tclm‖ + 1) * ‖D v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg (L v)) hLv 2
      _ = (‖Tclm‖ + 1) ^ 2 * ‖D v‖ ^ 2 := mul_pow _ _ 2
  rw [dofStabForm_apply, ← hD_norm]
  calc
    (c / (‖Tclm‖ + 1) ^ 2) * ‖L v‖ ^ 2
      ≤ (c / (‖Tclm‖ + 1) ^ 2) * ((‖Tclm‖ + 1) ^ 2 * ‖D v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hc.le (sq_nonneg _))
    _ = c * ‖D v‖ ^ 2 := by
        have hne : (‖Tclm‖ + 1) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (by positivity))
        field_simp [hne]

/-- **Scale-invariant DOF-unisolvence lower stability bound**: given a reference DOF family
`d_ref : ι → (V →ₗ[ℝ] ℝ)` and reference seminorm map `L_ref : V →ₗ[ℝ] W` satisfying unisolvence
modulo `ker L_ref`, there exists a scale-independent constant `0 < c_hat` such that for any
positive weight `0 < c`, physical map `L`, and physical DOF family `d` with
`‖L v‖ ≤ C_hi * h⁻¹ * ‖L_ref v‖` and `∑ i, (d_ref i v)^2 ≤ C_d * ∑ i, (d i v)^2` (`0 < C_hi`,
`0 < C_d`, `0 < h`), one has
`(c * c_hat / (C_hi ^ 2 * C_d)) * ‖L v‖ ^ 2 ≤`
`PaperLib.VirtualElement.dofStabForm (c * h⁻¹ ^ 2) d v v`. -/
theorem exists_pos_mul_seminorm_sq_le_dofStab_scaling
    (d_ref : ι → (V →ₗ[ℝ] ℝ)) (L_ref : V →ₗ[ℝ] W)
    (hUnisolv : ∀ v : V, (∀ i : ι, d_ref i v = 0) → L_ref v = 0) :
    ∃ c_hat : ℝ, 0 < c_hat ∧
      ∀ {c h C_hi C_d : ℝ}, 0 < c → 0 < h → 0 < C_hi → 0 < C_d →
        ∀ (d : ι → (V →ₗ[ℝ] ℝ)) (L : V →ₗ[ℝ] W),
          (∀ v : V, ‖L v‖ ≤ C_hi * h⁻¹ * ‖L_ref v‖) →
          (∀ v : V, ∑ i : ι, d_ref i v * d_ref i v ≤ C_d * ∑ i : ι, d i v * d i v) →
          ∀ v : V,
            (c * c_hat / (C_hi ^ 2 * C_d)) * ‖L v‖ ^ 2 ≤
              dofStabForm (c * h⁻¹ ^ 2) d v v := by
  obtain ⟨c_hat, hc_hat, href⟩ := exists_pos_mul_seminorm_sq_le_dofStab one_pos d_ref L_ref hUnisolv
  refine ⟨c_hat, hc_hat, fun {c h C_hi C_d} hc hh hChi hCd d L hL hd v ↦ ?_⟩
  have h1 : ‖L v‖ ^ 2 ≤ C_hi ^ 2 * h⁻¹ ^ 2 * ‖L_ref v‖ ^ 2 := by
    calc
      ‖L v‖ ^ 2 ≤ (C_hi * h⁻¹ * ‖L_ref v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg (L v)) (hL v) 2
      _ = C_hi ^ 2 * h⁻¹ ^ 2 * ‖L_ref v‖ ^ 2 := by ring
  have h2 : c_hat * ‖L_ref v‖ ^ 2 ≤ C_d * ∑ i : ι, d i v * d i v := by
    have hr := href v
    rw [dofStabForm_apply, one_mul] at hr
    exact hr.trans (hd v)
  have h3 : c_hat * ‖L v‖ ^ 2 ≤ C_hi ^ 2 * C_d * h⁻¹ ^ 2 * ∑ i : ι, d i v * d i v := by
    calc
      c_hat * ‖L v‖ ^ 2 ≤ c_hat * (C_hi ^ 2 * h⁻¹ ^ 2 * ‖L_ref v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hc_hat.le
      _ = C_hi ^ 2 * h⁻¹ ^ 2 * (c_hat * ‖L_ref v‖ ^ 2) := by ring
      _ ≤ C_hi ^ 2 * h⁻¹ ^ 2 * (C_d * ∑ i : ι, d i v * d i v) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_hi ^ 2 * C_d * h⁻¹ ^ 2 * ∑ i : ι, d i v * d i v := by ring
  rw [dofStabForm_apply]
  have hden : C_hi ^ 2 * C_d ≠ 0 := ne_of_gt (by positivity)
  calc
    (c * c_hat / (C_hi ^ 2 * C_d)) * ‖L v‖ ^ 2
      = (c / (C_hi ^ 2 * C_d)) * (c_hat * ‖L v‖ ^ 2) := by ring
    _ ≤ (c / (C_hi ^ 2 * C_d)) * (C_hi ^ 2 * C_d * h⁻¹ ^ 2 * ∑ i : ι, d i v * d i v) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (c * h⁻¹ ^ 2) * ∑ i : ι, d i v * d i v := by field_simp [hden]

end DofUnisolvenceLowerBound

/-! ### 2. Abstract `S_D` and `S_curl` Stability Transfer Theorems -/

section InterpBound

variable {V : Type*} [AddCommGroup V]

private lemma sq_add_le_two_mul_sq_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- **Abstract `H^1`-interpolation inequality** from three seminorms `n₀, n₁, n₂` and a
polynomial approximant `p`: from `n₁ v ≤ n₁ (v - p) + n₁ p`, approximation
`n₁ (v - p) ≤ C_a * h * n₂ v`, polynomial inverse inequality `n₁ p ≤ C_inv * h⁻¹ * n₀ p`, and
stability `n₀ p ≤ C_st * n₀ v`, deduce
`n₁ v ^ 2 ≤ 2 * C_a ^ 2 * h ^ 2 * n₂ v ^ 2 + 2 * (C_inv * C_st) ^ 2 * h⁻¹ ^ 2 * n₀ v ^ 2`. -/
theorem seminorm_mid_sq_le_interp_bounds {n₀ n₁ n₂ : V → ℝ} {h C_a C_inv C_st : ℝ}
    (hh : 0 < h) (hC_inv : 0 ≤ C_inv)
    {v p : V} (hn₁_nonneg : 0 ≤ n₁ v) (hTri : n₁ v ≤ n₁ (v - p) + n₁ p)
    (hApprox : n₁ (v - p) ≤ C_a * h * n₂ v)
    (hInv : n₁ p ≤ C_inv * h⁻¹ * n₀ p)
    (hStab : n₀ p ≤ C_st * n₀ v) :
    n₁ v ^ 2 ≤ 2 * C_a ^ 2 * h ^ 2 * n₂ v ^ 2 + 2 * (C_inv * C_st) ^ 2 * h⁻¹ ^ 2 * n₀ v ^ 2 := by
  have hp_le : n₁ p ≤ (C_inv * C_st) * h⁻¹ * n₀ v := by
    have hmul : C_inv * h⁻¹ * n₀ p ≤ C_inv * h⁻¹ * (C_st * n₀ v) :=
      mul_le_mul_of_nonneg_left hStab (mul_nonneg hC_inv (inv_nonneg.mpr hh.le))
    linarith [show C_inv * h⁻¹ * (C_st * n₀ v) = (C_inv * C_st) * h⁻¹ * n₀ v by ring]
  have hsum : n₁ v ≤ C_a * h * n₂ v + (C_inv * C_st) * h⁻¹ * n₀ v := by
    linarith
  have hsq : n₁ v ^ 2 ≤ (C_a * h * n₂ v + (C_inv * C_st) * h⁻¹ * n₀ v) ^ 2 := by
    nlinarith [hsum]
  calc
    n₁ v ^ 2 ≤ (C_a * h * n₂ v + (C_inv * C_st) * h⁻¹ * n₀ v) ^ 2 := hsq
    _ ≤ 2 * (C_a * h * n₂ v) ^ 2 + 2 * ((C_inv * C_st) * h⁻¹ * n₀ v) ^ 2 :=
        sq_add_le_two_mul_sq_add_sq _ _
    _ = 2 * C_a ^ 2 * h ^ 2 * n₂ v ^ 2 + 2 * (C_inv * C_st) ^ 2 * h⁻¹ ^ 2 * n₀ v ^ 2 := by
        ring

end InterpBound

section StabilityTransfer

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Abstract `S_D` kernel upper bound**: combining a three-level DOF bound
`S_D v v ≤ C_s * (h⁻⁴ * n₀ v ^ 2 + h⁻² * n₁ v ^ 2 + n₂ v ^ 2)`, the `H^1`-interpolation bound on
`n₁ v ^ 2`, and `H^2`-Poincaré `h⁻² * n₀ v ≤ C_P2 * n₂ v` eliminates all inverse powers of `h` and
yields `S_D v v ≤ C_s * (C_P2^2 + 2 * C_a^2 + 2 * (C_inv * C_st * C_P2)^2 + 1) * n₂ v ^ 2`. -/
theorem dofStab_high_upper_bound {S_D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {n₀ n₁ n₂ : V → ℝ}
    {h C_s C_a C_inv C_st C_P2 : ℝ} (hh : 0 < h) (hC_s : 0 ≤ C_s) (hC_inv : 0 ≤ C_inv)
    {v : V} (hn₀_nonneg : 0 ≤ n₀ v) (hn₁_nonneg : 0 ≤ n₁ v)
    (hSD : S_D v v ≤ C_s * (h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2))
    (hInterp : ∃ p : V,
      n₁ v ≤ n₁ (v - p) + n₁ p ∧ n₁ (v - p) ≤ C_a * h * n₂ v ∧
        n₁ p ≤ C_inv * h⁻¹ * n₀ p ∧ n₀ p ≤ C_st * n₀ v)
    (hPoincare : h⁻¹ ^ 2 * n₀ v ≤ C_P2 * n₂ v) :
    S_D v v ≤
      C_s * (C_P2 ^ 2 + 2 * C_a ^ 2 + 2 * (C_inv * C_st * C_P2) ^ 2 + 1) * n₂ v ^ 2 := by
  obtain ⟨p, hTri, hApprox, hInv, hStab⟩ := hInterp
  have hn₁_sq := seminorm_mid_sq_le_interp_bounds hh hC_inv hn₁_nonneg hTri hApprox hInv hStab
  have hP2_sq : h⁻¹ ^ 4 * n₀ v ^ 2 ≤ C_P2 ^ 2 * n₂ v ^ 2 := by
    have h0 : 0 ≤ h⁻¹ ^ 2 * n₀ v := mul_nonneg (sq_nonneg _) hn₀_nonneg
    calc
      h⁻¹ ^ 4 * n₀ v ^ 2 = (h⁻¹ ^ 2 * n₀ v) ^ 2 := by ring
      _ ≤ (C_P2 * n₂ v) ^ 2 := by nlinarith
      _ = C_P2 ^ 2 * n₂ v ^ 2 := by ring
  have hmid : h⁻¹ ^ 2 * n₁ v ^ 2 ≤
      (2 * C_a ^ 2 + 2 * (C_inv * C_st * C_P2) ^ 2) * n₂ v ^ 2 := by
    have hterm : 2 * (C_inv * C_st) ^ 2 * (h⁻¹ ^ 4 * n₀ v ^ 2) ≤
        2 * (C_inv * C_st) ^ 2 * (C_P2 ^ 2 * n₂ v ^ 2) :=
      mul_le_mul_of_nonneg_left hP2_sq (by positivity)
    calc
      h⁻¹ ^ 2 * n₁ v ^ 2
        ≤ h⁻¹ ^ 2 * (2 * C_a ^ 2 * h ^ 2 * n₂ v ^ 2 +
            2 * (C_inv * C_st) ^ 2 * h⁻¹ ^ 2 * n₀ v ^ 2) :=
          mul_le_mul_of_nonneg_left hn₁_sq (sq_nonneg _)
      _ = 2 * C_a ^ 2 * (h⁻¹ * h) ^ 2 * n₂ v ^ 2 +
            2 * (C_inv * C_st) ^ 2 * (h⁻¹ ^ 4 * n₀ v ^ 2) := by ring
      _ = 2 * C_a ^ 2 * n₂ v ^ 2 + 2 * (C_inv * C_st) ^ 2 * (h⁻¹ ^ 4 * n₀ v ^ 2) := by
          rw [inv_mul_cancel₀ hh.ne', one_pow, mul_one]
      _ ≤ 2 * C_a ^ 2 * n₂ v ^ 2 + 2 * (C_inv * C_st) ^ 2 * (C_P2 ^ 2 * n₂ v ^ 2) :=
          add_le_add_right hterm _
      _ = (2 * C_a ^ 2 + 2 * (C_inv * C_st * C_P2) ^ 2) * n₂ v ^ 2 := by ring
  have hcomb : h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2 ≤
      (C_P2 ^ 2 + 2 * C_a ^ 2 + 2 * (C_inv * C_st * C_P2) ^ 2 + 1) * n₂ v ^ 2 := by
    linarith
  calc
    S_D v v ≤ C_s * (h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2) := hSD
    _ ≤ C_s * ((C_P2 ^ 2 + 2 * C_a ^ 2 + 2 * (C_inv * C_st * C_P2) ^ 2 + 1) * n₂ v ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb hC_s
    _ = C_s * (C_P2 ^ 2 + 2 * C_a ^ 2 + 2 * (C_inv * C_st * C_P2) ^ 2 + 1) * n₂ v ^ 2 := by ring

/-- **Abstract `S_D` kernel spectral equivalence** on a subspace `K` (e.g., `ker Π`), combining a
coercive lower bound `c_low * n₂ v ^ 2 ≤ S_D v v` with
`PaperLib.VirtualElement.dofStab_high_upper_bound`. -/
theorem dofStab_high_equiv {S_D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {n₀ n₁ n₂ : V → ℝ} {K : Submodule ℝ V}
    {h c_low C_s C_a C_inv C_st C_P2 : ℝ} (hh : 0 < h) (hC_s : 0 ≤ C_s) (hC_inv : 0 ≤ C_inv)
    (hn₀ : ∀ v ∈ K, 0 ≤ n₀ v) (hn₁ : ∀ v ∈ K, 0 ≤ n₁ v)
    (hLower : ∀ v ∈ K, c_low * n₂ v ^ 2 ≤ S_D v v)
    (hSD : ∀ v ∈ K, S_D v v ≤ C_s * (h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2))
    (hInterp : ∀ v ∈ K, ∃ p : V,
      n₁ v ≤ n₁ (v - p) + n₁ p ∧ n₁ (v - p) ≤ C_a * h * n₂ v ∧
        n₁ p ≤ C_inv * h⁻¹ * n₀ p ∧ n₀ p ≤ C_st * n₀ v)
    (hPoincare : ∀ v ∈ K, h⁻¹ ^ 2 * n₀ v ≤ C_P2 * n₂ v) :
    ∀ v ∈ K,
      c_low * n₂ v ^ 2 ≤ S_D v v ∧
        S_D v v ≤
          C_s * (C_P2 ^ 2 + 2 * C_a ^ 2 + 2 * (C_inv * C_st * C_P2) ^ 2 + 1) * n₂ v ^ 2 :=
  fun v hv ↦ ⟨hLower v hv,
    dofStab_high_upper_bound hh hC_s hC_inv (hn₀ v hv) (hn₁ v hv)
      (hSD v hv) (hInterp v hv) (hPoincare v hv)⟩

/-- **Abstract `S_curl` kernel upper bound**: from the scaling `S_curl v v ≤ c_s2 * h^2 * S_D v v`,
the `S_D` three-level bound, the virtual inverse inequality `n₂ v ≤ C_inv2 * h⁻¹ * n₁ v`, and
`H^1`-Poincaré `h⁻¹ * n₀ v ≤ C_P1 * n₁ v`, deduce
`S_curl v v ≤ c_s2 * C_s * (C_P1^2 + 1 + C_inv2^2) * n₁ v ^ 2` with mesh-independent constant. -/
theorem dofStab_curl_upper_bound {S_D S_curl : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {n₀ n₁ n₂ : V → ℝ}
    {h c_s2 C_s C_inv2 C_P1 : ℝ} (hh : 0 < h) (hc_s2 : 0 ≤ c_s2) (hC_s : 0 ≤ C_s)
    {v : V} (hn₀_nonneg : 0 ≤ n₀ v) (hn₂_nonneg : 0 ≤ n₂ v)
    (hScale : S_curl v v ≤ c_s2 * h ^ 2 * S_D v v)
    (hSD : S_D v v ≤ C_s * (h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2))
    (hInv2 : n₂ v ≤ C_inv2 * h⁻¹ * n₁ v)
    (hPoincare1 : h⁻¹ * n₀ v ≤ C_P1 * n₁ v) :
    S_curl v v ≤ c_s2 * C_s * (C_P1 ^ 2 + 1 + C_inv2 ^ 2) * n₁ v ^ 2 := by
  have hP1_sq : h⁻¹ ^ 2 * n₀ v ^ 2 ≤ C_P1 ^ 2 * n₁ v ^ 2 := by
    have h0 : 0 ≤ h⁻¹ * n₀ v := mul_nonneg (inv_nonneg.mpr hh.le) hn₀_nonneg
    calc
      h⁻¹ ^ 2 * n₀ v ^ 2 = (h⁻¹ * n₀ v) ^ 2 := by ring
      _ ≤ (C_P1 * n₁ v) ^ 2 := by nlinarith
      _ = C_P1 ^ 2 * n₁ v ^ 2 := by ring
  have hInv2_sq : h ^ 2 * n₂ v ^ 2 ≤ C_inv2 ^ 2 * n₁ v ^ 2 := by
    have h0 : 0 ≤ h * n₂ v := mul_nonneg hh.le hn₂_nonneg
    have hmul : h * n₂ v ≤ C_inv2 * n₁ v := by
      calc
        h * n₂ v ≤ h * (C_inv2 * h⁻¹ * n₁ v) := mul_le_mul_of_nonneg_left hInv2 hh.le
        _ = C_inv2 * (h * h⁻¹) * n₁ v := by ring
        _ = C_inv2 * n₁ v := by rw [mul_inv_cancel₀ hh.ne', mul_one]
    calc
      h ^ 2 * n₂ v ^ 2 = (h * n₂ v) ^ 2 := by ring
      _ ≤ (C_inv2 * n₁ v) ^ 2 := by nlinarith
      _ = C_inv2 ^ 2 * n₁ v ^ 2 := by ring
  have hinner : h ^ 2 * (h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2) ≤
      (C_P1 ^ 2 + 1 + C_inv2 ^ 2) * n₁ v ^ 2 := by
    have hid1 : h ^ 2 * (h⁻¹ ^ 4 * n₀ v ^ 2) = h⁻¹ ^ 2 * n₀ v ^ 2 := by
      calc
        h ^ 2 * (h⁻¹ ^ 4 * n₀ v ^ 2) = (h * h⁻¹) ^ 2 * (h⁻¹ ^ 2 * n₀ v ^ 2) := by ring
        _ = h⁻¹ ^ 2 * n₀ v ^ 2 := by rw [mul_inv_cancel₀ hh.ne', one_pow, one_mul]
    have hid2 : h ^ 2 * (h⁻¹ ^ 2 * n₁ v ^ 2) = n₁ v ^ 2 := by
      calc
        h ^ 2 * (h⁻¹ ^ 2 * n₁ v ^ 2) = (h * h⁻¹) ^ 2 * n₁ v ^ 2 := by ring
        _ = n₁ v ^ 2 := by rw [mul_inv_cancel₀ hh.ne', one_pow, one_mul]
    rw [mul_add, mul_add, hid1, hid2]
    linarith
  calc
    S_curl v v ≤ c_s2 * h ^ 2 * S_D v v := hScale
    _ ≤ c_s2 * h ^ 2 * (C_s * (h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2)) :=
        mul_le_mul_of_nonneg_left hSD (mul_nonneg hc_s2 (sq_nonneg h))
    _ = c_s2 * C_s * (h ^ 2 * (h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2)) := by ring
    _ ≤ c_s2 * C_s * ((C_P1 ^ 2 + 1 + C_inv2 ^ 2) * n₁ v ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg hc_s2 hC_s)
    _ = c_s2 * C_s * (C_P1 ^ 2 + 1 + C_inv2 ^ 2) * n₁ v ^ 2 := by ring

/-- **Abstract `S_curl` kernel lower bound**: from `c_s1 * h^2 * S_D v v ≤ S_curl v v`, the `S_D`
lower bound `c_low * n₂ v ^ 2 ≤ S_D v v`, and the gradient Poincaré inequality
`h⁻¹ * n₁ v ≤ C_Pg * n₂ v` (with `C_Pg > 0`), deduce
`(c_s1 * c_low / C_Pg ^ 2) * n₁ v ^ 2 ≤ S_curl v v`. -/
theorem dofStab_curl_lower_bound {S_D S_curl : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {n₁ n₂ : V → ℝ}
    {h c_s1 c_low C_Pg : ℝ} (hh : 0 < h) (hc_s1 : 0 ≤ c_s1) (hc_low : 0 ≤ c_low)
    (hC_Pg : 0 < C_Pg) {v : V} (hn₁_nonneg : 0 ≤ n₁ v)
    (hScale : c_s1 * h ^ 2 * S_D v v ≤ S_curl v v)
    (hLower : c_low * n₂ v ^ 2 ≤ S_D v v)
    (hGradPoincare : h⁻¹ * n₁ v ≤ C_Pg * n₂ v) :
    (c_s1 * c_low / C_Pg ^ 2) * n₁ v ^ 2 ≤ S_curl v v := by
  have h1 : h⁻¹ ^ 2 * n₁ v ^ 2 ≤ C_Pg ^ 2 * n₂ v ^ 2 := by
    have h0 : 0 ≤ h⁻¹ * n₁ v := mul_nonneg (inv_nonneg.mpr hh.le) hn₁_nonneg
    calc
      h⁻¹ ^ 2 * n₁ v ^ 2 = (h⁻¹ * n₁ v) ^ 2 := by ring
      _ ≤ (C_Pg * n₂ v) ^ 2 := by nlinarith
      _ = C_Pg ^ 2 * n₂ v ^ 2 := by ring
  have h2 : n₁ v ^ 2 ≤ C_Pg ^ 2 * h ^ 2 * n₂ v ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
    calc
      n₁ v ^ 2 = (h * h⁻¹) ^ 2 * n₁ v ^ 2 := by rw [mul_inv_cancel₀ hh.ne', one_pow, one_mul]
      _ = h ^ 2 * (h⁻¹ ^ 2 * n₁ v ^ 2) := by ring
      _ ≤ h ^ 2 * (C_Pg ^ 2 * n₂ v ^ 2) := hmul
      _ = C_Pg ^ 2 * h ^ 2 * n₂ v ^ 2 := by ring
  have h3 : (1 / C_Pg ^ 2) * n₁ v ^ 2 ≤ h ^ 2 * n₂ v ^ 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hC_Pg)]
    linarith
  calc
    (c_s1 * c_low / C_Pg ^ 2) * n₁ v ^ 2
      = c_s1 * c_low * ((1 / C_Pg ^ 2) * n₁ v ^ 2) := by ring
    _ ≤ c_s1 * c_low * (h ^ 2 * n₂ v ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hc_s1 hc_low)
    _ = c_s1 * h ^ 2 * (c_low * n₂ v ^ 2) := by ring
    _ ≤ c_s1 * h ^ 2 * S_D v v :=
        mul_le_mul_of_nonneg_left hLower (mul_nonneg hc_s1 (sq_nonneg h))
    _ ≤ S_curl v v := hScale

/-- **Combined `S_curl` kernel spectral equivalence** on a subspace `K` (e.g., `ker Π`):
`(c_s1 * c_low / C_Pg ^ 2) * n₁ v ^ 2 ≤ S_curl v v ≤`
`c_s2 * C_s * (C_P1 ^ 2 + 1 + C_inv2 ^ 2) * n₁ v ^ 2`. -/
theorem dofStab_curl_equiv {S_D S_curl : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {n₀ n₁ n₂ : V → ℝ}
    {K : Submodule ℝ V} {h c_s1 c_s2 c_low C_s C_inv2 C_P1 C_Pg : ℝ}
    (hh : 0 < h) (hc_s1 : 0 ≤ c_s1) (hc_s2 : 0 ≤ c_s2) (hc_low : 0 ≤ c_low)
    (hC_s : 0 ≤ C_s) (hC_Pg : 0 < C_Pg)
    (hn₀ : ∀ v ∈ K, 0 ≤ n₀ v) (hn₁ : ∀ v ∈ K, 0 ≤ n₁ v) (hn₂ : ∀ v ∈ K, 0 ≤ n₂ v)
    (hScale : ∀ v ∈ K, c_s1 * h ^ 2 * S_D v v ≤ S_curl v v ∧ S_curl v v ≤ c_s2 * h ^ 2 * S_D v v)
    (hLower : ∀ v ∈ K, c_low * n₂ v ^ 2 ≤ S_D v v)
    (hSD : ∀ v ∈ K, S_D v v ≤ C_s * (h⁻¹ ^ 4 * n₀ v ^ 2 + h⁻¹ ^ 2 * n₁ v ^ 2 + n₂ v ^ 2))
    (hInv2 : ∀ v ∈ K, n₂ v ≤ C_inv2 * h⁻¹ * n₁ v)
    (hPoincare1 : ∀ v ∈ K, h⁻¹ * n₀ v ≤ C_P1 * n₁ v)
    (hGradPoincare : ∀ v ∈ K, h⁻¹ * n₁ v ≤ C_Pg * n₂ v) :
    ∀ v ∈ K,
      (c_s1 * c_low / C_Pg ^ 2) * n₁ v ^ 2 ≤ S_curl v v ∧
        S_curl v v ≤ c_s2 * C_s * (C_P1 ^ 2 + 1 + C_inv2 ^ 2) * n₁ v ^ 2 :=
  fun v hv ↦
    ⟨dofStab_curl_lower_bound hh hc_s1 hc_low hC_Pg (hn₁ v hv) (hScale v hv).1
        (hLower v hv) (hGradPoincare v hv),
      dofStab_curl_upper_bound hh hc_s2 hC_s (hn₀ v hv) (hn₂ v hv) (hScale v hv).2
        (hSD v hv) (hInv2 v hv) (hPoincare1 v hv)⟩

end StabilityTransfer

/-! ### 3. Nontrivial Witnesses and Poincaré Sharpness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Coordinate evaluation DOF family on `EuclideanSpace ℝ (Fin 2)`. -/
def planeDof : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :=
  fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

/-- Definitional unfolding of `PaperLib.VirtualElement.planeDof`. -/
theorem planeDof_def (i : Fin 2) :
    planeDof i = (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap := by
  rfl

@[simp, grind =]
theorem planeDof_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    planeDof i v = v i := by
  rfl

/-- Concrete evaluation of `PaperLib.VirtualElement.dofStabForm` on
`EuclideanSpace ℝ (Fin 2)`:
`PaperLib.VirtualElement.dofStabForm w PaperLib.VirtualElement.planeDof u v` equals
`w * (u 0 * v 0 + u 1 * v 1)`. -/
theorem planeDofStab_apply (w : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    dofStabForm w planeDof u v = w * (u 0 * v 0 + u 1 * v 1) := by
  simp [dofStabForm_apply, Fin.sum_univ_two]

/-- Concrete scaling witness for `PaperLib.VirtualElement.dofStabForm` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planeDofStab_scale (ρ h w : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    dofStabForm (ρ * h ^ 2 * w) planeDof u v = (ρ * h ^ 2) * dofStabForm w planeDof u v :=
  dofStabForm_scale ρ h w planeDof u v

/-- Unit-weight Euclidean DOF stabilization bilinear form on `EuclideanSpace ℝ (Fin 2)`. -/
def planeNormSqBilin :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  dofStabForm 1 planeDof

/-- Definitional unfolding of `PaperLib.VirtualElement.planeNormSqBilin`. -/
theorem planeNormSqBilin_def : planeNormSqBilin = dofStabForm 1 planeDof := by
  rfl

@[simp, grind =]
theorem planeNormSqBilin_self (v : EuclideanSpace ℝ (Fin 2)) :
    planeNormSqBilin v v = ‖v‖ ^ 2 := by
  rw [planeNormSqBilin_def, planeDofStab_apply, one_mul, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  ring

/-- Concrete `[Nontrivial]` witness for `PaperLib.VirtualElement.dofStab_high_equiv` on
`EuclideanSpace ℝ (Fin 2)` with scaled seminorms `n₀ v = h^2 ‖v‖`, `n₁ v = h ‖v‖`,
`n₂ v = ‖v‖`, and `S_D = PaperLib.VirtualElement.planeNormSqBilin`. -/
theorem planeStabD_equiv {h : ℝ} (hh : 0 < h) (v : EuclideanSpace ℝ (Fin 2)) :
    1 * (‖v‖ ^ 2) ≤ planeNormSqBilin v v ∧
      planeNormSqBilin v v ≤
        1 * (1 ^ 2 + 2 * 1 ^ 2 + 2 * (0 * 1 * 1) ^ 2 + 1) * (‖v‖ ^ 2) := by
  refine dofStab_high_equiv (K := ⊤) hh zero_le_one (le_refl (0 : ℝ))
    (fun x _ ↦ mul_nonneg (sq_nonneg h) (norm_nonneg x))
    (fun x _ ↦ mul_nonneg hh.le (norm_nonneg x))
    (fun x _ ↦ by rw [planeNormSqBilin_self, one_mul])
    (fun x _ ↦ ?_)
    (fun x _ ↦ ⟨0, ?_, ?_, ?_, ?_⟩)
    (fun x _ ↦ ?_) v trivial
  · rw [planeNormSqBilin_self, one_mul]
    have h0 : h⁻¹ ^ 4 * (h ^ 2 * ‖x‖) ^ 2 = ‖x‖ ^ 2 := by
      calc
        h⁻¹ ^ 4 * (h ^ 2 * ‖x‖) ^ 2 = (h⁻¹ * h) ^ 4 * ‖x‖ ^ 2 := by ring
        _ = ‖x‖ ^ 2 := by rw [inv_mul_cancel₀ hh.ne', one_pow, one_mul]
    have h1 : h⁻¹ ^ 2 * (h * ‖x‖) ^ 2 = ‖x‖ ^ 2 := by
      calc
        h⁻¹ ^ 2 * (h * ‖x‖) ^ 2 = (h⁻¹ * h) ^ 2 * ‖x‖ ^ 2 := by ring
        _ = ‖x‖ ^ 2 := by rw [inv_mul_cancel₀ hh.ne', one_pow, one_mul]
    rw [h0, h1]
    nlinarith [sq_nonneg ‖x‖]
  · simp
  · simp
  · simp
  · simp [mul_nonneg (sq_nonneg h) (norm_nonneg x)]
  · exact le_of_eq <| calc
      h⁻¹ ^ 2 * (h ^ 2 * ‖x‖) = (h⁻¹ * h) ^ 2 * ‖x‖ := by ring
      _ = 1 * ‖x‖ := by rw [inv_mul_cancel₀ hh.ne', one_pow]

/-- Concrete `[Nontrivial]` witness for `PaperLib.VirtualElement.dofStab_curl_equiv` on
`EuclideanSpace ℝ (Fin 2)` with `S_D = PaperLib.VirtualElement.planeNormSqBilin` and
`S_curl = h^2 • PaperLib.VirtualElement.planeNormSqBilin`. -/
theorem planeStabCurl_equiv {h : ℝ} (hh : 0 < h) (v : EuclideanSpace ℝ (Fin 2)) :
    (1 * 1 / 1 ^ 2) * (h * ‖v‖) ^ 2 ≤ (h ^ 2 • planeNormSqBilin) v v ∧
      (h ^ 2 • planeNormSqBilin) v v ≤ 1 * 1 * (1 ^ 2 + 1 + 1 ^ 2) * (h * ‖v‖) ^ 2 := by
  refine dofStab_curl_equiv (K := ⊤) hh zero_le_one zero_le_one zero_le_one zero_le_one zero_lt_one
    (fun x _ ↦ mul_nonneg (sq_nonneg h) (norm_nonneg x))
    (fun x _ ↦ mul_nonneg hh.le (norm_nonneg x))
    (fun x _ ↦ norm_nonneg x)
    (fun x _ ↦ by
      change 1 * h ^ 2 * planeNormSqBilin x x ≤ h ^ 2 * planeNormSqBilin x x ∧
        h ^ 2 * planeNormSqBilin x x ≤ 1 * h ^ 2 * planeNormSqBilin x x
      rw [one_mul]
      exact ⟨le_rfl, le_rfl⟩)
    (fun x _ ↦ by rw [planeNormSqBilin_self, one_mul])
    (fun x _ ↦ ?_)
    (fun x _ ↦ ?_)
    (fun x _ ↦ ?_)
    (fun x _ ↦ ?_) v trivial
  · rw [planeNormSqBilin_self, one_mul]
    have h0 : h⁻¹ ^ 4 * (h ^ 2 * ‖x‖) ^ 2 = ‖x‖ ^ 2 := by
      calc
        h⁻¹ ^ 4 * (h ^ 2 * ‖x‖) ^ 2 = (h⁻¹ * h) ^ 4 * ‖x‖ ^ 2 := by ring
        _ = ‖x‖ ^ 2 := by rw [inv_mul_cancel₀ hh.ne', one_pow, one_mul]
    have h1 : h⁻¹ ^ 2 * (h * ‖x‖) ^ 2 = ‖x‖ ^ 2 := by
      calc
        h⁻¹ ^ 2 * (h * ‖x‖) ^ 2 = (h⁻¹ * h) ^ 2 * ‖x‖ ^ 2 := by ring
        _ = ‖x‖ ^ 2 := by rw [inv_mul_cancel₀ hh.ne', one_pow, one_mul]
    rw [h0, h1]
    nlinarith [sq_nonneg ‖x‖]
  · exact le_of_eq <| calc
      ‖x‖ = 1 * (h⁻¹ * h) * ‖x‖ := by rw [inv_mul_cancel₀ hh.ne', mul_one, one_mul]
      _ = 1 * h⁻¹ * (h * ‖x‖) := by ring
  · exact le_of_eq <| calc
      h⁻¹ * (h ^ 2 * ‖x‖) = (h⁻¹ * h) * (h * ‖x‖) := by ring
      _ = 1 * (h * ‖x‖) := by rw [inv_mul_cancel₀ hh.ne', one_mul]
  · exact le_of_eq <| calc
      h⁻¹ * (h * ‖x‖) = (h⁻¹ * h) * ‖x‖ := by ring
      _ = 1 * ‖x‖ := by rw [inv_mul_cancel₀ hh.ne', one_mul]

/-- **Sharpness witness without Poincaré control**: if `n₀` is nonzero on a vector `v ≠ 0`
while `n₁ v = n₂ v = 0` (e.g., an unprojected nonzero constant mode outside `ker Π`), then
`S_D v v = ‖v‖^2 > 0` violates any upper bound `S_D v v ≤ C * n₂ v ^ 2`. -/
theorem not_dofStab_high_upper_without_poincare (C : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ¬ planeNormSqBilin v v ≤ C * (0 : ℝ) ^ 2 := by
  refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
  rw [planeNormSqBilin_self]
  norm_num

end Witnesses

end PaperLib.VirtualElement

end
