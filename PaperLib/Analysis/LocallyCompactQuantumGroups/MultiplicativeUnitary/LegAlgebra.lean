module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Slice
public import PaperLib.Analysis.LocallyCompactQuantumGroups.MultiplicativeUnitary.Basic

/-!
# Dual Banach Leg-Slice Algebras of a Multiplicative Unitary

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) and a Hilbert space `H`, this module develops the
right- and left-leg normal slice spans $\mathcal{S}_R(W)$ and $\mathcal{S}_L(W)$, their
operator-norm closures $A_R(W)$ and $A_L(W)$, dual-flip adjoint symmetries, coupled two-leg slices
$\rho_{\Xi, \mathrm{H}}(T)$ and $\lambda_{\Xi, \mathrm{H}}(T)$, exact slice multiplication
formulas for multiplicative unitaries, and the closed non-unital Banach leg subalgebras
`rightLegBanachAlgebra` and `leftLegBanachAlgebra` with completeness instances.

## Main declarations

* `HilbertTensor.rightLegSpan`, `HilbertTensor.leftLegSpan`, `HilbertTensor.rightLegClosure`,
  `HilbertTensor.leftLegClosure`: right- and left-leg slice subspaces and their operator-norm
  closures, together with finite-dimensional coincidence `rightLegClosure_eq_rightLegSpan` and
  `leftLegClosure_eq_leftLegSpan`.
* `HilbertTensor.leftSlice_dualFlip`, `HilbertTensor.rightSlice_dualFlip`,
  `HilbertTensor.mem_rightLegSpan_dualFlip_iff`, `HilbertTensor.mem_leftLegSpan_dualFlip_iff`,
  `HilbertTensor.mem_rightLegClosure_dualFlip_iff`,
  `HilbertTensor.mem_leftLegClosure_dualFlip_iff`: dual-flip adjoint symmetries intertwining the
  right- and left-leg slice spaces and closures.
* `HilbertTensor.coupledRightSlice`, `HilbertTensor.coupledLeftSlice`,
  `HilbertTensor.norm_coupledRightSlice_le`, `HilbertTensor.norm_coupledLeftSlice_le`,
  `HilbertTensor.coupledRightSlice_tmul`, `HilbertTensor.coupledLeftSlice_tmul`,
  `HilbertTensor.coupledRightSlice_mem_rightLegClosure`,
  `HilbertTensor.coupledLeftSlice_mem_leftLegClosure`: coupled two-leg slices, norm bounds, pure
  tensor reduction, and membership in the norm closures.
* `HilbertTensor.leftSlice_mul_leftSlice`, `HilbertTensor.rightSlice_mul_rightSlice`,
  `HilbertTensor.mul_mem_rightLegClosure`, `HilbertTensor.mul_mem_leftLegClosure`,
  `HilbertTensor.rightLegBanachAlgebra`, `HilbertTensor.leftLegBanachAlgebra`,
  `HilbertTensor.instCompleteSpaceRightLegBanachAlgebra`,
  `HilbertTensor.instCompleteSpaceLeftLegBanachAlgebra`: exact slice multiplication identities,
  multiplicative closure, and bundled complete non-unital Banach leg subalgebras.
-/

public section

namespace HilbertTensor

/-! ### Leg-slice spans, coupled two-leg slices, exact multiplication, and Banach leg algebras -/

section SubalgebraClosureHelpers
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
private theorem mem_closure_of_bilinear_bound
    (f : HilbertTensor 𝕜 H H → HilbertTensor 𝕜 H H → (H →L[𝕜] H))
    (K : Submodule 𝕜 (H →L[𝕜] H)) (hK : IsClosed (K : Set (H →L[𝕜] H))) (C : ℝ)
    (hbound : ∀ Ξ Η, ‖f Ξ Η‖ ≤ C * ‖Ξ‖ * ‖Η‖)
    (hz_l : ∀ Η, f 0 Η = 0) (ha_l : ∀ Ξ₁ Ξ₂ Η, f (Ξ₁ + Ξ₂) Η = f Ξ₁ Η + f Ξ₂ Η)
    (hs_l : ∀ (c : 𝕜) Ξ Η, f (c • Ξ) Η = star c • f Ξ Η)
    (hz_r : ∀ Ξ, f Ξ 0 = 0) (ha_r : ∀ Ξ Η₁ Η₂, f Ξ (Η₁ + Η₂) = f Ξ Η₁ + f Ξ Η₂)
    (hs_r : ∀ (c : 𝕜) Ξ Η, f Ξ (c • Η) = c • f Ξ Η)
    (htmul : ∀ a b c d : H, f (tmul 𝕜 a b) (tmul 𝕜 c d) ∈ K) (Ξ Η : HilbertTensor 𝕜 H H) :
    f Ξ Η ∈ K := by
  let P : Submodule 𝕜 (HilbertTensor 𝕜 H H) :=
    Submodule.span 𝕜 {z : HilbertTensor 𝕜 H H | ∃ a b : H, tmul 𝕜 a b = z}
  have hcont_r : ∀ u, Continuous fun v ↦ f u v := fun u ↦
    (LipschitzWith.of_dist_le' (K := C * ‖u‖) fun v₁ v₂ ↦ by
      have hneg : f u (-v₂) = -f u v₂ := by simpa [neg_one_smul] using hs_r (-1 : 𝕜) u v₂
      rw [dist_eq_norm, dist_eq_norm, sub_eq_add_neg, ← hneg, ← ha_r, ← sub_eq_add_neg]
      exact hbound u (v₁ - v₂)).continuous
  have hcont_l : ∀ v, Continuous fun u ↦ f u v := fun v ↦
    (LipschitzWith.of_dist_le' (K := C * ‖v‖) fun u₁ u₂ ↦ by
      have hneg : f (-u₂) v = -f u₂ v := by
        have h1 := hs_l (-1 : 𝕜) u₂ v
        rwa [neg_one_smul, star_neg, star_one, neg_one_smul] at h1
      rw [dist_eq_norm, dist_eq_norm, sub_eq_add_neg, ← hneg, ← ha_l, ← sub_eq_add_neg,
        mul_right_comm]
      exact hbound (u₁ - u₂) v).continuous
  have hpure_P : ∀ (a b : H), ∀ v ∈ P, f (tmul 𝕜 a b) v ∈ K := fun a b v hv ↦
    Submodule.span_induction (fun _ ⟨c, d, h⟩ ↦ h ▸ htmul a b c d)
      (by rw [hz_r]; exact K.zero_mem) (fun _ _ _ _ h₁ h₂ ↦ by rw [ha_r]; exact K.add_mem h₁ h₂)
      (fun c _ _ h₁ ↦ by rw [hs_r]; exact K.smul_mem c h₁) hv
  have hP_P : ∀ u ∈ P, ∀ v ∈ P, f u v ∈ K := fun u hu v hv ↦
    Submodule.span_induction (fun _ ⟨a, b, h⟩ ↦ h ▸ hpure_P a b v hv)
      (by rw [hz_l]; exact K.zero_mem) (fun _ _ _ _ h₁ h₂ ↦ by rw [ha_l]; exact K.add_mem h₁ h₂)
      (fun c _ _ h₁ ↦ by rw [hs_l]; exact K.smul_mem (star c) h₁) hu
  have hP_all : ∀ u ∈ P, ∀ v, f u v ∈ K := fun u hu ↦
    Dense.induction dense_span_tmul (P := fun w ↦ f u w ∈ (K : Set (H →L[𝕜] H)))
      (hP_P u hu) (hK.preimage (hcont_r u))
  exact Dense.induction dense_span_tmul (P := fun u ↦ f u Η ∈ (K : Set (H →L[𝕜] H)))
    (fun u hu ↦ hP_all u hu Η) (hK.preimage (hcont_l Η)) Ξ

private theorem closure_mul_mem_of_gen_mul_mem {g : Set (H →L[𝕜] H)} {S K : Submodule 𝕜 (H →L[𝕜] H)}
    (hS : S = Submodule.span 𝕜 g) (hK : K = S.topologicalClosure)
    (hgen : ∀ x ∈ g, ∀ y ∈ g, x * y ∈ K) {a b : H →L[𝕜] H} (ha : a ∈ K) (hb : b ∈ K) :
    a * b ∈ K := by
  have hclosed : IsClosed (K : Set (H →L[𝕜] H)) := hK ▸ Submodule.isClosed_topologicalClosure S
  have hdense : ∀ x ∈ K, x ∈ closure (S : Set (H →L[𝕜] H)) := fun x hx ↦ by
    rwa [hK, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  have hgen_S : ∀ x ∈ g, ∀ y ∈ S, x * y ∈ K := fun x hx y hy ↦ by
    rw [hS] at hy; exact Submodule.span_induction (hgen x hx) (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact K.add_mem hu hv)
      (fun c _ _ hu ↦ by rw [mul_smul_comm]; exact K.smul_mem c hu) hy
  have hS_S : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ K := fun x hx y hy ↦ by
    rw [hS] at hx; exact Submodule.span_induction (fun z hz ↦ hgen_S z hz y hy) (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact K.add_mem hu hv)
      (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact K.smul_mem c hu) hx
  have hS_K : ∀ x ∈ S, ∀ y ∈ K, x * y ∈ K := fun x hx y hy ↦ by
    have hm : x * y ∈ closure (K : Set (H →L[𝕜] H)) :=
      map_mem_closure (f := fun z ↦ x * z) (continuous_const_mul x) (hdense y hy) fun z hz ↦
        SetLike.mem_coe.mpr (hS_S x hx z (SetLike.mem_coe.mp hz))
    rwa [hclosed.closure_eq, SetLike.mem_coe] at hm
  have hm : a * b ∈ closure (K : Set (H →L[𝕜] H)) :=
    map_mem_closure (f := fun z ↦ z * b) (continuous_mul_const b) (hdense a ha) fun z hz ↦
      SetLike.mem_coe.mpr (hS_K z (SetLike.mem_coe.mp hz) b hb)
  rwa [hclosed.closure_eq, SetLike.mem_coe] at hm
end SubalgebraClosureHelpers

section LegSliceAlgebras
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
/-- Right-leg slice subspace $\mathcal{S}_R(W) = \mathrm{span}_{\mathbb{K}}
\{(\omega_{\xi, \eta} \otimes \mathrm{id}_H)(W) : \xi, \eta \in H\}$. -/
noncomputable def rightLegSpan (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    Submodule 𝕜 (H →L[𝕜] H) := Submodule.span 𝕜 {x | ∃ ξ η : H, leftSlice ξ η W = x}

/-- Definitional unfolding of `HilbertTensor.rightLegSpan`. -/
theorem rightLegSpan_def (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    rightLegSpan W = Submodule.span 𝕜 {x | ∃ ξ η : H, leftSlice ξ η W = x} := by rfl

/-- Left-leg slice subspace $\mathcal{S}_L(W) = \mathrm{span}_{\mathbb{K}}
\{(\mathrm{id}_H \otimes \omega_{u, v})(W) : u, v \in H\}$. -/
noncomputable def leftLegSpan (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    Submodule 𝕜 (H →L[𝕜] H) := Submodule.span 𝕜 {y | ∃ u v : H, rightSlice u v W = y}

/-- Definitional unfolding of `HilbertTensor.leftLegSpan`. -/
theorem leftLegSpan_def (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leftLegSpan W = Submodule.span 𝕜 {y | ∃ u v : H, rightSlice u v W = y} := by rfl

/-- Operator-norm closure $A_R(W) = \overline{\mathcal{S}_R(W)}^{\|\cdot\|}$ of the right-leg slice
subspace. -/
noncomputable def rightLegClosure (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    Submodule 𝕜 (H →L[𝕜] H) := (rightLegSpan W).topologicalClosure

/-- Definitional unfolding of `HilbertTensor.rightLegClosure`. -/
theorem rightLegClosure_def (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    rightLegClosure W = (rightLegSpan W).topologicalClosure := by rfl

/-- Operator-norm closure $A_L(W) = \overline{\mathcal{S}_L(W)}^{\|\cdot\|}$ of the left-leg slice
subspace. -/
noncomputable def leftLegClosure (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    Submodule 𝕜 (H →L[𝕜] H) := (leftLegSpan W).topologicalClosure

/-- Definitional unfolding of `HilbertTensor.leftLegClosure`. -/
theorem leftLegClosure_def (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leftLegClosure W = (leftLegSpan W).topologicalClosure := by rfl

/-- Every left-leg slice `leftSlice ξ η W` belongs to `rightLegSpan W`. -/
theorem leftSlice_mem_rightLegSpan (ξ η : H) (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leftSlice ξ η W ∈ rightLegSpan W := Submodule.subset_span ⟨ξ, η, rfl⟩

/-- Every right-leg slice `rightSlice u v W` belongs to `leftLegSpan W`. -/
theorem rightSlice_mem_leftLegSpan (u v : H) (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    rightSlice u v W ∈ leftLegSpan W := Submodule.subset_span ⟨u, v, rfl⟩

/-- Inclusion `rightLegSpan W ≤ rightLegClosure W` into the operator-norm closure. -/
theorem rightLegSpan_le_rightLegClosure (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    rightLegSpan W ≤ rightLegClosure W := Submodule.le_topologicalClosure _

/-- Inclusion `leftLegSpan W ≤ leftLegClosure W` into the operator-norm closure. -/
theorem leftLegSpan_le_leftLegClosure (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leftLegSpan W ≤ leftLegClosure W := Submodule.le_topologicalClosure _

/-- Every left-leg slice `leftSlice ξ η W` belongs to `rightLegClosure W`. -/
theorem leftSlice_mem_rightLegClosure (ξ η : H)
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : leftSlice ξ η W ∈ rightLegClosure W :=
  rightLegSpan_le_rightLegClosure W (leftSlice_mem_rightLegSpan ξ η W)

/-- Every right-leg slice `rightSlice u v W` belongs to `leftLegClosure W`. -/
theorem rightSlice_mem_leftLegClosure (u v : H)
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : rightSlice u v W ∈ leftLegClosure W :=
  leftLegSpan_le_leftLegClosure W (rightSlice_mem_leftLegSpan u v W)

/-- `rightLegClosure W` is norm-closed in `H →L[𝕜] H`. -/
theorem isClosed_rightLegClosure (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    IsClosed (rightLegClosure W : Set (H →L[𝕜] H)) := Submodule.isClosed_topologicalClosure _

/-- `leftLegClosure W` is norm-closed in `H →L[𝕜] H`. -/
theorem isClosed_leftLegClosure (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    IsClosed (leftLegClosure W : Set (H →L[𝕜] H)) := Submodule.isClosed_topologicalClosure _

/-- When $H$ is finite-dimensional, $A_R(W)$ coincides with the algebraic slice span
$\mathcal{S}_R(W)$. -/
theorem rightLegClosure_eq_rightLegSpan [FiniteDimensional 𝕜 H]
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : rightLegClosure W = rightLegSpan W :=
  SetLike.coe_injective <| by rw [rightLegClosure_def, Submodule.topologicalClosure_coe,
    (Submodule.isClosed_of_finiteDimensional (rightLegSpan W)).closure_eq]

/-- When $H$ is finite-dimensional, $A_L(W)$ coincides with the algebraic slice span
$\mathcal{S}_L(W)$. -/
theorem leftLegClosure_eq_leftLegSpan [FiniteDimensional 𝕜 H]
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : leftLegClosure W = leftLegSpan W :=
  SetLike.coe_injective <| by rw [leftLegClosure_def, Submodule.topologicalClosure_coe,
    (Submodule.isClosed_of_finiteDimensional (leftLegSpan W)).closure_eq]

/-- Adjoint duality between left slices of `dualFlip W` and right slices of `W`. -/
@[simp, grind =] theorem leftSlice_dualFlip (ξ η : H)
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leftSlice ξ η (dualFlip W) = (rightSlice η ξ W).adjoint := by
  rw [dualFlip_def, leftSlice_conj_commIsometry, adjoint_rightSlice]

/-- Adjoint duality between right slices of `dualFlip W` and left slices of `W`. -/
@[simp, grind =] theorem rightSlice_dualFlip (u v : H)
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    rightSlice u v (dualFlip W) = (leftSlice v u W).adjoint := by
  rw [← ContinuousLinearMap.adjoint_adjoint (rightSlice u v (dualFlip W)),
    ← leftSlice_dualFlip v u (dualFlip W), dualFlip_dualFlip]

private theorem star_mem_span_of_mem_span {S T : Submodule 𝕜 (H →L[𝕜] H)} {g : Set (H →L[𝕜] H)}
    (hS : S = Submodule.span 𝕜 g) (hg : ∀ y ∈ g, star y ∈ T) {x : H →L[𝕜] H} (hx : x ∈ S) :
    star x ∈ T := by
  rw [hS] at hx; exact Submodule.span_induction hg (by simp)
    (fun a b _ _ ha hb ↦ by rw [star_add]; exact T.add_mem ha hb)
    (fun c a _ ha ↦ by rw [star_smul]; exact T.smul_mem (star c) ha) hx

/-- Adjoint duality $\mathcal{S}_R(\widehat{W}) = \{x^* : x \in \mathcal{S}_L(W)\}$. -/
@[simp, grind =] theorem mem_rightLegSpan_dualFlip_iff
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} {x : H →L[𝕜] H} :
    x ∈ rightLegSpan (dualFlip W) ↔ star x ∈ leftLegSpan W := by
  refine ⟨star_mem_span_of_mem_span (rightLegSpan_def (dualFlip W)) fun _ ⟨ξ, η, h⟩ ↦ ?_,
    fun h ↦ ?_⟩
  · subst h; rw [leftSlice_dualFlip, ← ContinuousLinearMap.star_eq_adjoint, star_star]
    exact rightSlice_mem_leftLegSpan η ξ W
  · have h' : star x ∈ leftLegSpan (dualFlip (dualFlip W)) := by rwa [dualFlip_dualFlip]
    simpa only [star_star] using
      star_mem_span_of_mem_span (leftLegSpan_def (dualFlip (dualFlip W))) (fun _ ⟨u, v, hy⟩ ↦ by
        subst hy; rw [rightSlice_dualFlip, ← ContinuousLinearMap.star_eq_adjoint, star_star]
        exact leftSlice_mem_rightLegSpan v u (dualFlip W)) h'

/-- Adjoint duality $\mathcal{S}_L(\widehat{W}) = \{x^* : x \in \mathcal{S}_R(W)\}$. -/
@[simp, grind =] theorem mem_leftLegSpan_dualFlip_iff
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} {x : H →L[𝕜] H} :
    x ∈ leftLegSpan (dualFlip W) ↔ star x ∈ rightLegSpan W := by
  simpa only [dualFlip_dualFlip, star_star] using
    (mem_rightLegSpan_dualFlip_iff (W := dualFlip W) (x := star x)).symm

/-- Adjoint duality $A_R(\widehat{W}) = \{x^* : x \in A_L(W)\}$ on norm closures. -/
@[simp, grind =] theorem mem_rightLegClosure_dualFlip_iff
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} {x : H →L[𝕜] H} :
    x ∈ rightLegClosure (dualFlip W) ↔ star x ∈ leftLegClosure W := by
  rw [rightLegClosure_def, leftLegClosure_def, ← SetLike.mem_coe, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe]
  refine ⟨fun hx ↦ map_mem_closure continuous_star hx fun y hy ↦
      mem_rightLegSpan_dualFlip_iff.mp (SetLike.mem_coe.mp hy), fun hx ↦ ?_⟩
  simpa only [star_star] using (map_mem_closure continuous_star hx fun y hy ↦ SetLike.mem_coe.mpr <|
    mem_rightLegSpan_dualFlip_iff.mpr <| by simpa only [star_star] using SetLike.mem_coe.mp hy :
    star (star x) ∈ closure (rightLegSpan (dualFlip W) : Set (H →L[𝕜] H)))

/-- Adjoint duality $A_L(\widehat{W}) = \{x^* : x \in A_R(W)\}$ on norm closures. -/
@[simp, grind =] theorem mem_leftLegClosure_dualFlip_iff
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} {x : H →L[𝕜] H} :
    x ∈ leftLegClosure (dualFlip W) ↔ star x ∈ rightLegClosure W := by
  simpa only [dualFlip_dualFlip, star_star] using
    (mem_rightLegClosure_dualFlip_iff (W := dualFlip W) (x := star x)).symm

/-- Coupled two-leg right slice $\rho_{\Xi, \mathrm{H}}(T) =
(\omega_{\Xi, \mathrm{H}} \otimes \mathrm{id}_H)(\alpha_{H, H, H}^{-1}\,T_{23}\,\alpha_{H, H, H})
\in \mathcal{B}(H)$. -/
noncomputable def coupledRightSlice (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : H →L[𝕜] H :=
  leftSlice Ξ Η ((assocIsometry 𝕜 H H H).symm.toLinearIsometry.toContinuousLinearMap ∘L
    leg23 H T ∘L (assocIsometry 𝕜 H H H).toLinearIsometry.toContinuousLinearMap)

/-- Definitional unfolding of `HilbertTensor.coupledRightSlice`. -/
theorem coupledRightSlice_def (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice Ξ Η T = leftSlice Ξ Η
      ((assocIsometry 𝕜 H H H).symm.toLinearIsometry.toContinuousLinearMap ∘L
        leg23 H T ∘L (assocIsometry 𝕜 H H H).toLinearIsometry.toContinuousLinearMap) := by rfl

/-- Coupled two-leg left slice $\lambda_{\Xi, \mathrm{H}}(T) =
(\mathrm{id}_H \otimes \omega_{\Xi, \mathrm{H}})(T_{12}) \in \mathcal{B}(H)$. -/
noncomputable def coupledLeftSlice (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : H →L[𝕜] H := rightSlice Ξ Η (leg12 H T)

/-- Definitional unfolding of `HilbertTensor.coupledLeftSlice`. -/
theorem coupledLeftSlice_def (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice Ξ Η T = rightSlice Ξ Η (leg12 H T) := by rfl

/-- Matrix-coefficient characterization of `coupledRightSlice Ξ Η T`. -/
@[simp, grind =] theorem inner_coupledRightSlice_apply (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (z₁ z₂ : H) :
    inner 𝕜 z₁ (coupledRightSlice Ξ Η T z₂) = inner 𝕜 (assocIsometry 𝕜 H H H (tmul 𝕜 Ξ z₁))
      (leg23 H T (assocIsometry 𝕜 H H H (tmul 𝕜 Η z₂))) := by
  rw [coupledRightSlice_def, inner_leftSlice_apply]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← LinearIsometryEquiv.inner_map_map (assocIsometry 𝕜 H H H),
    LinearIsometryEquiv.apply_symm_apply]

/-- Matrix-coefficient characterization of `coupledLeftSlice Ξ Η T`. -/
@[simp, grind =] theorem inner_coupledLeftSlice_apply (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (z₁ z₂ : H) :
    inner 𝕜 z₁ (coupledLeftSlice Ξ Η T z₂) = inner 𝕜 (tmul 𝕜 z₁ Ξ) (leg12 H T (tmul 𝕜 z₂ Η)) := by
  rw [coupledLeftSlice_def, inner_rightSlice_apply]

/-- `coupledRightSlice` vanishes when its first vector argument is `0`. -/
@[simp, grind =] theorem coupledRightSlice_zero_left (Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : coupledRightSlice 0 Η T = 0 :=
  leftSlice_zero_left Η _

/-- `coupledRightSlice` vanishes when its second vector argument is `0`. -/
@[simp, grind =] theorem coupledRightSlice_zero_mid (Ξ : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : coupledRightSlice Ξ 0 T = 0 :=
  leftSlice_zero_mid Ξ _

/-- `coupledRightSlice` vanishes on the zero operator. -/
@[simp, grind =] theorem coupledRightSlice_zero (Ξ Η : HilbertTensor 𝕜 H H) :
    coupledRightSlice Ξ Η (0 : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) = 0 := by
  simp [coupledRightSlice_def]

/-- Additivity of `coupledRightSlice` in its first vector argument. -/
theorem coupledRightSlice_add_left (Ξ₁ Ξ₂ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice (Ξ₁ + Ξ₂) Η T = coupledRightSlice Ξ₁ Η T + coupledRightSlice Ξ₂ Η T :=
  leftSlice_add_left Ξ₁ Ξ₂ Η _

/-- Additivity of `coupledRightSlice` in its second vector argument. -/
theorem coupledRightSlice_add_mid (Ξ Η₁ Η₂ : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice Ξ (Η₁ + Η₂) T = coupledRightSlice Ξ Η₁ T + coupledRightSlice Ξ Η₂ T :=
  leftSlice_add_mid Ξ Η₁ Η₂ _

/-- Additivity of `coupledRightSlice` in its operator argument. -/
theorem coupledRightSlice_add (Ξ Η : HilbertTensor 𝕜 H H)
    (T₁ T₂ : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice Ξ Η (T₁ + T₂) = coupledRightSlice Ξ Η T₁ + coupledRightSlice Ξ Η T₂ := by
  simp [coupledRightSlice_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    leftSlice_add]

/-- Conjugate-linearity of `coupledRightSlice` in its first vector argument. -/
theorem coupledRightSlice_smul_left (c : 𝕜) (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice (c • Ξ) Η T = star c • coupledRightSlice Ξ Η T := leftSlice_smul_left c Ξ Η _

/-- Linearity of `coupledRightSlice` in its second vector argument. -/
theorem coupledRightSlice_smul_mid (c : 𝕜) (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice Ξ (c • Η) T = c • coupledRightSlice Ξ Η T := leftSlice_smul_mid c Ξ Η _

/-- Linearity of `coupledRightSlice` in its operator argument. -/
theorem coupledRightSlice_smul (c : 𝕜) (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice Ξ Η (c • T) = c • coupledRightSlice Ξ Η T := by
  simp [coupledRightSlice_def, leftSlice_smul]

/-- `coupledLeftSlice` vanishes when its first vector argument is `0`. -/
@[simp, grind =] theorem coupledLeftSlice_zero_left (Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : coupledLeftSlice 0 Η T = 0 :=
  rightSlice_zero_left Η _

/-- `coupledLeftSlice` vanishes when its second vector argument is `0`. -/
@[simp, grind =] theorem coupledLeftSlice_zero_mid (Ξ : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : coupledLeftSlice Ξ 0 T = 0 :=
  rightSlice_zero_mid Ξ _

/-- `coupledLeftSlice` vanishes on the zero operator. -/
@[simp, grind =] theorem coupledLeftSlice_zero (Ξ Η : HilbertTensor 𝕜 H H) :
    coupledLeftSlice Ξ Η (0 : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) = 0 := by
  simp [coupledLeftSlice_def]

/-- Additivity of `coupledLeftSlice` in its first vector argument. -/
theorem coupledLeftSlice_add_left (Ξ₁ Ξ₂ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice (Ξ₁ + Ξ₂) Η T = coupledLeftSlice Ξ₁ Η T + coupledLeftSlice Ξ₂ Η T :=
  rightSlice_add_left Ξ₁ Ξ₂ Η _

/-- Additivity of `coupledLeftSlice` in its second vector argument. -/
theorem coupledLeftSlice_add_mid (Ξ Η₁ Η₂ : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice Ξ (Η₁ + Η₂) T = coupledLeftSlice Ξ Η₁ T + coupledLeftSlice Ξ Η₂ T :=
  rightSlice_add_mid Ξ Η₁ Η₂ _

/-- Additivity of `coupledLeftSlice` in its operator argument. -/
theorem coupledLeftSlice_add (Ξ Η : HilbertTensor 𝕜 H H)
    (T₁ T₂ : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice Ξ Η (T₁ + T₂) = coupledLeftSlice Ξ Η T₁ + coupledLeftSlice Ξ Η T₂ := by
  simp [coupledLeftSlice_def, rightSlice_add]

/-- Conjugate-linearity of `coupledLeftSlice` in its first vector argument. -/
theorem coupledLeftSlice_smul_left (c : 𝕜) (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice (c • Ξ) Η T = star c • coupledLeftSlice Ξ Η T := rightSlice_smul_left c Ξ Η _

/-- Linearity of `coupledLeftSlice` in its second vector argument. -/
theorem coupledLeftSlice_smul_mid (c : 𝕜) (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice Ξ (c • Η) T = c • coupledLeftSlice Ξ Η T := rightSlice_smul_mid c Ξ Η _

/-- Linearity of `coupledLeftSlice` in its operator argument. -/
theorem coupledLeftSlice_smul (c : 𝕜) (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice Ξ Η (c • T) = c • coupledLeftSlice Ξ Η T := by
  simp [coupledLeftSlice_def, rightSlice_smul]

/-- Operator-norm bound $\|\rho_{\Xi, \mathrm{H}}(T)\| \le \|T\|\,\|\Xi\|\,\|\mathrm{H}\|$. -/
theorem norm_coupledRightSlice_le (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    ‖coupledRightSlice Ξ Η T‖ ≤ ‖T‖ * ‖Ξ‖ * ‖Η‖ := by
  have hconj : ‖(assocIsometry 𝕜 H H H).symm.toLinearIsometry.toContinuousLinearMap ∘L
      leg23 H T ∘L (assocIsometry 𝕜 H H H).toLinearIsometry.toContinuousLinearMap‖ ≤ ‖T‖ := by
    rw [LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
      LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]; exact norm_leg23_le T
  exact (norm_leftSlice_le Ξ Η _).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconj (norm_nonneg Ξ)) (norm_nonneg Η)

/-- Operator-norm bound $\|\lambda_{\Xi, \mathrm{H}}(T)\| \le \|T\|\,\|\Xi\|\,\|\mathrm{H}\|$. -/
theorem norm_coupledLeftSlice_le (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    ‖coupledLeftSlice Ξ Η T‖ ≤ ‖T‖ * ‖Ξ‖ * ‖Η‖ :=
  (norm_rightSlice_le Ξ Η (leg12 H T)).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_leg12_le T) (norm_nonneg Ξ)) (norm_nonneg Η)

/-- On completed pure tensors, $\rho_{a \mathbin{\widehat{\otimes}} b,\,
c \mathbin{\widehat{\otimes}} d}(T) = \langle a, c \rangle\,(\omega_{b, d} \otimes \mathrm{id}_H)
(T)$. -/
@[simp, grind =] theorem coupledRightSlice_tmul (a b c d : H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice (tmul 𝕜 a b) (tmul 𝕜 c d) T = inner 𝕜 a c • leftSlice b d T := by
  ext z₂; refine ext_inner_left 𝕜 fun z₁ ↦ ?_
  rw [inner_coupledRightSlice_apply, smul_apply, inner_smul_right,
    inner_leftSlice_apply, assocIsometry_tmul, assocIsometry_tmul, leg23_tmul, inner_tmul]

/-- On completed pure tensors, $\lambda_{a \mathbin{\widehat{\otimes}} b,\,
c \mathbin{\widehat{\otimes}} d}(T) = \langle b, d \rangle\,(\mathrm{id}_H \otimes \omega_{a, c})
(T)$. -/
@[simp, grind =] theorem coupledLeftSlice_tmul (a b c d : H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice (tmul 𝕜 a b) (tmul 𝕜 c d) T = inner 𝕜 b d • rightSlice a c T := by
  ext z₂; refine ext_inner_left 𝕜 fun z₁ ↦ ?_
  rw [inner_coupledLeftSlice_apply, smul_apply, inner_smul_right, inner_rightSlice_apply, leg12_def]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, assocIsometry_symm_tmul, mapL_tmul,
    ContinuousLinearMap.id_apply]
  rw [← assocIsometry_tmul z₁ a b, LinearIsometryEquiv.inner_map_map, inner_tmul, mul_comm]

/-- Every coupled two-leg right slice $\rho_{\Xi, \mathrm{H}}(T)$ belongs to $A_R(T)$. -/
theorem coupledRightSlice_mem_rightLegClosure (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice Ξ Η T ∈ rightLegClosure T :=
  mem_closure_of_bilinear_bound (coupledRightSlice · · T) (rightLegClosure T)
    (isClosed_rightLegClosure T) ‖T‖ (norm_coupledRightSlice_le · · T)
    (coupledRightSlice_zero_left · T) (coupledRightSlice_add_left · · · T)
    (coupledRightSlice_smul_left · · · T) (coupledRightSlice_zero_mid · T)
    (coupledRightSlice_add_mid · · · T) (coupledRightSlice_smul_mid · · · T)
    (fun a b c d ↦ coupledRightSlice_tmul a b c d T ▸
      (rightLegClosure T).smul_mem (inner 𝕜 a c) (leftSlice_mem_rightLegClosure b d T)) Ξ Η

/-- Every coupled two-leg left slice $\lambda_{\Xi, \mathrm{H}}(T)$ belongs to $A_L(T)$. -/
theorem coupledLeftSlice_mem_leftLegClosure (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledLeftSlice Ξ Η T ∈ leftLegClosure T :=
  mem_closure_of_bilinear_bound (coupledLeftSlice · · T) (leftLegClosure T)
    (isClosed_leftLegClosure T) ‖T‖ (norm_coupledLeftSlice_le · · T)
    (coupledLeftSlice_zero_left · T) (coupledLeftSlice_add_left · · · T)
    (coupledLeftSlice_smul_left · · · T) (coupledLeftSlice_zero_mid · T)
    (coupledLeftSlice_add_mid · · · T) (coupledLeftSlice_smul_mid · · · T)
    (fun a b c d ↦ coupledLeftSlice_tmul a b c d T ▸
      (leftLegClosure T).smul_mem (inner 𝕜 b d) (rightSlice_mem_leftLegClosure a c T)) Ξ Η

/-- When `H` is finite-dimensional, every coupled two-leg right slice belongs to
`rightLegSpan T`. -/
theorem coupledRightSlice_mem_rightLegSpan [FiniteDimensional 𝕜 H] (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    coupledRightSlice Ξ Η T ∈ rightLegSpan T :=
  rightLegClosure_eq_rightLegSpan T ▸ coupledRightSlice_mem_rightLegClosure Ξ Η T

/-- When `H` is finite-dimensional, every coupled two-leg left slice belongs to `leftLegSpan T`. -/
theorem coupledLeftSlice_mem_leftLegSpan [FiniteDimensional 𝕜 H] (Ξ Η : HilbertTensor 𝕜 H H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : coupledLeftSlice Ξ Η T ∈ leftLegSpan T :=
  leftLegClosure_eq_leftLegSpan T ▸ coupledLeftSlice_mem_leftLegClosure Ξ Η T

/-- Exact multiplication formula for right-leg slices of a multiplicative unitary:
$(\omega_{\xi_1, \eta_1} \otimes \mathrm{id}_H)(W)\,(\omega_{\xi_2, \eta_2} \otimes \mathrm{id}_H)
(W) = \rho_{W(\xi_1 \mathbin{\widehat{\otimes}} \xi_2),\,
W(\eta_1 \mathbin{\widehat{\otimes}} \eta_2)}(W)$. -/
theorem leftSlice_mul_leftSlice {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) (ξ₁ η₁ ξ₂ η₂ : H) :
    leftSlice ξ₁ η₁ W * leftSlice ξ₂ η₂ W =
      coupledRightSlice (W (tmul 𝕜 ξ₁ ξ₂)) (W (tmul 𝕜 η₁ η₂)) W := by
  ext z₂; refine ext_inner_left 𝕜 fun z₁ ↦ ?_
  have hpent := DFunLike.congr_fun hW.leg12_adjoint_comp_leg23_comp_leg12 (tmul 𝕜 η₁ (tmul 𝕜 η₂ z₂))
  rw [inner_coupledRightSlice_apply, ← leg12_tmul W ξ₁ ξ₂ z₁, ← leg12_tmul W η₁ η₂ z₂,
    ← ContinuousLinearMap.adjoint_inner_right (leg12 H W), adjoint_leg12,
    show leg12 H W.adjoint (leg23 H W (leg12 H W (tmul 𝕜 η₁ (tmul 𝕜 η₂ z₂)))) =
      (leg12 H W.adjoint ∘L (leg23 H W ∘L leg12 H W)) (tmul 𝕜 η₁ (tmul 𝕜 η₂ z₂)) from rfl,
    hpent, ← inner_leftSlice_apply, leftSlice_leg13_comp_leg23, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left (mapL (.id 𝕜 H) (leftSlice ξ₁ η₁ W)),
    adjoint_mapL_id_left, mapL_tmul, ContinuousLinearMap.id_apply, ← inner_leftSlice_apply,
    ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp]

/-- Exact multiplication formula for left-leg slices of a multiplicative unitary:
$(\mathrm{id}_H \otimes \omega_{u_1, v_1})(W)\,(\mathrm{id}_H \otimes \omega_{u_2, v_2})(W) =
\lambda_{W^*(u_1 \mathbin{\widehat{\otimes}} u_2),\,
W^*(v_1 \mathbin{\widehat{\otimes}} v_2)}(W)$. -/
theorem rightSlice_mul_rightSlice {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) (u₁ v₁ u₂ v₂ : H) :
    rightSlice u₁ v₁ W * rightSlice u₂ v₂ W =
      coupledLeftSlice (W.adjoint (tmul 𝕜 u₁ u₂)) (W.adjoint (tmul 𝕜 v₁ v₂)) W := by
  ext z₂; refine ext_inner_left 𝕜 fun z₁ ↦ ?_
  have hpent := DFunLike.congr_fun hW.leg23_comp_leg12_comp_leg23_adjoint (tmul 𝕜 z₂ (tmul 𝕜 v₁ v₂))
  rw [inner_coupledLeftSlice_apply, ← leg23_tmul (E := H) W.adjoint z₁,
    ← leg23_tmul (E := H) W.adjoint z₂,
    ← ContinuousLinearMap.adjoint_inner_right (leg23 H W.adjoint), adjoint_leg23,
    ContinuousLinearMap.adjoint_adjoint,
    show leg23 H W (leg12 H W (leg23 H W.adjoint (tmul 𝕜 z₂ (tmul 𝕜 v₁ v₂)))) =
      (leg23 H W ∘L (leg12 H W ∘L leg23 H W.adjoint)) (tmul 𝕜 z₂ (tmul 𝕜 v₁ v₂)) from rfl,
    hpent, ← LinearIsometryEquiv.inner_map_map (assocIsometry 𝕜 H H H).symm,
    assocIsometry_symm_tmul]
  have hrhs : (assocIsometry 𝕜 H H H).symm ((leg12 H W ∘L leg13 H W) (tmul 𝕜 z₂ (tmul 𝕜 v₁ v₂))) =
      ((assocIsometry 𝕜 H H H).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (leg12 H W ∘L leg13 H W) ∘L (assocIsometry 𝕜 H H H).toLinearIsometry.toContinuousLinearMap)
        (tmul 𝕜 (tmul 𝕜 z₂ v₁) v₂) := by simp
  rw [hrhs, ← inner_rightSlice_apply, rightSlice_conj_assocIsometry_leg12_comp_leg13,
    ContinuousLinearMap.comp_apply, mapL_tmul, ContinuousLinearMap.id_apply,
    ← inner_rightSlice_apply, mul_apply_eq_comp]

/-- Multiplicative closure of $A_R(W)$ for a multiplicative unitary $W$. -/
theorem mul_mem_rightLegClosure {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) {a b : H →L[𝕜] H} (ha : a ∈ rightLegClosure W)
    (hb : b ∈ rightLegClosure W) : a * b ∈ rightLegClosure W :=
  closure_mul_mem_of_gen_mul_mem (rightLegSpan_def W) (rightLegClosure_def W)
    (fun _ ⟨ξ₁, η₁, h₁⟩ _ ⟨ξ₂, η₂, h₂⟩ ↦ h₁ ▸ h₂ ▸ leftSlice_mul_leftSlice hW ξ₁ η₁ ξ₂ η₂ ▸
      coupledRightSlice_mem_rightLegClosure _ _ W) ha hb

/-- Multiplicative closure of $A_L(W)$ for a multiplicative unitary $W$. -/
theorem mul_mem_leftLegClosure {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) {a b : H →L[𝕜] H} (ha : a ∈ leftLegClosure W)
    (hb : b ∈ leftLegClosure W) : a * b ∈ leftLegClosure W :=
  closure_mul_mem_of_gen_mul_mem (leftLegSpan_def W) (leftLegClosure_def W)
    (fun _ ⟨u₁, v₁, h₁⟩ _ ⟨u₂, v₂, h₂⟩ ↦ h₁ ▸ h₂ ▸ rightSlice_mul_rightSlice hW u₁ v₁ u₂ v₂ ▸
      coupledLeftSlice_mem_leftLegClosure _ _ W) ha hb

/-- Multiplicative closure of `rightLegSpan W` for a multiplicative unitary on finite-dimensional
`H`. -/
theorem mul_mem_rightLegSpan [FiniteDimensional 𝕜 H]
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W)
    {a b : H →L[𝕜] H} (ha : a ∈ rightLegSpan W) (hb : b ∈ rightLegSpan W) :
    a * b ∈ rightLegSpan W := by
  rw [← rightLegClosure_eq_rightLegSpan] at ha hb ⊢; exact mul_mem_rightLegClosure hW ha hb

/-- Multiplicative closure of `leftLegSpan W` for a multiplicative unitary on finite-dimensional
`H`. -/
theorem mul_mem_leftLegSpan [FiniteDimensional 𝕜 H]
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W)
    {a b : H →L[𝕜] H} (ha : a ∈ leftLegSpan W) (hb : b ∈ leftLegSpan W) :
    a * b ∈ leftLegSpan W := by
  rw [← leftLegClosure_eq_leftLegSpan] at ha hb ⊢; exact mul_mem_leftLegClosure hW ha hb

/-- The closed non-unital Banach right-leg subalgebra $A_R(W) \subseteq \mathcal{B}(H)$ of a
multiplicative unitary $W$. -/
noncomputable def rightLegBanachAlgebra {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : NonUnitalSubalgebra 𝕜 (H →L[𝕜] H) :=
  { toSubmodule := rightLegClosure W, mul_mem' := fun ha hb ↦ mul_mem_rightLegClosure hW ha hb }

/-- The underlying submodule of `rightLegBanachAlgebra hW` is `rightLegClosure W`. -/
@[simp, grind =] theorem toSubmodule_rightLegBanachAlgebra
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W) :
    (rightLegBanachAlgebra hW).toSubmodule = rightLegClosure W := by rfl

/-- Membership characterization for `rightLegBanachAlgebra hW`. -/
@[simp, grind =] theorem mem_rightLegBanachAlgebra_iff
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W)
    {x : H →L[𝕜] H} : x ∈ rightLegBanachAlgebra hW ↔ x ∈ rightLegClosure W := by rfl

/-- `rightLegBanachAlgebra hW` is norm-closed in `H →L[𝕜] H`. -/
theorem isClosed_rightLegBanachAlgebra {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : IsClosed (rightLegBanachAlgebra hW : Set (H →L[𝕜] H)) :=
  isClosed_rightLegClosure W

/-- The right-leg Banach algebra $A_R(W)$ of a multiplicative unitary is complete. -/
instance instCompleteSpaceRightLegBanachAlgebra {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : CompleteSpace (rightLegBanachAlgebra hW) :=
  (isClosed_rightLegBanachAlgebra hW).completeSpace_coe

/-- The closed non-unital Banach left-leg subalgebra $A_L(W) \subseteq \mathcal{B}(H)$ of a
multiplicative unitary $W$. -/
noncomputable def leftLegBanachAlgebra {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : NonUnitalSubalgebra 𝕜 (H →L[𝕜] H) :=
  { toSubmodule := leftLegClosure W, mul_mem' := fun ha hb ↦ mul_mem_leftLegClosure hW ha hb }

/-- The underlying submodule of `leftLegBanachAlgebra hW` is `leftLegClosure W`. -/
@[simp, grind =] theorem toSubmodule_leftLegBanachAlgebra
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W) :
    (leftLegBanachAlgebra hW).toSubmodule = leftLegClosure W := by rfl

/-- Membership characterization for `leftLegBanachAlgebra hW`. -/
@[simp, grind =] theorem mem_leftLegBanachAlgebra_iff
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W)
    {x : H →L[𝕜] H} : x ∈ leftLegBanachAlgebra hW ↔ x ∈ leftLegClosure W := by rfl

/-- `leftLegBanachAlgebra hW` is norm-closed in `H →L[𝕜] H`. -/
theorem isClosed_leftLegBanachAlgebra {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : IsClosed (leftLegBanachAlgebra hW : Set (H →L[𝕜] H)) :=
  isClosed_leftLegClosure W

/-- The left-leg Banach algebra $A_L(W)$ of a multiplicative unitary is complete. -/
instance instCompleteSpaceLeftLegBanachAlgebra {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : CompleteSpace (leftLegBanachAlgebra hW) :=
  (isClosed_leftLegBanachAlgebra hW).completeSpace_coe
end LegSliceAlgebras

end HilbertTensor
