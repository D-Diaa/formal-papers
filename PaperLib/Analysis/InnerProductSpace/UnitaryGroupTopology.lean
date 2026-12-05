module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Strong Operator Topology on the Unitary Group

This module develops the strong operator topology (SOT) on the unitary group of a Hilbert space,
proving that it forms a Hausdorff topological group, that it is a Polish space when the Hilbert
space is separable, and that scalar unitaries embed centrally and continuously (with a closed
embedding of `Circle` on nontrivial complex Hilbert spaces).

To avoid a typeclass diamond with the operator-norm topology on `unitary (H →L[𝕜] H)`, we introduce
the structure `InnerProductSpace.StrongUnitary 𝕜 H` wrapping `val : unitary (H →L[𝕜] H)` and equip
it with the topology induced by `ContinuousLinearMap.toPointwiseConvergenceCLM`.

## Main declarations

- `InnerProductSpace.StrongUnitary`, `StrongUnitary.instGroup`,
  `StrongUnitary.instTopologicalSpace`, `StrongUnitary.tendsto_iff_forall_tendsto`,
  `StrongUnitary.continuous_iff_forall_continuous`, `StrongUnitary.continuous_of_normTopology`:
  the unitary group of a Hilbert space equipped with the strong operator topology.
- `InnerProductSpace.StrongUnitary.norm_inv_sub_inv_apply_sq`,
  `StrongUnitary.instContinuousMul`, `StrongUnitary.instContinuousInv`,
  `StrongUnitary.instIsTopologicalGroup`:
  joint SOT-continuity of operator multiplication and SOT-continuity of unitary inversion.
- `InnerProductSpace.StrongUnitary.evalDenseSeq`, `StrongUnitary.evalDenseSeq_injective`,
  `StrongUnitary.isInducing_evalDenseSeq`, `StrongUnitary.isClosedEmbedding_evalDenseSeq`,
  `StrongUnitary.instPolishSpace`:
  Polish space structure on `StrongUnitary 𝕜 H` when `H` is separable, via closed embedding
  into `(ℕ → H) × (ℕ → H)` along a dense sequence.
- `InnerProductSpace.StrongUnitary.scalar`, `StrongUnitary.scalarHom`,
  `StrongUnitary.continuous_scalarHom`, `StrongUnitary.scalarHom_injective`,
  `StrongUnitary.scalarCircle`, `StrongUnitary.scalarCircleHom`,
  `StrongUnitary.continuous_scalarCircleHom`, `StrongUnitary.scalarCircleHom_injective`,
  `StrongUnitary.isClosedEmbedding_scalarCircleHom`, `StrongUnitary.commute_scalarCircle`:
  central scalar unitary embeddings.
-/

public section

open Filter Set Topology TopologicalSpace
open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Strong Operator Topology on the Unitary Group -/

section StrongUnitaryBasic

variable (𝕜 : Type*) (H : Type*) [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The unitary group of a Hilbert space `H` over `𝕜`, wrapped as a structure so that it can be
endowed with the strong operator topology without conflicting with the operator-norm topology on
`unitary (H →L[𝕜] H)`. -/
@[ext] structure StrongUnitary where
  /-- The underlying unitary operator in `unitary (H →L[𝕜] H)`. -/
  val : unitary (H →L[𝕜] H)

end StrongUnitaryBasic

namespace StrongUnitary

section GroupAPI

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

instance instCoeOut : CoeOut (StrongUnitary 𝕜 H) (H →L[𝕜] H) where coe U := U.val.1

noncomputable instance instGroup : Group (StrongUnitary 𝕜 H) where
  one := ⟨1⟩
  mul U V := ⟨U.val * V.val⟩
  inv U := ⟨U.val⁻¹⟩
  mul_assoc a b c := StrongUnitary.ext (mul_assoc a.val b.val c.val)
  one_mul a := StrongUnitary.ext (one_mul a.val)
  mul_one a := StrongUnitary.ext (mul_one a.val)
  inv_mul_cancel a := StrongUnitary.ext (inv_mul_cancel a.val)

noncomputable instance instInhabited : Inhabited (StrongUnitary 𝕜 H) := ⟨1⟩

@[simp] theorem val_one : (1 : StrongUnitary 𝕜 H).val = 1 := rfl

@[simp] theorem val_mul (U V : StrongUnitary 𝕜 H) : (U * V).val = U.val * V.val := rfl

@[simp] theorem val_inv (U : StrongUnitary 𝕜 H) : U⁻¹.val = U.val⁻¹ := rfl

@[simp] theorem coe_one : ((1 : StrongUnitary 𝕜 H) : H →L[𝕜] H) = 1 := rfl

/-- Coercion of a product of `StrongUnitary` operators to a continuous linear map is composition. -/
theorem coe_mul (U V : StrongUnitary 𝕜 H) :
    ((U * V : StrongUnitary 𝕜 H) : H →L[𝕜] H) = (U : H →L[𝕜] H) ∘L (V : H →L[𝕜] H) := rfl

/-- Coercion of the inverse of a `StrongUnitary` operator to a continuous linear map is the
adjoint. -/
theorem coe_inv (U : StrongUnitary 𝕜 H) :
    ((U⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) =
      ContinuousLinearMap.adjoint (U : H →L[𝕜] H) := rfl

/-- Two `StrongUnitary` operators are equal if and only if their underlying continuous linear maps
are equal. -/
theorem coe_inj {U V : StrongUnitary 𝕜 H} :
    (U : H →L[𝕜] H) = (V : H →L[𝕜] H) ↔ U = V :=
  ⟨fun h ↦ StrongUnitary.ext (Subtype.ext h), fun h ↦ h ▸ rfl⟩

/-- Every unitary operator preserves norms. -/
theorem norm_map (U : StrongUnitary 𝕜 H) (x : H) : ‖(U : H →L[𝕜] H) x‖ = ‖x‖ :=
  Unitary.norm_map U.val x

/-- Every unitary operator preserves inner products. -/
theorem inner_map_map (U : StrongUnitary 𝕜 H) (x y : H) :
    ⟪(U : H →L[𝕜] H) x, (U : H →L[𝕜] H) y⟫_𝕜 = ⟪x, y⟫_𝕜 := Unitary.inner_map_map U.val x y

/-- Every unitary operator has operator norm at most `1`. -/
theorem norm_coe_le_one (U : StrongUnitary 𝕜 H) : ‖(U : H →L[𝕜] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, norm_map]

/-- Left composition of a unitary operator with its adjoint equals the identity. -/
theorem adjoint_comp_self (U : StrongUnitary 𝕜 H) :
    ContinuousLinearMap.adjoint (U : H →L[𝕜] H) ∘L (U : H →L[𝕜] H) = 1 :=
  Unitary.coe_star_mul_self U.val

/-- Right composition of a unitary operator with its adjoint equals the identity. -/
theorem self_comp_adjoint (U : StrongUnitary 𝕜 H) :
    (U : H →L[𝕜] H) ∘L ContinuousLinearMap.adjoint (U : H →L[𝕜] H) = 1 :=
  Unitary.coe_mul_star_self U.val

/-- Group isomorphism between `StrongUnitary 𝕜 H` and `unitary (H →L[𝕜] H)`. -/
def toUnitary : StrongUnitary 𝕜 H ≃* unitary (H →L[𝕜] H) where
  toFun := StrongUnitary.val; invFun := StrongUnitary.mk
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Group isomorphism between `StrongUnitary 𝕜 H` and linear isometric equivalences
`H ≃ₗᵢ[𝕜] H`. -/
noncomputable def toLinearIsometryEquiv : StrongUnitary 𝕜 H ≃* (H ≃ₗᵢ[𝕜] H) :=
  toUnitary.trans Unitary.linearIsometryEquiv

@[simp] theorem toLinearIsometryEquiv_apply (U : StrongUnitary 𝕜 H) (x : H) :
    toLinearIsometryEquiv U x = (U : H →L[𝕜] H) x := by rfl

@[simp] theorem coe_toLinearIsometryEquiv_symm_apply (E : H ≃ₗᵢ[𝕜] H) (x : H) :
    ((toLinearIsometryEquiv.symm E : StrongUnitary 𝕜 H) : H →L[𝕜] H) x = E x := by
  change (toLinearIsometryEquiv (toLinearIsometryEquiv.symm E)) x = E x
  rw [MulEquiv.apply_symm_apply]

instance instNontrivial [Nontrivial H] : Nontrivial (StrongUnitary 𝕜 H) where
  exists_pair_ne := by
    refine ⟨1, ⟨⟨-1, by simp [Unitary.mem_iff]⟩⟩, fun h ↦ ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h1 : x = -x := by
      simpa using congrArg (fun U : StrongUnitary 𝕜 H ↦ (U : H →L[𝕜] H) x) h
    have h2 : (2 : 𝕜) • x = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
    exact hx ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-! #### Strong Operator Topology -/

/-- The canonical injection of `StrongUnitary 𝕜 H` into `H →Lₚₜ[𝕜] H` equipped with the topology
of pointwise convergence. -/
def toPointwise (U : StrongUnitary 𝕜 H) : H →Lₚₜ[𝕜] H :=
  ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (U : H →L[𝕜] H)

instance instTopologicalSpace : TopologicalSpace (StrongUnitary 𝕜 H) :=
  TopologicalSpace.induced toPointwise inferInstance

theorem isInducing_toPointwise :
    IsInducing (toPointwise : StrongUnitary 𝕜 H → H →Lₚₜ[𝕜] H) := ⟨rfl⟩

theorem toPointwise_injective :
    Function.Injective (toPointwise : StrongUnitary 𝕜 H → H →Lₚₜ[𝕜] H) :=
  fun _ _ h ↦ coe_inj.mp (congrArg (fun f : H →Lₚₜ[𝕜] H ↦ (f : H →L[𝕜] H)) h)

theorem isEmbedding_toPointwise :
    IsEmbedding (toPointwise : StrongUnitary 𝕜 H → H →Lₚₜ[𝕜] H) :=
  ⟨isInducing_toPointwise, toPointwise_injective⟩

instance instT2Space : T2Space (StrongUnitary 𝕜 H) := isEmbedding_toPointwise.t2Space

/-- Convergence in `StrongUnitary 𝕜 H` is equivalent to pointwise convergence on every `x : H`. -/
@[simp] theorem tendsto_iff_forall_tendsto {ι : Type*} {p : Filter ι}
    {u : ι → StrongUnitary 𝕜 H} {U : StrongUnitary 𝕜 H} :
    Tendsto u p (𝓝 U) ↔
      ∀ x : H, Tendsto (fun i ↦ (u i : H →L[𝕜] H) x) p (𝓝 ((U : H →L[𝕜] H) x)) := by
  rw [isEmbedding_toPointwise.tendsto_nhds_iff,
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  rfl

/-- A map into `StrongUnitary 𝕜 H` is continuous iff its evaluation at every `x : H` is
continuous. -/
theorem continuous_iff_forall_continuous {α : Type*} [TopologicalSpace α]
    {f : α → StrongUnitary 𝕜 H} :
    Continuous f ↔ ∀ x : H, Continuous (fun a ↦ (f a : H →L[𝕜] H) x) := by
  rw [isEmbedding_toPointwise.continuous_iff]
  exact ⟨fun h x ↦ (PointwiseConvergenceCLM.evalCLM (RingHom.id 𝕜) H x).continuous.comp h,
    PointwiseConvergenceCLM.continuous_of_continuous_eval⟩

/-- The strong operator topology on `StrongUnitary 𝕜 H` is coarser than the operator-norm
topology on `unitary (H →L[𝕜] H)`. -/
theorem continuous_of_normTopology :
    Continuous (StrongUnitary.mk : unitary (H →L[𝕜] H) → StrongUnitary 𝕜 H) := by
  rw [isInducing_toPointwise.continuous_iff]
  exact (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H).continuous.comp
    continuous_subtype_val

/-- Polarization identity for the strong difference of adjoints of two unitary operators. -/
theorem norm_inv_sub_inv_apply_sq (U V : StrongUnitary 𝕜 H) (x : H) :
    ‖((U⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) x -
        ((V⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) x‖ ^ 2 =
      2 * ‖x‖ ^ 2 -
        2 * RCLike.re ⟪x, (U : H →L[𝕜] H) (((V⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) x)⟫_𝕜 := by
  rw [norm_sub_sq (𝕜 := 𝕜), norm_map U⁻¹ x, norm_map V⁻¹ x, coe_inv,
    ContinuousLinearMap.adjoint_inner_left]; ring

instance instContinuousMul : ContinuousMul (StrongUnitary 𝕜 H) where
  continuous_mul := by
    rw [continuous_iff_forall_continuous]; intro x; rw [continuous_iff_continuousAt]
    rintro ⟨U₀, V₀⟩
    have hid : Continuous (id : StrongUnitary 𝕜 H → StrongUnitary 𝕜 H) := continuous_id
    change Tendsto (fun p : StrongUnitary 𝕜 H × StrongUnitary 𝕜 H ↦
      ((p.1 * p.2 : StrongUnitary 𝕜 H) : H →L[𝕜] H) x) (𝓝 (U₀, V₀))
      (𝓝 (((U₀ * V₀ : StrongUnitary 𝕜 H) : H →L[𝕜] H) x))
    rw [Metric.tendsto_nhds]; intro ε hε
    have hU := Metric.tendsto_nhds.mp (((continuous_iff_forall_continuous.mp hid
      ((V₀ : H →L[𝕜] H) x)).comp (continuous_fst : Continuous (Prod.fst :
        StrongUnitary 𝕜 H × StrongUnitary 𝕜 H → _))).continuousAt (x := (U₀, V₀))) (ε / 2)
      (half_pos hε)
    have hV := Metric.tendsto_nhds.mp (((continuous_iff_forall_continuous.mp hid x).comp
      (continuous_snd : Continuous (Prod.snd :
        StrongUnitary 𝕜 H × StrongUnitary 𝕜 H → _))).continuousAt (x := (U₀, V₀))) (ε / 2)
      (half_pos hε)
    filter_upwards [hU, hV] with p hpU hpV; rw [dist_eq_norm] at hpU hpV ⊢
    change ‖(p.1 : H →L[𝕜] H) ((V₀ : H →L[𝕜] H) x) -
      (U₀ : H →L[𝕜] H) ((V₀ : H →L[𝕜] H) x)‖ < ε / 2 at hpU
    change ‖(p.2 : H →L[𝕜] H) x - (V₀ : H →L[𝕜] H) x‖ < ε / 2 at hpV
    rw [coe_mul, ContinuousLinearMap.comp_apply, coe_mul, ContinuousLinearMap.comp_apply]
    have hsplit :
        (p.1 : H →L[𝕜] H) ((p.2 : H →L[𝕜] H) x) - (U₀ : H →L[𝕜] H) ((V₀ : H →L[𝕜] H) x) =
        (p.1 : H →L[𝕜] H) ((p.2 : H →L[𝕜] H) x - (V₀ : H →L[𝕜] H) x) +
        ((p.1 : H →L[𝕜] H) ((V₀ : H →L[𝕜] H) x) - (U₀ : H →L[𝕜] H) ((V₀ : H →L[𝕜] H) x)) := by
      rw [map_sub, sub_add_sub_cancel]
    have htri := hsplit ▸
      norm_add_le ((p.1 : H →L[𝕜] H) ((p.2 : H →L[𝕜] H) x - (V₀ : H →L[𝕜] H) x))
        ((p.1 : H →L[𝕜] H) ((V₀ : H →L[𝕜] H) x) - (U₀ : H →L[𝕜] H) ((V₀ : H →L[𝕜] H) x))
    rw [norm_map p.1] at htri; linarith

instance instContinuousInv : ContinuousInv (StrongUnitary 𝕜 H) where
  continuous_inv := by
    rw [continuous_iff_forall_continuous]; intro x; rw [continuous_iff_continuousAt]; intro U₀
    have hid : Continuous (id : StrongUnitary 𝕜 H → StrongUnitary 𝕜 H) := continuous_id
    set y : H := ((U₀⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) x
    have hy : (U₀ : H →L[𝕜] H) y = x := by
      change ((U₀ : H →L[𝕜] H) ∘L ((U₀⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H)) x = x
      rw [coe_inv, self_comp_adjoint, one_apply_eq_self]
    have heval : Tendsto (fun U : StrongUnitary 𝕜 H ↦ (U : H →L[𝕜] H) y) (𝓝 U₀) (𝓝 x) :=
      hy ▸ (continuous_iff_forall_continuous.mp hid y).continuousAt
    have hinner : Tendsto (fun U : StrongUnitary 𝕜 H ↦
        2 * ‖x‖ ^ 2 - 2 * RCLike.re ⟪x, (U : H →L[𝕜] H) y⟫_𝕜)
        (𝓝 U₀) (𝓝 (2 * ‖x‖ ^ 2 - 2 * RCLike.re ⟪x, x⟫_𝕜)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul ((RCLike.continuous_re.comp
        (continuous_const.inner continuous_id)).continuousAt.tendsto.comp heval))
    rw [show 2 * ‖x‖ ^ 2 - 2 * RCLike.re ⟪x, x⟫_𝕜 = 0 by
      rw [inner_self_eq_norm_sq]; ring] at hinner
    change Tendsto (fun U : StrongUnitary 𝕜 H ↦ ((U⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) x)
      (𝓝 U₀) (𝓝 y)
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hinner (ε ^ 2) (sq_pos_of_pos hε)] with U hU
    rw [Real.dist_eq, sub_zero] at hU
    have hsq : ‖((U⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) x - y‖ ^ 2 < ε ^ 2 := by
      rw [norm_inv_sub_inv_apply_sq U U₀ x]; exact (le_abs_self _).trans_lt hU
    rw [dist_eq_norm]; nlinarith [norm_nonneg (((U⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) x - y)]

instance instIsTopologicalGroup : IsTopologicalGroup (StrongUnitary 𝕜 H) where

/-! #### Polish Space Structure on Separable Hilbert Spaces -/

private lemma norm_apply_sub_lt_of_unitary (U V : StrongUnitary 𝕜 H) {x d : H} {ε : ℝ}
    (h1 : dist d x < ε / 3) (h2 : dist ((U : H →L[𝕜] H) d) ((V : H →L[𝕜] H) d) < ε / 3) :
    ‖(U : H →L[𝕜] H) x - (V : H →L[𝕜] H) x‖ < ε := by
  rw [dist_eq_norm, norm_sub_rev] at h1; rw [dist_eq_norm] at h2
  have hsplit : (U : H →L[𝕜] H) x - (V : H →L[𝕜] H) x = (U : H →L[𝕜] H) (x - d) +
      ((U : H →L[𝕜] H) d - (V : H →L[𝕜] H) d) + (V : H →L[𝕜] H) (d - x) := by
    simp only [map_sub]; abel
  have htri1 := hsplit ▸ norm_add_le ((U : H →L[𝕜] H) (x - d) +
    ((U : H →L[𝕜] H) d - (V : H →L[𝕜] H) d)) ((V : H →L[𝕜] H) (d - x))
  have htri2 := norm_add_le ((U : H →L[𝕜] H) (x - d)) ((U : H →L[𝕜] H) d - (V : H →L[𝕜] H) d)
  simp only [norm_map] at htri1 htri2; rw [norm_sub_rev (a := d) (b := x)] at htri1; linarith

/-- Evaluation of a unitary operator and its adjoint along `TopologicalSpace.denseSeq H`. -/
noncomputable def evalDenseSeq [SeparableSpace H] (U : StrongUnitary 𝕜 H) : (ℕ → H) × (ℕ → H) :=
  (fun n ↦ (U : H →L[𝕜] H) (TopologicalSpace.denseSeq H n),
   fun n ↦ ((U⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) (TopologicalSpace.denseSeq H n))

theorem evalDenseSeq_injective [SeparableSpace H] :
    Function.Injective (evalDenseSeq : StrongUnitary 𝕜 H → (ℕ → H) × (ℕ → H)) := fun U V h ↦
  coe_inj.mp (ContinuousLinearMap.ext fun x ↦
    (TopologicalSpace.denseRange_denseSeq (α := H)).induction_on x
      (isClosed_eq (U : H →L[𝕜] H).continuous (V : H →L[𝕜] H).continuous)
      (congrFun (congrArg Prod.fst h)))

theorem isInducing_evalDenseSeq [SeparableSpace H] :
    IsInducing (evalDenseSeq : StrongUnitary 𝕜 H → (ℕ → H) × (ℕ → H)) := by
  rw [isInducing_iff_nhds]; intro U; refine le_antisymm ?_ ?_
  · have hid : Continuous (id : StrongUnitary 𝕜 H → StrongUnitary 𝕜 H) := continuous_id
    have hcont : Continuous (evalDenseSeq : StrongUnitary 𝕜 H → (ℕ → H) × (ℕ → H)) :=
      (continuous_pi fun n ↦ (continuous_iff_forall_continuous.mp hid _)).prodMk
        (continuous_pi fun n ↦ ((continuous_iff_forall_continuous.mp hid _).comp continuous_inv))
    exact (hcont.tendsto U).le_comap
  · rw [nhds_induced]; intro S hS; rw [mem_comap] at hS ⊢; obtain ⟨T, hT, hTS⟩ := hS
    rw [← map_add_left_nhds_zero U.toPointwise, Filter.mem_map,
      PointwiseConvergenceCLM.hasBasis_nhds_zero.mem_iff] at hT
    obtain ⟨⟨F, V⟩, ⟨hF, hV⟩, hFV⟩ := hT; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hε3 : 0 < ε / 3 := by linarith
    have hdense : ∀ x : H, ∃ n : ℕ, dist (TopologicalSpace.denseSeq H n) x < ε / 3 := fun x ↦ by
      obtain ⟨_, ⟨n, rfl⟩, hy⟩ := (TopologicalSpace.denseRange_denseSeq
        (α := H)).inter_nhds_nonempty (Metric.ball_mem_nhds x hε3)
      exact ⟨n, Metric.mem_ball.mp hy⟩
    choose idx hidx using hdense; let G : Finset ℕ := (Set.Finite.toFinset hF).image idx
    refine ⟨⋂ n ∈ G, {p : (ℕ → H) × (ℕ → H) | dist (p.1 n)
        ((U : H →L[𝕜] H) (TopologicalSpace.denseSeq H n)) < ε / 3}, ?_, ?_⟩
    · refine (isOpen_biInter_finset fun n _ ↦ isOpen_lt
        (((continuous_apply n).comp continuous_fst).dist continuous_const)
        continuous_const).mem_nhds (mem_iInter₂.mpr fun n _ ↦ ?_)
      simpa [evalDenseSeq, dist_self] using hε3
    · rintro W hW; rw [Set.mem_preimage, mem_iInter₂] at hW; refine hTS ?_
      have hmem : U.toPointwise + (W.toPointwise - U.toPointwise) ∈ T := by
        refine hFV fun x hxF ↦ hball ?_
        rw [Metric.mem_ball, dist_zero_right]
        exact norm_apply_sub_lt_of_unitary W U (hidx x)
          (hW (idx x) (Finset.mem_image_of_mem idx ((Set.Finite.mem_toFinset hF).mpr hxF)))
      rwa [add_sub_cancel] at hmem

private lemma tendsto_pointwise_of_tendsto_denseSeq [SeparableSpace H]
    (u : ℕ → StrongUnitary 𝕜 H) (f : ℕ → H)
    (hf : ∀ n : ℕ, Tendsto (fun k ↦ (u k : H →L[𝕜] H) (TopologicalSpace.denseSeq H n))
      atTop (𝓝 (f n))) :
    ∃ T : H →L[𝕜] H, ∀ x : H, Tendsto (fun k ↦ (u k : H →L[𝕜] H) x) atTop (𝓝 (T x)) := by
  have hcauchy : ∀ x : H, CauchySeq (fun k ↦ (u k : H →L[𝕜] H) x) := by
    intro x; rw [Metric.cauchySeq_iff]; intro ε hε; have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨_, ⟨n, rfl⟩, hy⟩ := (TopologicalSpace.denseRange_denseSeq
      (α := H)).inter_nhds_nonempty (Metric.ball_mem_nhds x hε3)
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hf n).cauchySeq (ε / 3) hε3
    refine ⟨K, fun k hk m hm ↦ ?_⟩; rw [dist_eq_norm]
    exact norm_apply_sub_lt_of_unitary (u k) (u m) (Metric.mem_ball.mp hy) (hK k hk m hm)
  choose T₀ hT₀ using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨LinearMap.mkContinuous
    { toFun := T₀
      map_add' := fun x y ↦ tendsto_nhds_unique (hT₀ (x + y))
        (by simpa only [map_add] using (hT₀ x).add (hT₀ y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hT₀ (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hT₀ x).const_smul c) } 1 fun x ↦ by
    rw [one_mul]; have hlim := (hT₀ x).norm; simp_rw [norm_map] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds).le, hT₀⟩

theorem isClosedEmbedding_evalDenseSeq [SeparableSpace H] :
    IsClosedEmbedding (evalDenseSeq : StrongUnitary 𝕜 H → (ℕ → H) × (ℕ → H)) := by
  refine ⟨⟨isInducing_evalDenseSeq, evalDenseSeq_injective⟩, ?_⟩
  rw [← isSeqClosed_iff_isClosed]; intro seq p hseq hp; choose u hu using hseq
  have hp1 : ∀ n : ℕ, Tendsto (fun k ↦ (u k : H →L[𝕜] H) (TopologicalSpace.denseSeq H n))
      atTop (𝓝 (p.1 n)) := fun n ↦ by
    simpa only [Function.comp_def, ← hu, evalDenseSeq] using
      ((continuous_apply n).comp continuous_fst).continuousAt.tendsto.comp hp
  have hp2 : ∀ n : ℕ, Tendsto (fun k ↦ ((u k)⁻¹ : StrongUnitary 𝕜 H).val.1
      (TopologicalSpace.denseSeq H n)) atTop (𝓝 (p.2 n)) := fun n ↦ by
    simpa only [Function.comp_def, ← hu, evalDenseSeq] using
      ((continuous_apply n).comp continuous_snd).continuousAt.tendsto.comp hp
  obtain ⟨T, hT⟩ := tendsto_pointwise_of_tendsto_denseSeq u p.1 hp1
  obtain ⟨S, hS⟩ := tendsto_pointwise_of_tendsto_denseSeq (fun k ↦ (u k)⁻¹) p.2 hp2
  have hcomp_lim : ∀ (a b : ℕ → StrongUnitary 𝕜 H) (A B : H →L[𝕜] H),
      (∀ x, Tendsto (fun k ↦ (a k : H →L[𝕜] H) x) atTop (𝓝 (A x))) →
      (∀ x, Tendsto (fun k ↦ (b k : H →L[𝕜] H) x) atTop (𝓝 (B x))) →
      (∀ k, (a k : H →L[𝕜] H) ∘L (b k : H →L[𝕜] H) = 1) → A ∘L B = 1 := by
    intro a b A B ha hb hab; ext x; rw [ContinuousLinearMap.comp_apply, one_apply_eq_self]
    refine tendsto_nhds_unique (l := atTop)
      (f := fun k ↦ (a k : H →L[𝕜] H) ((b k : H →L[𝕜] H) x)) ?_ ?_
    · rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hb x) (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp (ha (B x)) (ε / 2) (half_pos hε)] with k hk1 hk2
      rw [dist_eq_norm] at hk1 hk2 ⊢
      have hsplit : (a k : H →L[𝕜] H) ((b k : H →L[𝕜] H) x) - A (B x) =
          (a k : H →L[𝕜] H) ((b k : H →L[𝕜] H) x - B x) +
          ((a k : H →L[𝕜] H) (B x) - A (B x)) := by rw [map_sub, sub_add_sub_cancel]
      have htri := hsplit ▸ norm_add_le ((a k : H →L[𝕜] H) ((b k : H →L[𝕜] H) x - B x))
        ((a k : H →L[𝕜] H) (B x) - A (B x))
      rw [norm_map (a k)] at htri; linarith
    · have h1 : ∀ k, (a k : H →L[𝕜] H) ((b k : H →L[𝕜] H) x) = x := fun k ↦ by
        change ((a k : H →L[𝕜] H) ∘L (b k : H →L[𝕜] H)) x = x; rw [hab k, one_apply_eq_self]
      simp_rw [h1]; exact tendsto_const_nhds
  have hST : S ∘L T = 1 := hcomp_lim (fun k ↦ (u k)⁻¹) u S T hS hT fun k ↦ by
    rw [coe_inv, adjoint_comp_self]
  have hTS : T ∘L S = 1 := hcomp_lim u (fun k ↦ (u k)⁻¹) T S hT hS fun k ↦ by
    rw [coe_inv, self_comp_adjoint]
  have hadj : ContinuousLinearMap.adjoint T = S := by
    ext x; apply ext_inner_right 𝕜; intro y; rw [ContinuousLinearMap.adjoint_inner_left]
    have hinner_cont : Continuous (fun q : H × H ↦ ⟪q.1, q.2⟫_𝕜) :=
      continuous_fst.inner continuous_snd
    have hinner_eq : ∀ k, ⟪x, (u k : H →L[𝕜] H) y⟫_𝕜 =
        ⟪((u k)⁻¹ : StrongUnitary 𝕜 H).val.1 x, y⟫_𝕜 := fun k ↦ by
      rw [coe_inv, ContinuousLinearMap.adjoint_inner_left]
    have hlim1 : Tendsto (fun k ↦ ⟪x, (u k : H →L[𝕜] H) y⟫_𝕜) atTop (𝓝 ⟪x, T y⟫_𝕜) :=
      (hinner_cont.tendsto (x, T y)).comp (tendsto_const_nhds.prodMk_nhds (hT y))
    have hlim2 : Tendsto (fun k ↦ ⟪x, (u k : H →L[𝕜] H) y⟫_𝕜) atTop (𝓝 ⟪S x, y⟫_𝕜) :=
      ((hinner_cont.tendsto (S x, y)).comp ((hS x).prodMk_nhds tendsto_const_nhds)).congr
        fun k ↦ (hinner_eq k).symm
    exact tendsto_nhds_unique hlim1 hlim2
  let U_lim : StrongUnitary 𝕜 H := ⟨⟨T, by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj]; exact ⟨hST, hTS⟩⟩⟩
  refine ⟨U_lim,
    Prod.ext (funext fun n ↦ tendsto_nhds_unique (hT _) (hp1 n)) (funext fun n ↦ ?_)⟩
  change ((U_lim⁻¹ : StrongUnitary 𝕜 H) : H →L[𝕜] H) (TopologicalSpace.denseSeq H n) = p.2 n
  rw [coe_inv, hadj]; exact tendsto_nhds_unique (hS _) (hp2 n)

instance instPolishSpace [SeparableSpace H] : PolishSpace (StrongUnitary 𝕜 H) :=
  isClosedEmbedding_evalDenseSeq.polishSpace

/-! #### Scalar Unitaries -/

variable (𝕜 H) in
/-- The scalar unitary operator `ζ • 1` associated to `ζ : unitary 𝕜`. -/
@[expose] public noncomputable def scalar (ζ : unitary 𝕜) : StrongUnitary 𝕜 H :=
  ⟨⟨(ζ : 𝕜) • (1 : H →L[𝕜] H), by
    have hadj : ContinuousLinearMap.adjoint ((ζ : 𝕜) • (1 : H →L[𝕜] H)) =
        star (ζ : 𝕜) • (1 : H →L[𝕜] H) := by
      ext x; apply ext_inner_right 𝕜; intro y
      simp [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, inner_smul_right,
        RCLike.star_def]
    rcases Unitary.mem_iff.mp ζ.2 with ⟨h1, h2⟩
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj]
    refine ⟨?_, ?_⟩
    · ext x; simp [smul_smul, -RCLike.star_def, h2]
    · ext x; simp [smul_smul, -RCLike.star_def, h1]⟩⟩

@[simp] theorem coe_scalar (ζ : unitary 𝕜) :
    ((scalar 𝕜 H ζ : StrongUnitary 𝕜 H) : H →L[𝕜] H) = (ζ : 𝕜) • (1 : H →L[𝕜] H) := rfl

variable (𝕜 H) in
/-- The central embedding of `unitary 𝕜` into `StrongUnitary 𝕜 H`. -/
noncomputable def scalarHom : unitary 𝕜 →* StrongUnitary 𝕜 H where
  toFun := scalar 𝕜 H; map_one' := by ext x; simp
  map_mul' a b := by
    ext x; change ((a * b : unitary 𝕜) : 𝕜) • x = (a : 𝕜) • ((b : 𝕜) • x)
    rw [Submonoid.coe_mul, mul_smul]

@[simp] theorem scalarHom_apply (ζ : unitary 𝕜) : scalarHom 𝕜 H ζ = scalar 𝕜 H ζ := by rfl

theorem continuous_scalarHom : Continuous (scalarHom 𝕜 H) := by
  rw [continuous_iff_forall_continuous]; intro x
  have heq : (fun a : unitary 𝕜 ↦ ((scalarHom 𝕜 H a : StrongUnitary 𝕜 H) : H →L[𝕜] H) x) =
      fun a : unitary 𝕜 ↦ (a : 𝕜) • x := funext fun a ↦ by simp [scalarHom]
  rw [heq]
  exact (continuous_subtype_val : Continuous fun a : unitary 𝕜 ↦ (a : 𝕜)).smul continuous_const

theorem scalarHom_injective [Nontrivial H] : Function.Injective (scalarHom 𝕜 H) := by
  intro a b h; obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h1 := congrArg (fun U : StrongUnitary 𝕜 H ↦ (U : H →L[𝕜] H) x) h
  simp only [scalarHom, MonoidHom.coe_mk, OneHom.coe_mk, coe_scalar, smul_apply,
    one_apply_eq_self] at h1
  exact Subtype.ext (smul_left_injective 𝕜 hx h1)

end GroupAPI

section ComplexScalar

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The scalar unitary operator `(ζ : ℂ) • 1` on a complex Hilbert space for `ζ : Circle`. -/
@[expose] public noncomputable def scalarCircle (ζ : Circle) : StrongUnitary ℂ H :=
  scalar ℂ H ⟨(ζ : ℂ), by
    rw [Unitary.mem_iff, RCLike.star_def, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul, ← Circle.coe_mul, inv_mul_cancel, mul_inv_cancel, Circle.coe_one]
    exact ⟨rfl, rfl⟩⟩

@[simp] theorem coe_scalarCircle (ζ : Circle) :
    ((scalarCircle H ζ : StrongUnitary ℂ H) : H →L[ℂ] H) = (ζ : ℂ) • (1 : H →L[ℂ] H) := rfl

/-- The central embedding of `Circle` into `StrongUnitary ℂ H`. -/
noncomputable def scalarCircleHom : Circle →* StrongUnitary ℂ H where
  toFun := scalarCircle H; map_one' := by ext x; simp
  map_mul' a b := by
    ext x; change ((a * b : Circle) : ℂ) • x = (a : ℂ) • ((b : ℂ) • x)
    rw [Circle.coe_mul, mul_smul]

@[simp] theorem scalarCircleHom_apply (ζ : Circle) :
    scalarCircleHom H ζ = scalarCircle H ζ := by rfl

theorem continuous_scalarCircleHom : Continuous (scalarCircleHom H) := by
  rw [continuous_iff_forall_continuous]; intro x
  have heq : (fun a : Circle ↦ ((scalarCircleHom H a : StrongUnitary ℂ H) : H →L[ℂ] H) x) =
      fun a : Circle ↦ (a : ℂ) • x := funext fun a ↦ by simp [scalarCircleHom]
  rw [heq]; exact Continuous.smul continuous_subtype_val continuous_const

theorem scalarCircleHom_injective [Nontrivial H] : Function.Injective (scalarCircleHom H) := by
  intro a b h; obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h1 := congrArg (fun U : StrongUnitary ℂ H ↦ (U : H →L[ℂ] H) x) h
  simp only [scalarCircleHom, MonoidHom.coe_mk, OneHom.coe_mk, coe_scalarCircle, smul_apply,
    one_apply_eq_self] at h1
  exact Subtype.ext (smul_left_injective ℂ hx h1)

theorem isClosedEmbedding_scalarCircleHom [Nontrivial H] :
    IsClosedEmbedding (scalarCircleHom H) :=
  (continuous_scalarCircleHom H).isClosedEmbedding (scalarCircleHom_injective H)

theorem commute_scalarCircle (ζ : Circle) (U : StrongUnitary ℂ H) :
    Commute (scalarCircle H ζ) U := by ext x; simp

end ComplexScalar

end StrongUnitary

end InnerProductSpace
