module

public import PaperLib.Analysis.LocallyConvex.BanachDisk

/-!
# Permanence Properties of Banach Disks and Balanced-Disk Series Convergence

Permanence properties of bounded disks and Banach disks under Cartesian products, images along
continuous linear maps, Minkowski sums, preimages under continuous linear equivalences, closed
unit balls of Banach spaces, and finite-span Banach disks, together with `[RCLike 𝕜]` scalar
multiplication and absolute series convergence in `DiskSpan B`.

## Main declarations

- `DiskSpan.smul_mem_span_of_balanced`, `DiskSpan.fieldSmul`, `DiskSpan.coe_fieldSmul`,
  `DiskSpan.norm_fieldSmul`, `DiskSpan.exists_hasSum_of_isBanachDisk`: `[RCLike 𝕜]` scalar action
  and series convergence in the Minkowski-gauge span of a `𝕜`-balanced Banach disk.
- `IsBoundedDisk.prod`, `IsBanachDisk.prod`: permanence of bounded disks and Banach disks under
  Cartesian products.
- `IsBanachDisk.image_linearMap`, `IsBanachDisk.image_of_continuousLinearMap`,
  `IsBanachDisk.image_of_continuousLinearMap_field`, `Balanced.image_continuousLinearMap`:
  permanence of Banach disks and balanced sets under continuous linear maps.
- `IsBanachDisk.add`: permanence of Banach disks under Minkowski sums.
- `IsBanachDisk.preimage_continuousLinearEquiv`,
  `IsBanachDisk.preimage_continuousLinearEquiv_field`, `Balanced.preimage_continuousLinearEquiv`:
  permanence of Banach disks and balanced sets under preimages by continuous linear equivalences.
- `IsBanachDisk.closedBall_unit`, `exists_balanced_isBanachDisk_containing_fin`: closed unit balls
  in real Banach spaces and finite-span `𝕜`-balanced Banach disks.
-/

@[expose] public section

open Filter Set Bornology
open scoped Pointwise Topology

section BalancedMaps

/-- The image of a `𝕜`-balanced set under a continuous `𝕜`-linear map is `𝕜`-balanced. -/
theorem Balanced.image_continuousLinearMap {𝕜 E F : Type*} [SeminormedRing 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    {B : Set E} (hB : Balanced 𝕜 B) (T : E →L[𝕜] F) : Balanced 𝕜 (T '' B) := by
  refine balanced_iff_smul_mem.mpr ?_
  rintro c hc _ ⟨x, hx, rfl⟩
  exact ⟨c • x, hB.smul_mem hc hx, map_smul T c x⟩

/-- The preimage of a `𝕜`-balanced set under a continuous `𝕜`-linear equivalence is
`𝕜`-balanced. -/
theorem Balanced.preimage_continuousLinearEquiv {𝕜 E F : Type*} [SeminormedRing 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    {B : Set F} (hB : Balanced 𝕜 B) (e : E ≃L[𝕜] F) : Balanced 𝕜 (e ⁻¹' B) :=
  hB.mulActionHom_preimage e.toLinearEquiv.toLinearMap.toMulActionHom

end BalancedMaps

namespace DiskSpan

section RCLikeFieldSmul
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- If `B` is `𝕜`-balanced, then `Submodule.span ℝ B` is closed under scalar multiplication by
`𝕜`. -/
theorem smul_mem_span_of_balanced {B : Set E} (hBal : Balanced 𝕜 B) (c : 𝕜) {x : E}
    (hx : x ∈ Submodule.span ℝ B) : c • x ∈ Submodule.span ℝ B := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    by_cases hc : c = 0
    · simp [hc]
    · have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hu_norm : ‖((‖c‖ : 𝕜)⁻¹ * c)‖ ≤ 1 := by
        rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_pos,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hu_mem : (((‖c‖ : 𝕜)⁻¹ * c) • y) ∈ B := hBal.smul_mem hu_norm hy
      have heq : c • y = ‖c‖ • (((‖c‖ : 𝕜)⁻¹ * c) • y) := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
          mul_inv_cancel_left₀ (RCLike.ofReal_eq_zero.not.mpr hnorm_pos.ne')]
      rw [heq]
      exact (Submodule.span ℝ B).smul_mem ‖c‖ (Submodule.subset_span hu_mem)
  | zero => simp
  | add _ _ _ _ ihx ihy =>
    rw [smul_add]
    exact (Submodule.span ℝ B).add_mem ihx ihy
  | smul r y _ ihy =>
    have hcomm : c • (r • y) = r • (c • y) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
        smul_smul, smul_smul, mul_comm]
    rw [hcomm]
    exact (Submodule.span ℝ B).smul_mem r ihy

/-- Scalar multiplication by `c : 𝕜` on `DiskSpan B` when `B` is `𝕜`-balanced.
Defined explicitly rather than as a global `Module 𝕜 (DiskSpan B)` instance so that no
`ℝ`-module instance diamond arises with `DiskSpan.instModule`. -/
def fieldSmul {B : Set E} (hBal : Balanced 𝕜 B) (c : 𝕜) (x : DiskSpan B) : DiskSpan B :=
  ofMem B (smul_mem_span_of_balanced hBal c x.coe_mem)

/-- Coercion of `DiskSpan.fieldSmul hBal c x` to the ambient space `E`. -/
@[simp, grind =] theorem coe_fieldSmul {B : Set E} (hBal : Balanced 𝕜 B) (c : 𝕜) (x : DiskSpan B) :
    ((fieldSmul hBal c x : DiskSpan B) : E) = c • (x : E) := rfl

/-- Scalar multiplication by `0 : 𝕜` via `DiskSpan.fieldSmul` yields `0`. -/
@[simp] theorem zero_fieldSmul {B : Set E} (hBal : Balanced 𝕜 B) (x : DiskSpan B) :
    fieldSmul hBal (0 : 𝕜) x = 0 :=
  ext (by simp)

/-- Scalar multiplication by `1 : 𝕜` via `DiskSpan.fieldSmul` is the identity. -/
@[simp] theorem one_fieldSmul {B : Set E} (hBal : Balanced 𝕜 B) (x : DiskSpan B) :
    fieldSmul hBal (1 : 𝕜) x = x :=
  ext (by simp)

/-- `DiskSpan.fieldSmul` sends `0` to `0`. -/
@[simp] theorem fieldSmul_zero {B : Set E} (hBal : Balanced 𝕜 B) (c : 𝕜) :
    fieldSmul hBal c (0 : DiskSpan B) = 0 :=
  ext (by simp)

/-- `DiskSpan.fieldSmul` distributes over addition in `DiskSpan B`. -/
theorem fieldSmul_add {B : Set E} (hBal : Balanced 𝕜 B) (c : 𝕜) (x y : DiskSpan B) :
    fieldSmul hBal c (x + y) = fieldSmul hBal c x + fieldSmul hBal c y :=
  ext (by simp [smul_add])

/-- `DiskSpan.fieldSmul` distributes over addition of scalars in `𝕜`. -/
theorem add_fieldSmul {B : Set E} (hBal : Balanced 𝕜 B) (c d : 𝕜) (x : DiskSpan B) :
    fieldSmul hBal (c + d) x = fieldSmul hBal c x + fieldSmul hBal d x :=
  ext (by simp [add_smul])

/-- `DiskSpan.fieldSmul` is associative with respect to multiplication in `𝕜`. -/
theorem mul_fieldSmul {B : Set E} (hBal : Balanced 𝕜 B) (c d : 𝕜) (x : DiskSpan B) :
    fieldSmul hBal (c * d) x = fieldSmul hBal c (fieldSmul hBal d x) :=
  ext (by simp [mul_smul])

/-- On real scalars coerced to `𝕜`, `DiskSpan.fieldSmul` agrees with the `ℝ`-module action. -/
theorem ofReal_fieldSmul {B : Set E} (hBal : Balanced 𝕜 B) (r : ℝ) (x : DiskSpan B) :
    fieldSmul hBal (r : 𝕜) x = r • x :=
  ext (by rw [coe_fieldSmul, coe_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)])

/-- The Minkowski-gauge norm on `DiskSpan B` is `𝕜`-homogeneous under `DiskSpan.fieldSmul`. -/
theorem norm_fieldSmul {B : Set E} (hBal : Balanced 𝕜 B) (c : 𝕜) (x : DiskSpan B) :
    ‖fieldSmul hBal c x‖ = ‖c‖ * ‖x‖ := by
  rw [norm_def, norm_def, coe_fieldSmul]
  exact gauge_smul hBal c (x : E)

/-- In a topological additive group `E`, if `B` is a `𝕜`-balanced Banach disk, `x m ∈ B` for all
`m : ℕ`, and `∑' m, ‖a m‖` converges, then the series `∑' m, a m • x m` converges in `DiskSpan B`
to a limit `s` with `‖s‖ ≤ ∑' m, ‖a m‖`, and its ambient series converges in `E` to `(s : E)`. -/
theorem exists_hasSum_of_isBanachDisk [TopologicalSpace E] [IsTopologicalAddGroup E]
    {B : Set E} [IsBanachDisk B] (hBal : Balanced 𝕜 B) {a : ℕ → 𝕜} {x : ℕ → E}
    (ha : Summable fun m ↦ ‖a m‖) (hx : ∀ m, x m ∈ B) :
    ∃ s : DiskSpan B,
      HasSum (fun m ↦ fieldSmul hBal (a m) (ofMem B (Submodule.subset_span (hx m)))) s ∧
        ‖s‖ ≤ ∑' m, ‖a m‖ ∧ HasSum (fun m ↦ a m • x m) (s : E) := by
  let u : ℕ → DiskSpan B :=
    fun m ↦ fieldSmul hBal (a m) (ofMem B (Submodule.subset_span (hx m)))
  have hbound : ∀ m, ‖u m‖ ≤ ‖a m‖ := fun m ↦ by
    rw [norm_fieldSmul]
    calc ‖a m‖ * ‖ofMem B (Submodule.subset_span (hx m))‖
        ≤ ‖a m‖ * 1 := mul_le_mul_of_nonneg_left (norm_le_one_of_mem (hx m)) (norm_nonneg _)
      _ = ‖a m‖ := mul_one _
  have hu : Summable u := Summable.of_norm_bounded ha hbound
  refine ⟨∑' m, u m, hu.hasSum, hu.hasSum.norm_le_of_bounded ha.hasSum hbound, ?_⟩
  exact hu.hasSum.map (diskSpanInclusion B).toLinearMap.toAddMonoidHom
    (diskSpanInclusion B).continuous

end RCLikeFieldSmul

end DiskSpan

section SpanProdAlgebraic
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private lemma span_prod_eq {B₁ : Set E} {B₂ : Set F} (h0₁ : (0 : E) ∈ B₁) (h0₂ : (0 : F) ∈ B₂) :
    Submodule.span ℝ (B₁ ×ˢ B₂) = (Submodule.span ℝ B₁).prod (Submodule.span ℝ B₂) := by
  refine le_antisymm
    (Submodule.span_le.mpr fun p hp ↦ ⟨Submodule.subset_span hp.1, Submodule.subset_span hp.2⟩) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have h1 : Submodule.map (LinearMap.inl ℝ E F) (Submodule.span ℝ B₁) ≤
      Submodule.span ℝ (B₁ ×ˢ B₂) := by
    rw [LinearMap.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    exact Submodule.subset_span ⟨hb, h0₂⟩
  have h2 : Submodule.map (LinearMap.inr ℝ E F) (Submodule.span ℝ B₂) ≤
      Submodule.span ℝ (B₁ ×ˢ B₂) := by
    rw [LinearMap.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    exact Submodule.subset_span ⟨h0₁, hb⟩
  have hx' : (x, (0 : F)) ∈ Submodule.span ℝ (B₁ ×ˢ B₂) := h1 (Submodule.mem_map_of_mem hx)
  have hy' : ((0 : E), y) ∈ Submodule.span ℝ (B₁ ×ˢ B₂) := h2 (Submodule.mem_map_of_mem hy)
  simpa using (Submodule.span ℝ (B₁ ×ˢ B₂)).add_mem hx' hy'

end SpanProdAlgebraic

section BoundedAndBanachDiskProd
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The Cartesian product of two bounded disks is a bounded disk. -/
theorem IsBoundedDisk.prod {B₁ : Set E} {B₂ : Set F}
    (hB₁ : IsBoundedDisk B₁) (hB₂ : IsBoundedDisk B₂) : IsBoundedDisk (B₁ ×ˢ B₂) where
  zero_mem := ⟨hB₁.zero_mem, hB₂.zero_mem⟩
  balanced := balanced_iff_smul_mem.mpr fun _ ha _ hp ↦
    ⟨hB₁.balanced.smul_mem ha hp.1, hB₂.balanced.smul_mem ha hp.2⟩
  convex := hB₁.convex.prod hB₂.convex
  isVonNBounded := by
    intro W hW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
    rcases hW with ⟨U, hU, V, hV, hUV⟩
    filter_upwards [hB₁.isVonNBounded hU, hB₂.isVonNBounded hV] with a haU haV
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases haU hx with ⟨u, hu, rfl⟩
    rcases haV hy with ⟨v, hv, rfl⟩
    exact ⟨(u, v), hUV ⟨hu, hv⟩, rfl⟩

private noncomputable def diskSpanProdEquiv (B₁ : Set E) (B₂ : Set F)
    [hB₁ : IsBoundedDisk B₁] [hB₂ : IsBoundedDisk B₂] [IsBoundedDisk (B₁ ×ˢ B₂)] :
    DiskSpan (B₁ ×ˢ B₂) ≃ₗᵢ[ℝ] DiskSpan B₁ × DiskSpan B₂ := by
  have hspan : Submodule.span ℝ (B₁ ×ˢ B₂) =
      (Submodule.span ℝ B₁).prod (Submodule.span ℝ B₂) :=
    span_prod_eq hB₁.zero_mem hB₂.zero_mem
  have hp_mem : ∀ p : DiskSpan (B₁ ×ˢ B₂),
      (p : E × F).1 ∈ Submodule.span ℝ B₁ ∧ (p : E × F).2 ∈ Submodule.span ℝ B₂ := fun p ↦ by
    have hp : (p : E × F) ∈ (Submodule.span ℝ B₁).prod (Submodule.span ℝ B₂) := by
      rw [← hspan]
      exact p.coe_mem
    exact hp
  have hq_mem : ∀ q : DiskSpan B₁ × DiskSpan B₂,
      ((q.1 : E), (q.2 : F)) ∈ Submodule.span ℝ (B₁ ×ˢ B₂) := fun q ↦ by
    rw [hspan]
    exact ⟨q.1.coe_mem, q.2.coe_mem⟩
  refine
    { toFun := fun p ↦ (DiskSpan.ofMem B₁ (hp_mem p).1, DiskSpan.ofMem B₂ (hp_mem p).2)
      invFun := fun q ↦ DiskSpan.ofMem (B₁ ×ˢ B₂) (hq_mem q)
      map_add' := fun _ _ ↦ Prod.ext (DiskSpan.ext (by simp)) (DiskSpan.ext (by simp))
      map_smul' := fun _ _ ↦ Prod.ext (DiskSpan.ext (by simp)) (DiskSpan.ext (by simp))
      left_inv := fun _ ↦ DiskSpan.ext (by simp)
      right_inv := fun _ ↦ Prod.ext (DiskSpan.ext (by simp)) (DiskSpan.ext (by simp))
      norm_map' := fun p ↦ ?_ }
  let u : DiskSpan B₁ := DiskSpan.ofMem B₁ (hp_mem p).1
  let v : DiskSpan B₂ := DiskSpan.ofMem B₂ (hp_mem p).2
  change ‖(u, v)‖ = ‖p‖
  rw [Prod.norm_def]
  refine le_antisymm (max_le ?_ ?_) ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases DiskSpan.norm_lt_imp_mem_smul (lt_add_of_pos_right ‖p‖ hε) with
      ⟨⟨b₁, b₂⟩, ⟨hb₁, _⟩, hpb⟩
    exact DiskSpan.norm_le_of_mem_smul (by positivity) ⟨b₁, hb₁, congrArg Prod.fst hpb⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases DiskSpan.norm_lt_imp_mem_smul (lt_add_of_pos_right ‖p‖ hε) with
      ⟨⟨b₁, b₂⟩, ⟨_, hb₂⟩, hpb⟩
    exact DiskSpan.norm_le_of_mem_smul (by positivity) ⟨b₂, hb₂, congrArg Prod.snd hpb⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hu : ‖u‖ < max ‖u‖ ‖v‖ + ε :=
      lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ hε)
    have hv : ‖v‖ < max ‖u‖ ‖v‖ + ε :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ hε)
    rcases DiskSpan.norm_lt_imp_mem_smul hu with ⟨b₁, hb₁, hub⟩
    rcases DiskSpan.norm_lt_imp_mem_smul hv with ⟨b₂, hb₂, hvb⟩
    exact DiskSpan.norm_le_of_mem_smul (by positivity) ⟨(b₁, b₂), ⟨hb₁, hb₂⟩, Prod.ext hub hvb⟩

/-- The Cartesian product of two Banach disks is a Banach disk. -/
theorem IsBanachDisk.prod {B₁ : Set E} {B₂ : Set F}
    (hB₁ : IsBanachDisk B₁) (hB₂ : IsBanachDisk B₂) : IsBanachDisk (B₁ ×ˢ B₂) := by
  have : IsBoundedDisk B₁ := hB₁.isBoundedDisk
  have : IsBoundedDisk B₂ := hB₂.isBoundedDisk
  have : CompleteSpace (DiskSpan B₁) := hB₁.completeSpace
  have : CompleteSpace (DiskSpan B₂) := hB₂.completeSpace
  have hprod : IsBoundedDisk (B₁ ×ˢ B₂) := hB₁.isBoundedDisk.prod hB₂.isBoundedDisk
  exact
    { toIsBoundedDisk := hprod
      completeSpace :=
        (diskSpanProdEquiv B₁ B₂).toIsometryEquiv.completeSpace_iff.mpr inferInstance }

end BoundedAndBanachDiskProd

namespace IsBanachDisk

section LinearAndContinuousImages
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The image of a Banach disk under an `ℝ`-linear map whose image is von Neumann bounded is a
Banach disk. -/
theorem image_linearMap {B : Set E} (hB : IsBanachDisk B) (T : E →ₗ[ℝ] F)
    (hTB : IsVonNBounded ℝ (T '' B)) : IsBanachDisk (T '' B) := by
  have : IsBoundedDisk B := hB.isBoundedDisk
  have : CompleteSpace (DiskSpan B) := hB.completeSpace
  have hTB_disk : IsBoundedDisk (T '' B) := hB.isBoundedDisk.image_linearMap T hTB
  let φ : DiskSpan B →ₗ[ℝ] DiskSpan (T '' B) :=
    { toFun := fun x ↦ DiskSpan.ofMem (T '' B)
        (by rw [← LinearMap.map_span]; exact Submodule.mem_map_of_mem x.coe_mem)
      map_add' := fun x y ↦ DiskSpan.ext (by simp [map_add])
      map_smul' := fun r x ↦ DiskSpan.ext (by simp [map_smul]) }
  have hφ_coe : ∀ z : DiskSpan B, (φ z : F) = T (z : E) := fun _ ↦ rfl
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hy : (y : F) ∈ Submodule.map T (Submodule.span ℝ B) := by
      rw [LinearMap.map_span]; exact y.coe_mem
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hTx⟩
    exact ⟨DiskSpan.ofMem B hx, DiskSpan.ext (by rw [hφ_coe, DiskSpan.coe_ofMem, hTx])⟩
  let eLin : (DiskSpan B ⧸ LinearMap.ker φ) ≃ₗ[ℝ] DiskSpan (T '' B) :=
    LinearMap.quotKerEquivOfSurjective φ hφ_surj
  have hnorm : ∀ q : DiskSpan B ⧸ LinearMap.ker φ, ‖eLin q‖ = ‖q‖ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker φ) q
    dsimp only [eLin]
    rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · obtain ⟨y, hy_eq, hy_lt⟩ := Submodule.Quotient.norm_mk_lt
        (S := LinearMap.ker φ) (Submodule.Quotient.mk x) hε
      have hφyx : φ y = φ x := by
        have hsub : y - x ∈ LinearMap.ker φ :=
          (Submodule.Quotient.eq (LinearMap.ker φ)).mp hy_eq
        exact sub_eq_zero.mp (by simpa [LinearMap.mem_ker, map_sub] using hsub)
      rcases DiskSpan.norm_lt_imp_mem_smul hy_lt with ⟨b, hbB, hyb⟩
      have hmem :
          (φ x : F) ∈ (‖(Submodule.Quotient.mk x : DiskSpan B ⧸ LinearMap.ker φ)‖ + ε) •
            (T '' B) := by
        refine ⟨T b, mem_image_of_mem T hbB, ?_⟩
        dsimp only at hyb ⊢
        rw [← map_smul, hyb, ← hφ_coe y, hφyx]
      exact DiskSpan.norm_le_of_mem_smul (by positivity) hmem
    · have hlt : ‖φ x‖ < ‖φ x‖ + ε := lt_add_of_pos_right _ hε
      rcases DiskSpan.norm_lt_imp_mem_smul hlt with ⟨_, ⟨b, hbB, rfl⟩, hxb⟩
      let r : ℝ := ‖φ x‖ + ε
      let y : DiskSpan B :=
        DiskSpan.ofMem B ((Submodule.span ℝ B).smul_mem r (Submodule.subset_span hbB))
      have hφyx : φ y = φ x := DiskSpan.ext (by
        rw [hφ_coe, DiskSpan.coe_ofMem, map_smul]
        exact hxb)
      have hmk : (Submodule.Quotient.mk y : DiskSpan B ⧸ LinearMap.ker φ) =
          Submodule.Quotient.mk x :=
        (Submodule.Quotient.eq (LinearMap.ker φ)).mpr (by
          simp [LinearMap.mem_ker, map_sub, hφyx])
      have hy_le : ‖y‖ ≤ r :=
        DiskSpan.norm_le_of_mem_smul (by positivity) ⟨b, hbB, rfl⟩
      calc ‖(Submodule.Quotient.mk x : DiskSpan B ⧸ LinearMap.ker φ)‖
          = ‖(Submodule.Quotient.mk y : DiskSpan B ⧸ LinearMap.ker φ)‖ := by rw [hmk]
        _ ≤ ‖y‖ := Submodule.Quotient.norm_mk_le (LinearMap.ker φ) y
        _ ≤ r := hy_le
  let eIso : (DiskSpan B ⧸ LinearMap.ker φ) ≃ₗᵢ[ℝ] DiskSpan (T '' B) :=
    { eLin with norm_map' := hnorm }
  exact
    { toIsBoundedDisk := hTB_disk
      completeSpace := eIso.toIsometryEquiv.completeSpace_iff.mp inferInstance }

/-- The image of a Banach disk under a continuous `ℝ`-linear map is a Banach disk. -/
theorem image_of_continuousLinearMap {B : Set E} (hB : IsBanachDisk B) (T : E →L[ℝ] F) :
    IsBanachDisk (T '' B) :=
  hB.image_linearMap T.toLinearMap (hB.isBoundedDisk.isVonNBounded.image T)

/-- The Minkowski sum of two Banach disks is a Banach disk when addition is continuous. -/
theorem add [ContinuousAdd E] {B₁ B₂ : Set E} (hB₁ : IsBanachDisk B₁) (hB₂ : IsBanachDisk B₂) :
    IsBanachDisk (B₁ + B₂) := by
  have himg : B₁ + B₂ =
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) '' (B₁ ×ˢ B₂) := by
    ext z
    simp [Set.mem_add]
  rw [himg]
  exact (hB₁.prod hB₂).image_of_continuousLinearMap _

/-- The preimage of a Banach disk under a continuous `ℝ`-linear equivalence is a Banach disk. -/
theorem preimage_continuousLinearEquiv {B : Set F} (hB : IsBanachDisk B) (e : E ≃L[ℝ] F) :
    IsBanachDisk (e ⁻¹' B) := by
  have hpre : e ⁻¹' B = (e.symm : F →L[ℝ] E) '' B := by
    ext x
    constructor
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [hpre]
  exact hB.image_of_continuousLinearMap (e.symm : F →L[ℝ] E)

end LinearAndContinuousImages

section FieldImages
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]

/-- The image of a Banach disk under a continuous `𝕜`-linear map (`[RCLike 𝕜]`) is a
Banach disk. -/
theorem image_of_continuousLinearMap_field {B : Set E} (hB : IsBanachDisk B) (T : E →L[𝕜] F) :
    IsBanachDisk (T '' B) :=
  hB.image_of_continuousLinearMap (T.restrictScalars ℝ)

/-- The preimage of a Banach disk under a continuous `𝕜`-linear equivalence (`[RCLike 𝕜]`) is a
Banach disk. -/
theorem preimage_continuousLinearEquiv_field {B : Set F} (hB : IsBanachDisk B) (e : E ≃L[𝕜] F) :
    IsBanachDisk (e ⁻¹' B) := by
  have hpre : e ⁻¹' B = (e.symm : F →L[𝕜] E) '' B := by
    ext x
    constructor
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [hpre]
  exact hB.image_of_continuousLinearMap_field (e.symm : F →L[𝕜] E)

end FieldImages

/-- The closed unit ball `Metric.closedBall (0 : E) 1` of any real Banach space is a
Banach disk. -/
theorem closedBall_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    IsBanachDisk (Metric.closedBall (0 : E) 1) :=
  CompleteSpace.convenientSpace.isBanachDisk_of_isClosedBoundedDisk
    instIsClosedBoundedDiskClosedBallUnit

end IsBanachDisk

/-- In a topological vector space `F` over `[RCLike 𝕜]` with continuous addition and continuous
`𝕜`-scalar multiplication, every finite family `v : Fin n → F` is contained in a `𝕜`-balanced
Banach disk. -/
theorem exists_balanced_isBanachDisk_containing_fin
    {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    {n : ℕ} (v : Fin n → F) :
    ∃ B : Set F, IsBanachDisk B ∧ Balanced 𝕜 B ∧ ∀ i : Fin n, v i ∈ B := by
  let Φ : (Fin n → 𝕜) →L[𝕜] F :=
    ∑ i : Fin n, (ContinuousLinearMap.proj (R := 𝕜) i).smulRight (v i)
  refine ⟨Φ '' Metric.closedBall (0 : Fin n → 𝕜) 1,
    (IsBanachDisk.closedBall_unit (E := Fin n → 𝕜)).image_of_continuousLinearMap_field Φ,
    (balanced_closedBall_zero (𝕜 := 𝕜) (E := Fin n → 𝕜) (r := 1)).image_continuousLinearMap Φ,
    fun i ↦ ?_⟩
  refine ⟨Pi.single i (1 : 𝕜), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_single, norm_one]
  · simp [Φ, Pi.single_apply]

end
