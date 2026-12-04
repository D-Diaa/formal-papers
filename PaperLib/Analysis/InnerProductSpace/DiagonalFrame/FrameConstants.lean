module

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

/-!
# Extremal Subspace Frame Constants and Dual Synthesis

Frame seminorms, subspace Hilbert frames, extremal subspace frame constants `|w|_inf` and
`|w|_sup`, orthogonal projection Bessel inequalities, canonical dual synthesis bounds, tight-frame
dual scaling, and closed-subspace minimality transfer over `𝕜` (`[RCLike 𝕜]`).

## Main declarations

- Frame seminorm & subspace frames (`PaperLib.InnerProductSpace`): `frameSeminorm`,
  `frameSeminorm_def`, `frameSeminorm_nonneg`, `frameSeminorm_sq`, `frameSeminorm_zero`,
  `frameSeminorm_smul`, `frameSeminorm_neg`, `frameSeminorm_comp_equiv`,
  `frameSeminorm_starProjection_eq`, `frameSeminorm_add_le`,
  `IsBesselFamily.norm_analysisCLM_apply_eq_frameSeminorm`, `IsSubspaceFrame`,
  `isSubspaceFrame_def`, `isSubspaceFrame_iff`, `isSubspaceFrame_iff_isHilbertFrame`,
  `isSubspaceFrame_top_iff`, `IsSubspaceFrame.isBesselFamily`.
- Extremal constants & bounds (`PaperLib.InnerProductSpace`): `subspaceFrameInf`,
  `subspaceFrameSup`, `subspaceFrameInf_def`, `subspaceFrameSup_def`,
  `IsSubspaceFrame.sqrt_le_subspaceFrameInf`, `IsSubspaceFrame.subspaceFrameInf_pos`,
  `IsSubspaceFrame.subspaceFrameInf_le_sup`, `IsSubspaceFrame.subspaceFrameSup_le_sqrt`,
  `IsSubspaceFrame.subspaceFrameInf_mul_le`, `IsSubspaceFrame.frameSeminorm_le_subspaceFrameSup`,
  `IsSubspaceFrame.frameSeminorm_sq_le_ambient`, `IsSubspaceFrame.isSubspaceFrame_extremal`.
- Dual frame & minimality (`PaperLib.InnerProductSpace`): `IsSubspaceFrame.dualFamily`,
  `IsSubspaceFrame.dualSynthesisCLM`, `IsSubspaceFrame.dualSynthesisCLM_apply_mem`,
  `IsSubspaceFrame.norm_dualSynthesisCLM_apply_le`, `IsSubspaceFrame.dualFamily_eq_tight`,
  `IsSubspaceFrame.subspaceFrameInf_tight`, `IsSubspaceFrame.subspaceFrameSup_tight`,
  `IsSubspaceFrame.hasSum_inner_dualFamily`, `IsSubspaceFrame.hasSum_dualFamily_inner`,
  `isMinimalFamily_subtype_iff`, `IsSubspaceFrame.dualFamily_inner_eq_ite`,
  `IsSubspaceFrame.inner_dualFamily_eq_ite`.
- Witnesses (`PaperLib.InnerProductSpace`): `exists_properSubspace_tightFrame_finThree`,
  `exists_infDim_subspaceFrame_minimal_l2`, `exists_frameSeminorm_sq_gt_subspaceFrameSup_finTwo`.

## References

* H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Springer, 1996,
  `doi:10.1007/978-94-009-1740-8`.
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001,
  `doi:10.1007/978-1-4612-0003-1`.
* E. J. Candès and D. L. Donoho, *Recovering edges in ill-posed inverse problems: optimality of
  curvelet frames*, The Annals of Statistics (2002), `doi:10.1214/aos/1028674842`.
* P. Mathé and S. V. Pereverzev, *Geometry of linear ill-posed problems in variable Hilbert
  scales*, Inverse Problems **19** (2003), `doi:10.1088/0266-5611/19/3/319`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Frame seminorm and subspace Hilbert frames -/

section Defs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Frame seminorm `‖x‖_w = (∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2)^{1/2}` of an indexed family `w : ι → H` at
`x : H` (totalized to `0` when the series fails to converge). -/
def frameSeminorm (w : ι → H) (x : H) : ℝ :=
  √(∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2)

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.frameSeminorm`. -/
theorem frameSeminorm_def (w : ι → H) (x : H) :
    frameSeminorm 𝕜 w x = √(∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2) := by rfl

/-- Nonnegativity of `PaperLib.InnerProductSpace.frameSeminorm`. -/
@[simp] theorem frameSeminorm_nonneg (w : ι → H) (x : H) : 0 ≤ frameSeminorm 𝕜 w x :=
  Real.sqrt_nonneg _

/-- Squared frame seminorm identity `(frameSeminorm 𝕜 w x) ^ 2 = ∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2`. -/
theorem frameSeminorm_sq (w : ι → H) (x : H) :
    frameSeminorm 𝕜 w x ^ 2 = ∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Vanishing of the frame seminorm at `0`. -/
@[simp] theorem frameSeminorm_zero (w : ι → H) : frameSeminorm 𝕜 w 0 = 0 := by
  simp [frameSeminorm]

/-- Scalar homogeneity `frameSeminorm 𝕜 w (c • x) = ‖c‖ * frameSeminorm 𝕜 w x`. -/
@[simp] theorem frameSeminorm_smul (w : ι → H) (c : 𝕜) (x : H) :
    frameSeminorm 𝕜 w (c • x) = ‖c‖ * frameSeminorm 𝕜 w x := by
  have hterm : (fun i : ι ↦ ‖⟪w i, c • x⟫_𝕜‖ ^ 2) =
      fun i : ι ↦ ‖c‖ ^ 2 * ‖⟪w i, x⟫_𝕜‖ ^ 2 := by
    ext i; rw [inner_smul_right, norm_mul, mul_pow]
  rw [frameSeminorm, hterm, tsum_mul_left, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg c), frameSeminorm]

/-- Negation invariance `frameSeminorm 𝕜 w (-x) = frameSeminorm 𝕜 w x`. -/
@[simp] theorem frameSeminorm_neg (w : ι → H) (x : H) :
    frameSeminorm 𝕜 w (-x) = frameSeminorm 𝕜 w x := by
  simpa using frameSeminorm_smul (𝕜 := 𝕜) w (-1) x

/-- Index reparametrization invariance for `frameSeminorm`. -/
theorem frameSeminorm_comp_equiv {ι' : Type*} (w : ι → H) (σ : ι' ≃ ι) (x : H) :
    frameSeminorm 𝕜 (w ∘ σ) x = frameSeminorm 𝕜 w x := by
  simpa [frameSeminorm] using congrArg Real.sqrt (σ.tsum_eq (fun i ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2))

/-- Orthogonal projection invariance: if every `w i` lies in `S` and `S` admits an orthogonal
projection, then `frameSeminorm 𝕜 w (S.starProjection x) = frameSeminorm 𝕜 w x`. -/
@[simp] theorem frameSeminorm_starProjection_eq {S : Submodule 𝕜 H} [S.HasOrthogonalProjection]
    {w : ι → H} (hw : ∀ i, w i ∈ S) (x : H) :
    frameSeminorm 𝕜 w (S.starProjection x) = frameSeminorm 𝕜 w x := by
  have hinner : ∀ i : ι, ⟪w i, S.starProjection x⟫_𝕜 = ⟪w i, x⟫_𝕜 := fun i ↦ by
    have horth := Submodule.starProjection_inner_eq_zero (K := S) x (w i) (hw i)
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  simp [frameSeminorm, hinner]

/-- Triangle inequality for `frameSeminorm` when both vectors have summable frame series. -/
theorem frameSeminorm_add_le {w : ι → H} {x y : H}
    (hx : Summable (fun i : ι ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2))
    (hy : Summable (fun i : ι ↦ ‖⟪w i, y⟫_𝕜‖ ^ 2)) :
    frameSeminorm 𝕜 w (x + y) ≤ frameSeminorm 𝕜 w x + frameSeminorm 𝕜 w y := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hmx : Memℓp (fun i ↦ ⟪w i, x⟫_𝕜) 2 :=
    memℓp_gen (by simpa [h2, Real.rpow_two] using hx)
  have hmy : Memℓp (fun i ↦ ⟪w i, y⟫_𝕜) 2 :=
    memℓp_gen (by simpa [h2, Real.rpow_two] using hy)
  let fx : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, hmx⟩
  let fy : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, hmy⟩
  have hnorm_eq : ∀ (u : H) (fu : lp (fun _ : ι ↦ 𝕜) 2),
      (∀ i, (fu : ι → 𝕜) i = ⟪w i, u⟫_𝕜) → ‖fu‖ = frameSeminorm 𝕜 w u := fun u fu hfu ↦ by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) fu
    rw [h2] at hn
    simp_rw [Real.rpow_two, hfu] at hn
    rw [← Real.sqrt_sq (norm_nonneg fu), hn, frameSeminorm]
  have hfadd : ∀ i, ((fx + fy : lp (fun _ : ι ↦ 𝕜) 2) : ι → 𝕜) i = ⟪w i, x + y⟫_𝕜 := fun i ↦ by
    rw [lp.coeFn_add, Pi.add_apply, inner_add_right]
  rw [← hnorm_eq (x + y) (fx + fy) hfadd, ← hnorm_eq x fx fun _ ↦ rfl,
    ← hnorm_eq y fy fun _ ↦ rfl]
  exact norm_add_le fx fy

/-- For a Bessel family `w`, `‖hw.analysisCLM x‖` equals `frameSeminorm 𝕜 w x`. -/
theorem IsBesselFamily.norm_analysisCLM_apply_eq_frameSeminorm {w : ι → H} {B : ℝ}
    (hw : IsBesselFamily 𝕜 w B) (x : H) : ‖hw.analysisCLM x‖ = frameSeminorm 𝕜 w x := by
  rw [← Real.sqrt_sq (norm_nonneg _), hw.norm_analysisCLM_apply_sq, frameSeminorm]

variable (𝕜) in
/-- An indexed family `w : ι → H` is an `(A, B)`-Hilbert frame over a subspace `S : Submodule 𝕜 H`
if `w i ∈ S` for all `i`, `0 < A ≤ B`, and every `x ∈ S` has summable squared inner products in
`[A * ‖x‖ ^ 2, B * ‖x‖ ^ 2]`. -/
def IsSubspaceFrame (S : Submodule 𝕜 H) (w : ι → H) (A B : ℝ) : Prop :=
  (∀ i : ι, w i ∈ S) ∧ 0 < A ∧ A ≤ B ∧ ∀ x ∈ S,
    Summable (fun i : ι ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) ∧
      A * ‖x‖ ^ 2 ≤ (∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2) ∧ (∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.IsSubspaceFrame`. -/
theorem isSubspaceFrame_def (S : Submodule 𝕜 H) (w : ι → H) (A B : ℝ) :
    IsSubspaceFrame 𝕜 S w A B =
      ((∀ i : ι, w i ∈ S) ∧ 0 < A ∧ A ≤ B ∧ ∀ x ∈ S,
        Summable (fun i : ι ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) ∧
          A * ‖x‖ ^ 2 ≤ (∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2) ∧
            (∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsSubspaceFrame`. -/
@[grind =] theorem isSubspaceFrame_iff {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ} :
    IsSubspaceFrame 𝕜 S w A B ↔
      (∀ i : ι, w i ∈ S) ∧ 0 < A ∧ A ≤ B ∧ ∀ x ∈ S,
        Summable (fun i : ι ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) ∧
          A * ‖x‖ ^ 2 ≤ (∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2) ∧
            (∑' i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by rfl

/-- Membership `w i ∈ S` for every index `i` of a subspace frame. -/
theorem IsSubspaceFrame.mem {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) (i : ι) : w i ∈ S := hw.1 i

/-- Lower frame bound positivity `0 < A` for a subspace frame. -/
theorem IsSubspaceFrame.pos {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) : 0 < A := hw.2.1

/-- Ordering `A ≤ B` between the bounds of a subspace frame. -/
theorem IsSubspaceFrame.le {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) : A ≤ B := hw.2.2.1

/-- Summability of `(‖⟪w i, x⟫_𝕜‖ ^ 2)` for `x ∈ S`. -/
theorem IsSubspaceFrame.summable {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) {x : H} (hx : x ∈ S) :
    Summable (fun i : ι ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) := (hw.2.2.2 x hx).1

/-- Summability of `(‖⟪w i, x⟫_𝕜‖ ^ 2)` for all `x : H` when `S` admits orthogonal projection. -/
theorem IsSubspaceFrame.summable_ambient {S : Submodule 𝕜 H} [S.HasOrthogonalProjection]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (x : H) :
    Summable (fun i : ι ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) := by
  have hinner : ∀ i : ι, ⟪w i, x⟫_𝕜 = ⟪w i, S.starProjection x⟫_𝕜 := fun i ↦ by
    have horth := Submodule.starProjection_inner_eq_zero (K := S) x (w i) (hw.mem i)
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero] at horth
    exact horth
  simpa only [hinner] using hw.summable (S.starProjection_apply_mem x)

/-- Restriction of a subspace frame `w` in `S` to a Hilbert frame on the subtype `S`. -/
theorem IsSubspaceFrame.toSubmodule {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) :
    IsHilbertFrame 𝕜 (fun i ↦ (⟨w i, hw.mem i⟩ : S)) A B :=
  isHilbertFrame_iff.mpr ⟨hw.pos, hw.le, fun ⟨x, hx⟩ ↦ hw.2.2.2 x hx⟩

/-- Equivalence between `IsSubspaceFrame 𝕜 S w A B` and having elements in `S` forming an
`(A, B)`-Hilbert frame in `S`. -/
theorem isSubspaceFrame_iff_isHilbertFrame {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ} :
    IsSubspaceFrame 𝕜 S w A B ↔
      ∃ hw : ∀ i, w i ∈ S, IsHilbertFrame 𝕜 (fun i ↦ (⟨w i, hw i⟩ : S)) A B := by
  simp only [isSubspaceFrame_iff, isHilbertFrame_iff]
  exact ⟨fun ⟨hm, hA, hAB, h⟩ ↦ ⟨hm, hA, hAB, fun ⟨x, hx⟩ ↦ h x hx⟩,
    fun ⟨hm, hA, hAB, h⟩ ↦ ⟨hm, hA, hAB, fun x hx ↦ h ⟨x, hx⟩⟩⟩

/-- On `S = ⊤`, `IsSubspaceFrame 𝕜 ⊤ w A B` coincides with `IsHilbertFrame 𝕜 w A B`. -/
theorem isSubspaceFrame_top_iff {w : ι → H} {A B : ℝ} :
    IsSubspaceFrame 𝕜 (⊤ : Submodule 𝕜 H) w A B ↔ IsHilbertFrame 𝕜 w A B := by
  simp only [isSubspaceFrame_iff, isHilbertFrame_iff]
  exact ⟨fun ⟨_, hA, hAB, h⟩ ↦ ⟨hA, hAB, fun x ↦ h x trivial⟩,
    fun ⟨hA, hAB, h⟩ ↦ ⟨fun _ ↦ trivial, hA, hAB, fun x _ ↦ h x⟩⟩

/-- Every ambient Hilbert frame is a subspace frame over `⊤`. -/
theorem IsHilbertFrame.isSubspaceFrame_top {w : ι → H} {A B : ℝ} (hw : IsHilbertFrame 𝕜 w A B) :
    IsSubspaceFrame 𝕜 (⊤ : Submodule 𝕜 H) w A B :=
  isSubspaceFrame_top_iff.mpr hw

/-- Weakening subspace frame bounds from `(A, B)` to `(A', B')` with `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsSubspaceFrame.mono {S : Submodule 𝕜 H} {w : ι → H} {A B A' B' : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    IsSubspaceFrame 𝕜 S w A' B' :=
  ⟨hw.mem, hA', hAA'.trans (hw.le.trans hBB'), fun x hx ↦
    ⟨hw.summable hx,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖x‖)).trans (hw.2.2.2 x hx).2.1,
      (hw.2.2.2 x hx).2.2.trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖))⟩⟩

/-- Any subspace frame over a subspace `S` with orthogonal projection is a `B`-Bessel family on
the entire ambient space `H`. -/
theorem IsSubspaceFrame.isBesselFamily {S : Submodule 𝕜 H} [S.HasOrthogonalProjection]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) : IsBesselFamily 𝕜 w B := by
  refine isBesselFamily_iff.mpr ⟨(hw.pos.trans_le hw.le).le, fun x ↦ ⟨hw.summable_ambient x, ?_⟩⟩
  calc ∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2 = frameSeminorm 𝕜 w (S.starProjection x) ^ 2 := by
        rw [frameSeminorm_starProjection_eq hw.mem x, frameSeminorm_sq]
    _ ≤ B * ‖S.starProjection x‖ ^ 2 := by
        rw [frameSeminorm_sq]; exact (hw.2.2.2 _ (S.starProjection_apply_mem x)).2.2
    _ ≤ B * ‖x‖ ^ 2 := by
        have hle := S.norm_starProjection_apply_le x
        have hsq : ‖S.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        exact mul_le_mul_of_nonneg_left hsq (hw.pos.trans_le hw.le).le

/-- Every vector in `S` orthogonal to all `w i` is zero. -/
theorem IsSubspaceFrame.eq_zero_of_mem_of_forall_inner_eq_zero {S : Submodule 𝕜 H} {w : ι → H}
    {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) {x : H} (hx : x ∈ S)
    (horth : ∀ i : ι, ⟪w i, x⟫_𝕜 = 0) : x = 0 :=
  congrArg Subtype.val
    (hw.toSubmodule.eq_zero_of_forall_inner_eq_zero (x := ⟨x, hx⟩) horth)

variable (𝕜) in
/-- Lower extremal frame constant `|w|_inf = sInf {‖x‖_w | x ∈ S, ‖x‖ = 1}` of `w` over `S`. -/
def subspaceFrameInf (S : Submodule 𝕜 H) (w : ι → H) : ℝ :=
  sInf { r : ℝ | ∃ x ∈ S, ‖x‖ = 1 ∧ frameSeminorm 𝕜 w x = r }

variable (𝕜) in
/-- Upper extremal frame constant `|w|_sup = sSup {‖x‖_w | x ∈ S, ‖x‖ = 1}` of `w` over `S`. -/
def subspaceFrameSup (S : Submodule 𝕜 H) (w : ι → H) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ S, ‖x‖ = 1 ∧ frameSeminorm 𝕜 w x = r }

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.subspaceFrameInf`. -/
theorem subspaceFrameInf_def (S : Submodule 𝕜 H) (w : ι → H) :
    subspaceFrameInf 𝕜 S w = sInf { r : ℝ | ∃ x ∈ S, ‖x‖ = 1 ∧ frameSeminorm 𝕜 w x = r } := by
  rfl

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.subspaceFrameSup`. -/
theorem subspaceFrameSup_def (S : Submodule 𝕜 H) (w : ι → H) :
    subspaceFrameSup 𝕜 S w = sSup { r : ℝ | ∃ x ∈ S, ‖x‖ = 1 ∧ frameSeminorm 𝕜 w x = r } := by
  rfl

/-- Reparametrization invariance of `subspaceFrameInf`. -/
theorem subspaceFrameInf_comp_equiv {ι' : Type*} (S : Submodule 𝕜 H) (w : ι → H)
    (σ : ι' ≃ ι) : subspaceFrameInf 𝕜 S (w ∘ σ) = subspaceFrameInf 𝕜 S w := by
  simp only [subspaceFrameInf_def, frameSeminorm_comp_equiv]

/-- Reparametrization invariance of `subspaceFrameSup`. -/
theorem subspaceFrameSup_comp_equiv {ι' : Type*} (S : Submodule 𝕜 H) (w : ι → H)
    (σ : ι' ≃ ι) : subspaceFrameSup 𝕜 S (w ∘ σ) = subspaceFrameSup 𝕜 S w := by
  simp only [subspaceFrameSup_def, frameSeminorm_comp_equiv]

end Defs

/-! ### Extremal frame constant inequalities and projection Bessel bounds -/

section Bounds

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma unitSphere_nonempty_of_ne_bot {S : Submodule 𝕜 H} (hSne : S ≠ ⊥) :
    ∃ x : H, x ∈ S ∧ ‖x‖ = 1 := by
  obtain ⟨y, hyS, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
  refine ⟨((‖y‖ : 𝕜)⁻¹) • y, S.smul_mem _ hyS, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]

private lemma frameSeminorm_set_nonempty {S : Submodule 𝕜 H} (hSne : S ≠ ⊥) (w : ι → H) :
    { r : ℝ | ∃ x ∈ S, ‖x‖ = 1 ∧ frameSeminorm 𝕜 w x = r }.Nonempty := by
  obtain ⟨x, hxS, hx1⟩ := unitSphere_nonempty_of_ne_bot hSne
  exact ⟨frameSeminorm 𝕜 w x, x, hxS, hx1, rfl⟩

private lemma frameSeminorm_bounds_on_subspace {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) {x : H} (hx : x ∈ S) :
    √A * ‖x‖ ≤ frameSeminorm 𝕜 w x ∧ frameSeminorm 𝕜 w x ≤ √B * ‖x‖ := by
  have hB : 0 ≤ B := (hw.pos.trans_le hw.le).le
  have ⟨_, hlow, hupp⟩ := hw.2.2.2 x hx
  rw [← frameSeminorm_sq] at hlow hupp
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg A) (norm_nonneg x)),
      ← Real.sqrt_sq (frameSeminorm_nonneg w x), mul_pow, Real.sq_sqrt hw.pos.le]
    exact Real.sqrt_le_sqrt hlow
  · rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg x)),
      ← Real.sqrt_sq (frameSeminorm_nonneg w x), mul_pow, Real.sq_sqrt hB]
    exact Real.sqrt_le_sqrt hupp

private lemma frameSeminorm_set_bddBelow {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) :
    BddBelow { r : ℝ | ∃ x ∈ S, ‖x‖ = 1 ∧ frameSeminorm 𝕜 w x = r } := by
  refine ⟨√A, ?_⟩
  rintro r ⟨x, hxS, hx1, rfl⟩
  simpa [hx1] using (frameSeminorm_bounds_on_subspace hw hxS).1

private lemma frameSeminorm_set_bddAbove {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) :
    BddAbove { r : ℝ | ∃ x ∈ S, ‖x‖ = 1 ∧ frameSeminorm 𝕜 w x = r } := by
  refine ⟨√B, ?_⟩
  rintro r ⟨x, hxS, hx1, rfl⟩
  simpa [hx1] using (frameSeminorm_bounds_on_subspace hw hxS).2

/-- Lower bound `√A ≤ |w|_inf` for an `(A, B)`-frame over a nontrivial subspace `S ≠ ⊥`. -/
theorem IsSubspaceFrame.sqrt_le_subspaceFrameInf {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) (hSne : S ≠ ⊥) : √A ≤ subspaceFrameInf 𝕜 S w :=
  le_csInf (frameSeminorm_set_nonempty hSne w) fun _ ⟨x, hxS, hx1, hx⟩ ↦ by
    rw [← hx]; simpa [hx1] using (frameSeminorm_bounds_on_subspace hw hxS).1

/-- Strict positivity `0 < |w|_inf` for a subspace frame over a nontrivial subspace `S ≠ ⊥`. -/
theorem IsSubspaceFrame.subspaceFrameInf_pos {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) (hSne : S ≠ ⊥) : 0 < subspaceFrameInf 𝕜 S w :=
  (Real.sqrt_pos.mpr hw.pos).trans_le (hw.sqrt_le_subspaceFrameInf hSne)

/-- Ordering `|w|_inf ≤ |w|_sup` for a subspace frame over a nontrivial subspace `S ≠ ⊥`. -/
theorem IsSubspaceFrame.subspaceFrameInf_le_sup {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) (hSne : S ≠ ⊥) :
    subspaceFrameInf 𝕜 S w ≤ subspaceFrameSup 𝕜 S w := by
  obtain ⟨x, hxS, hx1⟩ := unitSphere_nonempty_of_ne_bot hSne
  exact (csInf_le (frameSeminorm_set_bddBelow hw) ⟨x, hxS, hx1, rfl⟩).trans
    (le_csSup (frameSeminorm_set_bddAbove hw) ⟨x, hxS, hx1, rfl⟩)

/-- Upper bound `|w|_sup ≤ √B` for an `(A, B)`-frame over a nontrivial subspace `S ≠ ⊥`. -/
theorem IsSubspaceFrame.subspaceFrameSup_le_sqrt {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) (hSne : S ≠ ⊥) : subspaceFrameSup 𝕜 S w ≤ √B :=
  csSup_le (frameSeminorm_set_nonempty hSne w) fun _ ⟨x, hxS, hx1, hx⟩ ↦ by
    rw [← hx]; simpa [hx1] using (frameSeminorm_bounds_on_subspace hw hxS).2

/-- Lower extremal frame inequality `|w|_inf * ‖x‖ ≤ frameSeminorm 𝕜 w x` for all `x ∈ S`. -/
theorem IsSubspaceFrame.subspaceFrameInf_mul_le {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) {x : H} (hx : x ∈ S) :
    subspaceFrameInf 𝕜 S w * ‖x‖ ≤ frameSeminorm 𝕜 w x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let u : H := ((‖x‖ : 𝕜)⁻¹) • x
  have huS : u ∈ S := S.smul_mem _ hx
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hinf : subspaceFrameInf 𝕜 S w ≤ frameSeminorm 𝕜 w u :=
    csInf_le (frameSeminorm_set_bddBelow hw) ⟨u, huS, hu1, rfl⟩
  have hscale : frameSeminorm 𝕜 w u = ‖x‖⁻¹ * frameSeminorm 𝕜 w x := by
    rw [frameSeminorm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hnorm_pos.le]
  rw [hscale] at hinf
  calc subspaceFrameInf 𝕜 S w * ‖x‖ ≤ (‖x‖⁻¹ * frameSeminorm 𝕜 w x) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hinf hnorm_pos.le
    _ = frameSeminorm 𝕜 w x := by
        rw [mul_comm (‖x‖⁻¹), mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one]

/-- Upper extremal frame inequality `frameSeminorm 𝕜 w x ≤ |w|_sup * ‖x‖` for all `x ∈ S`. -/
theorem IsSubspaceFrame.frameSeminorm_le_subspaceFrameSup {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) {x : H} (hx : x ∈ S) :
    frameSeminorm 𝕜 w x ≤ subspaceFrameSup 𝕜 S w * ‖x‖ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let u : H := ((‖x‖ : 𝕜)⁻¹) • x
  have huS : u ∈ S := S.smul_mem _ hx
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hsup : frameSeminorm 𝕜 w u ≤ subspaceFrameSup 𝕜 S w :=
    le_csSup (frameSeminorm_set_bddAbove hw) ⟨u, huS, hu1, rfl⟩
  have hscale : frameSeminorm 𝕜 w u = ‖x‖⁻¹ * frameSeminorm 𝕜 w x := by
    rw [frameSeminorm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hnorm_pos.le]
  rw [hscale] at hsup
  calc frameSeminorm 𝕜 w x = (‖x‖⁻¹ * frameSeminorm 𝕜 w x) * ‖x‖ := by
        rw [mul_comm (‖x‖⁻¹), mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    _ ≤ subspaceFrameSup 𝕜 S w * ‖x‖ := mul_le_mul_of_nonneg_right hsup hnorm_pos.le

/-- Ambient projection Bessel inequality:
`frameSeminorm 𝕜 w x ^ 2 ≤ |w|_sup ^ 2 * ‖S.starProjection x‖ ^ 2 ≤ |w|_sup ^ 2 * ‖x‖ ^ 2`
for every `x : H`. -/
theorem IsSubspaceFrame.frameSeminorm_sq_le_ambient {S : Submodule 𝕜 H}
    [S.HasOrthogonalProjection] {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (x : H) :
    frameSeminorm 𝕜 w x ^ 2 ≤ subspaceFrameSup 𝕜 S w ^ 2 * ‖S.starProjection x‖ ^ 2 ∧
      subspaceFrameSup 𝕜 S w ^ 2 * ‖S.starProjection x‖ ^ 2 ≤
        subspaceFrameSup 𝕜 S w ^ 2 * ‖x‖ ^ 2 := by
  have hproj := hw.frameSeminorm_le_subspaceFrameSup (S.starProjection_apply_mem x)
  rw [frameSeminorm_starProjection_eq hw.mem x] at hproj
  have hsq1 : frameSeminorm 𝕜 w x ^ 2 ≤ subspaceFrameSup 𝕜 S w ^ 2 * ‖S.starProjection x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (frameSeminorm_nonneg w x) hproj 2
  have hsq2 : ‖S.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (S.norm_starProjection_apply_le x) 2
  exact ⟨hsq1, mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)⟩

/-- The squared extremal constants `|w|_inf ^ 2` and `|w|_sup ^ 2` form valid frame bounds on a
nontrivial subspace `S ≠ ⊥`. -/
theorem IsSubspaceFrame.isSubspaceFrame_extremal {S : Submodule 𝕜 H} {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) (hSne : S ≠ ⊥) :
    IsSubspaceFrame 𝕜 S w (subspaceFrameInf 𝕜 S w ^ 2) (subspaceFrameSup 𝕜 S w ^ 2) := by
  have hinf_pos : 0 < subspaceFrameInf 𝕜 S w := hw.subspaceFrameInf_pos hSne
  refine ⟨hw.mem, sq_pos_of_pos hinf_pos,
    pow_le_pow_left₀ hinf_pos.le (hw.subspaceFrameInf_le_sup hSne) 2, fun x hx ↦ ?_⟩
  refine ⟨hw.summable hx, ?_, ?_⟩
  · rw [← frameSeminorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hinf_pos.le (norm_nonneg x))
      (hw.subspaceFrameInf_mul_le hx) 2
  · rw [← frameSeminorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (frameSeminorm_nonneg w x)
      (hw.frameSeminorm_le_subspaceFrameSup hx) 2

end Bounds

/-! ### Canonical dual frame, dual synthesis bound, tight frames, and minimality -/

section Dual

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Canonical dual frame `i ↦ S_w⁻¹ (w i) ∈ S ⊆ H` of a subspace frame `w` in a complete closed
subspace `S`. -/
def IsSubspaceFrame.dualFamily {S : Submodule 𝕜 H} [CompleteSpace S] {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) (i : ι) : H :=
  (hw.toSubmodule.dualFamily i : H)

/-- Definitional equation for `IsSubspaceFrame.dualFamily`. -/
theorem IsSubspaceFrame.dualFamily_def {S : Submodule 𝕜 H} [CompleteSpace S] {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) :
    hw.dualFamily = fun i ↦ (hw.toSubmodule.dualFamily i : H) := by rfl

/-- Membership `hw.dualFamily i ∈ S` for every index `i`. -/
@[simp] theorem IsSubspaceFrame.dualFamily_mem {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (i : ι) : hw.dualFamily i ∈ S :=
  Subtype.coe_prop _

/-- Ambient inner product `⟪hw.dualFamily i, x⟫_𝕜` for `x ∈ S` matches subtype dual inner
product. -/
theorem IsSubspaceFrame.inner_dualFamily_mem {S : Submodule 𝕜 H} [CompleteSpace S] {w : ι → H}
    {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (i : ι) {x : H} (hx : x ∈ S) :
    ⟪hw.dualFamily i, x⟫_𝕜 = ⟪hw.toSubmodule.dualFamily i, (⟨x, hx⟩ : S)⟫_𝕜 := by
  rw [dualFamily, Submodule.coe_inner]

/-- The canonical dual family of an `(A, B)`-subspace frame is a `(B⁻¹, A⁻¹)`-subspace frame in
`S`. -/
theorem IsSubspaceFrame.isSubspaceFrame_dualFamily {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) :
    IsSubspaceFrame 𝕜 S hw.dualFamily B⁻¹ A⁻¹ := by
  refine isSubspaceFrame_iff_isHilbertFrame.mpr ⟨hw.dualFamily_mem, ?_⟩
  simpa [dualFamily] using hw.toSubmodule.isHilbertFrame_dualFamily

/-- Canonical dual synthesis operator `T_{\tilde{w}}^* : ℓ²(ι, 𝕜) →L[𝕜] H`, landing in `S`. -/
def IsSubspaceFrame.dualSynthesisCLM {S : Submodule 𝕜 H} [CompleteSpace S] {w : ι → H} {A B : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A B) : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H :=
  S.subtypeL.comp hw.toSubmodule.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM

/-- Definitional equation for `IsSubspaceFrame.dualSynthesisCLM`. -/
theorem IsSubspaceFrame.dualSynthesisCLM_def {S : Submodule 𝕜 H} [CompleteSpace S] {w : ι → H}
    {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) :
    hw.dualSynthesisCLM =
      S.subtypeL.comp hw.toSubmodule.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM := by
  rfl

/-- Pointwise membership `hw.dualSynthesisCLM c ∈ S` for every `c : ℓ²(ι, 𝕜)`. -/
@[simp] theorem IsSubspaceFrame.dualSynthesisCLM_apply_mem {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hw.dualSynthesisCLM c ∈ S :=
  Subtype.coe_prop _

/-- Unconditional `HasSum` series `∑' i, c i • hw.dualFamily i = hw.dualSynthesisCLM c` in `H`. -/
theorem IsSubspaceFrame.hasSum_dualSynthesisCLM {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    HasSum (fun i : ι ↦ c i • hw.dualFamily i) (hw.dualSynthesisCLM c) := by
  simpa only [dualSynthesisCLM, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_smul, dualFamily] using
    S.subtypeL.hasSum
      (hw.toSubmodule.isHilbertFrame_dualFamily.isBesselFamily.hasSum_synthesisCLM c)

/-- Singleton synthesis evaluation `hw.dualSynthesisCLM (lp.single 2 i a) = a • hw.dualFamily i`. -/
@[simp] theorem IsSubspaceFrame.dualSynthesisCLM_single [DecidableEq ι] {S : Submodule 𝕜 H}
    [CompleteSpace S] {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (i : ι) (a : 𝕜) :
    hw.dualSynthesisCLM (lp.single 2 i a) = a • hw.dualFamily i := by
  simp [dualSynthesisCLM, dualFamily]

/-- Adjoint relation between `hw.dualSynthesisCLM` and dual analysis on the orthogonal projection
onto `S`. -/
theorem IsSubspaceFrame.inner_dualSynthesisCLM_left {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (c : lp (fun _ : ι ↦ 𝕜) 2) (x : H) :
    ⟪hw.dualSynthesisCLM c, x⟫_𝕜 =
      ⟪c, hw.toSubmodule.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM
        (S.orthogonalProjectionOnto x)⟫_𝕜 := by
  have horth := Submodule.starProjection_inner_eq_zero (K := S) x (hw.dualSynthesisCLM c)
    (hw.dualSynthesisCLM_apply_mem c)
  rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero] at horth
  rw [horth, ← Submodule.coe_orthogonalProjectionOnto_apply, dualSynthesisCLM,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← Submodule.coe_inner]
  exact hw.toSubmodule.isHilbertFrame_dualFamily.isBesselFamily.inner_synthesisCLM_left c
    (S.orthogonalProjectionOnto x)

/-- Sharp dual-synthesis operator bound `‖hw.dualSynthesisCLM c‖ ≤ |w|_inf⁻¹ * ‖c‖` for a
subspace frame on a nontrivial closed subspace `S ≠ ⊥`. -/
theorem IsSubspaceFrame.norm_dualSynthesisCLM_apply_le {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (hSne : S ≠ ⊥)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    ‖hw.dualSynthesisCLM c‖ ≤ (subspaceFrameInf 𝕜 S w)⁻¹ * ‖c‖ := by
  have hinf_pos : 0 < subspaceFrameInf 𝕜 S w := hw.subspaceFrameInf_pos hSne
  let hf := hw.toSubmodule
  let u : S := hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM c
  have hu_eq : u = hf.frameEquiv.symm (hf.isBesselFamily.synthesisCLM c) := by
    refine ext_inner_right 𝕜 fun x ↦ ?_
    calc ⟪u, x⟫_𝕜 = ⟪c, hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x⟫_𝕜 :=
          hf.isHilbertFrame_dualFamily.isBesselFamily.inner_synthesisCLM_left c x
      _ = ⟪c, hf.isBesselFamily.analysisCLM (hf.frameEquiv.symm x)⟫_𝕜 := by
          rw [hf.analysisCLM_dualFamily, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe]
      _ = ⟪hf.isBesselFamily.synthesisCLM c, hf.frameEquiv.symm x⟫_𝕜 :=
          (hf.isBesselFamily.inner_synthesisCLM_left c _).symm
      _ = ⟪hf.frameEquiv.symm (hf.isBesselFamily.synthesisCLM c), x⟫_𝕜 :=
          (hf.isSelfAdjoint_frameEquiv_symm.isSymmetric _ x).symm
  have hTu_eq : hf.isBesselFamily.synthesisCLM (hf.isBesselFamily.analysisCLM u) =
      hf.isBesselFamily.synthesisCLM c := by
    rw [← IsBesselFamily.frameCLM_apply, hu_eq, hf.frameCLM_frameEquiv_symm]
  have horth : ⟪hf.isBesselFamily.analysisCLM u, c - hf.isBesselFamily.analysisCLM u⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, ← hf.isBesselFamily.inner_synthesisCLM_left,
      map_sub, hTu_eq, sub_self, inner_zero_left, map_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (hf.isBesselFamily.analysisCLM u) (c - hf.isBesselFamily.analysisCLM u) horth
  rw [add_sub_cancel] at hpyth
  have hTu_sq : ‖hf.isBesselFamily.analysisCLM u‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg ‖c - hf.isBesselFamily.analysisCLM u‖, hpyth]
  have hu_fs : frameSeminorm 𝕜 w (u : H) = ‖hf.isBesselFamily.analysisCLM u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hf.isBesselFamily.norm_analysisCLM_apply_sq]
    simp [frameSeminorm, Submodule.coe_inner]
  have hinf_le : subspaceFrameInf 𝕜 S w * ‖(u : H)‖ ≤ ‖c‖ := by
    calc subspaceFrameInf 𝕜 S w * ‖(u : H)‖ ≤ frameSeminorm 𝕜 w (u : H) :=
          hw.subspaceFrameInf_mul_le u.2
      _ = ‖hf.isBesselFamily.analysisCLM u‖ := hu_fs
      _ ≤ ‖c‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hTu_sq
  have hcoe_norm : ‖hw.dualSynthesisCLM c‖ = ‖(u : H)‖ := rfl
  rw [hcoe_norm]
  exact (le_inv_mul_iff₀ hinf_pos).mpr hinf_le

/-- Unconditional `HasSum` expansion `∑' i, ⟪w i, x⟫_𝕜 • hw.dualFamily i = x` for `x ∈ S`. -/
theorem IsSubspaceFrame.hasSum_inner_dualFamily {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) {x : H} (hx : x ∈ S) :
    HasSum (fun i : ι ↦ ⟪w i, x⟫_𝕜 • hw.dualFamily i) x := by
  have hterm : (fun i : ι ↦
      S.subtypeL (⟪(⟨w i, hw.mem i⟩ : S), (⟨x, hx⟩ : S)⟫_𝕜 • hw.toSubmodule.dualFamily i)) =
      fun i : ι ↦ ⟪w i, x⟫_𝕜 • hw.dualFamily i := by
    ext i
    rw [Submodule.subtypeL_apply, Submodule.coe_smul, Submodule.coe_inner, dualFamily]
  have h := S.subtypeL.hasSum (hw.toSubmodule.hasSum_inner_dualFamily (⟨x, hx⟩ : S))
  rwa [hterm] at h

/-- Unconditional `HasSum` expansion `∑' i, ⟪hw.dualFamily i, x⟫_𝕜 • w i = x` for `x ∈ S`. -/
theorem IsSubspaceFrame.hasSum_dualFamily_inner {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) {x : H} (hx : x ∈ S) :
    HasSum (fun i : ι ↦ ⟪hw.dualFamily i, x⟫_𝕜 • w i) x := by
  have hterm : (fun i : ι ↦
      S.subtypeL (⟪hw.toSubmodule.dualFamily i, (⟨x, hx⟩ : S)⟫_𝕜 • (⟨w i, hw.mem i⟩ : S))) =
      fun i : ι ↦ ⟪hw.dualFamily i, x⟫_𝕜 • w i := by
    ext i
    rw [Submodule.subtypeL_apply, Submodule.coe_smul, Submodule.coe_inner, dualFamily]
  have h := S.subtypeL.hasSum (hw.toSubmodule.hasSum_dualFamily_inner (⟨x, hx⟩ : S))
  rwa [hterm] at h

/-- Canonical dual synthesis applied to the analysis coefficients of `x ∈ S` recovers `x`. -/
theorem IsSubspaceFrame.dualSynthesisCLM_eq_self {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) {x : H} (hx : x ∈ S)
    {c : lp (fun _ : ι ↦ 𝕜) 2} (hc : ∀ i : ι, (c : ι → 𝕜) i = ⟪w i, x⟫_𝕜) :
    hw.dualSynthesisCLM c = x := by
  have hc_eq : c = hw.toSubmodule.isBesselFamily.analysisCLM ⟨x, hx⟩ := by
    ext i
    rw [IsBesselFamily.analysisCLM_apply, Submodule.coe_inner]
    exact hc i
  rw [hc_eq]
  exact congrArg Subtype.val (hw.toSubmodule.dualFamily_synthesisCLM_analysisCLM ⟨x, hx⟩)

private lemma linearMap_eq_zero_of_isSymmetric_of_re_inner_self_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {D : E →L[𝕜] E}
    (hD_sym : ∀ u v : E, ⟪D u, v⟫_𝕜 = ⟪u, D v⟫_𝕜)
    (hD_quad : ∀ z : E, RCLike.re ⟪D z, z⟫_𝕜 = 0) : D = 0 := by
  have hre : ∀ u v : E, RCLike.re ⟪D u, v⟫_𝕜 = 0 := fun u v ↦ by
    have h0 := hD_quad (u + v)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add,
      hD_quad u, hD_quad v, zero_add, add_zero] at h0
    have hswap : RCLike.re ⟪D v, u⟫_𝕜 = RCLike.re ⟪D u, v⟫_𝕜 := by
      rw [hD_sym v u, inner_re_symm]
    rw [hswap] at h0
    linarith
  ext x
  have hinner : ∀ y : E, ⟪D x, y⟫_𝕜 = 0 := fun y ↦ by
    have h0 := hre x ((conj ⟪D x, y⟫_𝕜) • y)
    rw [inner_smul_right, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hnorm : ‖D x‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (D x), hinner (D x), map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Tight-frame extremal constants satisfy `|w|_inf = √A` and `|w|_sup = √A` on `S ≠ ⊥`. -/
theorem IsSubspaceFrame.subspaceFrameInf_tight {S : Submodule 𝕜 H} {w : ι → H} {A : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A A) (hSne : S ≠ ⊥) : subspaceFrameInf 𝕜 S w = √A := by
  refine le_antisymm ?_ (hw.sqrt_le_subspaceFrameInf hSne)
  obtain ⟨x, hxS, hx1⟩ := unitSphere_nonempty_of_ne_bot hSne
  have hle : subspaceFrameInf 𝕜 S w ≤ frameSeminorm 𝕜 w x :=
    csInf_le (frameSeminorm_set_bddBelow hw) ⟨x, hxS, hx1, rfl⟩
  have hfs : frameSeminorm 𝕜 w x = √A := by
    have hbounds := frameSeminorm_bounds_on_subspace hw hxS
    rw [hx1, mul_one] at hbounds
    exact le_antisymm hbounds.2 hbounds.1
  exact hle.trans_eq hfs

/-- Tight-frame upper extremal constant satisfies `|w|_sup = √A` on `S ≠ ⊥`. -/
theorem IsSubspaceFrame.subspaceFrameSup_tight {S : Submodule 𝕜 H} {w : ι → H} {A : ℝ}
    (hw : IsSubspaceFrame 𝕜 S w A A) (hSne : S ≠ ⊥) : subspaceFrameSup 𝕜 S w = √A := by
  refine le_antisymm (hw.subspaceFrameSup_le_sqrt hSne) ?_
  obtain ⟨x, hxS, hx1⟩ := unitSphere_nonempty_of_ne_bot hSne
  have hle : frameSeminorm 𝕜 w x ≤ subspaceFrameSup 𝕜 S w :=
    le_csSup (frameSeminorm_set_bddAbove hw) ⟨x, hxS, hx1, rfl⟩
  have hfs : frameSeminorm 𝕜 w x = √A := by
    have hbounds := frameSeminorm_bounds_on_subspace hw hxS
    rw [hx1, mul_one] at hbounds
    exact le_antisymm hbounds.2 hbounds.1
  exact hfs.symm.trans_le hle

/-- Canonical dual of an `A`-tight subspace frame is `(A⁻¹ : 𝕜) • w i` (i.e., `|w|_fr⁻² • w i`,
NOT `|w|_fr⁻¹ • w i`). -/
theorem IsSubspaceFrame.dualFamily_eq_tight {S : Submodule 𝕜 H} [CompleteSpace S] {w : ι → H}
    {A : ℝ} (hw : IsSubspaceFrame 𝕜 S w A A) (i : ι) :
    hw.dualFamily i = ((A⁻¹ : ℝ) : 𝕜) • w i := by
  let hf := hw.toSubmodule
  let D : S →L[𝕜] S := hf.isBesselFamily.frameCLM - (A : 𝕜) • ContinuousLinearMap.id 𝕜 S
  have hD_sym : ∀ x y : S, ⟪D x, y⟫_𝕜 = ⟪x, D y⟫_𝕜 := fun x y ↦ by
    have hsym : ⟪hf.isBesselFamily.frameCLM x, y⟫_𝕜 = ⟪x, hf.isBesselFamily.frameCLM y⟫_𝕜 := by
      simpa only [ContinuousLinearMap.coe_coe] using
        hf.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric x y
    calc ⟪D x, y⟫_𝕜 = ⟪hf.isBesselFamily.frameCLM x, y⟫_𝕜 - (A : 𝕜) * ⟪x, y⟫_𝕜 := by
          simp [D, inner_sub_left, inner_smul_left, RCLike.conj_ofReal]
      _ = ⟪x, hf.isBesselFamily.frameCLM y⟫_𝕜 - ⟪x, (A : 𝕜) • y⟫_𝕜 := by
          rw [hsym, inner_smul_right]
      _ = ⟪x, D y⟫_𝕜 := by simp [D, inner_sub_right]
  have hD_quad : ∀ z : S, RCLike.re ⟪D z, z⟫_𝕜 = 0 := fun z ↦ by
    have hzf := (isHilbertFrame_iff.mp hf).2.2 z
    have htight : (∑' j : ι, ‖⟪(⟨w j, hw.mem j⟩ : S), z⟫_𝕜‖ ^ 2) = A * ‖z‖ ^ 2 :=
      le_antisymm hzf.2.2 hzf.2.1
    rw [sub_apply, inner_sub_left, map_sub,
      hf.isBesselFamily.re_inner_frameCLM_self, htight, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re, sub_self]
  have hframe_eq : hf.isBesselFamily.frameCLM = (A : 𝕜) • ContinuousLinearMap.id 𝕜 S :=
    sub_eq_zero.mp (linearMap_eq_zero_of_isSymmetric_of_re_inner_self_eq_zero hD_sym hD_quad)
  have happly : (A : 𝕜) • hf.dualFamily i = ⟨w i, hw.mem i⟩ := by
    have h := hf.frameCLM_frameEquiv_symm ⟨w i, hw.mem i⟩
    rw [hframe_eq, smul_apply, ContinuousLinearMap.id_apply, ← hf.dualFamily_apply] at h
    exact h
  have hsub : hf.dualFamily i = ((A⁻¹ : ℝ) : 𝕜) • ⟨w i, hw.mem i⟩ := by
    calc hf.dualFamily i = ((A⁻¹ : ℝ) : 𝕜) • ((A : 𝕜) • hf.dualFamily i) := by
          rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hw.pos.ne',
            RCLike.ofReal_one, one_smul]
      _ = ((A⁻¹ : ℝ) : 𝕜) • ⟨w i, hw.mem i⟩ := by rw [happly]
  exact congrArg Subtype.val hsub

/-- Tight-frame dual written with extremal constant `subspaceFrameInf`: on `S ≠ ⊥`,
`hw.dualFamily i = ((subspaceFrameInf 𝕜 S w ^ 2)⁻¹ : 𝕜) • w i`. -/
theorem IsSubspaceFrame.dualFamily_eq_subspaceFrameInf_sq_inv_smul {S : Submodule 𝕜 H}
    [CompleteSpace S] {w : ι → H} {A : ℝ} (hw : IsSubspaceFrame 𝕜 S w A A) (hSne : S ≠ ⊥)
    (i : ι) :
    hw.dualFamily i = (((subspaceFrameInf 𝕜 S w ^ 2)⁻¹ : ℝ) : 𝕜) • w i := by
  rw [hw.subspaceFrameInf_tight hSne, Real.sq_sqrt hw.pos.le]
  exact hw.dualFamily_eq_tight i

/-- Submodule inclusion is an isometry, so minimality transfers between `w : ι → H` (in ambient
`H`) and its subtype restriction `fun i ↦ (⟨w i, hw i⟩ : S)`. -/
theorem isMinimalFamily_subtype_iff {S : Submodule 𝕜 H} {w : ι → H} (hw : ∀ i : ι, w i ∈ S) :
    IsMinimalFamily 𝕜 (fun i : ι ↦ (⟨w i, hw i⟩ : S)) ↔ IsMinimalFamily 𝕜 w := by
  have hspan_sub : ∀ i : ι, Submodule.span 𝕜 (w '' {j : ι | j ≠ i}) ≤ S := fun i ↦
    Submodule.span_le.mpr (by rintro _ ⟨j, _, rfl⟩; exact hw j)
  have hmap : ∀ i : ι,
      Submodule.map S.subtype (Submodule.span 𝕜
        ((fun j : ι ↦ (⟨w j, hw j⟩ : S)) '' {j : ι | j ≠ i})) =
      Submodule.span 𝕜 (w '' {j : ι | j ≠ i}) := fun i ↦ by
    rw [Submodule.map_span]
    congr 1
    ext x
    simp
  have hcl_iff : ∀ i : ι,
      (⟨w i, hw i⟩ : S) ∈
        (Submodule.span 𝕜 ((fun j : ι ↦ (⟨w j, hw j⟩ : S)) '' {j : ι | j ≠ i})).topologicalClosure ↔
        w i ∈ (Submodule.span 𝕜 (w '' {j : ι | j ≠ i})).topologicalClosure := fun i ↦ by
    change (⟨w i, hw i⟩ : S) ∈ closure _ ↔ w i ∈ closure _
    rw [Metric.mem_closure_iff, Metric.mem_closure_iff]
    refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨z, hz, hdist⟩ := h ε hε
      refine ⟨(z : H), ?_, hdist⟩
      rw [← hmap i]
      exact ⟨z, hz, rfl⟩
    · obtain ⟨z, hz, hdist⟩ := h ε hε
      have hzS : z ∈ S := hspan_sub i hz
      have hz_mem : z ∈ Submodule.span 𝕜 (w '' {j : ι | j ≠ i}) := hz
      rw [← hmap i, Submodule.mem_map] at hz_mem
      obtain ⟨u, hu, hu_eq⟩ := hz_mem
      exact ⟨⟨z, hzS⟩, by rwa [show (⟨z, hzS⟩ : S) = u from Subtype.ext hu_eq.symm], hdist⟩
  simp_rw [isMinimalFamily_iff]
  exact forall_congr' fun i ↦ not_congr (hcl_iff i)

/-- Every minimal subspace frame restricts to a Riesz basis of `S`. -/
theorem IsSubspaceFrame.isRieszBasis_toSubmodule {S : Submodule 𝕜 H} [CompleteSpace S]
    {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B) (hm : IsMinimalFamily 𝕜 w) :
    IsRieszBasis 𝕜 (fun i : ι ↦ (⟨w i, hw.mem i⟩ : S)) A B :=
  hw.toSubmodule.isRieszBasis_of_isMinimalFamily ((isMinimalFamily_subtype_iff hw.mem).mpr hm)

/-- Biorthogonality `⟪hw.dualFamily i, w j⟫_𝕜 = if i = j then 1 else 0` for a minimal subspace
frame in a complete subspace `S`. -/
theorem IsSubspaceFrame.dualFamily_inner_eq_ite [DecidableEq ι] {S : Submodule 𝕜 H}
    [CompleteSpace S] {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B)
    (hm : IsMinimalFamily 𝕜 w) (i j : ι) :
    ⟪hw.dualFamily i, w j⟫_𝕜 = if i = j then 1 else 0 :=
  (hw.isRieszBasis_toSubmodule hm).dualFamily_inner_eq_ite i j

/-- Transposed biorthogonality `⟪w i, hw.dualFamily j⟫_𝕜 = if i = j then 1 else 0` for a minimal
subspace frame in a complete subspace `S`. -/
theorem IsSubspaceFrame.inner_dualFamily_eq_ite [DecidableEq ι] {S : Submodule 𝕜 H}
    [CompleteSpace S] {w : ι → H} {A B : ℝ} (hw : IsSubspaceFrame 𝕜 S w A B)
    (hm : IsMinimalFamily 𝕜 w) (i j : ι) :
    ⟪w i, hw.dualFamily j⟫_𝕜 = if i = j then 1 else 0 :=
  (hw.isRieszBasis_toSubmodule hm).inner_dualFamily_eq_ite i j

end Dual

/-! ### Domain-authentic finite-subspace, infinite-dimensional `ℓ²`, and sharpness witnesses -/

section Witnesses

private noncomputable def finThreeLiftMerc (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![mercedesBenzFrame i 0, mercedesBenzFrame i 1, 0]

private noncomputable def finThreeXYSubmodule : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) where
  carrier := { x : EuclideanSpace ℂ (Fin 3) | x 2 = 0 }
  add_mem' ha hb := by simp [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
  zero_mem' := by simp [Set.mem_ofPred_eq]
  smul_mem' c x hx := by simp [Set.mem_ofPred_eq] at hx ⊢; simp [hx]

private lemma mem_finThreeXYSubmodule {x : EuclideanSpace ℂ (Fin 3)} :
    x ∈ finThreeXYSubmodule ↔ x 2 = 0 := Iff.rfl

private noncomputable def finThreeXYIso :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] finThreeXYSubmodule where
  toFun y := ⟨WithLp.toLp 2 ![y 0, y 1, 0], rfl⟩
  invFun x := WithLp.toLp 2 ![x.1 0, x.1 1]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv x := Subtype.ext <| by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact x.2.symm
  map_add' y z := Subtype.ext <| by
    ext i
    fin_cases i <;> simp [PiLp.add_apply]
  map_smul' c y := Subtype.ext <| by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]
  norm_map' y := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg y)).mp (by
    change ‖WithLp.toLp 2 ![y 0, y 1, (0 : ℂ)]‖ ^ 2 = ‖y‖ ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two])

/-- Nontrivial proper-subspace tight-frame witness on `EuclideanSpace ℂ (Fin 3)`: lifting the
Mercedes-Benz frame onto `{x | x 2 = 0}` yields a `(3 / 2)`-tight non-minimal subspace frame
with `|w|_inf = |w|_sup = √(3 / 2)` and exact dual scaling `(2 / 3 : ℂ) • w i`. -/
theorem exists_properSubspace_tightFrame_finThree :
    ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (w : Fin 3 → EuclideanSpace ℂ (Fin 3)),
      S ≠ ⊥ ∧ S ≠ ⊤ ∧ IsClosed (S : Set (EuclideanSpace ℂ (Fin 3))) ∧
      IsSubspaceFrame ℂ S w (3 / 2) (3 / 2) ∧ ¬ IsMinimalFamily ℂ w ∧
      subspaceFrameInf ℂ S w = √(3 / 2) ∧ subspaceFrameSup ℂ S w = √(3 / 2) ∧
      (∀ (hw : IsSubspaceFrame ℂ S w (3 / 2) (3 / 2)) [CompleteSpace S] (i : Fin 3),
        hw.dualFamily i = (2 / 3 : ℂ) • w i) := by
  let S := finThreeXYSubmodule
  let w := finThreeLiftMerc
  have hSne : S ≠ ⊥ := fun hbot ↦ by
    have hmem : WithLp.toLp 2 ![1, 0, (0 : ℂ)] ∈ S := rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg (fun z : EuclideanSpace ℂ (Fin 3) ↦ z 0) hmem)
  have hSntop : S ≠ ⊤ := fun htop ↦ by
    have hmem : WithLp.toLp 2 ![0, 0, (1 : ℂ)] ∈ S := htop.symm ▸ trivial
    exact one_ne_zero (mem_finThreeXYSubmodule.mp hmem)
  have hSclosed : IsClosed (S : Set (EuclideanSpace ℂ (Fin 3))) :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) 2) continuous_const
  have hwmem : ∀ i : Fin 3, w i ∈ S := fun _ ↦ rfl
  have hiso : (fun i : Fin 3 ↦ (⟨w i, hwmem i⟩ : S)) =
      fun i : Fin 3 ↦ finThreeXYIso (mercedesBenzFrame i) := by
    ext i j; fin_cases j <;> rfl
  have hsub : IsHilbertFrame ℂ (fun i : Fin 3 ↦ (⟨w i, hwmem i⟩ : S)) (3 / 2) (3 / 2) := by
    rw [hiso, isHilbertFrame_map_linearIsometryEquiv_iff]
    exact isTightFrame_iff.mp isTightFrame_mercedesBenzFrame
  have hsf : IsSubspaceFrame ℂ S w (3 / 2) (3 / 2) :=
    isSubspaceFrame_iff_isHilbertFrame.mpr ⟨hwmem, hsub⟩
  have hnm : ¬ IsMinimalFamily ℂ w := fun hm ↦ by
    have hm_sub : IsMinimalFamily ℂ (fun i : Fin 3 ↦ (⟨w i, hwmem i⟩ : S)) :=
      (isMinimalFamily_subtype_iff hwmem).mpr hm
    rw [hiso, isMinimalFamily_map_linearIsometryEquiv_iff] at hm_sub
    exact not_isMinimalFamily_mercedesBenzFrame hm_sub
  refine ⟨S, w, hSne, hSntop, hSclosed, hsf, hnm, hsf.subspaceFrameInf_tight hSne,
    hsf.subspaceFrameSup_tight hSne, fun hw _ i ↦ ?_⟩
  simpa using hw.dualFamily_eq_tight (S := S) i

/-- Infinite-dimensional `ℓ²(ℕ, ℂ)` witness: on the closed codimension-1 subspace `{x | x 0 = 0}`,
the weighted orthonormal family `w n = (if n = 0 then 2 else 1) • e_{n+1}` is a minimal
`(1, 4)`-subspace frame with `|w|_inf = 1` and `|w|_sup = 2`. -/
theorem exists_infDim_subspaceFrame_minimal_l2 :
    ∃ (S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (w : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      S ≠ ⊥ ∧ S ≠ ⊤ ∧ IsClosed (S : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsSubspaceFrame ℂ S w 1 4 ∧ IsMinimalFamily ℂ w ∧
      subspaceFrameInf ℂ S w = 1 ∧ subspaceFrameSup ℂ S w = 2 := by
  let S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    (Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)})ᗮ
  let w : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦
    ((if n = 0 then (2 : ℝ) else 1 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) 1
  have hmem : ∀ n : ℕ, w n ∈ S := fun n ↦ by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [show w n =
      ((if n = 0 then (2 : ℝ) else 1 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) 1
      from rfl, inner_smul_left, inner_smul_right, lp.inner_single_left]
    simp
  have hmem_iff : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, x ∈ S ↔ x 0 = 0 := fun x ↦ by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h ↦ ?_, fun hx0 u hu ↦ ?_⟩
    · have h0 := h (lp.single 2 0 1) (Submodule.subset_span (Set.mem_singleton _))
      simpa [lp.inner_single_left] using h0
    · rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [inner_smul_left, lp.inner_single_left, hx0, inner_zero_right, mul_zero]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hnorm_sq : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, x ∈ S →
      ‖x‖ ^ 2 = ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 := fun x hx ↦ by
    have hs : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have hnorm : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
      simpa [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [hnorm, hs.tsum_eq_zero_add, (hmem_iff x).mp hx, norm_zero, zero_pow two_ne_zero, zero_add]
  have hinner_w : ∀ (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2),
      ⟪w n, x⟫_ℂ = ((if n = 0 then (2 : ℝ) else 1 : ℝ) : ℂ) * x (n + 1) := fun n x ↦ by
    rw [show w n =
      ((if n = 0 then (2 : ℝ) else 1 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) 1
      from rfl, inner_smul_left, lp.inner_single_left]
    simp [Complex.conj_ofReal]
  have hw_term : ∀ (x : lp (fun _ : ℕ ↦ ℂ) 2),
      (fun n : ℕ ↦ ‖⟪w n, x⟫_ℂ‖ ^ 2) =
        fun n : ℕ ↦ (if n = 0 then (4 : ℝ) else 1) * ‖x (n + 1)‖ ^ 2 := fun x ↦ by
    ext n
    rw [hinner_w n x]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, Complex.ofReal_ofNat, norm_mul, Complex.norm_ofNat, mul_pow]
      norm_num
    · simp [hn]
  have hsum_x : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      Summable (fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2) := fun x ↦ by
    have hs : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    exact hs.comp_injective Nat.succ_injective
  have hsf : IsSubspaceFrame ℂ S w 1 4 := by
    refine ⟨hmem, zero_lt_one, by norm_num, fun x hx ↦ ?_⟩
    rw [hw_term x]
    have hs4 : Summable (fun n : ℕ ↦ (if n = 0 then (4 : ℝ) else 1) * ‖x (n + 1)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (sq_nonneg _))
        ((hsum_x x).mul_left 4)
    refine ⟨hs4, ?_, ?_⟩
    · rw [one_mul, hnorm_sq x hx]
      exact (hsum_x x).tsum_le_tsum (fun n ↦
        le_mul_of_one_le_left (sq_nonneg _) (by split_ifs <;> norm_num)) hs4
    · rw [hnorm_sq x hx, ← tsum_mul_left]
      exact hs4.tsum_le_tsum (fun n ↦
        mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (sq_nonneg _))
        ((hsum_x x).mul_left 4)
  have hSne : S ≠ ⊥ := fun hbot ↦ by
    have hm1 : w 1 ∈ S := hmem 1
    rw [hbot, Submodule.mem_bot] at hm1
    have hval := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 2) hm1
    simp only [w, Nat.one_ne_zero, ↓reduceIte, Complex.ofReal_one, one_smul, lp.coeFn_zero,
      Pi.zero_apply, lp.single_apply_self] at hval
    exact one_ne_zero hval
  have hSntop : S ≠ ⊤ := fun htop ↦ by
    have hm0 : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 ∈ S := htop.symm ▸ trivial
    have hval := (hmem_iff _).mp hm0
    rw [lp.single_apply_self] at hval
    exact one_ne_zero hval
  have hmin : IsMinimalFamily ℂ w := by
    rw [isMinimalFamily_iff]
    intro i hmem_cl
    have hzero : ∀ x ∈ (Submodule.span ℂ (w '' {j : ℕ | j ≠ i})).topologicalClosure,
        ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i + 1) 1, x⟫_ℂ = 0 := by
      have hclosed : IsClosed {x : lp (fun _ : ℕ ↦ ℂ) 2 |
          ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i + 1) 1, x⟫_ℂ = 0} :=
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
      intro x hx
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
      have hspan_le : (Submodule.span ℂ (w '' {j : ℕ | j ≠ i}) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ⊆
          {y : lp (fun _ : ℕ ↦ ℂ) 2 |
            ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i + 1) 1, y⟫_ℂ = 0} := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨j, hj, rfl⟩
          have hji : j ≠ i := hj
          rw [Set.mem_ofPred_eq, show w j =
            ((if j = 0 then (2 : ℝ) else 1 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j + 1) 1
            from rfl, inner_smul_right, lp.inner_single_left]
          simp [Pi.single_eq_of_ne (by omega : i + 1 ≠ j + 1)]
        | zero => simp
        | add u v _ _ hu hv =>
          rw [Set.mem_ofPred_eq] at hu hv ⊢
          rw [inner_add_right, hu, hv, add_zero]
        | smul a u _ hu =>
          rw [Set.mem_ofPred_eq] at hu ⊢
          rw [inner_smul_right, hu, mul_zero]
      exact (closure_minimal hspan_le hclosed) hx
    have hi0 := hzero (w i) hmem_cl
    rw [show w i =
      ((if i = 0 then (2 : ℝ) else 1 : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i + 1) 1
      from rfl, inner_smul_right, lp.inner_single_left, lp.single_apply_self] at hi0
    simp at hi0
    split_ifs at hi0 <;> norm_num at hi0
  have hrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinf_eq : subspaceFrameInf ℂ S w = 1 := by
    refine le_antisymm ?_ (by simpa using hsf.sqrt_le_subspaceFrameInf hSne)
    let e2 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 2 1
    have he2S : e2 ∈ S := (hmem_iff e2).mpr (by simp [e2])
    have he2_norm : ‖e2‖ = 1 := by simp [e2, lp.norm_single]
    have he2_fs : frameSeminorm ℂ w e2 = 1 := by
      rw [frameSeminorm, hw_term e2]
      have heq : (fun n : ℕ ↦ (if n = 0 then (4 : ℝ) else 1) * ‖e2 (n + 1)‖ ^ 2) =
          fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0 := by
        ext n
        by_cases hn1 : n = 1
        · subst hn1; simp [e2]
        · simp [e2, hn1]
      rw [heq, tsum_ite_eq, Real.sqrt_one]
    exact (csInf_le (frameSeminorm_set_bddBelow hsf) ⟨e2, he2S, he2_norm, rfl⟩).trans_eq he2_fs
  have hsup_eq : subspaceFrameSup ℂ S w = 2 := by
    refine le_antisymm (hrt4 ▸ hsf.subspaceFrameSup_le_sqrt hSne) ?_
    let e1 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
    have he1S : e1 ∈ S := (hmem_iff e1).mpr (by simp [e1])
    have he1_norm : ‖e1‖ = 1 := by simp [e1, lp.norm_single]
    have he1_fs : frameSeminorm ℂ w e1 = 2 := by
      rw [frameSeminorm, hw_term e1]
      have heq : (fun n : ℕ ↦ (if n = 0 then (4 : ℝ) else 1) * ‖e1 (n + 1)‖ ^ 2) =
          fun n : ℕ ↦ if n = 0 then (4 : ℝ) else 0 := by
        ext n
        by_cases hn0 : n = 0
        · subst hn0; simp [e1]
        · simp [e1, hn0]
      rw [heq, tsum_ite_eq]
      exact hrt4
    exact he1_fs.symm.trans_le (le_csSup (frameSeminorm_set_bddAbove hsf)
      ⟨e1, he1S, he1_norm, rfl⟩)
  exact ⟨S, w, hSne, hSntop, Submodule.isClosed_orthogonal _, hsf, hmin, hinf_eq, hsup_eq⟩

/-- Negative/sharpness witness for the quadratic exponent `|w|_sup ^ 2`: for the scaled
orthonormal basis `w i = 2 • e_i` on `EuclideanSpace ℝ (Fin 2)`, `|w|_sup = 2` and
`‖e_0‖_w ^ 2 = 4 > 2 = |w|_sup * ‖e_0‖ ^ 2`, refuting a linear-exponent Bessel bound. -/
theorem exists_frameSeminorm_sq_gt_subspaceFrameSup_finTwo :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
      IsSubspaceFrame ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) w 4 4 ∧
      subspaceFrameSup ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) w = 2 ∧
      subspaceFrameSup ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) w * ‖x‖ ^ 2 <
        frameSeminorm ℝ w x ^ 2 := by
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    (2 : ℝ) • EuclideanSpace.single i (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hw : IsSubspaceFrame ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) w 4 4 := by
    refine ⟨fun _ ↦ trivial, by norm_num, le_rfl, fun y _ ↦ ⟨Summable.of_finite, ?_⟩⟩
    have hsum : (∑' i : Fin 2, ‖⟪w i, y⟫_ℝ‖ ^ 2) = 4 * ‖y‖ ^ 2 := by
      rw [tsum_fintype, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 2, ‖⟪w i, y⟫_ℝ‖ ^ 2 = 4 * ‖y i‖ ^ 2 := fun i ↦ by
        rw [show w i = (2 : ℝ) • EuclideanSpace.single i (1 : ℝ) from rfl, inner_smul_left]
        have hin : ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ = y i := by
          fin_cases i <;> simp [EuclideanSpace.single, PiLp.inner_apply]
        rw [hin]
        simp only [conj_trivial, norm_mul, Real.norm_ofNat, mul_pow]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    exact ⟨hsum.ge, hsum.le⟩
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≠ ⊥ := top_ne_bot
  have hrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsup : subspaceFrameSup ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) w = 2 :=
    hrt4 ▸ hw.subspaceFrameSup_tight htop
  have hx1 : ‖x‖ = 1 := by simp [x]
  have hxfs : frameSeminorm ℝ w x ^ 2 = 4 := by
    rw [frameSeminorm_sq, tsum_fintype, Fin.sum_univ_two]
    simp [w, x, inner_smul_left, EuclideanSpace.single, PiLp.inner_apply]
    norm_num
  refine ⟨w, x, hw, hsup, ?_⟩
  rw [hsup, hx1, hxfs]
  norm_num

end Witnesses

end PaperLib.InnerProductSpace
