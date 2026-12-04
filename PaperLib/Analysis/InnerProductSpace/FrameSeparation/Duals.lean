module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis

/-!
# Pseudo-Dual Families and Alternative Dual Frames

Synthesis pseudo-duals, analysis pseudo-duals, alternative dual frames, and the set of synthesis
pseudo-duals in inner product and Hilbert spaces over an `RCLike` scalar field `𝕜`.

## Main definitions

- Predicates and sets (`PaperLib.InnerProductSpace`): `IsSynthesisPseudoDual`,
  `IsAnalysisPseudoDual`, `IsAlternativeDualFrame`, `pseudoDualSet`.

## Main results

- Definitional and membership characterizations (`PaperLib.InnerProductSpace`):
  `isSynthesisPseudoDual_def`, `isSynthesisPseudoDual_iff`, `IsSynthesisPseudoDual.hasSum`,
  `IsSynthesisPseudoDual.tsum_eq`, `isAnalysisPseudoDual_def`, `isAnalysisPseudoDual_iff`,
  `isAnalysisPseudoDual_iff_isSynthesisPseudoDual_comm`, `IsAnalysisPseudoDual.hasSum`,
  `IsAnalysisPseudoDual.tsum_eq`, `isAlternativeDualFrame_def`, `isAlternativeDualFrame_iff`,
  `IsAlternativeDualFrame.isHilbertFrame`, `IsAlternativeDualFrame.isSynthesisPseudoDual`,
  `IsAlternativeDualFrame.isAnalysisPseudoDual`, `pseudoDualSet_def`, `mem_pseudoDualSet_iff`.
- Inner-product and Bessel characterizations (`PaperLib.InnerProductSpace`):
  `IsSynthesisPseudoDual.hasSum_inner`, `IsSynthesisPseudoDual.hasSum_inner_symm`,
  `IsSynthesisPseudoDual.isAnalysisPseudoDual`,
  `isSynthesisPseudoDual_iff_isAnalysisPseudoDual`,
  `IsBesselFamily.isSynthesisPseudoDual_iff_synthesisCLM_comp_analysisCLM`,
  `IsBesselFamily.isAlternativeDualFrame_iff_isHilbertFrame_and_pseudoDual`.
- Canonical dual, tight/Parseval self-duality, and non-uniqueness (`PaperLib.InnerProductSpace`):
  `IsHilbertFrame.isSynthesisPseudoDual_dualFamily`,
  `IsHilbertFrame.dualFamily_mem_pseudoDualSet`, `IsHilbertFrame.pseudoDualSet_nonempty`,
  `IsHilbertFrame.isAnalysisPseudoDual_dualFamily`,
  `IsHilbertFrame.isAlternativeDualFrame_dualFamily`, `IsTightFrame.frameCLM_eq_smul`,
  `IsTightFrame.dualFamily_eq_smul`, `IsParsevalFrame.frameCLM_eq_id`,
  `IsParsevalFrame.dualFamily_eq_self`, `IsParsevalFrame.isSynthesisPseudoDual_self`,
  `IsParsevalFrame.self_mem_pseudoDualSet`,
  `IsHilbertFrame.exists_oblique_alternativeDualFrame`, `IsHilbertFrame.exists_oblique_pseudoDual`.
- Equivalence transfers (`PaperLib.InnerProductSpace`):
  `isSynthesisPseudoDual_comp_equiv_iff`, `isAnalysisPseudoDual_comp_equiv_iff`,
  `isAlternativeDualFrame_comp_equiv_iff`, `isSynthesisPseudoDual_map_linearIsometryEquiv_iff`,
  `isAnalysisPseudoDual_map_linearIsometryEquiv_iff`,
  `isAlternativeDualFrame_map_linearIsometryEquiv_iff`.
- Non-vacuity and sharpness witnesses (`PaperLib.InnerProductSpace`):
  `dualFamily_mercedesBenzFrame`, `isAlternativeDualFrame_mercedesBenzFrame_canonical`,
  `exists_oblique_pseudoDual_mercedesBenzFrame`.

## References

* O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser, 2016,
  `doi:10.1007/978-3-319-25613-9`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  `doi:10.1007/978-0-8176-8224-8`.
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001,
  `doi:10.1007/978-1-4612-0003-1`.
* C. Heil, *A Basis Theory Primer*, Expanded ed., Birkhäuser, 2011,
  `doi:10.1007/978-0-8176-4687-5`.
* S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Birkhäuser, 2018,
  `doi:10.1007/978-0-8176-4815-2`.
-/

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

public noncomputable section

/-! ### Pseudo-dual families and alternative dual frames -/

section Defs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A family `w : ι → H` is a synthesis pseudo-dual of `v : ι → H` over `𝕜` if every `x : H`
admits the unconditional synthesis expansion `x = ∑' i, ⟪v i, x⟫_𝕜 • w i`. -/
def IsSynthesisPseudoDual (v w : ι → H) : Prop :=
  ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.IsSynthesisPseudoDual`. -/
theorem isSynthesisPseudoDual_def (v w : ι → H) :
    IsSynthesisPseudoDual 𝕜 v w = (∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsSynthesisPseudoDual`. -/
@[grind =] theorem isSynthesisPseudoDual_iff {v w : ι → H} :
    IsSynthesisPseudoDual 𝕜 v w ↔ ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x := by rfl

/-- Unconditional `HasSum` expansion `x = ∑' i, ⟪v i, x⟫_𝕜 • w i` for a synthesis pseudo-dual. -/
theorem IsSynthesisPseudoDual.hasSum {v w : ι → H} (h : IsSynthesisPseudoDual 𝕜 v w) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x := h x

/-- Unconditional `tsum` reconstruction `(∑' i, ⟪v i, x⟫_𝕜 • w i) = x`. -/
theorem IsSynthesisPseudoDual.tsum_eq {v w : ι → H} (h : IsSynthesisPseudoDual 𝕜 v w) (x : H) :
    (∑' i, ⟪v i, x⟫_𝕜 • w i) = x := (h x).tsum_eq

variable (𝕜) in
/-- A family `w : ι → H` is an analysis pseudo-dual of `v : ι → H` over `𝕜` if every `x : H`
admits the unconditional analysis expansion `x = ∑' i, ⟪w i, x⟫_𝕜 • v i`. -/
def IsAnalysisPseudoDual (v w : ι → H) : Prop :=
  ∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.IsAnalysisPseudoDual`. -/
theorem isAnalysisPseudoDual_def (v w : ι → H) :
    IsAnalysisPseudoDual 𝕜 v w = (∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsAnalysisPseudoDual`. -/
@[grind =] theorem isAnalysisPseudoDual_iff {v w : ι → H} :
    IsAnalysisPseudoDual 𝕜 v w ↔ ∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x := by rfl

/-- `w` is an analysis pseudo-dual of `v` iff `v` is a synthesis pseudo-dual of `w`. -/
theorem isAnalysisPseudoDual_iff_isSynthesisPseudoDual_comm {v w : ι → H} :
    IsAnalysisPseudoDual 𝕜 v w ↔ IsSynthesisPseudoDual 𝕜 w v := by rfl

/-- Unconditional `HasSum` expansion `x = ∑' i, ⟪w i, x⟫_𝕜 • v i` for an analysis pseudo-dual. -/
theorem IsAnalysisPseudoDual.hasSum {v w : ι → H} (h : IsAnalysisPseudoDual 𝕜 v w) (x : H) :
    HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x := h x

/-- Unconditional `tsum` reconstruction `(∑' i, ⟪w i, x⟫_𝕜 • v i) = x`. -/
theorem IsAnalysisPseudoDual.tsum_eq {v w : ι → H} (h : IsAnalysisPseudoDual 𝕜 v w) (x : H) :
    (∑' i, ⟪w i, x⟫_𝕜 • v i) = x := (h x).tsum_eq

variable (𝕜) in
/-- A family `w : ι → H` is an `(A_d, B_d)`-alternative dual frame of `v : ι → H` over `𝕜` if
`w` is an `(A_d, B_d)`-Hilbert frame that is both a synthesis and an analysis pseudo-dual of
`v`. -/
def IsAlternativeDualFrame (v w : ι → H) (A_d B_d : ℝ) : Prop :=
  IsHilbertFrame 𝕜 w A_d B_d ∧ IsSynthesisPseudoDual 𝕜 v w ∧ IsAnalysisPseudoDual 𝕜 v w

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.IsAlternativeDualFrame`. -/
theorem isAlternativeDualFrame_def (v w : ι → H) (A_d B_d : ℝ) :
    IsAlternativeDualFrame 𝕜 v w A_d B_d =
      (IsHilbertFrame 𝕜 w A_d B_d ∧ IsSynthesisPseudoDual 𝕜 v w ∧ IsAnalysisPseudoDual 𝕜 v w) := by
  rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsAlternativeDualFrame`. -/
@[grind =] theorem isAlternativeDualFrame_iff {v w : ι → H} {A_d B_d : ℝ} :
    IsAlternativeDualFrame 𝕜 v w A_d B_d ↔
      IsHilbertFrame 𝕜 w A_d B_d ∧ IsSynthesisPseudoDual 𝕜 v w ∧ IsAnalysisPseudoDual 𝕜 v w := by
  rfl

/-- An alternative dual frame is a Hilbert frame. -/
theorem IsAlternativeDualFrame.isHilbertFrame {v w : ι → H} {A_d B_d : ℝ}
    (hd : IsAlternativeDualFrame 𝕜 v w A_d B_d) : IsHilbertFrame 𝕜 w A_d B_d := hd.1

/-- An alternative dual frame is a synthesis pseudo-dual. -/
theorem IsAlternativeDualFrame.isSynthesisPseudoDual {v w : ι → H} {A_d B_d : ℝ}
    (hd : IsAlternativeDualFrame 𝕜 v w A_d B_d) : IsSynthesisPseudoDual 𝕜 v w := hd.2.1

/-- An alternative dual frame is an analysis pseudo-dual. -/
theorem IsAlternativeDualFrame.isAnalysisPseudoDual {v w : ι → H} {A_d B_d : ℝ}
    (hd : IsAlternativeDualFrame 𝕜 v w A_d B_d) : IsAnalysisPseudoDual 𝕜 v w := hd.2.2

variable (𝕜) in
/-- The set of all synthesis pseudo-dual families `w : ι → H` of `v : ι → H`. -/
def pseudoDualSet (v : ι → H) : Set (ι → H) :=
  {w | IsSynthesisPseudoDual 𝕜 v w}

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.pseudoDualSet`. -/
theorem pseudoDualSet_def (v : ι → H) :
    pseudoDualSet 𝕜 v = {w | IsSynthesisPseudoDual 𝕜 v w} := by rfl

/-- Membership characterization for `PaperLib.InnerProductSpace.pseudoDualSet`. -/
@[simp, grind =] theorem mem_pseudoDualSet_iff {v w : ι → H} :
    w ∈ pseudoDualSet 𝕜 v ↔ IsSynthesisPseudoDual 𝕜 v w := by rfl

end Defs

/-! ### Inner-product identities and Bessel pseudo-dual symmetry -/

section Characterizations

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Sesquilinear inner-product identity `⟪u, x⟫_𝕜 = ∑' i, ⟪v i, x⟫_𝕜 * ⟪u, w i⟫_𝕜` for a
synthesis pseudo-dual pair `(v, w)`. -/
theorem IsSynthesisPseudoDual.hasSum_inner {v w : ι → H}
    (h : IsSynthesisPseudoDual 𝕜 v w) (u x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 * ⟪u, w i⟫_𝕜) ⟪u, x⟫_𝕜 := by
  simpa [inner_smul_right] using (innerSL 𝕜 u).hasSum (h x)

/-- Conjugate-symmetric inner-product identity `⟪x, u⟫_𝕜 = ∑' i, ⟪w i, u⟫_𝕜 * ⟪x, v i⟫_𝕜` for a
synthesis pseudo-dual pair `(v, w)`. -/
theorem IsSynthesisPseudoDual.hasSum_inner_symm {v w : ι → H}
    (h : IsSynthesisPseudoDual 𝕜 v w) (u x : H) :
    HasSum (fun i ↦ ⟪w i, u⟫_𝕜 * ⟪x, v i⟫_𝕜) ⟪x, u⟫_𝕜 := by
  simpa [star_mul, mul_comm] using (h.hasSum_inner u x).star

section CompleteSpace

variable [CompleteSpace H]

private lemma hasSum_synthesisCLM_analysisCLM {v w : ι → H} {B₁ B₂ : ℝ}
    (hv : IsBesselFamily 𝕜 v B₁) (hw : IsBesselFamily 𝕜 w B₂) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) (hw.synthesisCLM (hv.analysisCLM x)) := by
  simpa [IsBesselFamily.analysisCLM_apply] using hw.hasSum_synthesisCLM (hv.analysisCLM x)

/-- Operator characterization of synthesis pseudo-duality for Bessel families `v` and `w` in a
Hilbert space: `IsSynthesisPseudoDual 𝕜 v w` iff `T_w^* ∘ T_v = id_H`. -/
theorem IsBesselFamily.isSynthesisPseudoDual_iff_synthesisCLM_comp_analysisCLM
    {v w : ι → H} {B₁ B₂ : ℝ} (hv : IsBesselFamily 𝕜 v B₁) (hw : IsBesselFamily 𝕜 w B₂) :
    IsSynthesisPseudoDual 𝕜 v w ↔
      hw.synthesisCLM.comp hv.analysisCLM = ContinuousLinearMap.id 𝕜 H := by
  refine ⟨fun h ↦ ?_, fun hcomp x ↦ ?_⟩
  · ext x
    exact (hasSum_synthesisCLM_analysisCLM hv hw x).unique (h x)
  · have hx : hw.synthesisCLM (hv.analysisCLM x) = x := DFunLike.congr_fun hcomp x
    simpa [hx] using hasSum_synthesisCLM_analysisCLM hv hw x

/-- For Bessel families `v` and `w` in a complete Hilbert space, every synthesis pseudo-dual is
an analysis pseudo-dual. -/
theorem IsSynthesisPseudoDual.isAnalysisPseudoDual {v w : ι → H} {B₁ B₂ : ℝ}
    (h : IsSynthesisPseudoDual 𝕜 v w) (hv : IsBesselFamily 𝕜 v B₁) (hw : IsBesselFamily 𝕜 w B₂) :
    IsAnalysisPseudoDual 𝕜 v w := by
  intro u
  have heq : hv.synthesisCLM (hw.analysisCLM u) = u := by
    refine ext_inner_right 𝕜 fun x ↦ ?_
    have hx : hw.synthesisCLM (hv.analysisCLM x) = x :=
      (hasSum_synthesisCLM_analysisCLM hv hw x).unique (h x)
    rw [hv.inner_synthesisCLM_left, ← inner_conj_symm, ← hw.inner_synthesisCLM_left, hx,
      inner_conj_symm]
  simpa [heq] using hasSum_synthesisCLM_analysisCLM hw hv u

/-- **Bessel pseudo-dual symmetry**: when both `v` and `w` are Bessel families in a complete
Hilbert space, `w` is a synthesis pseudo-dual of `v` iff `w` is an analysis pseudo-dual of `v`. -/
theorem isSynthesisPseudoDual_iff_isAnalysisPseudoDual {v w : ι → H} {B₁ B₂ : ℝ}
    (hv : IsBesselFamily 𝕜 v B₁) (hw : IsBesselFamily 𝕜 w B₂) :
    IsSynthesisPseudoDual 𝕜 v w ↔ IsAnalysisPseudoDual 𝕜 v w :=
  ⟨fun h ↦ h.isAnalysisPseudoDual hv hw,
    fun h ↦ (isAnalysisPseudoDual_iff_isSynthesisPseudoDual_comm.mp h).isAnalysisPseudoDual hw hv⟩

/-- When `v` is a Bessel family in a complete Hilbert space, `w` is an `(A_d, B_d)`-alternative
dual frame of `v` iff `w` is an `(A_d, B_d)`-Hilbert frame and a synthesis pseudo-dual of `v`. -/
theorem IsBesselFamily.isAlternativeDualFrame_iff_isHilbertFrame_and_pseudoDual
    {v w : ι → H} {B A_d B_d : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    IsAlternativeDualFrame 𝕜 v w A_d B_d ↔
      IsHilbertFrame 𝕜 w A_d B_d ∧ IsSynthesisPseudoDual 𝕜 v w :=
  ⟨fun hd ↦ ⟨hd.1, hd.2.1⟩,
    fun ⟨hw, hsyn⟩ ↦ ⟨hw, hsyn, hsyn.isAnalysisPseudoDual hv hw.isBesselFamily⟩⟩

end CompleteSpace

end Characterizations

/-! ### Canonical dual frames, tight/Parseval self-duality, and non-uniqueness -/

section CanonicalDual

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- The canonical dual family `hf.dualFamily` of a Hilbert frame is a synthesis pseudo-dual. -/
theorem IsHilbertFrame.isSynthesisPseudoDual_dualFamily {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) : IsSynthesisPseudoDual 𝕜 v hf.dualFamily :=
  hf.hasSum_inner_smul_dualFamily

/-- The canonical dual family `hf.dualFamily` belongs to `pseudoDualSet 𝕜 v`. -/
theorem IsHilbertFrame.dualFamily_mem_pseudoDualSet {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) : hf.dualFamily ∈ pseudoDualSet 𝕜 v :=
  IsHilbertFrame.isSynthesisPseudoDual_dualFamily hf

/-- Every Hilbert frame admits at least one synthesis pseudo-dual (its canonical dual). -/
theorem IsHilbertFrame.pseudoDualSet_nonempty {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) : (pseudoDualSet 𝕜 v).Nonempty :=
  ⟨hf.dualFamily, IsHilbertFrame.dualFamily_mem_pseudoDualSet hf⟩

/-- The canonical dual family `hf.dualFamily` of a Hilbert frame is an analysis pseudo-dual. -/
theorem IsHilbertFrame.isAnalysisPseudoDual_dualFamily {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) : IsAnalysisPseudoDual 𝕜 v hf.dualFamily :=
  hf.hasSum_inner_dualFamily_smul

/-- The canonical dual family `hf.dualFamily` of an `(A, B)`-Hilbert frame is an
`(B⁻¹, A⁻¹)`-alternative dual frame. -/
theorem IsHilbertFrame.isAlternativeDualFrame_dualFamily {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsAlternativeDualFrame 𝕜 v hf.dualFamily B⁻¹ A⁻¹ :=
  ⟨hf.isHilbertFrame_dualFamily, IsHilbertFrame.isSynthesisPseudoDual_dualFamily hf,
    IsHilbertFrame.isAnalysisPseudoDual_dualFamily hf⟩

private lemma eq_zero_of_isSelfAdjoint_of_inner_self_eq_zero {T : H →L[𝕜] H}
    (hT : IsSelfAdjoint T) (h0 : ∀ x : H, ⟪T x, x⟫_𝕜 = 0) : T = 0 :=
  ContinuousLinearMap.coe_injective
    ((LinearMap.IsSymmetric.inner_map_self_eq_zero
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)).mp h0)

/-- For an `A`-tight frame `v`, the frame operator equals scalar multiplication by `A`. -/
theorem IsTightFrame.frameCLM_eq_smul {v : ι → H} {A : ℝ} (ht : IsTightFrame 𝕜 v A) :
    (isTightFrame_iff.mp ht).isBesselFamily.frameCLM =
      (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  have hf := isTightFrame_iff.mp ht
  have hsmul_sa : IsSelfAdjoint ((A : 𝕜) • ContinuousLinearMap.id 𝕜 H) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
      simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  have hsub : IsSelfAdjoint (hf.isBesselFamily.frameCLM - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H) :=
    hf.isBesselFamily.isSelfAdjoint_frameCLM.sub hsmul_sa
  have h0 : ∀ x : H,
      ⟪(hf.isBesselFamily.frameCLM - (A : 𝕜) • ContinuousLinearMap.id 𝕜 H) x, x⟫_𝕜 = 0 := fun x ↦ by
    have hx := (isHilbertFrame_iff.mp hf).2.2 x
    have htsum : (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2 := le_antisymm hx.2.2 hx.2.1
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      hf.isBesselFamily.inner_frameCLM_self, htsum, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    push_cast
    ring
  exact sub_eq_zero.mp (eq_zero_of_isSelfAdjoint_of_inner_self_eq_zero hsub h0)

/-- For an `A`-tight frame `v`, the canonical dual family is `(A⁻¹ : 𝕜) • v`. -/
theorem IsTightFrame.dualFamily_eq_smul {v : ι → H} {A : ℝ} (ht : IsTightFrame 𝕜 v A) :
    (isTightFrame_iff.mp ht).dualFamily = fun i ↦ (A⁻¹ : 𝕜) • v i := by
  have hf := isTightFrame_iff.mp ht
  funext i
  have hA : (A : 𝕜) ≠ 0 := by exact_mod_cast (isHilbertFrame_iff.mp hf).1.ne'
  have hS : (A : 𝕜) • hf.frameEquiv.symm (v i) = v i := by
    have h1 : hf.isBesselFamily.frameCLM (hf.frameEquiv.symm (v i)) = v i :=
      hf.frameCLM_frameEquiv_symm (v i)
    rwa [IsTightFrame.frameCLM_eq_smul ht, smul_apply, ContinuousLinearMap.id_apply] at h1
  calc hf.dualFamily i = hf.frameEquiv.symm (v i) := hf.dualFamily_apply i
    _ = ((A⁻¹ : 𝕜) * (A : 𝕜)) • hf.frameEquiv.symm (v i) := by rw [inv_mul_cancel₀ hA, one_smul]
    _ = (A⁻¹ : 𝕜) • ((A : 𝕜) • hf.frameEquiv.symm (v i)) := (smul_smul _ _ _).symm
    _ = (A⁻¹ : 𝕜) • v i := by rw [hS]

/-- For a Parseval frame `v`, the frame operator is the identity. -/
theorem IsParsevalFrame.frameCLM_eq_id {v : ι → H} (hp : IsParsevalFrame 𝕜 v) :
    (isParsevalFrame_iff.mp hp).isBesselFamily.frameCLM = ContinuousLinearMap.id 𝕜 H := by
  simpa using IsTightFrame.frameCLM_eq_smul (isTightFrame_iff.mpr (isParsevalFrame_iff.mp hp))

/-- A Parseval frame coincides with its own canonical dual family. -/
theorem IsParsevalFrame.dualFamily_eq_self {v : ι → H} (hp : IsParsevalFrame 𝕜 v) :
    (isParsevalFrame_iff.mp hp).dualFamily = v := by
  simpa using IsTightFrame.dualFamily_eq_smul (isTightFrame_iff.mpr (isParsevalFrame_iff.mp hp))

/-- Every Parseval frame is a synthesis pseudo-dual of itself. -/
theorem IsParsevalFrame.isSynthesisPseudoDual_self {v : ι → H} (hp : IsParsevalFrame 𝕜 v) :
    IsSynthesisPseudoDual 𝕜 v v := by
  have h := IsHilbertFrame.isSynthesisPseudoDual_dualFamily (isParsevalFrame_iff.mp hp)
  rwa [IsParsevalFrame.dualFamily_eq_self hp] at h

/-- Every Parseval frame belongs to its own `pseudoDualSet`. -/
theorem IsParsevalFrame.self_mem_pseudoDualSet {v : ι → H} (hp : IsParsevalFrame 𝕜 v) :
    v ∈ pseudoDualSet 𝕜 v :=
  IsParsevalFrame.isSynthesisPseudoDual_self hp

/-- Every redundant Hilbert frame in a nontrivial Hilbert space admits an oblique alternative dual
frame distinct from its canonical dual family. -/
theorem IsHilbertFrame.exists_oblique_alternativeDualFrame [Nontrivial H]
    {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B)
    (hdep : ¬ LinearIndependent 𝕜 v) :
    ∃ w : ι → H, IsAlternativeDualFrame 𝕜 v w (4 * B)⁻¹ (2 * A⁻¹ + (2 * B)⁻¹) ∧
      w ≠ hf.dualFamily := by
  classical
  rw [linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨l, hl0, hlne⟩ := hdep
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl0
  have hsupp_ne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hlne
  obtain ⟨i₀, hi₀⟩ := hsupp_ne
  set L : ℝ := ∑ i ∈ l.support, ‖l i‖ ^ 2
  have hL_pos : 0 < L := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr
    (Finsupp.mem_support_iff.mp hi₀)))
    (Finset.single_le_sum (f := fun i ↦ ‖l i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hi₀)
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hA : 0 < A := (isHilbertFrame_iff.mp hf).1
  have hB : 0 < B := hA.trans_le (isHilbertFrame_iff.mp hf).2.1
  set t : ℝ := √((4 * B * L * ‖u‖ ^ 2)⁻¹)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (inv_pos.mpr (by positivity))
  have ht_sq : t ^ 2 * L * ‖u‖ ^ 2 = (4 * B)⁻¹ := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  let w : ι → H := fun i ↦ hf.dualFamily i + ((t : 𝕜) * star (l i)) • u
  have hsyn : IsSynthesisPseudoDual 𝕜 v w := by
    intro x
    have hpert_supp : ∀ i : ι, i ∉ l.support →
        ⟪v i, x⟫_𝕜 • (((t : 𝕜) * star (l i)) • u) = 0 := fun i hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, star_zero, mul_zero, zero_smul, smul_zero]
    have hpert_sum : ∑ i ∈ l.support, ⟪v i, x⟫_𝕜 • (((t : 𝕜) * star (l i)) • u) = 0 := by
      have hsc : (∑ i ∈ l.support, ⟪v i, x⟫_𝕜 • (((t : 𝕜) * star (l i)) • u)) =
          ((t : 𝕜) * ∑ i ∈ l.support, ⟪l i • v i, x⟫_𝕜) • u := by
        calc ∑ i ∈ l.support, ⟪v i, x⟫_𝕜 • (((t : 𝕜) * star (l i)) • u)
            = ∑ i ∈ l.support, ((t : 𝕜) * (star (l i) * ⟪v i, x⟫_𝕜)) • u :=
              Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; ring_nf
          _ = (∑ i ∈ l.support, (t : 𝕜) * ⟪l i • v i, x⟫_𝕜) • u := by
              simp_rw [← Finset.sum_smul, inner_smul_left, RCLike.star_def]
          _ = ((t : 𝕜) * ∑ i ∈ l.support, ⟪l i • v i, x⟫_𝕜) • u := by
              rw [Finset.mul_sum]
      rw [hsc, ← sum_inner, hl0, inner_zero_left, mul_zero, zero_smul]
    have hpert : HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • (((t : 𝕜) * star (l i)) • u)) 0 :=
      hpert_sum ▸ hasSum_sum_of_ne_finset_zero hpert_supp
    simpa [w, smul_add] using (IsHilbertFrame.isSynthesisPseudoDual_dualFamily hf x).add hpert
  have hframe : IsHilbertFrame 𝕜 w (4 * B)⁻¹ (2 * A⁻¹ + (2 * B)⁻¹) := by
    have hlow_pos : 0 < (4 * B)⁻¹ := inv_pos.mpr (by positivity)
    have hlow_le : (4 * B)⁻¹ ≤ 2 * A⁻¹ + (2 * B)⁻¹ := by
      have h1 : (4 * B)⁻¹ ≤ (2 * B)⁻¹ := (inv_anti₀ (by positivity) (by linarith)).trans_eq rfl
      have h2 : (0 : ℝ) ≤ 2 * A⁻¹ := by positivity
      linarith
    refine isHilbertFrame_iff.mpr ⟨hlow_pos, hlow_le, fun x ↦ ?_⟩
    let d : ι → 𝕜 := fun i ↦ ⟪hf.dualFamily i, x⟫_𝕜
    let p : ι → 𝕜 := fun i ↦ (t : 𝕜) * l i * ⟪u, x⟫_𝕜
    have hinner : ∀ i : ι, ⟪w i, x⟫_𝕜 = d i + p i := fun i ↦ by
      simp only [w, d, p, inner_add_left, inner_smul_left, RCLike.star_def, map_mul,
        starRingEnd_self_apply, RCLike.conj_ofReal]
    simp_rw [hinner]
    have hp_supp : ∀ i : ι, i ∉ l.support → ‖p i‖ ^ 2 = 0 := fun i hi ↦ by
      simp [p, Finsupp.notMem_support_iff.mp hi]
    have hp_sum : Summable (fun i ↦ ‖p i‖ ^ 2) := summable_of_ne_finset_zero hp_supp
    have hp_tsum_le : (∑' i, ‖p i‖ ^ 2) ≤ (4 * B)⁻¹ * ‖x‖ ^ 2 := by
      rw [tsum_eq_sum hp_supp]
      have hcalc : ∑ i ∈ l.support, ‖p i‖ ^ 2 = (t ^ 2 * L) * ‖⟪u, x⟫_𝕜‖ ^ 2 := by
        simp only [p, norm_mul, RCLike.norm_ofReal, abs_of_nonneg ht_pos.le, mul_pow, L,
          Finset.sum_mul, Finset.mul_sum]
      have hcs : ‖⟪u, x⟫_𝕜‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        simpa [mul_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) u x) 2
      calc ∑ i ∈ l.support, ‖p i‖ ^ 2 = (t ^ 2 * L) * ‖⟪u, x⟫_𝕜‖ ^ 2 := hcalc
        _ ≤ (t ^ 2 * L) * (‖u‖ ^ 2 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (t ^ 2 * L * ‖u‖ ^ 2) * ‖x‖ ^ 2 := by ring
        _ = (4 * B)⁻¹ * ‖x‖ ^ 2 := by rw [ht_sq]
    have hd_spec := (isHilbertFrame_iff.mp hf.isHilbertFrame_dualFamily).2.2 x
    have hup_pt : ∀ i : ι, ‖d i + p i‖ ^ 2 ≤ 2 * ‖d i‖ ^ 2 + 2 * ‖p i‖ ^ 2 := fun i ↦ by
      have htri : ‖d i + p i‖ ^ 2 ≤ (‖d i‖ + ‖p i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      nlinarith [sq_nonneg (‖d i‖ - ‖p i‖)]
    have hsum_dp : Summable (fun i ↦ ‖d i + p i‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hup_pt
        ((hd_spec.1.mul_left 2).add (hp_sum.mul_left 2))
    refine ⟨hsum_dp, ?_, ?_⟩
    · have hlow_pt : ∀ i : ι, (1 / 2 : ℝ) * ‖d i‖ ^ 2 - ‖p i‖ ^ 2 ≤ ‖d i + p i‖ ^ 2 := fun i ↦ by
        have htri : ‖d i‖ ^ 2 ≤ (‖d i + p i‖ + ‖p i‖) ^ 2 := by
          simpa [add_sub_cancel_right] using
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (d i + p i) (p i)) 2
        nlinarith [sq_nonneg (‖d i + p i‖ - ‖p i‖)]
      have htsum_le := ((hd_spec.1.mul_left (1 / 2 : ℝ)).sub hp_sum).tsum_le_tsum hlow_pt hsum_dp
      rw [Summable.tsum_sub (hd_spec.1.mul_left (1 / 2 : ℝ)) hp_sum, tsum_mul_left] at htsum_le
      have h1 : (4 * B)⁻¹ * ‖x‖ ^ 2 = (1 / 2 : ℝ) * (B⁻¹ * ‖x‖ ^ 2) - (4 * B)⁻¹ * ‖x‖ ^ 2 := by
        ring
      linarith [hd_spec.2.1]
    · have htsum_le := hsum_dp.tsum_le_tsum hup_pt
        ((hd_spec.1.mul_left 2).add (hp_sum.mul_left 2))
      rw [Summable.tsum_add (hd_spec.1.mul_left 2) (hp_sum.mul_left 2),
        tsum_mul_left, tsum_mul_left] at htsum_le
      have h1 : 2 * (A⁻¹ * ‖x‖ ^ 2) + 2 * ((4 * B)⁻¹ * ‖x‖ ^ 2) =
          (2 * A⁻¹ + (2 * B)⁻¹) * ‖x‖ ^ 2 := by ring
      linarith [hd_spec.2.2]
  have hana : IsAnalysisPseudoDual 𝕜 v w :=
    (isSynthesisPseudoDual_iff_isAnalysisPseudoDual hf.isBesselFamily hframe.isBesselFamily).mp hsyn
  refine ⟨w, ⟨hframe, hsyn, hana⟩, fun heq ↦ ?_⟩
  have h0 : w i₀ = hf.dualFamily i₀ := congrFun heq i₀
  have hsmul : ((t : 𝕜) * star (l i₀)) • u = 0 := by
    simpa [w] using sub_eq_zero.mpr h0
  rcases smul_eq_zero.mp hsmul with hc | hu0
  · rcases mul_eq_zero.mp hc with ht0 | hl0'
    · exact ht_pos.ne' (RCLike.ofReal_eq_zero.mp ht0)
    · exact Finsupp.mem_support_iff.mp hi₀ (star_eq_zero.mp hl0')
  · exact hu hu0

/-- Every redundant Hilbert frame in a nontrivial Hilbert space admits a synthesis pseudo-dual
distinct from its canonical dual family. -/
theorem IsHilbertFrame.exists_oblique_pseudoDual [Nontrivial H]
    {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B)
    (hdep : ¬ LinearIndependent 𝕜 v) :
    ∃ w : ι → H, IsSynthesisPseudoDual 𝕜 v w ∧ w ≠ hf.dualFamily :=
  let ⟨w, hd, hne⟩ := IsHilbertFrame.exists_oblique_alternativeDualFrame hf hdep
  ⟨w, hd.isSynthesisPseudoDual, hne⟩

end CanonicalDual

/-! ### Equivalence transfers under reindexing and linear isometries -/

section EquivalenceTransfers

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Invariance of `IsSynthesisPseudoDual` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isSynthesisPseudoDual_comp_equiv_iff {ι' : Type*} {v w : ι → H} (σ : ι' ≃ ι) :
    IsSynthesisPseudoDual 𝕜 (v ∘ σ) (w ∘ σ) ↔ IsSynthesisPseudoDual 𝕜 v w :=
  forall_congr' fun x ↦ σ.hasSum_iff (f := fun i ↦ ⟪v i, x⟫_𝕜 • w i)

/-- Invariance of `IsAnalysisPseudoDual` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isAnalysisPseudoDual_comp_equiv_iff {ι' : Type*} {v w : ι → H} (σ : ι' ≃ ι) :
    IsAnalysisPseudoDual 𝕜 (v ∘ σ) (w ∘ σ) ↔ IsAnalysisPseudoDual 𝕜 v w :=
  isSynthesisPseudoDual_comp_equiv_iff σ

/-- Invariance of `IsAlternativeDualFrame` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isAlternativeDualFrame_comp_equiv_iff {ι' : Type*} {v w : ι → H} {A_d B_d : ℝ}
    (σ : ι' ≃ ι) :
    IsAlternativeDualFrame 𝕜 (v ∘ σ) (w ∘ σ) A_d B_d ↔
      IsAlternativeDualFrame 𝕜 v w A_d B_d := by
  simp only [isAlternativeDualFrame_iff, isHilbertFrame_comp_equiv_iff,
    isSynthesisPseudoDual_comp_equiv_iff, isAnalysisPseudoDual_comp_equiv_iff]

/-- Invariance of `IsSynthesisPseudoDual` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isSynthesisPseudoDual_map_linearIsometryEquiv_iff {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v w : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    IsSynthesisPseudoDual 𝕜 (fun i ↦ e (v i)) (fun i ↦ e (w i)) ↔
      IsSynthesisPseudoDual 𝕜 v w := by
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := (e.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasSum (h (e x))
    simpa [e.inner_map_map] using hx
  · have hy := (e.toContinuousLinearEquiv.toContinuousLinearMap).hasSum (h (e.symm y))
    have hinner : ∀ i, ⟪e (v i), y⟫_𝕜 = ⟪v i, e.symm y⟫_𝕜 := fun i ↦ by
      simpa using e.inner_map_map (v i) (e.symm y)
    simpa [hinner] using hy

/-- Invariance of `IsAnalysisPseudoDual` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isAnalysisPseudoDual_map_linearIsometryEquiv_iff {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v w : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    IsAnalysisPseudoDual 𝕜 (fun i ↦ e (v i)) (fun i ↦ e (w i)) ↔
      IsAnalysisPseudoDual 𝕜 v w :=
  isSynthesisPseudoDual_map_linearIsometryEquiv_iff e

/-- Invariance of `IsAlternativeDualFrame` under a surjective linear isometry
`e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isAlternativeDualFrame_map_linearIsometryEquiv_iff {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v w : ι → H} {A_d B_d : ℝ}
    (e : H ≃ₗᵢ[𝕜] H') :
    IsAlternativeDualFrame 𝕜 (fun i ↦ e (v i)) (fun i ↦ e (w i)) A_d B_d ↔
      IsAlternativeDualFrame 𝕜 v w A_d B_d := by
  simp only [isAlternativeDualFrame_iff, isHilbertFrame_map_linearIsometryEquiv_iff,
    isSynthesisPseudoDual_map_linearIsometryEquiv_iff,
    isAnalysisPseudoDual_map_linearIsometryEquiv_iff]

end EquivalenceTransfers

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- The canonical dual family of `mercedesBenzFrame` is `(2 / 3 : ℂ) • mercedesBenzFrame`. -/
theorem dualFamily_mercedesBenzFrame :
    (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).dualFamily =
      fun i ↦ (2 / 3 : ℂ) • mercedesBenzFrame i := by
  rw [IsTightFrame.dualFamily_eq_smul isTightFrame_mercedesBenzFrame]
  norm_num

/-- The canonical dual `(2 / 3 : ℂ) • mercedesBenzFrame` is a `(2 / 3, 2 / 3)`-alternative
dual frame of `mercedesBenzFrame`. -/
theorem isAlternativeDualFrame_mercedesBenzFrame_canonical :
    IsAlternativeDualFrame ℂ mercedesBenzFrame
      (fun i ↦ (2 / 3 : ℂ) • mercedesBenzFrame i) (2 / 3) (2 / 3) := by
  have h := IsHilbertFrame.isAlternativeDualFrame_dualFamily
    (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame)
  rw [dualFamily_mercedesBenzFrame, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num] at h
  exact h

/-- `mercedesBenzFrame` admits an oblique `(1 / 6, 5 / 3)`-alternative dual frame (hence a
synthesis pseudo-dual) distinct from its canonical dual family. -/
theorem exists_oblique_pseudoDual_mercedesBenzFrame :
    ∃ w : Fin 3 → EuclideanSpace ℂ (Fin 2),
      IsAlternativeDualFrame ℂ mercedesBenzFrame w (1 / 6) (5 / 3) ∧
        IsSynthesisPseudoDual ℂ mercedesBenzFrame w ∧
        w ≠ (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).dualFamily := by
  have hdep : ¬ LinearIndependent ℂ mercedesBenzFrame := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    simp at hle
  obtain ⟨w, hd, hne⟩ := IsHilbertFrame.exists_oblique_alternativeDualFrame
    (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame) hdep
  rw [show (4 * (3 / 2 : ℝ))⁻¹ = 1 / 6 by norm_num,
    show 2 * (3 / 2 : ℝ)⁻¹ + (2 * (3 / 2 : ℝ))⁻¹ = 5 / 3 by norm_num] at hd
  exact ⟨w, hd, hd.isSynthesisPseudoDual, hne⟩

private def paddedBasisFinTwo : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | _ + 2 => 0

private def nonBesselPseudoDualFinTwo : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | _ + 2 => WithLp.toLp 2 ![1, 0]

/- Non-Bessel synthesis pseudo-dual witness on `EuclideanSpace ℂ (Fin 2)`: there exist a
Parseval frame `v` and a family `w ∈ pseudoDualSet ℂ v` that fails the Bessel property for every
bound `B : ℝ`. -/
example :
    ∃ v w : ℕ → EuclideanSpace ℂ (Fin 2),
      IsParsevalFrame ℂ v ∧ w ∈ pseudoDualSet ℂ v ∧ ∀ B : ℝ, ¬ IsBesselFamily ℂ w B := by
  refine ⟨paddedBasisFinTwo, nonBesselPseudoDualFinTwo, ?_, ?_, ?_⟩
  · refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
    have hsupp : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → ‖⟪paddedBasisFinTwo n, x⟫_ℂ‖ ^ 2 = 0 := by
      intro n hn; match n with
      | 0 => simp at hn
      | 1 => simp at hn
      | _ + 2 => simp [paddedBasisFinTwo]
    have htsum : (∑' n : ℕ, ‖⟪paddedBasisFinTwo n, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp [paddedBasisFinTwo, PiLp.inner_apply, Fin.sum_univ_two]
    exact ⟨summable_of_ne_finset_zero hsupp, by simp [htsum], by simp [htsum]⟩
  · intro x
    have hsupp : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
        ⟪paddedBasisFinTwo n, x⟫_ℂ • nonBesselPseudoDualFinTwo n = 0 := by
      intro n hn; match n with
      | 0 => simp at hn
      | 1 => simp at hn
      | _ + 2 => simp [paddedBasisFinTwo]
    have hsum : ∑ n ∈ ({0, 1} : Finset ℕ),
        ⟪paddedBasisFinTwo n, x⟫_ℂ • nonBesselPseudoDualFinTwo n = x := by
      rw [Finset.sum_pair (by decide)]
      ext i; fin_cases i <;>
        simp [paddedBasisFinTwo, nonBesselPseudoDualFinTwo, PiLp.inner_apply, Fin.sum_univ_two]
    simpa [hsum] using hasSum_sum_of_ne_finset_zero hsupp
  · intro B hw
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      simpa [Function.comp_def, nonBesselPseudoDualFinTwo, e₀, he₀] using
        (hw.summable e₀).comp_injective (Nat.succ_injective.comp Nat.succ_injective)
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

end Witnesses

end
end PaperLib.InnerProductSpace
