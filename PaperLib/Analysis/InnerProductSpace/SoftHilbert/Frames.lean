module

public import PaperLib.Analysis.GeneralizedFrame.DualCascade
public import PaperLib.Analysis.InnerProductSpace.SoftHilbert.Operators

/-!
# Soft Frames, Dual Soft Frames, and Soft $\ell^2$-Direct Sums

Soft Bessel families, soft Hilbert frames, tight, Parseval, and exact soft frames, the soft
frame operator and its Loewner-order characterization, canonical dual soft frames, dual soft frame
pairs, soft $\ell^2$-direct sums `SoftDirectSum` of soft Hilbert spaces, bounded soft linear
operators to and from soft direct sums together with fiber decompositions and adjoints, and
parameter-varying witnesses on `WeightedSoftHilbert`.

## Main declarations

* Soft Bessel families & soft frames (`PaperLib.InnerProductSpace`): `IsSoftBesselWithBound`,
  `IsSoftBessel`, `IsSoftFrameWithBounds`, `IsSoftFrame`, `IsTightSoftFrameWithBound`,
  `IsTightSoftFrame`, `IsParsevalSoftFrame`, `IsExactSoftFrame`,
  `isSoftBesselWithBound_iff_forall`, `isSoftBessel_iff_forall`,
  `isSoftFrameWithBounds_iff_forall`, `isSoftFrame_iff_forall`,
  `isTightSoftFrameWithBound_iff_forall`, `isTightSoftFrame_iff_forall`,
  `isParsevalSoftFrame_iff_forall`, `isExactSoftFrame_iff_forall`,
  `isExactSoftFrame_of_forall_fiber`.
* Soft frame operator, canonical dual, & dual pairs (`PaperLib.InnerProductSpace`): `softFrameOp`,
  `fiber_softFrameOp`, `hasSum_softFrameOp_fiber`, `hasSum_softFrameOp`,
  `re_softInner_softFrameOp_self`, `isSoftSelfAdjoint_softFrameOp`,
  `isSoftPositive_softFrameOp`, `IsSoftBesselWithBound.softFrameOp_le`,
  `IsSoftFrameWithBounds.smulId_le_softFrameOp`, `IsSoftFrameWithBounds.softFrameOp_le_smulId`,
  `isSoftFrameWithBounds_iff_smulId_le_softFrameOp`, `isSoftFrame_iff_isUnit_softFrameOp`,
  `canonicalDualSoftFrame`, `fiber_canonicalDualSoftFrame`,
  `IsSoftFrameWithBounds.ringInverse_softFrameOp_bounds`,
  `IsSoftFrameWithBounds.canonicalDualSoftFrame`, `IsSoftFrame.canonicalDualSoftFrame`,
  `IsTightSoftFrameWithBound.softFrameOp_eq`, `IsTightSoftFrameWithBound.canonicalDualSoftFrame_eq`,
  `IsDualSoftFramePair`, `isDualSoftFramePair_iff_forall_isDualFramePair`,
  `IsDualSoftFramePair.symm`, `IsDualSoftFramePair.softHasSum_symm`,
  `IsSoftFrameWithBounds.isDualSoftFramePair_canonicalDualSoftFrame`,
  `IsSoftFrame.isDualSoftFramePair_canonicalDualSoftFrame`.
* Soft $\ell^2$-direct sums (`PaperLib.InnerProductSpace`): `softDirectSumSet`,
  `isSoftVectorSpace_softDirectSumSet`, `SoftDirectSum`, `SoftDirectSum.equivSubspaceElements`,
  `SoftDirectSum.softNorm`, `SoftDirectSum.softInner`, `SoftDirectSum.softInner_apply`,
  `SoftDirectSum.norm_softInner_le`, `SoftDirectSum.IsSoftCauchy`, `SoftDirectSum.SoftTendsto`,
  `SoftDirectSum.SoftHasSum`, `SoftDirectSum.complete`.
* Bounded soft operators on direct sums (`PaperLib.InnerProductSpace`): `SoftDirectSumToSoftCLM`,
  `SoftDirectSumToSoftCLM.fiber`, `SoftDirectSumToSoftCLM.ofFiber`,
  `SoftDirectSumToSoftCLM.softOpNorm`, `SoftDirectSumToSoftCLM.softOpNorm_le_iff`,
  `SoftDirectSum.SoftTendsto.map`, `SoftDirectSum.SoftHasSum.map`, `SoftToDirectSumCLM`,
  `SoftToDirectSumCLM.fiber`, `SoftToDirectSumCLM.ofFiber`, `SoftToDirectSumCLM.softOpNorm`,
  `SoftToDirectSumCLM.softOpNorm_le_iff`, `SoftDirectSumToSoftCLM.adjoint`,
  `SoftDirectSumToSoftCLM.softInner_adjoint_right`,
  `SoftDirectSumToSoftCLM.softInner_adjoint_left`, `SoftDirectSumToSoftCLM.compToSoftCLM`,
  `SoftDirectSumToSoftCLM.isSoftPositive_comp_adjoint`.
* Weighted witnesses (`PaperLib.InnerProductSpace.WeightedSoftHilbert`): `weightedTightSoftFrame`,
  `isTightSoftFrameWithBound_weightedTightSoftFrame`, `softFrameOp_weightedTightSoftFrame`,
  `canonicalDualSoftFrame_weightedTightSoftFrame`, `weightedBasisSoftFrame`,
  `isSoftFrameWithBounds_weightedBasisSoftFrame`, `not_isTightSoftFrame_weightedBasisSoftFrame`,
  `isExactSoftFrame_weightedBasisSoftFrame`, `softFrameOp_weightedBasisSoftFrame`,
  `canonicalDualSoftFrame_weightedBasisSoftFrame`, `isDualSoftFramePair_weightedBasisSoftFrame`,
  `weightedDirectSumWitness`, `weightedDirectSumWitness_softNorm`,
  `weightedFrameSynthesisCLM`, `weightedFrameSynthesisCLM_comp_adjoint_eq_softFrameOp`.

## References

* O. Ferrer, A. Sierra, and J. Sanabria, *Soft Frames in Soft Hilbert Spaces*, Mathematics
  9(18) (2021), 2249, doi:10.3390/math9182249.
* S. Das and S. K. Samanta, *Operators on Soft Inner Product Spaces*, Fuzzy Information and
  Engineering 6(4) (2014), 435–450, doi:10.1016/j.fiae.2015.01.003.
* M. I. Yazar, T. Bilgin, S. Bayramov, and Ç. Gündüz Aras, *A new view on soft normed spaces*,
  International Mathematical Forum 9 (2014), 1149–1159, doi:10.12988/imf.2014.4470.
* D. Molodtsov, *Soft set theory—First results*, Computers & Mathematics with Applications
  37(4–5) (1999), 19–31, doi:10.1016/S0898-1221(99)00056-5.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  doi:10.1007/978-0-8176-8224-8.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  doi:10.1007/978-1-4757-3828-5.
-/

public section

noncomputable section

open Filter Topology _root_.InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace lp

namespace PaperLib.InnerProductSpace

/-! ### Soft Bessel families and soft frames -/

section SoftFrameDefs

variable {𝕜 U ι A : Type*} [RCLike 𝕜] [AddCommGroup U] [Module 𝕜 U] [SoftInnerProductSpace 𝕜 U A]
variable (𝕜) in
/-- Soft `B`-Bessel predicate: `0 ≤ B a` and `∑' j, ‖softInner x (f j) a‖ ^ 2 ≤ B a * ‖x‖_a ^ 2`. -/
def IsSoftBesselWithBound (f : ι → A → U) (B : A → ℝ) : Prop :=
  (∀ a : A, 0 ≤ B a) ∧ ∀ (x : A → U) (a : A),
    Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) ∧
      (∑' j, ‖softInner x (f j) a‖ ^ 2) ≤ B a * softNorm x a ^ 2
variable (𝕜) in
lemma isSoftBesselWithBound_def (f : ι → A → U) (B : A → ℝ) : IsSoftBesselWithBound 𝕜 f B ↔
    (∀ a : A, 0 ≤ B a) ∧ ∀ (x : A → U) (a : A), Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) ∧
      (∑' j, ‖softInner x (f j) a‖ ^ 2) ≤ B a * softNorm x a ^ 2 := Iff.rfl
variable (𝕜) in
@[grind =] lemma isSoftBesselWithBound_iff (f : ι → A → U) (B : A → ℝ) :
    IsSoftBesselWithBound 𝕜 f B ↔ (∀ a : A, 0 ≤ B a) ∧ ∀ (x : A → U) (a : A),
      Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) ∧
        (∑' j, ‖softInner x (f j) a‖ ^ 2) ≤ B a * softNorm x a ^ 2 := Iff.rfl
lemma IsSoftBesselWithBound.nonneg {f : ι → A → U} {B : A → ℝ}
    (hf : IsSoftBesselWithBound 𝕜 f B) (a : A) : 0 ≤ B a := hf.1 a
lemma IsSoftBesselWithBound.summable {f : ι → A → U} {B : A → ℝ}
    (hf : IsSoftBesselWithBound 𝕜 f B) (x : A → U) (a : A) :
    Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) := (hf.2 x a).1
lemma IsSoftBesselWithBound.tsum_le {f : ι → A → U} {B : A → ℝ}
    (hf : IsSoftBesselWithBound 𝕜 f B) (x : A → U) (a : A) :
    (∑' j, ‖softInner x (f j) a‖ ^ 2) ≤ B a * softNorm x a ^ 2 := (hf.2 x a).2
lemma IsSoftBesselWithBound.mono {f : ι → A → U} {B B' : A → ℝ}
    (hf : IsSoftBesselWithBound 𝕜 f B) (hBB' : SoftLe B B') : IsSoftBesselWithBound 𝕜 f B' :=
  ⟨fun a ↦ (hf.nonneg a).trans ((softLe_iff _ _).mp hBB' a), fun x a ↦ ⟨hf.summable x a,
    (hf.tsum_le x a).trans (mul_le_mul_of_nonneg_right ((softLe_iff _ _).mp hBB' a) (sq_nonneg _))⟩⟩
/-- Fiberwise characterization of `IsSoftBesselWithBound`. -/
theorem isSoftBesselWithBound_iff_forall {f : ι → A → U} {B : A → ℝ} :
    IsSoftBesselWithBound 𝕜 f B ↔
      ∀ a : A, IsBesselFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) (B a) := by
  rw [isSoftBesselWithBound_iff]; simp_rw [isBesselFamily_iff]
  refine ⟨fun ⟨hB, hx⟩ a ↦ ⟨hB a, fun u ↦ ?_⟩, fun h ↦ ⟨fun a ↦ (h a).1, fun x a ↦ ?_⟩⟩
  · simpa only [← SoftFiber.norm_def u, softInner_eq_fiberInner, SoftFiber.of_val] using
      hx (fun _ ↦ u.val) a
  · simpa only [SoftFiber.norm_of x a, (softInner_eq_fiberInner x _ a).symm] using
      (h a).2 (SoftFiber.of U a (x a))
variable (𝕜) in
/-- A family `f : ι → A → U` is a soft Bessel family if it admits a soft real bound `B`. -/
def IsSoftBessel (f : ι → A → U) : Prop := ∃ B : A → ℝ, IsSoftBesselWithBound 𝕜 f B
variable (𝕜) in
lemma isSoftBessel_def (f : ι → A → U) :
    IsSoftBessel 𝕜 f ↔ ∃ B : A → ℝ, IsSoftBesselWithBound 𝕜 f B := Iff.rfl
variable (𝕜) in
@[grind =] lemma isSoftBessel_iff (f : ι → A → U) :
    IsSoftBessel 𝕜 f ↔ ∃ B : A → ℝ, IsSoftBesselWithBound 𝕜 f B := Iff.rfl
lemma IsSoftBesselWithBound.isSoftBessel {f : ι → A → U} {B : A → ℝ}
    (hf : IsSoftBesselWithBound 𝕜 f B) : IsSoftBessel 𝕜 f := ⟨B, hf⟩
lemma IsSoftBessel.summable {f : ι → A → U} (hf : IsSoftBessel 𝕜 f) (x : A → U) (a : A) :
    Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) := let ⟨_, hB⟩ := hf; hB.summable x a
/-- Fiberwise characterization of `IsSoftBessel`. -/
theorem isSoftBessel_iff_forall {f : ι → A → U} :
    IsSoftBessel 𝕜 f ↔
      ∀ a : A, ∃ B : ℝ, IsBesselFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) B := by
  rw [isSoftBessel_iff]; simp_rw [isSoftBesselWithBound_iff_forall]
  exact ⟨fun ⟨B, hB⟩ a ↦ ⟨B a, hB a⟩, fun h ↦ ⟨fun a ↦ (h a).choose, fun a ↦ (h a).choose_spec⟩⟩
variable (𝕜) in
/-- Soft `(C, D)`-frame predicate: `0 < C a ≤ D a` and two-sided soft energy bounds. -/
def IsSoftFrameWithBounds (f : ι → A → U) (C D : A → ℝ) : Prop :=
  (∀ a : A, 0 < C a) ∧ (∀ a : A, C a ≤ D a) ∧ ∀ (x : A → U) (a : A),
    Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) ∧
      C a * softNorm x a ^ 2 ≤ (∑' j, ‖softInner x (f j) a‖ ^ 2) ∧
        (∑' j, ‖softInner x (f j) a‖ ^ 2) ≤ D a * softNorm x a ^ 2
variable (𝕜) in
lemma isSoftFrameWithBounds_def (f : ι → A → U) (C D : A → ℝ) :
    IsSoftFrameWithBounds 𝕜 f C D ↔ (∀ a : A, 0 < C a) ∧ (∀ a : A, C a ≤ D a) ∧
      ∀ (x : A → U) (a : A), Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) ∧
        C a * softNorm x a ^ 2 ≤ (∑' j, ‖softInner x (f j) a‖ ^ 2) ∧
          (∑' j, ‖softInner x (f j) a‖ ^ 2) ≤ D a * softNorm x a ^ 2 := Iff.rfl
variable (𝕜) in
@[grind =] lemma isSoftFrameWithBounds_iff (f : ι → A → U) (C D : A → ℝ) :
    IsSoftFrameWithBounds 𝕜 f C D ↔ (∀ a : A, 0 < C a) ∧ (∀ a : A, C a ≤ D a) ∧
      ∀ (x : A → U) (a : A), Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) ∧
        C a * softNorm x a ^ 2 ≤ (∑' j, ‖softInner x (f j) a‖ ^ 2) ∧
          (∑' j, ‖softInner x (f j) a‖ ^ 2) ≤ D a * softNorm x a ^ 2 := Iff.rfl
lemma IsSoftFrameWithBounds.lower_pos {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) (a : A) : 0 < C a := hf.1 a
lemma IsSoftFrameWithBounds.le {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) (a : A) : C a ≤ D a := hf.2.1 a
lemma IsSoftFrameWithBounds.upper_pos {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) (a : A) : 0 < D a := (hf.lower_pos a).trans_le (hf.le a)
lemma IsSoftFrameWithBounds.summable {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) (x : A → U) (a : A) :
    Summable (fun j ↦ ‖softInner x (f j) a‖ ^ 2) := (hf.2.2 x a).1
lemma IsSoftFrameWithBounds.lower_le {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) (x : A → U) (a : A) :
    C a * softNorm x a ^ 2 ≤ ∑' j, ‖softInner x (f j) a‖ ^ 2 := (hf.2.2 x a).2.1
lemma IsSoftFrameWithBounds.le_upper {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) (x : A → U) (a : A) :
    (∑' j, ‖softInner x (f j) a‖ ^ 2) ≤ D a * softNorm x a ^ 2 := (hf.2.2 x a).2.2
lemma IsSoftFrameWithBounds.isSoftBesselWithBound {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) : IsSoftBesselWithBound 𝕜 f D :=
  ⟨fun a ↦ (hf.upper_pos a).le, fun x a ↦ ⟨hf.summable x a, hf.le_upper x a⟩⟩
lemma IsSoftFrameWithBounds.isSoftBessel {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) : IsSoftBessel 𝕜 f := hf.isSoftBesselWithBound.isSoftBessel
lemma IsSoftFrameWithBounds.mono {f : ι → A → U} {C D C' D' : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) (hC' : SoftLt (softConst A 0) C')
    (hCC' : SoftLe C' C) (hDD' : SoftLe D D') : IsSoftFrameWithBounds 𝕜 f C' D' :=
  ⟨fun a ↦ by simpa [softConst_apply] using (softLt_iff _ _).mp hC' a,
    fun a ↦ ((softLe_iff _ _).mp hCC' a).trans ((hf.le a).trans ((softLe_iff _ _).mp hDD' a)),
    fun x a ↦ ⟨hf.summable x a,
      (mul_le_mul_of_nonneg_right ((softLe_iff _ _).mp hCC' a)
        (sq_nonneg _)).trans (hf.lower_le x a),
      (hf.le_upper x a).trans
        (mul_le_mul_of_nonneg_right ((softLe_iff _ _).mp hDD' a) (sq_nonneg _))⟩⟩
/-- Fiberwise characterization of `IsSoftFrameWithBounds`. -/
theorem isSoftFrameWithBounds_iff_forall {f : ι → A → U} {C D : A → ℝ} :
    IsSoftFrameWithBounds 𝕜 f C D ↔
      ∀ a : A, IsHilbertFrame 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) (C a) (D a) := by
  rw [isSoftFrameWithBounds_iff]; simp_rw [isHilbertFrame_iff]
  refine ⟨fun ⟨hC, hCD, hx⟩ a ↦ ⟨hC a, hCD a, fun u ↦ ?_⟩,
    fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2.1, fun x a ↦ ?_⟩⟩
  · simpa only [← SoftFiber.norm_def u, softInner_eq_fiberInner, SoftFiber.of_val] using
      hx (fun _ ↦ u.val) a
  · simpa only [SoftFiber.norm_of x a, (softInner_eq_fiberInner x _ a).symm] using
      (h a).2.2 (SoftFiber.of U a (x a))
variable (𝕜) in
/-- A family `f : ι → A → U` is a soft frame if it admits soft frame bounds `C, D : A → ℝ`. -/
def IsSoftFrame (f : ι → A → U) : Prop := ∃ C D : A → ℝ, IsSoftFrameWithBounds 𝕜 f C D
variable (𝕜) in
lemma isSoftFrame_def (f : ι → A → U) :
    IsSoftFrame 𝕜 f ↔ ∃ C D : A → ℝ, IsSoftFrameWithBounds 𝕜 f C D := Iff.rfl
variable (𝕜) in
@[grind =] lemma isSoftFrame_iff (f : ι → A → U) :
    IsSoftFrame 𝕜 f ↔ ∃ C D : A → ℝ, IsSoftFrameWithBounds 𝕜 f C D := Iff.rfl
lemma IsSoftFrameWithBounds.isSoftFrame {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) : IsSoftFrame 𝕜 f := ⟨C, D, hf⟩
lemma IsSoftFrame.isSoftBessel {f : ι → A → U} (hf : IsSoftFrame 𝕜 f) : IsSoftBessel 𝕜 f :=
  let ⟨_, _, hCD⟩ := hf; hCD.isSoftBessel
/-- Fiberwise characterization of `IsSoftFrame`. -/
theorem isSoftFrame_iff_forall {f : ι → A → U} :
    IsSoftFrame 𝕜 f ↔
      ∀ a : A, ∃ C D : ℝ, IsHilbertFrame 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) C D := by
  rw [isSoftFrame_iff]; simp_rw [isSoftFrameWithBounds_iff_forall]
  exact ⟨fun ⟨C, D, hCD⟩ a ↦ ⟨C a, D a, hCD a⟩, fun h ↦
    ⟨fun a ↦ (h a).choose, fun a ↦ (h a).choose_spec.choose,
      fun a ↦ (h a).choose_spec.choose_spec⟩⟩
variable (𝕜) in
/-- A family `f : ι → A → U` is a `C`-tight soft frame if it is a soft `(C, C)`-frame. -/
def IsTightSoftFrameWithBound (f : ι → A → U) (C : A → ℝ) : Prop := IsSoftFrameWithBounds 𝕜 f C C
variable (𝕜) in
lemma isTightSoftFrameWithBound_def (f : ι → A → U) (C : A → ℝ) :
    IsTightSoftFrameWithBound 𝕜 f C ↔ IsSoftFrameWithBounds 𝕜 f C C := Iff.rfl
variable (𝕜) in
@[grind =] lemma isTightSoftFrameWithBound_iff (f : ι → A → U) (C : A → ℝ) :
    IsTightSoftFrameWithBound 𝕜 f C ↔ IsSoftFrameWithBounds 𝕜 f C C := Iff.rfl
lemma IsTightSoftFrameWithBound.tsum_eq {f : ι → A → U} {C : A → ℝ}
    (hf : IsTightSoftFrameWithBound 𝕜 f C) (x : A → U) (a : A) :
    (∑' j, ‖softInner x (f j) a‖ ^ 2) = C a * softNorm x a ^ 2 :=
  le_antisymm (hf.le_upper x a) (hf.lower_le x a)
/-- Fiberwise characterization of `IsTightSoftFrameWithBound`. -/
theorem isTightSoftFrameWithBound_iff_forall {f : ι → A → U} {C : A → ℝ} :
    IsTightSoftFrameWithBound 𝕜 f C ↔
      ∀ a : A, IsTightFrame 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) (C a) := by
  simp only [isTightSoftFrameWithBound_iff, isTightFrame_iff, isSoftFrameWithBounds_iff_forall]
variable (𝕜) in
/-- A family `f : ι → A → U` is a tight soft frame if it is `C`-tight for some `C : A → ℝ`. -/
def IsTightSoftFrame (f : ι → A → U) : Prop := ∃ C : A → ℝ, IsTightSoftFrameWithBound 𝕜 f C
variable (𝕜) in
lemma isTightSoftFrame_def (f : ι → A → U) :
    IsTightSoftFrame 𝕜 f ↔ ∃ C : A → ℝ, IsTightSoftFrameWithBound 𝕜 f C := Iff.rfl
variable (𝕜) in
@[grind =] lemma isTightSoftFrame_iff (f : ι → A → U) :
    IsTightSoftFrame 𝕜 f ↔ ∃ C : A → ℝ, IsTightSoftFrameWithBound 𝕜 f C := Iff.rfl
lemma IsTightSoftFrameWithBound.isTightSoftFrame {f : ι → A → U} {C : A → ℝ}
    (hf : IsTightSoftFrameWithBound 𝕜 f C) : IsTightSoftFrame 𝕜 f := ⟨C, hf⟩
lemma IsTightSoftFrame.isSoftFrame {f : ι → A → U} (hf : IsTightSoftFrame 𝕜 f) :
    IsSoftFrame 𝕜 f := let ⟨_, hC⟩ := hf; hC.isSoftFrame
/-- Fiberwise characterization of `IsTightSoftFrame`. -/
theorem isTightSoftFrame_iff_forall {f : ι → A → U} :
    IsTightSoftFrame 𝕜 f ↔
      ∀ a : A, ∃ C : ℝ, IsTightFrame 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) C := by
  rw [isTightSoftFrame_iff]; simp_rw [isTightSoftFrameWithBound_iff_forall]
  exact ⟨fun ⟨C, hC⟩ a ↦ ⟨C a, hC a⟩, fun h ↦ ⟨fun a ↦ (h a).choose, fun a ↦ (h a).choose_spec⟩⟩
variable (𝕜) in
/-- A Parseval soft frame is a `(softConst A 1, softConst A 1)`-soft frame. -/
def IsParsevalSoftFrame (f : ι → A → U) : Prop :=
  IsSoftFrameWithBounds 𝕜 f (softConst A 1) (softConst A 1)
variable (𝕜) in
lemma isParsevalSoftFrame_def (f : ι → A → U) :
    IsParsevalSoftFrame 𝕜 f ↔ IsSoftFrameWithBounds 𝕜 f (softConst A 1) (softConst A 1) := Iff.rfl
variable (𝕜) in
@[grind =] lemma isParsevalSoftFrame_iff (f : ι → A → U) :
    IsParsevalSoftFrame 𝕜 f ↔ IsSoftFrameWithBounds 𝕜 f (softConst A 1) (softConst A 1) := Iff.rfl
lemma IsParsevalSoftFrame.tsum_eq {f : ι → A → U} (hf : IsParsevalSoftFrame 𝕜 f)
    (x : A → U) (a : A) : (∑' j, ‖softInner x (f j) a‖ ^ 2) = softNorm x a ^ 2 := by
  simpa [softConst_apply] using IsTightSoftFrameWithBound.tsum_eq hf x a
lemma IsParsevalSoftFrame.isTightSoftFrameWithBound {f : ι → A → U}
    (hf : IsParsevalSoftFrame 𝕜 f) : IsTightSoftFrameWithBound 𝕜 f (softConst A 1) := hf
/-- Fiberwise characterization of `IsParsevalSoftFrame`. -/
theorem isParsevalSoftFrame_iff_forall {f : ι → A → U} :
    IsParsevalSoftFrame 𝕜 f ↔
      ∀ a : A, IsParsevalFrame 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) := by
  simp only [isParsevalSoftFrame_iff, isParsevalFrame_iff, isSoftFrameWithBounds_iff_forall,
    softConst_apply]
variable (𝕜) in
/-- A soft frame `f : ι → A → U` is exact if removing any index `j : ι` fails to be a soft frame. -/
def IsExactSoftFrame (f : ι → A → U) : Prop :=
  IsSoftFrame 𝕜 f ∧ ∀ j : ι, ¬ IsSoftFrame 𝕜 (fun i : {i : ι // i ≠ j} ↦ f i.1)
variable (𝕜) in
lemma isExactSoftFrame_def (f : ι → A → U) : IsExactSoftFrame 𝕜 f ↔
    IsSoftFrame 𝕜 f ∧ ∀ j : ι, ¬ IsSoftFrame 𝕜 (fun i : {i : ι // i ≠ j} ↦ f i.1) := Iff.rfl
variable (𝕜) in
@[grind =] lemma isExactSoftFrame_iff (f : ι → A → U) : IsExactSoftFrame 𝕜 f ↔
    IsSoftFrame 𝕜 f ∧ ∀ j : ι, ¬ IsSoftFrame 𝕜 (fun i : {i : ι // i ≠ j} ↦ f i.1) := Iff.rfl
lemma IsExactSoftFrame.isSoftFrame {f : ι → A → U} (hf : IsExactSoftFrame 𝕜 f) :
    IsSoftFrame 𝕜 f := hf.1
lemma IsExactSoftFrame.not_isSoftFrame_erase {f : ι → A → U} (hf : IsExactSoftFrame 𝕜 f)
    (j : ι) : ¬ IsSoftFrame 𝕜 (fun i : {i : ι // i ≠ j} ↦ f i.1) := hf.2 j
/-- Exact fiberwise characterization of `IsExactSoftFrame` (arbitrary `A`). -/
theorem isExactSoftFrame_iff_forall {f : ι → A → U} :
    IsExactSoftFrame 𝕜 f ↔
      (∀ a : A, ∃ C D : ℝ, IsHilbertFrame 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) C D) ∧
        ∀ j : ι, ∃ a : A, ∀ C D : ℝ,
          ¬ IsHilbertFrame 𝕜 (fun i : {i : ι // i ≠ j} ↦ SoftFiber.of U a (f i.1 a)) C D := by
  rw [isExactSoftFrame_iff, isSoftFrame_iff_forall]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [isSoftFrame_iff_forall]; push Not; rfl
/-- If `A` is nonempty and every fiber of `f` is an exact Hilbert frame, then `f` is exact. -/
theorem isExactSoftFrame_of_forall_fiber [Nonempty A] {f : ι → A → U}
    (hf : ∀ a : A, (∃ C D : ℝ, IsHilbertFrame 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) C D) ∧
      ∀ j : ι, ∀ C D : ℝ,
        ¬ IsHilbertFrame 𝕜 (fun i : {i : ι // i ≠ j} ↦ SoftFiber.of U a (f i.1 a)) C D) :
    IsExactSoftFrame 𝕜 f :=
  isExactSoftFrame_iff_forall.mpr
    ⟨fun a ↦ (hf a).1, fun j ↦ ⟨Classical.arbitrary A, (hf (Classical.arbitrary A)).2 j⟩⟩

end SoftFrameDefs

/-! ### Soft frame operator, canonical dual soft frame, and dual pairs -/

section DualSoftFramePairBasic

variable {𝕜 U ι A : Type*} [RCLike 𝕜] [AddCommGroup U] [Module 𝕜 U] [SoftInnerProductSpace 𝕜 U A]
variable (𝕜) in
/-- Dual soft frame pair: both families are soft frames and `∑ j, softInner x (f j) • g j = x`. -/
def IsDualSoftFramePair (f g : ι → A → U) : Prop :=
  IsSoftFrame 𝕜 f ∧ IsSoftFrame 𝕜 g ∧
    ∀ x : A → U, SoftHasSum (fun j ↦ (fun a ↦ softInner x (f j) a) • g j) x
variable (𝕜) in
lemma isDualSoftFramePair_def (f g : ι → A → U) :
    IsDualSoftFramePair 𝕜 f g ↔ IsSoftFrame 𝕜 f ∧ IsSoftFrame 𝕜 g ∧
      ∀ x : A → U, SoftHasSum (fun j ↦ (fun a ↦ softInner x (f j) a) • g j) x := Iff.rfl
variable (𝕜) in
@[grind =] lemma isDualSoftFramePair_iff (f g : ι → A → U) :
    IsDualSoftFramePair 𝕜 f g ↔ IsSoftFrame 𝕜 f ∧ IsSoftFrame 𝕜 g ∧
      ∀ x : A → U, SoftHasSum (fun j ↦ (fun a ↦ softInner x (f j) a) • g j) x := Iff.rfl
/-- For finite `A`, `IsDualSoftFramePair 𝕜 f g` holds iff every fiber pair is a dual frame pair. -/
theorem isDualSoftFramePair_iff_forall_isDualFramePair [Finite A] {f g : ι → A → U} :
    IsDualSoftFramePair 𝕜 f g ↔
      ∀ a : A, IsDualFramePair 𝕜
        (fun j ↦ SoftFiber.of U a (f j a)) (fun j ↦ SoftFiber.of U a (g j a)) := by
  rw [isDualSoftFramePair_iff, isSoftFrame_iff_forall, isSoftFrame_iff_forall]
  simp_rw [isDualFramePair_iff, softHasSum_iff_forall_hasSum]
  refine ⟨fun ⟨hf, hg, hsum⟩ a ↦ ⟨hf a, hg a, fun u ↦ ?_⟩,
    fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2.1, fun x a ↦ ?_⟩⟩
  · simpa only [Pi.smul_apply', SoftFiber.of_smul, softInner_eq_fiberInner, SoftFiber.of_val]
      using hsum (fun _ ↦ u.val) a
  · simpa only [Pi.smul_apply', SoftFiber.of_smul, softInner_eq_fiberInner] using
      (h a).2.2 (SoftFiber.of U a (x a))

end DualSoftFramePairBasic

section SoftFrameOperator

local instance instCompleteSpaceSoftFiberFrames {𝕜 U A : Type*} [RCLike 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [SoftNormedSpace 𝕜 U A] [IsSoftComplete 𝕜 U A] (a : A) :
    CompleteSpace (SoftFiber U a) :=
  completeSpace_softFiber_of_isSoftComplete (𝕜 := 𝕜) a

variable {𝕜 U ι A : Type*} [RCLike 𝕜] [AddCommGroup U] [Module 𝕜 U]
  [SoftInnerProductSpace 𝕜 U A] [IsSoftComplete 𝕜 U A]
variable (𝕜) in
/-- Soft frame operator `softFrameOp 𝕜 f : SoftCLM 𝕜 U U A`, assembled fiberwise via `gFrameCLM`. -/
def softFrameOp (f : ι → A → U) : SoftCLM 𝕜 U U A :=
  SoftCLM.ofFiber fun a ↦ gFrameCLM (scalarGFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a)))
lemma softFrameOp_def (f : ι → A → U) : softFrameOp 𝕜 f =
    SoftCLM.ofFiber (fun a ↦ gFrameCLM (scalarGFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a)))) := by
  rw [softFrameOp]
@[simp, grind =] lemma fiber_softFrameOp (f : ι → A → U) (a : A) :
    (softFrameOp 𝕜 f).fiber a = gFrameCLM (scalarGFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a))) :=
  SoftCLM.fiber_ofFiber _ a
/-- Fiberwise unconditional series representation of `softFrameOp 𝕜 f` (arbitrary `A`). -/
theorem hasSum_softFrameOp_fiber {f : ι → A → U} (hf : IsSoftBessel 𝕜 f) (x : A → U) (a : A) :
    HasSum (fun j ↦ SoftFiber.of U a (((fun b ↦ softInner x (f j) b) • f j) a))
      (SoftFiber.of U a (softFrameOp 𝕜 f x a)) := by
  have hB : IsGBessel (scalarGFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a))) :=
    let ⟨_, hBa⟩ := isSoftBessel_iff_forall.mp hf a
    (isGBesselWithBound_scalarGFamily_iff.mpr hBa).isGBessel
  have hs := hasSum_gFrameCLM hB (SoftFiber.of U a (x a))
  have hterm : (fun j ↦ (scalarGFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) j).adjoint
      (scalarGFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a)) j (SoftFiber.of U a (x a)))) =
      fun j ↦ SoftFiber.of U a (((fun b ↦ softInner x (f j) b) • f j) a) := funext fun j ↦ by
    rw [scalarGFamily_apply, adjoint_scalarGFamily_apply, Pi.smul_apply', SoftFiber.of_smul,
      softInner_eq_fiberInner]
  rwa [hterm, ← fiber_softFrameOp, SoftCLM.fiber_apply] at hs
/-- Unconditional soft series representation `SoftHasSum` of `softFrameOp 𝕜 f` when `A` is finite.
-/
theorem hasSum_softFrameOp [Finite A] {f : ι → A → U} (hf : IsSoftBessel 𝕜 f) (x : A → U) :
    SoftHasSum (fun j ↦ (fun a ↦ softInner x (f j) a) • f j) (softFrameOp 𝕜 f x) :=
  (softHasSum_iff_forall_hasSum _ _).mpr fun a ↦ hasSum_softFrameOp_fiber hf x a
/-- Real quadratic form identity for `softFrameOp 𝕜 f` of a soft Bessel family `f`. -/
theorem re_softInner_softFrameOp_self {f : ι → A → U} (hf : IsSoftBessel 𝕜 f)
    (x : A → U) (a : A) :
    RCLike.re (softInner (softFrameOp 𝕜 f x) x a) = ∑' j, ‖softInner x (f j) a‖ ^ 2 := by
  have hB : IsGBessel (scalarGFamily 𝕜 (fun j ↦ SoftFiber.of U a (f j a))) :=
    let ⟨_, hBa⟩ := isSoftBessel_iff_forall.mp hf a
    (isGBesselWithBound_scalarGFamily_iff.mpr hBa).isGBessel
  rw [softInner_eq_fiberInner, ← SoftCLM.fiber_apply, fiber_softFrameOp, inner_re_symm,
    re_inner_gFrameCLM_self hB]
  exact tsum_congr fun j ↦ by rw [scalarGFamily_apply, softInner_eq_fiberInner]
lemma isSoftSelfAdjoint_softFrameOp (f : ι → A → U) : IsSoftSelfAdjoint (softFrameOp 𝕜 f) :=
  (isSoftSelfAdjoint_iff_forall_isSelfAdjoint _).mpr fun a ↦ by
    rw [fiber_softFrameOp]; exact isSelfAdjoint_gFrameCLM _
lemma isSoftPositive_softFrameOp (f : ι → A → U) : IsSoftPositive (softFrameOp 𝕜 f) :=
  (isSoftPositive_iff_forall_isPositive _).mpr fun a ↦ by
    rw [fiber_softFrameOp]; exact isPositive_gFrameCLM _
lemma IsSoftBesselWithBound.softFrameOp_le {f : ι → A → U} {B : A → ℝ}
    (hf : IsSoftBesselWithBound 𝕜 f B) :
    SoftOpLe (softFrameOp 𝕜 f) (SoftCLM.softSmulId (RCLike.ofReal ∘ B)) := by
  rw [softOpLe_iff_re_softInner_le (isSoftSelfAdjoint_softFrameOp f)
    (isSoftSelfAdjoint_softSmulId_ofReal B)]; intro x a
  rw [re_softInner_softFrameOp_self hf.isSoftBessel, SoftCLM.softSmulId_apply, softInner_smul_left,
    Function.comp_apply, RCLike.re_ofReal_mul, ← softNorm_sq_eq_re_softInner]
  exact hf.tsum_le x a
lemma IsSoftFrameWithBounds.smulId_le_softFrameOp {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) :
    SoftOpLe (SoftCLM.softSmulId (RCLike.ofReal ∘ C)) (softFrameOp 𝕜 f) := by
  rw [softOpLe_iff_forall_le]; intro a
  rw [SoftCLM.fiber_softSmulId, Function.comp_apply, fiber_softFrameOp]
  exact (isGFrameWithBounds_scalarGFamily_iff.mpr
    (isSoftFrameWithBounds_iff_forall.mp hf a)).smul_id_le_gFrameCLM
lemma IsSoftFrameWithBounds.softFrameOp_le_smulId {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) :
    SoftOpLe (softFrameOp 𝕜 f) (SoftCLM.softSmulId (RCLike.ofReal ∘ D)) :=
  hf.isSoftBesselWithBound.softFrameOp_le
/-- Equivalence between `IsSoftFrameWithBounds 𝕜 f C D` and Loewner bounds on `softFrameOp 𝕜 f`. -/
theorem isSoftFrameWithBounds_iff_smulId_le_softFrameOp {f : ι → A → U}
    (hf : IsSoftBessel 𝕜 f) {C D : A → ℝ} (hC : ∀ a : A, 0 < C a) (hCD : ∀ a : A, C a ≤ D a) :
    IsSoftFrameWithBounds 𝕜 f C D ↔
      SoftOpLe (SoftCLM.softSmulId (RCLike.ofReal ∘ C)) (softFrameOp 𝕜 f) ∧
        SoftOpLe (softFrameOp 𝕜 f) (SoftCLM.softSmulId (RCLike.ofReal ∘ D)) := by
  rw [isSoftFrameWithBounds_iff_forall, softOpLe_iff_forall_le, softOpLe_iff_forall_le]
  simp only [SoftCLM.fiber_softSmulId, Function.comp_apply, fiber_softFrameOp]
  refine ⟨fun h ↦ ⟨fun a ↦ (isGFrameWithBounds_scalarGFamily_iff.mpr (h a)).smul_id_le_gFrameCLM,
      fun a ↦ (isGFrameWithBounds_scalarGFamily_iff.mpr (h a)).gFrameCLM_le_smul_id⟩,
    fun ⟨hlow, hupp⟩ a ↦ ?_⟩
  obtain ⟨_, hBa⟩ := isSoftBessel_iff_forall.mp hf a
  exact isGFrameWithBounds_scalarGFamily_iff.mp ((isGFrameWithBounds_iff_smul_id_le_gFrameCLM
    (isGBesselWithBound_scalarGFamily_iff.mpr hBa).isGBessel (hC a) (hCD a)).mpr ⟨hlow a, hupp a⟩)
/-- A family `f : ι → A → U` is a soft frame if and only if `softFrameOp 𝕜 f` is a unit. -/
theorem isSoftFrame_iff_isUnit_softFrameOp {f : ι → A → U} :
    IsSoftFrame 𝕜 f ↔ IsUnit (softFrameOp 𝕜 f) := by
  rw [isSoftFrame_iff_forall, SoftCLM.isUnit_iff_forall_isUnit]
  refine forall_congr' fun a ↦ ?_
  rw [fiber_softFrameOp, ← isGFrame_iff_isUnit_gFrameCLM, isGFrame_scalarGFamily_iff]
variable (𝕜) in
/-- Canonical dual soft frame `j ↦ Ring.inverse (softFrameOp 𝕜 f) (f j)`. -/
def canonicalDualSoftFrame (f : ι → A → U) (j : ι) : A → U :=
  Ring.inverse (softFrameOp 𝕜 f) (f j)
lemma canonicalDualSoftFrame_def (f : ι → A → U) (j : ι) :
    canonicalDualSoftFrame 𝕜 f j = Ring.inverse (softFrameOp 𝕜 f) (f j) := by
  rw [canonicalDualSoftFrame]
@[simp, grind =] lemma canonicalDualSoftFrame_apply (f : ι → A → U) (j : ι) (a : A) :
    canonicalDualSoftFrame 𝕜 f j a = Ring.inverse (softFrameOp 𝕜 f) (f j) a := by
  rw [canonicalDualSoftFrame]
/-- Fiberwise formula for `canonicalDualSoftFrame 𝕜 f` when `f` is a soft frame. -/
theorem fiber_canonicalDualSoftFrame {f : ι → A → U} (hf : IsSoftFrame 𝕜 f) (j : ι) (a : A) :
    SoftFiber.of U a (canonicalDualSoftFrame 𝕜 f j a) =
      Ring.inverse ((softFrameOp 𝕜 f).fiber a) (SoftFiber.of U a (f j a)) := by
  rw [canonicalDualSoftFrame_apply, ← SoftCLM.fiber_apply,
    SoftCLM.ringInverse_fiber (isSoftFrame_iff_isUnit_softFrameOp.mp hf) a]
private lemma gFrameCLM_scalarGFamily_eq_frameCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    gFrameCLM (scalarGFamily 𝕜 v) = hv.frameCLM := by
  ext x
  have h1 := hasSum_gFrameCLM (isGBesselWithBound_scalarGFamily_iff.mpr hv).isGBessel x
  simp only [scalarGFamily_apply, adjoint_scalarGFamily_apply] at h1
  have h2 := hv.hasSum_synthesisCLM (hv.analysisCLM x)
  simp only [IsBesselFamily.analysisCLM_apply, ← IsBesselFamily.frameCLM_apply] at h2
  exact h1.unique h2
private lemma fiber_canonicalDualSoftFrame_eq_dualFamily {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) (j : ι) (a : A) :
    SoftFiber.of U a (canonicalDualSoftFrame 𝕜 f j a) =
      (isSoftFrameWithBounds_iff_forall.mp hf a).dualFamily j := by
  let hf_a := isSoftFrameWithBounds_iff_forall.mp hf a
  rw [fiber_canonicalDualSoftFrame hf.isSoftFrame, hf_a.dualFamily_apply]
  have hS : (softFrameOp 𝕜 f).fiber a = (hf_a.frameEquiv : SoftFiber U a →L[𝕜] SoftFiber U a) := by
    rw [fiber_softFrameOp, gFrameCLM_scalarGFamily_eq_frameCLM hf_a.isBesselFamily,
      hf_a.coe_frameEquiv]
  let u : (SoftFiber U a →L[𝕜] SoftFiber U a)ˣ :=
    { val := (hf_a.frameEquiv : SoftFiber U a →L[𝕜] SoftFiber U a)
      inv := (hf_a.frameEquiv.symm : SoftFiber U a →L[𝕜] SoftFiber U a)
      val_inv := ContinuousLinearMap.ext fun z ↦ hf_a.frameEquiv.apply_symm_apply z
      inv_val := ContinuousLinearMap.ext fun z ↦ hf_a.frameEquiv.symm_apply_apply z }
  rw [hS, show (hf_a.frameEquiv : SoftFiber U a →L[𝕜] SoftFiber U a) = ↑u from rfl,
    Ring.inverse_unit u]
  rfl
/-- Invertibility and soft Loewner inverse bounds `D⁻¹ • I ≤̃ S⁻¹ ≤̃ C⁻¹ • I` for `softFrameOp`. -/
theorem IsSoftFrameWithBounds.ringInverse_softFrameOp_bounds {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) :
    IsUnit (softFrameOp 𝕜 f) ∧
      SoftOpLe (SoftCLM.softSmulId (RCLike.ofReal ∘ D⁻¹)) (Ring.inverse (softFrameOp 𝕜 f)) ∧
      SoftOpLe (Ring.inverse (softFrameOp 𝕜 f)) (SoftCLM.softSmulId (RCLike.ofReal ∘ C⁻¹)) :=
  softOpLe_ringInverse_of_bounds hf.lower_pos hf.le hf.smulId_le_softFrameOp
    hf.softFrameOp_le_smulId
/-- The canonical dual of a soft `(C, D)`-frame is a soft `(D⁻¹, C⁻¹)`-frame. -/
theorem IsSoftFrameWithBounds.canonicalDualSoftFrame {f : ι → A → U} {C D : A → ℝ}
    (hf : IsSoftFrameWithBounds 𝕜 f C D) :
    IsSoftFrameWithBounds 𝕜 (PaperLib.InnerProductSpace.canonicalDualSoftFrame 𝕜 f) D⁻¹ C⁻¹ := by
  rw [isSoftFrameWithBounds_iff_forall]; intro a
  have hdual :
      (fun j ↦ SoftFiber.of U a (PaperLib.InnerProductSpace.canonicalDualSoftFrame 𝕜 f j a)) =
      (isSoftFrameWithBounds_iff_forall.mp hf a).dualFamily :=
    funext fun j ↦ fiber_canonicalDualSoftFrame_eq_dualFamily hf j a
  rw [hdual]; exact (isSoftFrameWithBounds_iff_forall.mp hf a).isHilbertFrame_dualFamily
lemma IsSoftFrame.canonicalDualSoftFrame {f : ι → A → U} (hf : IsSoftFrame 𝕜 f) :
    IsSoftFrame 𝕜 (PaperLib.InnerProductSpace.canonicalDualSoftFrame 𝕜 f) :=
  let ⟨_, _, hCD⟩ := hf; hCD.canonicalDualSoftFrame.isSoftFrame
/-- For a `C`-tight soft frame `f`, `softFrameOp 𝕜 f = C • I`. -/
theorem IsTightSoftFrameWithBound.softFrameOp_eq {f : ι → A → U} {C : A → ℝ}
    (hf : IsTightSoftFrameWithBound 𝕜 f C) :
    softFrameOp 𝕜 f = SoftCLM.softSmulId (RCLike.ofReal ∘ C) :=
  softOpLe_antisymm hf.softFrameOp_le_smulId hf.smulId_le_softFrameOp
/-- For a `C`-tight soft frame `f`, `canonicalDualSoftFrame 𝕜 f j = (RCLike.ofReal ∘ C⁻¹) • f j`.
-/
theorem IsTightSoftFrameWithBound.canonicalDualSoftFrame_eq {f : ι → A → U} {C : A → ℝ}
    (hf : IsTightSoftFrameWithBound 𝕜 f C) (j : ι) :
    canonicalDualSoftFrame 𝕜 f j = (RCLike.ofReal (K := 𝕜) ∘ C⁻¹) • f j := by
  have hc : (RCLike.ofReal (K := 𝕜) ∘ C) * (RCLike.ofReal (K := 𝕜) ∘ C⁻¹) = 1 := funext fun a ↦ by
    rw [Pi.mul_apply, Pi.one_apply, Function.comp_apply, Function.comp_apply, Pi.inv_apply,
      ← RCLike.ofReal_mul, mul_inv_cancel₀ (hf.lower_pos a).ne', RCLike.ofReal_one]
  let u : (SoftCLM 𝕜 U U A)ˣ :=
    { val := SoftCLM.softSmulId (RCLike.ofReal (K := 𝕜) ∘ C)
      inv := SoftCLM.softSmulId (RCLike.ofReal (K := 𝕜) ∘ C⁻¹)
      val_inv := by rw [← SoftCLM.softSmulId_mul, hc, SoftCLM.softSmulId_one]
      inv_val := by rw [← SoftCLM.softSmulId_mul, mul_comm, hc, SoftCLM.softSmulId_one] }
  have hinv : Ring.inverse (softFrameOp 𝕜 f) =
      SoftCLM.softSmulId (RCLike.ofReal (K := 𝕜) ∘ C⁻¹) := by
    rw [hf.softFrameOp_eq]; exact Ring.inverse_unit u
  rw [canonicalDualSoftFrame_def, hinv, SoftCLM.softSmulId_apply]
/-- Symmetry of dual soft frame pairs for finite parameter sets `A`. -/
theorem IsDualSoftFramePair.symm [Finite A] {f g : ι → A → U} (h : IsDualSoftFramePair 𝕜 f g) :
    IsDualSoftFramePair 𝕜 g f :=
  isDualSoftFramePair_iff_forall_isDualFramePair.mpr fun a ↦
    (isDualSoftFramePair_iff_forall_isDualFramePair.mp h a).symm
/-- Symmetric soft reconstruction series for a dual soft frame pair over finite `A`. -/
theorem IsDualSoftFramePair.softHasSum_symm [Finite A] {f g : ι → A → U}
    (h : IsDualSoftFramePair 𝕜 f g) (x : A → U) :
    SoftHasSum (fun j ↦ (fun a ↦ softInner x (g j) a) • f j) x := h.symm.2.2 x
/-- Every soft `(C, D)`-frame forms a dual soft frame pair with its canonical dual when `A` is
finite. -/
theorem IsSoftFrameWithBounds.isDualSoftFramePair_canonicalDualSoftFrame [Finite A]
    {f : ι → A → U} {C D : A → ℝ} (hf : IsSoftFrameWithBounds 𝕜 f C D) :
    IsDualSoftFramePair 𝕜 f (PaperLib.InnerProductSpace.canonicalDualSoftFrame 𝕜 f) := by
  refine isDualSoftFramePair_iff_forall_isDualFramePair.mpr fun a ↦ ?_
  have hpair := (isSoftFrameWithBounds_iff_forall.mp hf a).isDualFramePair_dualFamily
  have hdual :
      (fun j ↦ SoftFiber.of U a (PaperLib.InnerProductSpace.canonicalDualSoftFrame 𝕜 f j a)) =
      (isSoftFrameWithBounds_iff_forall.mp hf a).dualFamily :=
    funext fun j ↦ fiber_canonicalDualSoftFrame_eq_dualFamily hf j a
  rwa [hdual]
/-- Every soft frame forms a dual soft frame pair with its canonical dual when `A` is finite. -/
theorem IsSoftFrame.isDualSoftFramePair_canonicalDualSoftFrame [Finite A] {f : ι → A → U}
    (hf : IsSoftFrame 𝕜 f) :
    IsDualSoftFramePair 𝕜 f (PaperLib.InnerProductSpace.canonicalDualSoftFrame 𝕜 f) :=
  let ⟨_, _, hCD⟩ := hf; hCD.isDualSoftFramePair_canonicalDualSoftFrame

end SoftFrameOperator

/-! ### Soft $\ell^2$-direct sums of soft Hilbert spaces -/

section SoftDirectSum

section SoftDirectSumSet

variable {𝕜 ι : Type*} [RCLike 𝕜] (V : ι → Type*) (A : Type*)
  [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]
/-- Soft subset of `∀ j : ι, V j` consisting at `a : A` of all square-summable families in
`SoftFiber (V j) a`. -/
def softDirectSumSet : SoftSet (∀ j : ι, V j) A :=
  fun a ↦ { v : ∀ j : ι, V j | Memℓp (fun j ↦ SoftFiber.of (V j) a (v j)) 2 }
lemma softDirectSumSet_def : softDirectSumSet V A =
    fun a ↦ { v : ∀ j : ι, V j | Memℓp (fun j ↦ SoftFiber.of (V j) a (v j)) 2 } := by
  funext _; rw [softDirectSumSet]
@[simp, grind =] lemma mem_softDirectSumSet_iff (v : ∀ j : ι, V j) (a : A) :
    v ∈ softDirectSumSet V A a ↔ Memℓp (fun j ↦ SoftFiber.of (V j) a (v j)) 2 := Iff.rfl
/-- `softDirectSumSet V A` is a soft `𝕜`-vector space on `∀ j : ι, V j`. -/
theorem isSoftVectorSpace_softDirectSumSet : IsSoftVectorSpace 𝕜 (softDirectSumSet V A) := by
  rw [isSoftVectorSpace_iff_closure]; intro a
  exact ⟨zero_mem_ℓp', fun x hx y hy ↦ Memℓp.add ((mem_softDirectSumSet_iff V A x a).mp hx)
    ((mem_softDirectSumSet_iff V A y a).mp hy),
    fun c x hx ↦ Memℓp.const_smul ((mem_softDirectSumSet_iff V A x a).mp hx) c⟩

end SoftDirectSumSet
/-- Soft $\ell^2$-direct sum of a family of soft normed/Hilbert spaces `V : ι → Type*`. -/
@[ext]
structure SoftDirectSum (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] (V : ι → Type*) (A : Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A] where
  /-- The fiberwise `ℓ²` coordinate tuple at each parameter `a : A`. -/
  toFun : ∀ a : A, lp (fun j : ι ↦ SoftFiber (V j) a) 2

namespace SoftDirectSum

section Algebra

variable {𝕜 ι A : Type*} [RCLike 𝕜] {V : ι → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]
/-- Dependent function coercion for `SoftDirectSum 𝕜 V A`. -/
instance instDFunLike :
    DFunLike (SoftDirectSum 𝕜 V A) A (fun a ↦ lp (fun j : ι ↦ SoftFiber (V j) a) 2) where
  coe := SoftDirectSum.toFun
  coe_injective _ _ h := SoftDirectSum.ext h
@[simp, grind =] lemma coe_mk (f : ∀ a : A, lp (fun j : ι ↦ SoftFiber (V j) a) 2) :
    ⇑(mk f) = f := rfl
@[ext] lemma ext_apply {g h : SoftDirectSum 𝕜 V A} (hgh : ∀ a : A, g a = h a) : g = h :=
  DFunLike.ext g h hgh
/-- Embed a single fiber vector `u : lp (fun j ↦ SoftFiber (V j) a) 2` at parameter `a`. -/
def single (a : A) (u : lp (fun j : ι ↦ SoftFiber (V j) a) 2) : SoftDirectSum 𝕜 V A where
  toFun b := by classical exact if h : a = b then h ▸ u else 0
@[simp] lemma single_apply_same (a : A) (u : lp (fun j : ι ↦ SoftFiber (V j) a) 2) :
    single a u a = u := by classical simp [single]
@[simp] lemma single_apply_ne {a b : A} (hab : a ≠ b)
    (u : lp (fun j : ι ↦ SoftFiber (V j) a) 2) : single a u b = 0 := by classical simp [single, hab]
/-- Zero element of `SoftDirectSum 𝕜 V A`. -/
instance instZero : Zero (SoftDirectSum 𝕜 V A) := ⟨⟨fun _ ↦ 0⟩⟩
/-- Pointwise addition on `SoftDirectSum 𝕜 V A`. -/
instance instAdd : Add (SoftDirectSum 𝕜 V A) := ⟨fun g h ↦ ⟨fun a ↦ g a + h a⟩⟩
/-- Pointwise negation on `SoftDirectSum 𝕜 V A`. -/
instance instNeg : Neg (SoftDirectSum 𝕜 V A) := ⟨fun g ↦ ⟨fun a ↦ -g a⟩⟩
/-- Pointwise subtraction on `SoftDirectSum 𝕜 V A`. -/
instance instSub : Sub (SoftDirectSum 𝕜 V A) := ⟨fun g h ↦ ⟨fun a ↦ g a - h a⟩⟩
/-- Constant scalar multiplication on `SoftDirectSum 𝕜 V A`. -/
instance instSMulScalar : SMul 𝕜 (SoftDirectSum 𝕜 V A) := ⟨fun c g ↦ ⟨fun a ↦ c • g a⟩⟩
/-- Soft scalar multiplication on `SoftDirectSum 𝕜 V A`. -/
instance instSMulSoft : SMul (A → 𝕜) (SoftDirectSum 𝕜 V A) := ⟨fun α g ↦ ⟨fun a ↦ α a • g a⟩⟩
@[simp, grind =] lemma zero_apply (a : A) : (0 : SoftDirectSum 𝕜 V A) a = 0 := rfl
@[simp, grind =] lemma add_apply (g h : SoftDirectSum 𝕜 V A) (a : A) : (g + h) a = g a + h a := rfl
@[simp, grind =] lemma neg_apply (g : SoftDirectSum 𝕜 V A) (a : A) : (-g) a = -g a := rfl
@[simp, grind =] lemma sub_apply (g h : SoftDirectSum 𝕜 V A) (a : A) : (g - h) a = g a - h a := rfl
@[simp, grind =] lemma smul_apply (c : 𝕜) (g : SoftDirectSum 𝕜 V A) (a : A) :
    (c • g) a = c • g a := rfl
@[simp, grind =] lemma softSmul_apply (α : A → 𝕜) (g : SoftDirectSum 𝕜 V A) (a : A) :
    (α • g) a = α a • g a := rfl
/-- Additive commutative group structure on `SoftDirectSum 𝕜 V A`. -/
instance instAddCommGroup : AddCommGroup (SoftDirectSum 𝕜 V A) where
  add_assoc _ _ _ := by ext a; exact add_assoc _ _ _
  zero_add _ := by ext a; exact zero_add _
  add_zero _ := by ext a; exact add_zero _
  neg_add_cancel _ := by ext a; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext a; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext a; exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
@[simp] lemma sum_apply {κ : Type*} (s : Finset κ) (f : κ → SoftDirectSum 𝕜 V A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (⟨⟨fun g : SoftDirectSum 𝕜 V A ↦ g a, rfl⟩, fun _ _ ↦ rfl⟩ :
    SoftDirectSum 𝕜 V A →+ lp (fun j : ι ↦ SoftFiber (V j) a) 2) f s
/-- `𝕜`-module structure on `SoftDirectSum 𝕜 V A`. -/
instance instModuleScalar : Module 𝕜 (SoftDirectSum 𝕜 V A) where
  one_smul _ := by ext a; exact one_smul 𝕜 _
  mul_smul _ _ _ := by ext a; exact mul_smul _ _ _
  smul_zero _ := by ext a; exact smul_zero _
  smul_add _ _ _ := by ext a; exact smul_add _ _ _
  add_smul _ _ _ := by ext a; exact add_smul _ _ _
  zero_smul _ := by ext a; exact zero_smul 𝕜 _
/-- `(A → 𝕜)`-module structure on `SoftDirectSum 𝕜 V A`. -/
instance instModuleSoft : Module (A → 𝕜) (SoftDirectSum 𝕜 V A) where
  one_smul _ := by ext a; simp [one_smul]
  mul_smul _ _ _ := by ext a; simp [mul_smul]
  smul_zero _ := by ext a; simp [smul_zero]
  smul_add _ _ _ := by ext a; simp [smul_add]
  add_smul _ _ _ := by ext a; simp [add_smul]
  zero_smul _ := by ext a; simp [zero_smul]
@[simp] lemma single_add (a : A) (u v : lp (fun j : ι ↦ SoftFiber (V j) a) 2) :
    single a (u + v) = single a u + single a v := by
  classical ext b; by_cases h : a = b; · subst h; simp
  · simp [h]
@[simp] lemma single_smul (a : A) (c : 𝕜) (u : lp (fun j : ι ↦ SoftFiber (V j) a) 2) :
    single a (c • u) = c • single a u := by
  classical ext b; by_cases h : a = b; · subst h; simp
  · simp [h]
/-- Additive commutative group structure on soft elements in `softDirectSumSet V A`. -/
instance instAddCommGroupSubtype :
    AddCommGroup { g : A → ∀ j, V j // ∀ a : A, g a ∈ softDirectSumSet V A a } :=
  let S : AddSubgroup (A → ∀ j, V j) :=
    { carrier := { g : A → ∀ j, V j | ∀ a : A, g a ∈ softDirectSumSet V A a }
      zero_mem' := (softMem_iff _ _).mp (isSoftVectorSpace_softDirectSumSet V A).zero_mem
      add_mem' := fun hx hy ↦ (softMem_iff _ _).mp
        ((isSoftVectorSpace_softDirectSumSet V A).add_mem ((softMem_iff _ _).mpr hx)
          ((softMem_iff _ _).mpr hy))
      neg_mem' := fun {x} hx a ↦ by
        have hneg : -x = (softConst A (-1 : 𝕜)) • x := by ext b j; simp
        change (-x) a ∈ _; rw [hneg]
        exact (softMem_iff _ _).mp ((isSoftVectorSpace_softDirectSumSet V A).smul_mem
          (softConst A (-1 : 𝕜)) ((softMem_iff _ _).mpr hx)) a }
  inferInstanceAs (AddCommGroup ↥S)
/-- `𝕜`-module structure on soft elements in `softDirectSumSet V A`. -/
instance instModuleSubtype :
    Module 𝕜 { g : A → ∀ j, V j // ∀ a : A, g a ∈ softDirectSumSet V A a } :=
  let S : Submodule 𝕜 (A → ∀ j, V j) :=
    { carrier := { g : A → ∀ j, V j | ∀ a : A, g a ∈ softDirectSumSet V A a }
      zero_mem' := (softMem_iff _ _).mp (isSoftVectorSpace_softDirectSumSet V A).zero_mem
      add_mem' := fun hx hy ↦ (softMem_iff _ _).mp
        ((isSoftVectorSpace_softDirectSumSet V A).add_mem ((softMem_iff _ _).mpr hx)
          ((softMem_iff _ _).mpr hy))
      smul_mem' := fun c _ hx ↦ (softMem_iff _ _).mp
        ((isSoftVectorSpace_softDirectSumSet V A).smul_mem (softConst A c)
          ((softMem_iff _ _).mpr hx)) }
  inferInstanceAs (Module 𝕜 ↥S)

end Algebra

/-- `𝕜`-linear equivalence identifying `SoftDirectSum 𝕜 V A` with soft elements in
`softDirectSumSet V A`. -/
def equivSubspaceElements (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] (V : ι → Type*) (A : Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A] :
    SoftDirectSum 𝕜 V A ≃ₗ[𝕜] { g : A → ∀ j, V j // ∀ a : A, g a ∈ softDirectSumSet V A a } where
  toFun g := ⟨fun a j ↦ (g a j).val, fun a ↦ by
    simpa [mem_softDirectSumSet_iff] using lp.memℓp (g a)⟩
  invFun g := ⟨fun a ↦ ⟨fun j ↦ SoftFiber.of (V j) a (g.1 a j),
    (mem_softDirectSumSet_iff V A (g.1 a) a).mp (g.2 a)⟩⟩
  left_inv g := by ext a j; rfl
  right_inv g := by ext a j; rfl
  map_add' _ _ := by ext a j; rfl
  map_smul' _ _ := by ext a j; rfl
@[simp] lemma equivSubspaceElements_apply {𝕜 ι A : Type*} [RCLike 𝕜] {V : ι → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]
    (g : SoftDirectSum 𝕜 V A) (a : A) (j : ι) :
    (equivSubspaceElements 𝕜 V A g).1 a j = (g a j).val := by rw [equivSubspaceElements]; rfl
@[simp] lemma equivSubspaceElements_symm_apply {𝕜 ι A : Type*} [RCLike 𝕜] {V : ι → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]
    (g : { g : A → ∀ j, V j // ∀ a : A, g a ∈ softDirectSumSet V A a }) (a : A) (j : ι) :
    ((equivSubspaceElements 𝕜 V A).symm g a : ∀ j, SoftFiber (V j) a) j =
      SoftFiber.of (V j) a (g.1 a j) := by rw [equivSubspaceElements]; rfl

section NormAndInner

variable {𝕜 ι A : Type*} [RCLike 𝕜] {V : ι → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]
/-- Soft norm on `SoftDirectSum 𝕜 V A`, evaluating to the `ℓ²` fiber norm `‖g a‖` at `a : A`. -/
def softNorm (g : SoftDirectSum 𝕜 V A) (a : A) : ℝ := ‖g a‖
lemma softNorm_def (g : SoftDirectSum 𝕜 V A) (a : A) : softNorm g a = ‖g a‖ := by rw [softNorm]
lemma softNorm_nonneg (g : SoftDirectSum 𝕜 V A) (a : A) : 0 ≤ softNorm g a := norm_nonneg _
lemma softNorm_eq_zero_iff (g : SoftDirectSum 𝕜 V A) : (∀ a : A, softNorm g a = 0) ↔ g = 0 := by
  refine ⟨fun h ↦ ext_apply fun a ↦ norm_eq_zero.mp (h a), fun h a ↦ ?_⟩; rw [h]; exact norm_zero
@[simp, grind =] lemma softNorm_zero (a : A) : softNorm (0 : SoftDirectSum 𝕜 V A) a = 0 := by
  simp [softNorm_def]
@[simp] lemma softNorm_neg (g : SoftDirectSum 𝕜 V A) (a : A) : softNorm (-g) a = softNorm g a := by
  simp [softNorm_def]
lemma softNorm_smul (α : A → 𝕜) (g : SoftDirectSum 𝕜 V A) (a : A) :
    softNorm (α • g) a = ‖α a‖ * softNorm g a := by
  rw [softNorm_def, softSmul_apply, norm_smul, softNorm_def]
lemma softNorm_smul_const (c : 𝕜) (g : SoftDirectSum 𝕜 V A) (a : A) :
    softNorm (c • g) a = ‖c‖ * softNorm g a := softNorm_smul (softConst A c) g a
lemma softNorm_add_le (g h : SoftDirectSum 𝕜 V A) (a : A) :
    softNorm (g + h) a ≤ softNorm g a + softNorm h a := by
  rw [softNorm_def, add_apply]; exact norm_add_le _ _

end NormAndInner

section InnerProduct

variable {𝕜 ι A : Type*} [RCLike 𝕜] {V : ι → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftInnerProductSpace 𝕜 (V j) A]
/-- Soft inner product on `SoftDirectSum 𝕜 V A` (linear in 1st arg `g`, conjugate-linear in 2nd). -/
def softInner (g h : SoftDirectSum 𝕜 V A) (a : A) : 𝕜 := ⟪h a, g a⟫_𝕜
lemma softInner_def (g h : SoftDirectSum 𝕜 V A) (a : A) :
    softInner g h a = ⟪h a, g a⟫_𝕜 := by rw [softInner]
/-- Series expansion of `SoftDirectSum.softInner` in terms of coordinate soft inner products. -/
theorem softInner_apply (g h : SoftDirectSum 𝕜 V A) (a : A) :
    softInner g h a =
      ∑' j : ι, PaperLib.InnerProductSpace.softInner (fun _ ↦ (g a j).val)
        (fun _ ↦ (h a j).val) a := by
  rw [softInner_def, lp.inner_eq_tsum]; exact tsum_congr fun j ↦ by rw [SoftFiber.inner_def]
lemma softNorm_sq_eq_re_softInner (g : SoftDirectSum 𝕜 V A) (a : A) :
    softNorm g a ^ 2 = RCLike.re (softInner g g a) := by
  rw [softNorm_def, softInner_def, norm_sq_eq_re_inner (𝕜 := 𝕜)]
lemma conj_softInner_symm (g h : SoftDirectSum 𝕜 V A) (a : A) :
    starRingEnd 𝕜 (softInner h g a) = softInner g h a := by
  rw [softInner_def, softInner_def, inner_conj_symm]
lemma softInner_add_left (g₁ g₂ h : SoftDirectSum 𝕜 V A) (a : A) :
    softInner (g₁ + g₂) h a = softInner g₁ h a + softInner g₂ h a := by
  rw [softInner_def, add_apply, inner_add_right, softInner_def, softInner_def]
lemma softInner_add_right (g h₁ h₂ : SoftDirectSum 𝕜 V A) (a : A) :
    softInner g (h₁ + h₂) a = softInner g h₁ a + softInner g h₂ a := by
  rw [softInner_def, add_apply, inner_add_left, softInner_def, softInner_def]
lemma softInner_smul_left (α : A → 𝕜) (g h : SoftDirectSum 𝕜 V A) (a : A) :
    softInner (α • g) h a = α a * softInner g h a := by
  rw [softInner_def, softSmul_apply, inner_smul_right, softInner_def]
lemma softInner_smul_right (α : A → 𝕜) (g h : SoftDirectSum 𝕜 V A) (a : A) :
    softInner g (α • h) a = starRingEnd 𝕜 (α a) * softInner g h a := by
  rw [softInner_def, softSmul_apply, inner_smul_left, softInner_def]
/-- Soft Cauchy–Schwarz inequality on `SoftDirectSum 𝕜 V A`. -/
theorem norm_softInner_le (g h : SoftDirectSum 𝕜 V A) (a : A) :
    ‖softInner g h a‖ ≤ softNorm g a * softNorm h a := by
  rw [softInner_def, softNorm_def, softNorm_def, mul_comm]
  exact norm_inner_le_norm (𝕜 := 𝕜) (h a) (g a)

end InnerProduct

section Convergence

variable {𝕜 ι A : Type*} [RCLike 𝕜] {V : ι → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]
/-- Soft Cauchy condition for sequences in `SoftDirectSum 𝕜 V A`. -/
def IsSoftCauchy (u : ℕ → SoftDirectSum 𝕜 V A) : Prop :=
  ∀ ε : A → ℝ, SoftLt (softConst A 0) ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, SoftLt (softNorm (u m - u n)) ε
lemma isSoftCauchy_def (u : ℕ → SoftDirectSum 𝕜 V A) : IsSoftCauchy u ↔
    ∀ ε : A → ℝ, SoftLt (softConst A 0) ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, SoftLt (softNorm (u m - u n)) ε := Iff.rfl
/-- Soft convergence of a net in `SoftDirectSum 𝕜 V A`. -/
def SoftTendsto {κ : Type*} (u : κ → SoftDirectSum 𝕜 V A) (l : Filter κ)
    (g : SoftDirectSum 𝕜 V A) : Prop :=
  ∀ ε : A → ℝ, SoftLt (softConst A 0) ε → ∀ᶠ i in l, SoftLt (softNorm (u i - g)) ε
lemma softTendsto_def {κ : Type*} (u : κ → SoftDirectSum 𝕜 V A) (l : Filter κ)
    (g : SoftDirectSum 𝕜 V A) : SoftTendsto u l g ↔
      ∀ ε : A → ℝ, SoftLt (softConst A 0) ε → ∀ᶠ i in l, SoftLt (softNorm (u i - g)) ε := Iff.rfl
/-- Unconditional soft convergence of a series in `SoftDirectSum 𝕜 V A`. -/
def SoftHasSum {κ : Type*} (f : κ → SoftDirectSum 𝕜 V A) (g : SoftDirectSum 𝕜 V A) : Prop :=
  SoftTendsto (fun s : Finset κ ↦ ∑ i ∈ s, f i) atTop g
lemma softHasSum_def {κ : Type*} (f : κ → SoftDirectSum 𝕜 V A) (g : SoftDirectSum 𝕜 V A) :
    SoftHasSum f g ↔ SoftTendsto (fun s : Finset κ ↦ ∑ i ∈ s, f i) atTop g := Iff.rfl
/-- Soft series characterization in `SoftDirectSum 𝕜 V A` when `A` is finite. -/
theorem softHasSum_iff_forall_hasSum [Finite A] {κ : Type*} (f : κ → SoftDirectSum 𝕜 V A)
    (g : SoftDirectSum 𝕜 V A) : SoftHasSum f g ↔ ∀ a : A, HasSum (fun i ↦ f i a) (g a) := by
  classical
  constructor
  · intro hg a; refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
      (hg (softConst A δ) ((softLt_iff _ _).mpr fun _ ↦ by simpa [softConst_apply] using hδ))
    exact ⟨s₀, fun s hs ↦ by
      rw [dist_eq_norm, ← sum_apply, ← sub_apply]
      simpa only [softConst_apply, softNorm_def] using (softLt_iff _ _).mp (hs₀ s hs) a⟩
  · intro hsum ε hε; rw [Filter.eventually_atTop]; let _ := Fintype.ofFinite A
    have hfa : ∀ a : A, ∃ s₀ : Finset κ,
        ∀ s : Finset κ, s₀ ⊆ s → softNorm ((∑ i ∈ s, f i) - g) a < ε a := fun a ↦ by
      obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp (hsum a) (ε a)
        (by simpa [softConst_apply] using (softLt_iff _ _).mp hε a)
      exact ⟨s₀, fun s hs ↦ by
        simpa only [softNorm_def, sub_apply, sum_apply, dist_eq_norm] using hs₀ s hs⟩
    choose s₀ hs₀ using hfa
    exact ⟨Finset.univ.biUnion s₀, fun s hs ↦ (softLt_iff _ _).mpr fun a ↦
      hs₀ a s ((Finset.subset_biUnion_of_mem s₀ (Finset.mem_univ a)).trans hs)⟩
/-- **Completeness of `SoftDirectSum`** when `A` is finite and each `V j` is soft complete. -/
theorem complete [Finite A] [∀ j, IsSoftComplete 𝕜 (V j) A]
    (u : ℕ → SoftDirectSum 𝕜 V A) (hu : IsSoftCauchy u) :
    ∃ g : SoftDirectSum 𝕜 V A, SoftTendsto u atTop g := by
  classical
  let _ : ∀ (a : A) (j : ι), CompleteSpace (SoftFiber (V j) a) :=
    fun a j ↦ completeSpace_softFiber_of_isSoftComplete (𝕜 := 𝕜) (X := V j) a
  have hfib : ∀ a : A, ∃ y : lp (fun j : ι ↦ SoftFiber (V j) a) 2,
      Tendsto (fun n ↦ u n a) atTop (𝓝 y) := fun a ↦
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
      obtain ⟨N, hN⟩ :=
        hu (softConst A δ) ((softLt_iff _ _).mpr fun _ ↦ by simpa [softConst_apply] using hδ)
      exact ⟨N, fun m hm n hn ↦ by
        rw [dist_eq_norm, ← sub_apply]
        simpa only [softConst_apply, softNorm_def] using (softLt_iff _ _).mp (hN m hm n hn) a⟩
  choose y hy using hfib
  refine ⟨⟨y⟩, fun ε hε ↦ ?_⟩; rw [Filter.eventually_atTop]
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨0, fun _ _ ↦ (softLt_iff _ _).mpr fun a ↦ (IsEmpty.false a).elim⟩
  · have hN : ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, softNorm (u n - ⟨y⟩) a < ε a := fun a ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hy a) (ε a)
        (by simpa [softConst_apply] using (softLt_iff _ _).mp hε a)
      exact ⟨N, fun n hn ↦ by rw [softNorm_def, sub_apply, coe_mk, ← dist_eq_norm]; exact hN n hn⟩
    choose N hN using hN; let _ := Fintype.ofFinite A
    exact ⟨Finset.univ.sup N, fun n hn ↦ (softLt_iff _ _).mpr fun a ↦
      hN a n ((Finset.le_sup (Finset.mem_univ a)).trans hn)⟩

end Convergence

end SoftDirectSum

end SoftDirectSum

/-! ### Bounded soft linear operators on `SoftDirectSum` -/

section DirectSumOperators

/-- Bounded soft linear operator from `SoftDirectSum 𝕜 V A` to `(U, A)`. -/
@[ext]
structure SoftDirectSumToSoftCLM (𝕜 : Type*) {ι : Type*} (V : ι → Type*) (U A : Type*)
    [RCLike 𝕜] [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]
    [AddCommGroup U] [Module 𝕜 U] [SoftNormedSpace 𝕜 U A] where
  /-- Underlying map from `SoftDirectSum 𝕜 V A` to `A → U`. -/
  toFun : SoftDirectSum 𝕜 V A → (A → U)
  /-- Additivity on `SoftDirectSum 𝕜 V A`. -/
  map_add' : ∀ g h : SoftDirectSum 𝕜 V A, toFun (g + h) = toFun g + toFun h
  /-- Homogeneity under arbitrary soft scalars `α : A → 𝕜`. -/
  map_softSmul' : ∀ (α : A → 𝕜) (g : SoftDirectSum 𝕜 V A), toFun (α • g) = α • toFun g
  /-- Existence of a nonnegative soft real bound for `softNorm (toFun g)`. -/
  bound' : ∃ M : A → ℝ, (∀ a : A, 0 ≤ M a) ∧
    ∀ (g : SoftDirectSum 𝕜 V A) (a : A), softNorm (toFun g) a ≤ M a * SoftDirectSum.softNorm g a
/-- Bounded soft linear operator from `(U, A)` to `SoftDirectSum 𝕜 V A`. -/
@[ext]
structure SoftToDirectSumCLM (𝕜 : Type*) {ι : Type*} (U : Type*) (V : ι → Type*) (A : Type*)
    [RCLike 𝕜] [AddCommGroup U] [Module 𝕜 U] [SoftNormedSpace 𝕜 U A]
    [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A] where
  /-- Underlying map from `A → U` to `SoftDirectSum 𝕜 V A`. -/
  toFun : (A → U) → SoftDirectSum 𝕜 V A
  /-- Additivity on soft vectors `A → U`. -/
  map_add' : ∀ x y : A → U, toFun (x + y) = toFun x + toFun y
  /-- Homogeneity under arbitrary soft scalars `α : A → 𝕜`. -/
  map_softSmul' : ∀ (α : A → 𝕜) (x : A → U), toFun (α • x) = α • toFun x
  /-- Existence of a nonnegative soft real bound for `SoftDirectSum.softNorm (toFun x)`. -/
  bound' : ∃ M : A → ℝ, (∀ a : A, 0 ≤ M a) ∧
    ∀ (x : A → U) (a : A), SoftDirectSum.softNorm (toFun x) a ≤ M a * softNorm x a

section DirectSumToSoft

variable {𝕜 ι : Type*} {V : ι → Type*} {U A : Type*} [RCLike 𝕜]
  [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]
  [AddCommGroup U] [Module 𝕜 U] [SoftNormedSpace 𝕜 U A]

namespace SoftDirectSumToSoftCLM

/-- Function coercion for `SoftDirectSumToSoftCLM`. -/
instance instFunLike : FunLike (SoftDirectSumToSoftCLM 𝕜 V U A) (SoftDirectSum 𝕜 V A) (A → U) where
  coe := SoftDirectSumToSoftCLM.toFun
  coe_injective _ _ h := SoftDirectSumToSoftCLM.ext h
/-- `𝕜`-linear map class instance for `SoftDirectSumToSoftCLM`. -/
instance instLinearMapClass :
    LinearMapClass (SoftDirectSumToSoftCLM 𝕜 V U A) 𝕜 (SoftDirectSum 𝕜 V A) (A → U) where
  map_add T := T.map_add'
  map_smulₛₗ T c g := T.map_softSmul' (softConst A c) g
@[simp, grind =] lemma coe_mk (f : SoftDirectSum 𝕜 V A → (A → U))
    (hadd : ∀ g h, f (g + h) = f g + f h) (hsmul : ∀ (α : A → 𝕜) g, f (α • g) = α • f g)
    (hb : ∃ M : A → ℝ, (∀ a, 0 ≤ M a) ∧
      ∀ g a, softNorm (f g) a ≤ M a * SoftDirectSum.softNorm g a) :
    ⇑(mk f hadd hsmul hb) = f := rfl
@[ext] lemma ext_apply {S T : SoftDirectSumToSoftCLM 𝕜 V U A}
    (h : ∀ g : SoftDirectSum 𝕜 V A, S g = T g) : S = T := DFunLike.ext S T h
@[simp, grind =] lemma map_softSmul (T : SoftDirectSumToSoftCLM 𝕜 V U A) (α : A → 𝕜)
    (g : SoftDirectSum 𝕜 V A) : T (α • g) = α • T g := T.map_softSmul' α g
lemma bound (T : SoftDirectSumToSoftCLM 𝕜 V U A) : ∃ M : A → ℝ, (∀ a : A, 0 ≤ M a) ∧
    ∀ (g : SoftDirectSum 𝕜 V A) (a : A),
      softNorm (T g) a ≤ M a * SoftDirectSum.softNorm g a := T.bound'
/-- **Locality**: `T g a` depends only on `g a`. -/
theorem apply_eq_of_apply_eq (T : SoftDirectSumToSoftCLM 𝕜 V U A)
    {g₁ g₂ : SoftDirectSum 𝕜 V A} {a : A} (h : g₁ a = g₂ a) : T g₁ a = T g₂ a := by
  classical
  let α : A → 𝕜 := Pi.single a 1
  have hsingle : α • g₁ = α • g₂ := by
    ext b; by_cases hb : b = a; · subst hb; simp [α, h]
    · simp [α, hb]
  have h1 : T g₁ a = (T (α • g₁)) a := by simp [α]
  have h2 : T g₂ a = (T (α • g₂)) a := by simp [α]
  rw [h1, hsingle, ← h2]
/-- Fiber operator `lp (fun j ↦ SoftFiber (V j) a) 2 →L[𝕜] SoftFiber U a` induced by `T`. -/
def fiber (T : SoftDirectSumToSoftCLM 𝕜 V U A) (a : A) :
    lp (fun j : ι ↦ SoftFiber (V j) a) 2 →L[𝕜] SoftFiber U a :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ SoftFiber.of U a (T (SoftDirectSum.single a u) a)
      map_add' := fun u v ↦ SoftFiber.ext <| by simp [map_add]
      map_smul' := fun c u ↦ SoftFiber.ext <| by simp [map_smul] }
    (T.bound.choose a) fun u ↦ show ‖SoftFiber.of U a (T (SoftDirectSum.single a u) a)‖ ≤ _ by
      rw [SoftFiber.norm_of]
      exact (T.bound.choose_spec.2 _ a).trans_eq
        (by rw [SoftDirectSum.softNorm_def, SoftDirectSum.single_apply_same])
lemma fiber_def (T : SoftDirectSumToSoftCLM 𝕜 V U A) (a : A)
    (u : lp (fun j : ι ↦ SoftFiber (V j) a) 2) :
    T.fiber a u = SoftFiber.of U a (T (SoftDirectSum.single a u) a) := by rw [fiber]; rfl
@[simp, grind =_] lemma fiber_apply (T : SoftDirectSumToSoftCLM 𝕜 V U A)
    (g : SoftDirectSum 𝕜 V A) (a : A) : T.fiber a (g a) = SoftFiber.of U a (T g a) := by
  apply SoftFiber.ext; rw [fiber_def, SoftFiber.val_of, SoftFiber.val_of]
  exact T.apply_eq_of_apply_eq (SoftDirectSum.single_apply_same a (g a))
/-- Assemble a `SoftDirectSumToSoftCLM 𝕜 V U A` from fiber operators. -/
def ofFiber (f : ∀ a : A, lp (fun j : ι ↦ SoftFiber (V j) a) 2 →L[𝕜] SoftFiber U a) :
    SoftDirectSumToSoftCLM 𝕜 V U A where
  toFun g a := (f a (g a)).val
  map_add' g h := by ext a; simp [map_add]
  map_softSmul' α g := by ext a; simp [map_smul]
  bound' := ⟨fun a ↦ ‖f a‖, fun a ↦ ContinuousLinearMap.opNorm_nonneg (f a), fun g a ↦ by
    rw [← SoftFiber.norm_of (fun b ↦ (f b (g b)).val) a, SoftFiber.of_val,
      SoftDirectSum.softNorm_def]; exact (f a).le_opNorm (g a)⟩
lemma ofFiber_def (f : ∀ a : A, lp (fun j : ι ↦ SoftFiber (V j) a) 2 →L[𝕜] SoftFiber U a) :
    ⇑(ofFiber f) = fun g a ↦ (f a (g a)).val := by rw [ofFiber]; rfl
@[simp, grind =] lemma ofFiber_apply
    (f : ∀ a : A, lp (fun j : ι ↦ SoftFiber (V j) a) 2 →L[𝕜] SoftFiber U a)
    (g : SoftDirectSum 𝕜 V A) (a : A) : ofFiber f g a = (f a (g a)).val := by rw [ofFiber]; rfl
@[simp, grind =] lemma fiber_ofFiber
    (f : ∀ a : A, lp (fun j : ι ↦ SoftFiber (V j) a) 2 →L[𝕜] SoftFiber U a) (a : A) :
    (ofFiber f).fiber a = f a := by
  ext u; rw [fiber_def, ofFiber_apply, SoftDirectSum.single_apply_same, SoftFiber.val_of]
@[simp, grind =] lemma ofFiber_fiber (T : SoftDirectSumToSoftCLM 𝕜 V U A) :
    ofFiber T.fiber = T := by ext g a; simp
/-- Soft operator norm of `T : SoftDirectSumToSoftCLM 𝕜 V U A`, defined as `‖T.fiber a‖`. -/
def softOpNorm (T : SoftDirectSumToSoftCLM 𝕜 V U A) (a : A) : ℝ := ‖T.fiber a‖
lemma softOpNorm_def (T : SoftDirectSumToSoftCLM 𝕜 V U A) (a : A) :
    T.softOpNorm a = ‖T.fiber a‖ := by rw [softOpNorm]
lemma softOpNorm_nonneg (T : SoftDirectSumToSoftCLM 𝕜 V U A) (a : A) : 0 ≤ T.softOpNorm a :=
  ContinuousLinearMap.opNorm_nonneg _
lemma softNorm_apply_le_softOpNorm_mul (T : SoftDirectSumToSoftCLM 𝕜 V U A)
    (g : SoftDirectSum 𝕜 V A) (a : A) :
    softNorm (T g) a ≤ T.softOpNorm a * SoftDirectSum.softNorm g a := by
  rw [softOpNorm_def, ← SoftFiber.norm_of (T g) a, ← fiber_apply, SoftDirectSum.softNorm_def]
  exact (T.fiber a).le_opNorm (g a)
/-- Characterization of `SoftLe T.softOpNorm M` for nonnegative soft reals `M`. -/
theorem softOpNorm_le_iff (T : SoftDirectSumToSoftCLM 𝕜 V U A) {M : A → ℝ}
    (hM : ∀ a : A, 0 ≤ M a) :
    SoftLe T.softOpNorm M ↔ ∀ (g : SoftDirectSum 𝕜 V A) (a : A),
      softNorm (T g) a ≤ M a * SoftDirectSum.softNorm g a := by
  rw [softLe_iff]
  refine ⟨fun h g a ↦ (T.softNorm_apply_le_softOpNorm_mul g a).trans
    (mul_le_mul_of_nonneg_right (h a) (SoftDirectSum.softNorm_nonneg g a)), fun h a ↦ ?_⟩
  rw [softOpNorm_def, ContinuousLinearMap.opNorm_le_iff (hM a)]; intro u
  have hu := h (SoftDirectSum.single a u) a
  rwa [SoftDirectSum.softNorm_def, SoftDirectSum.single_apply_same, ← SoftFiber.norm_of _ a,
    ← fiber_def] at hu

end SoftDirectSumToSoftCLM
/-- Bounded operators from `SoftDirectSum 𝕜 V A` preserve soft convergence along any filter. -/
theorem SoftDirectSum.SoftTendsto.map {κ : Type*} {u : κ → SoftDirectSum 𝕜 V A} {l : Filter κ}
    {g : SoftDirectSum 𝕜 V A} (hu : SoftDirectSum.SoftTendsto u l g)
    (T : SoftDirectSumToSoftCLM 𝕜 V U A) :
    PaperLib.InnerProductSpace.SoftTendsto (fun i ↦ T (u i)) l (T g) := by
  obtain ⟨M, hM0, hM⟩ := T.bound
  rw [PaperLib.InnerProductSpace.softTendsto_def]; intro ε hε
  have hε' : ∀ a : A, 0 < ε a := fun a ↦ by simpa [softConst_apply] using (softLt_iff _ _).mp hε a
  let δ : A → ℝ := fun a ↦ ε a / (M a + 1)
  have hδ' : ∀ a : A, 0 < δ a :=
    fun a ↦ div_pos (hε' a) (add_pos_of_nonneg_of_pos (hM0 a) zero_lt_one)
  have hδ : SoftLt (softConst A 0) δ :=
    (softLt_iff _ _).mpr fun a ↦ by simpa [softConst_apply] using hδ' a
  filter_upwards [hu δ hδ] with i hi
  refine (softLt_iff _ _).mpr fun a ↦ ?_
  have hdiff : PaperLib.InnerProductSpace.softNorm (T (u i) - T g) a ≤
      M a * SoftDirectSum.softNorm (u i - g) a := by rw [← map_sub]; exact hM (u i - g) a
  have hlt : M a * SoftDirectSum.softNorm (u i - g) a < (M a + 1) * δ a :=
    (mul_le_mul_of_nonneg_left ((softLt_iff _ _).mp hi a).le (hM0 a)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one (M a)) (hδ' a))
  exact hdiff.trans_lt (hlt.trans_eq (mul_div_cancel₀ (ε a)
    (add_pos_of_nonneg_of_pos (hM0 a) zero_lt_one).ne'))
/-- Bounded operators from `SoftDirectSum 𝕜 V A` preserve unconditional soft series. -/
theorem SoftDirectSum.SoftHasSum.map {κ : Type*} {f : κ → SoftDirectSum 𝕜 V A}
    {g : SoftDirectSum 𝕜 V A} (hf : SoftDirectSum.SoftHasSum f g)
    (T : SoftDirectSumToSoftCLM 𝕜 V U A) :
    PaperLib.InnerProductSpace.SoftHasSum (fun i ↦ T (f i)) (T g) := by
  rw [SoftDirectSum.softHasSum_def] at hf; rw [PaperLib.InnerProductSpace.softHasSum_def]
  simpa only [map_sum] using SoftDirectSum.SoftTendsto.map hf T

end DirectSumToSoft

section SoftToDirectSum

variable {𝕜 ι : Type*} {U : Type*} {V : ι → Type*} {A : Type*} [RCLike 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [SoftNormedSpace 𝕜 U A]
  [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftNormedSpace 𝕜 (V j) A]

namespace SoftToDirectSumCLM

/-- Function coercion for `SoftToDirectSumCLM`. -/
instance instFunLike : FunLike (SoftToDirectSumCLM 𝕜 U V A) (A → U) (SoftDirectSum 𝕜 V A) where
  coe := SoftToDirectSumCLM.toFun
  coe_injective _ _ h := SoftToDirectSumCLM.ext h
/-- `𝕜`-linear map class instance for `SoftToDirectSumCLM`. -/
instance instLinearMapClass :
    LinearMapClass (SoftToDirectSumCLM 𝕜 U V A) 𝕜 (A → U) (SoftDirectSum 𝕜 V A) where
  map_add R := R.map_add'
  map_smulₛₗ R c x := R.map_softSmul' (softConst A c) x
@[simp, grind =] lemma coe_mk (f : (A → U) → SoftDirectSum 𝕜 V A)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (α : A → 𝕜) x, f (α • x) = α • f x)
    (hb : ∃ M : A → ℝ, (∀ a, 0 ≤ M a) ∧
      ∀ x a, SoftDirectSum.softNorm (f x) a ≤ M a * softNorm x a) :
    ⇑(mk f hadd hsmul hb) = f := rfl
@[ext] lemma ext_apply {R₁ R₂ : SoftToDirectSumCLM 𝕜 U V A} (h : ∀ x : A → U, R₁ x = R₂ x) :
    R₁ = R₂ := DFunLike.ext R₁ R₂ h
@[simp, grind =] lemma map_softSmul (R : SoftToDirectSumCLM 𝕜 U V A) (α : A → 𝕜) (x : A → U) :
    R (α • x) = α • R x := R.map_softSmul' α x
lemma bound (R : SoftToDirectSumCLM 𝕜 U V A) : ∃ M : A → ℝ, (∀ a : A, 0 ≤ M a) ∧
    ∀ (x : A → U) (a : A), SoftDirectSum.softNorm (R x) a ≤ M a * softNorm x a := R.bound'
/-- **Locality**: `R x a` depends only on `x a`. -/
theorem apply_eq_of_apply_eq (R : SoftToDirectSumCLM 𝕜 U V A) {x₁ x₂ : A → U} {a : A}
    (h : x₁ a = x₂ a) : R x₁ a = R x₂ a := by
  classical
  let α : A → 𝕜 := Pi.single a 1
  have hsingle : α • x₁ = α • x₂ := by ext b; by_cases hb : b = a <;> simp [α, hb, h]
  have h1 : R x₁ a = (R (α • x₁)) a := by simp [α]
  have h2 : R x₂ a = (R (α • x₂)) a := by simp [α]
  rw [h1, hsingle, ← h2]
/-- Fiber operator `SoftFiber U a →L[𝕜] lp (fun j ↦ SoftFiber (V j) a) 2` induced by `R`. -/
def fiber (R : SoftToDirectSumCLM 𝕜 U V A) (a : A) :
    SoftFiber U a →L[𝕜] lp (fun j : ι ↦ SoftFiber (V j) a) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ R (fun _ ↦ u.val) a
      map_add' := fun u v ↦ by
        have hadd : (fun _ : A ↦ u.val + v.val) = (fun _ ↦ u.val) + (fun _ ↦ v.val) := rfl
        simp [hadd, map_add]
      map_smul' := fun c u ↦ by
        have hsmul : (fun _ : A ↦ c • u.val) = c • (fun _ ↦ u.val) := rfl
        simp [hsmul, map_smul] }
    (R.bound.choose a) fun u ↦ show ‖R (fun _ ↦ u.val) a‖ ≤ R.bound.choose a * ‖u‖ by
      rw [← SoftDirectSum.softNorm_def, SoftFiber.norm_def]
      exact R.bound.choose_spec.2 (fun _ ↦ u.val) a
lemma fiber_def (R : SoftToDirectSumCLM 𝕜 U V A) (a : A) (u : SoftFiber U a) :
    R.fiber a u = R (fun _ ↦ u.val) a := by rw [fiber]; rfl
@[simp, grind =_] lemma fiber_apply (R : SoftToDirectSumCLM 𝕜 U V A) (x : A → U) (a : A) :
    R.fiber a (SoftFiber.of U a (x a)) = R x a := by
  rw [fiber_def, SoftFiber.val_of]
  exact R.apply_eq_of_apply_eq (x₁ := fun _ ↦ x a) (x₂ := x) rfl
/-- Assemble a `SoftToDirectSumCLM 𝕜 U V A` from fiber operators. -/
def ofFiber (f : ∀ a : A, SoftFiber U a →L[𝕜] lp (fun j : ι ↦ SoftFiber (V j) a) 2) :
    SoftToDirectSumCLM 𝕜 U V A where
  toFun x := ⟨fun a ↦ f a (SoftFiber.of U a (x a))⟩
  map_add' x y := by ext a j; simp [SoftFiber.of_add, map_add]
  map_softSmul' α x := by ext a j; simp [SoftFiber.of_smul, map_smul]
  bound' := ⟨fun a ↦ ‖f a‖, fun a ↦ ContinuousLinearMap.opNorm_nonneg (f a), fun x a ↦ by
    rw [SoftDirectSum.softNorm_def, SoftDirectSum.coe_mk, ← SoftFiber.norm_of x a]
    exact (f a).le_opNorm (SoftFiber.of U a (x a))⟩
lemma ofFiber_def (f : ∀ a : A, SoftFiber U a →L[𝕜] lp (fun j : ι ↦ SoftFiber (V j) a) 2) :
    ⇑(ofFiber f) = fun x ↦ ⟨fun a ↦ f a (SoftFiber.of U a (x a))⟩ := by rw [ofFiber]; rfl
@[simp, grind =] lemma ofFiber_apply
    (f : ∀ a : A, SoftFiber U a →L[𝕜] lp (fun j : ι ↦ SoftFiber (V j) a) 2)
    (x : A → U) (a : A) : (ofFiber f x) a = f a (SoftFiber.of U a (x a)) := by rw [ofFiber]; rfl
@[simp, grind =] lemma fiber_ofFiber
    (f : ∀ a : A, SoftFiber U a →L[𝕜] lp (fun j : ι ↦ SoftFiber (V j) a) 2) (a : A) :
    (ofFiber f).fiber a = f a := by ext u j; simp [fiber_def]
@[simp, grind =] lemma ofFiber_fiber (R : SoftToDirectSumCLM 𝕜 U V A) :
    ofFiber R.fiber = R := by ext x a j; simp
/-- Soft operator norm of `R : SoftToDirectSumCLM 𝕜 U V A`, defined as `‖R.fiber a‖`. -/
def softOpNorm (R : SoftToDirectSumCLM 𝕜 U V A) (a : A) : ℝ := ‖R.fiber a‖
lemma softOpNorm_def (R : SoftToDirectSumCLM 𝕜 U V A) (a : A) :
    R.softOpNorm a = ‖R.fiber a‖ := by rw [softOpNorm]
lemma softOpNorm_nonneg (R : SoftToDirectSumCLM 𝕜 U V A) (a : A) : 0 ≤ R.softOpNorm a :=
  ContinuousLinearMap.opNorm_nonneg _
lemma softNorm_apply_le_softOpNorm_mul (R : SoftToDirectSumCLM 𝕜 U V A) (x : A → U) (a : A) :
    SoftDirectSum.softNorm (R x) a ≤ R.softOpNorm a * softNorm x a := by
  rw [softOpNorm_def, SoftDirectSum.softNorm_def, ← fiber_apply, ← SoftFiber.norm_of x a]
  exact (R.fiber a).le_opNorm _
/-- Characterization of `SoftLe R.softOpNorm M` for nonnegative soft reals `M`. -/
theorem softOpNorm_le_iff (R : SoftToDirectSumCLM 𝕜 U V A) {M : A → ℝ}
    (hM : ∀ a : A, 0 ≤ M a) :
    SoftLe R.softOpNorm M ↔
      ∀ (x : A → U) (a : A), SoftDirectSum.softNorm (R x) a ≤ M a * softNorm x a := by
  rw [softLe_iff]
  refine ⟨fun h x a ↦ (R.softNorm_apply_le_softOpNorm_mul x a).trans
    (mul_le_mul_of_nonneg_right (h a) (softNorm_nonneg x a)), fun h a ↦ ?_⟩
  rw [softOpNorm_def, ContinuousLinearMap.opNorm_le_iff (hM a)]; intro u
  have hu := h (fun _ ↦ u.val) a
  rwa [SoftDirectSum.softNorm_def, ← fiber_def, ← SoftFiber.norm_def u] at hu

end SoftToDirectSumCLM

end SoftToDirectSum

section DirectSumCompAndAdjoint

variable {𝕜 ι : Type*} {V : ι → Type*} {U A : Type*} [RCLike 𝕜]
  [∀ j, AddCommGroup (V j)] [∀ j, Module 𝕜 (V j)] [∀ j, SoftInnerProductSpace 𝕜 (V j) A]
  [AddCommGroup U] [Module 𝕜 U] [SoftInnerProductSpace 𝕜 U A]
/-- Composition of `T : SoftDirectSumToSoftCLM 𝕜 V U A` and `R : SoftToDirectSumCLM 𝕜 U V A`. -/
def SoftDirectSumToSoftCLM.compToSoftCLM (T : SoftDirectSumToSoftCLM 𝕜 V U A)
    (R : SoftToDirectSumCLM 𝕜 U V A) : SoftCLM 𝕜 U U A where
  toFun x := T (R x)
  map_add' x y := by simp [map_add]
  map_softSmul' α x := by simp [map_softSmul]
  bound' := by
    obtain ⟨MT, hMT0, hMT⟩ := T.bound; obtain ⟨MR, hMR0, hMR⟩ := R.bound
    exact ⟨fun a ↦ MT a * MR a, fun a ↦ mul_nonneg (hMT0 a) (hMR0 a), fun x a ↦
      (hMT (R x) a).trans ((mul_le_mul_of_nonneg_left (hMR x a) (hMT0 a)).trans_eq
        (mul_assoc _ _ _).symm)⟩
lemma SoftDirectSumToSoftCLM.compToSoftCLM_def (T : SoftDirectSumToSoftCLM 𝕜 V U A)
    (R : SoftToDirectSumCLM 𝕜 U V A) : ⇑(T.compToSoftCLM R) = fun x ↦ T (R x) := by
  rw [compToSoftCLM]; rfl
@[simp, grind =] lemma SoftDirectSumToSoftCLM.compToSoftCLM_apply
    (T : SoftDirectSumToSoftCLM 𝕜 V U A) (R : SoftToDirectSumCLM 𝕜 U V A) (x : A → U) :
    T.compToSoftCLM R x = T (R x) := by rw [compToSoftCLM]; rfl
@[simp, grind =] lemma SoftDirectSumToSoftCLM.fiber_compToSoftCLM
    (T : SoftDirectSumToSoftCLM 𝕜 V U A) (R : SoftToDirectSumCLM 𝕜 U V A) (a : A) :
    (T.compToSoftCLM R).fiber a = (T.fiber a).comp (R.fiber a) := by
  ext u
  rw [SoftCLM.fiber_def, ContinuousLinearMap.comp_apply, SoftToDirectSumCLM.fiber_def,
    compToSoftCLM_apply, SoftDirectSumToSoftCLM.fiber_def, SoftFiber.val_of, SoftFiber.val_of]
  exact T.apply_eq_of_apply_eq (SoftDirectSum.single_apply_same a _).symm

section Adjoint

local instance instCompleteSpaceFiberDirectSum {𝕜 X A : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [SoftNormedSpace 𝕜 X A] [IsSoftComplete 𝕜 X A] (a : A) :
    CompleteSpace (SoftFiber X a) :=
  completeSpace_softFiber_of_isSoftComplete (𝕜 := 𝕜) a

variable [∀ j, IsSoftComplete 𝕜 (V j) A] [IsSoftComplete 𝕜 U A]

/-- Soft Hilbert-space adjoint of `T : SoftDirectSumToSoftCLM 𝕜 V U A`. -/
def SoftDirectSumToSoftCLM.adjoint (T : SoftDirectSumToSoftCLM 𝕜 V U A) :
    SoftToDirectSumCLM 𝕜 U V A := SoftToDirectSumCLM.ofFiber fun a ↦ (T.fiber a).adjoint
lemma SoftDirectSumToSoftCLM.adjoint_def (T : SoftDirectSumToSoftCLM 𝕜 V U A) :
    T.adjoint = SoftToDirectSumCLM.ofFiber (fun a ↦ (T.fiber a).adjoint) := by rw [adjoint]
@[simp, grind =] lemma SoftDirectSumToSoftCLM.fiber_adjoint
    (T : SoftDirectSumToSoftCLM 𝕜 V U A) (a : A) :
    T.adjoint.fiber a = (T.fiber a).adjoint := SoftToDirectSumCLM.fiber_ofFiber _ a
/-- Adjoint identity `softInner (T g) f a = SoftDirectSum.softInner g (T.adjoint f) a`. -/
theorem SoftDirectSumToSoftCLM.softInner_adjoint_right (T : SoftDirectSumToSoftCLM 𝕜 V U A)
    (g : SoftDirectSum 𝕜 V A) (f : A → U) (a : A) :
    softInner (T g) f a = SoftDirectSum.softInner g (T.adjoint f) a := by
  rw [softInner_eq_fiberInner, SoftDirectSum.softInner_def, ← SoftDirectSumToSoftCLM.fiber_apply,
    ← SoftToDirectSumCLM.fiber_apply, SoftDirectSumToSoftCLM.fiber_adjoint]
  exact ((T.fiber a).adjoint_inner_left (g a) (SoftFiber.of U a (f a))).symm
/-- Adjoint identity `SoftDirectSum.softInner (T.adjoint f) g a = softInner f (T g) a`. -/
theorem SoftDirectSumToSoftCLM.softInner_adjoint_left (T : SoftDirectSumToSoftCLM 𝕜 V U A)
    (f : A → U) (g : SoftDirectSum 𝕜 V A) (a : A) :
    SoftDirectSum.softInner (T.adjoint f) g a = softInner f (T g) a := by
  rw [← conj_softInner_symm, softInner_adjoint_right, SoftDirectSum.conj_softInner_symm]
@[simp] lemma SoftDirectSumToSoftCLM.softOpNorm_adjoint (T : SoftDirectSumToSoftCLM 𝕜 V U A)
    (a : A) : T.adjoint.softOpNorm a = T.softOpNorm a := by
  rw [SoftToDirectSumCLM.softOpNorm_def, SoftDirectSumToSoftCLM.softOpNorm_def, fiber_adjoint,
    LinearIsometryEquiv.norm_map]
/-- For any `T : SoftDirectSumToSoftCLM 𝕜 V U A`, `T.compToSoftCLM T.adjoint` is soft positive.
-/
theorem SoftDirectSumToSoftCLM.isSoftPositive_comp_adjoint (T : SoftDirectSumToSoftCLM 𝕜 V U A) :
    IsSoftPositive (T.compToSoftCLM T.adjoint) := by
  rw [isSoftPositive_iff_forall_isPositive]; intro a
  rw [fiber_compToSoftCLM, fiber_adjoint]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint (T.fiber a)

end Adjoint

end DirectSumCompAndAdjoint

end DirectSumOperators

/-! ### Nontrivial parameter-varying witnesses on `WeightedSoftHilbert` -/

namespace WeightedSoftHilbert
private lemma softInner_e0_real (r : ℝ) (x : Fin 2 → WeightedSoftHilbert) (a : Fin 2) :
    softInner x (fun _ ↦ of !₂[(r : ℂ), 0]) a =
      (weightedSoftWeight a 0 * r : ℝ) * (x a).val.ofLp 0 := by
  rw [softInner_apply, Fin.sum_univ_two]
  simp only [val_of, RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.conj_ofReal, map_zero, Complex.ofReal_mul]; ring
private lemma softInner_e1_real (r : ℝ) (x : Fin 2 → WeightedSoftHilbert) (a : Fin 2) :
    softInner x (fun _ ↦ of !₂[0, (r : ℂ)]) a =
      (weightedSoftWeight a 1 * r : ℝ) * (x a).val.ofLp 1 := by
  rw [softInner_apply, Fin.sum_univ_two]
  simp only [val_of, RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.conj_ofReal, map_zero, Complex.ofReal_mul]; ring
private lemma norm_ofReal_mul_sq (r : ℝ) (z : ℂ) : ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
/-- Parameter-varying `![2, 3]`-tight soft frame on `WeightedSoftHilbert`. -/
def weightedTightSoftFrame : Fin 2 → Fin 2 → WeightedSoftHilbert
  | 0, 0 => of !₂[Real.sqrt 2, 0]
  | 0, 1 => of !₂[1, 0]
  | 1, 0 => of !₂[0, 1]
  | 1, 1 => of !₂[0, Real.sqrt 3]
/-- `weightedTightSoftFrame` is a `![2, 3]`-tight soft frame on `WeightedSoftHilbert`. -/
theorem isTightSoftFrameWithBound_weightedTightSoftFrame :
    IsTightSoftFrameWithBound ℂ weightedTightSoftFrame ![2, 3] := by
  rw [isTightSoftFrameWithBound_iff, isSoftFrameWithBounds_iff]
  refine ⟨fun a ↦ by fin_cases a <;> norm_num, fun a ↦ le_rfl, fun x a ↦ ⟨Summable.of_finite, ?_⟩⟩
  have hsum : (∑' j : Fin 2, ‖softInner x (weightedTightSoftFrame j) a‖ ^ 2) =
      (![2, 3] : Fin 2 → ℝ) a * softNorm x a ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_two, softNorm_sq_apply, Fin.sum_univ_two]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · have h0 : softInner x (weightedTightSoftFrame 0) 0 =
          softInner x (fun _ ↦ of !₂[(Real.sqrt 2 : ℂ), 0]) 0 := softInner_eq_of_apply_eq rfl rfl
      have h1 : softInner x (weightedTightSoftFrame 1) 0 =
          softInner x (fun _ ↦ of !₂[0, ((1 : ℝ) : ℂ)]) 0 := by
        simpa using (softInner_eq_of_apply_eq (x₁ := x) (x₂ := x)
          (y₁ := weightedTightSoftFrame 1) (y₂ := fun _ ↦ of !₂[0, 1]) (a := 0) rfl rfl)
      rw [h0, h1, softInner_e0_real, softInner_e1_real, norm_ofReal_mul_sq, norm_ofReal_mul_sq,
        weightedSoftWeight_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    · rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one]
      have h0 : softInner x (weightedTightSoftFrame 0) 1 =
          softInner x (fun _ ↦ of !₂[((1 : ℝ) : ℂ), 0]) 1 := by
        simpa using (softInner_eq_of_apply_eq (x₁ := x) (x₂ := x)
          (y₁ := weightedTightSoftFrame 0) (y₂ := fun _ ↦ of !₂[1, 0]) (a := 1) rfl rfl)
      have h1 : softInner x (weightedTightSoftFrame 1) 1 =
          softInner x (fun _ ↦ of !₂[0, (Real.sqrt 3 : ℂ)]) 1 := softInner_eq_of_apply_eq rfl rfl
      rw [h0, h1, softInner_e0_real, softInner_e1_real, norm_ofReal_mul_sq, norm_ofReal_mul_sq,
        weightedSoftWeight_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  exact ⟨hsum.ge, hsum.le⟩
/-- The soft frame operator of `weightedTightSoftFrame` equals `![2, 3] • I`. -/
theorem softFrameOp_weightedTightSoftFrame :
    softFrameOp ℂ weightedTightSoftFrame = SoftCLM.softSmulId (RCLike.ofReal ∘ ![2, 3]) :=
  isTightSoftFrameWithBound_weightedTightSoftFrame.softFrameOp_eq
/-- Explicit canonical dual of `weightedTightSoftFrame`. -/
theorem canonicalDualSoftFrame_weightedTightSoftFrame (j : Fin 2) :
    canonicalDualSoftFrame ℂ weightedTightSoftFrame j =
      (RCLike.ofReal (K := ℂ) ∘ (![2, 3] : Fin 2 → ℝ)⁻¹) • weightedTightSoftFrame j :=
  isTightSoftFrameWithBound_weightedTightSoftFrame.canonicalDualSoftFrame_eq j
/-- Standard coordinate basis family on `WeightedSoftHilbert`: `j = 0 ↦ e₀`, `j = 1 ↦ e₁`. -/
def weightedBasisSoftFrame : Fin 2 → Fin 2 → WeightedSoftHilbert
  | 0, _ => of !₂[1, 0]
  | 1, _ => of !₂[0, 1]
private lemma softInner_weightedBasis_0 (x : Fin 2 → WeightedSoftHilbert) (a : Fin 2) :
    softInner x (weightedBasisSoftFrame 0) a =
      (weightedSoftWeight a 0 : ℂ) * (x a).val.ofLp 0 := by
  simpa [weightedBasisSoftFrame] using softInner_e0_real 1 x a
private lemma softInner_weightedBasis_1 (x : Fin 2 → WeightedSoftHilbert) (a : Fin 2) :
    softInner x (weightedBasisSoftFrame 1) a =
      (weightedSoftWeight a 1 : ℂ) * (x a).val.ofLp 1 := by
  simpa [weightedBasisSoftFrame] using softInner_e1_real 1 x a
/-- `weightedBasisSoftFrame` is a non-tight soft `(![1, 1], ![2, 3])`-frame. -/
theorem isSoftFrameWithBounds_weightedBasisSoftFrame :
    IsSoftFrameWithBounds ℂ weightedBasisSoftFrame ![1, 1] ![2, 3] := by
  rw [isSoftFrameWithBounds_iff]
  refine ⟨fun a ↦ by fin_cases a <;> norm_num, fun a ↦ by fin_cases a <;> norm_num,
    fun x a ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype, Fin.sum_univ_two, softInner_weightedBasis_0, softInner_weightedBasis_1,
    norm_ofReal_mul_sq, norm_ofReal_mul_sq, softNorm_sq_apply, Fin.sum_univ_two]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · rw [weightedSoftWeight_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by nlinarith [sq_nonneg ‖(x 0).val.ofLp 0‖, sq_nonneg ‖(x 0).val.ofLp 1‖],
      by nlinarith [sq_nonneg ‖(x 0).val.ofLp 0‖, sq_nonneg ‖(x 0).val.ofLp 1‖]⟩
  · rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one, weightedSoftWeight_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by nlinarith [sq_nonneg ‖(x 1).val.ofLp 0‖, sq_nonneg ‖(x 1).val.ofLp 1‖],
      by nlinarith [sq_nonneg ‖(x 1).val.ofLp 0‖, sq_nonneg ‖(x 1).val.ofLp 1‖]⟩
/-- `weightedBasisSoftFrame` is not a tight soft frame. -/
theorem not_isTightSoftFrame_weightedBasisSoftFrame :
    ¬ IsTightSoftFrame ℂ weightedBasisSoftFrame := by
  rintro ⟨C, hC⟩
  let x₀ : Fin 2 → WeightedSoftHilbert := fun _ ↦ of !₂[1, 0]
  let x₁ : Fin 2 → WeightedSoftHilbert := fun _ ↦ of !₂[0, 1]
  have h0 := hC.tsum_eq x₀ 0; have h1 := hC.tsum_eq x₁ 0
  have hx0 : softNorm x₀ 0 ^ 2 = 1 := by rw [softNorm_sq_apply, Fin.sum_univ_two]; simp [x₀]
  have hx1 : softNorm x₁ 0 ^ 2 = 2 := by rw [softNorm_sq_apply, Fin.sum_univ_two]; simp [x₁]
  have hs0 : (∑' j : Fin 2, ‖softInner x₀ (weightedBasisSoftFrame j) 0‖ ^ 2) = 1 := by
    rw [tsum_fintype, Fin.sum_univ_two, softInner_weightedBasis_0, softInner_weightedBasis_1]
    simp [x₀]
  have hs1 : (∑' j : Fin 2, ‖softInner x₁ (weightedBasisSoftFrame j) 0‖ ^ 2) = 4 := by
    rw [tsum_fintype, Fin.sum_univ_two, softInner_weightedBasis_0, softInner_weightedBasis_1]
    simp [x₁]; norm_num
  rw [hs0, hx0, mul_one] at h0; rw [hs1, hx1] at h1; linarith
/-- `weightedBasisSoftFrame` is an exact soft frame. -/
theorem isExactSoftFrame_weightedBasisSoftFrame :
    IsExactSoftFrame ℂ weightedBasisSoftFrame := by
  refine ⟨isSoftFrameWithBounds_weightedBasisSoftFrame.isSoftFrame, fun j ⟨C, D, hCD⟩ ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · let x : Fin 2 → WeightedSoftHilbert := fun _ ↦ of !₂[1, 0]
    have hlow := hCD.lower_le x 0
    have hz : ∀ i : {i : Fin 2 // i ≠ 0},
        ‖softInner x (weightedBasisSoftFrame i.1) 0‖ ^ 2 = 0 := fun i ↦ by
      rcases Fin.eq_zero_or_eq_succ i.1 with h0 | ⟨m, hm⟩
      · exact (i.2 h0).elim
      · rw [Subsingleton.elim m 0, Fin.succ_zero_eq_one] at hm
        rw [hm, softInner_weightedBasis_1]; simp [x]
    have hzero : (∑' i : {i : Fin 2 // i ≠ 0},
        ‖softInner x (weightedBasisSoftFrame i.1) 0‖ ^ 2) = 0 := by simp_rw [hz]; exact tsum_zero
    have hx : softNorm x 0 ^ 2 = 1 := by rw [softNorm_sq_apply, Fin.sum_univ_two]; simp [x]
    rw [hzero, hx, mul_one] at hlow; linarith [hCD.lower_pos 0]
  · rw [Subsingleton.elim k 0, Fin.succ_zero_eq_one] at hCD
    let x : Fin 2 → WeightedSoftHilbert := fun _ ↦ of !₂[0, 1]
    have hlow := hCD.lower_le x 0
    have hz : ∀ i : {i : Fin 2 // i ≠ 1},
        ‖softInner x (weightedBasisSoftFrame i.1) 0‖ ^ 2 = 0 := fun i ↦ by
      rcases Fin.eq_zero_or_eq_succ i.1 with h0 | ⟨m, hm⟩
      · rw [h0, softInner_weightedBasis_0]; simp [x]
      · rw [Subsingleton.elim m 0, Fin.succ_zero_eq_one] at hm; exact (i.2 hm).elim
    have hzero : (∑' i : {i : Fin 2 // i ≠ 1},
        ‖softInner x (weightedBasisSoftFrame i.1) 0‖ ^ 2) = 0 := by simp_rw [hz]; exact tsum_zero
    have hx : softNorm x 0 ^ 2 = 2 := by rw [softNorm_sq_apply, Fin.sum_univ_two]; simp [x]
    rw [hzero, hx] at hlow; linarith [hCD.lower_pos 0]
/-- Soft frame operator of `weightedBasisSoftFrame` and its distinct fiber norms `2` and `3`. -/
theorem softFrameOp_weightedBasisSoftFrame :
    softFrameOp ℂ weightedBasisSoftFrame = weightedDiagOp weightedSoftWeight ∧
      softOpNorm (softFrameOp ℂ weightedBasisSoftFrame) 0 = 2 ∧
      softOpNorm (softFrameOp ℂ weightedBasisSoftFrame) 1 = 3 := by
  have hS : softFrameOp ℂ weightedBasisSoftFrame = weightedDiagOp weightedSoftWeight := by
    ext x a i
    have hsum1 := (softHasSum_iff_forall_hasSum _ _).mp
      (hasSum_softFrameOp isSoftFrameWithBounds_weightedBasisSoftFrame.isSoftBessel x) a
    have hsum2 : HasSum (fun j : Fin 2 ↦ SoftFiber.of WeightedSoftHilbert a
        (((fun b ↦ softInner x (weightedBasisSoftFrame j) b) • weightedBasisSoftFrame j) a))
        (SoftFiber.of WeightedSoftHilbert a (weightedDiagOp weightedSoftWeight x a)) := by
      have heq : (∑ j : Fin 2, SoftFiber.of WeightedSoftHilbert a
          (((fun b ↦ softInner x (weightedBasisSoftFrame j) b) • weightedBasisSoftFrame j) a)) =
          SoftFiber.of WeightedSoftHilbert a (weightedDiagOp weightedSoftWeight x a) := by
        apply SoftFiber.ext; rw [SoftFiber.val_sum, SoftFiber.val_of]; ext k; rw [Fin.sum_univ_two]
        simp only [Pi.smul_apply', SoftFiber.val_of, val_add, val_smul,
          softInner_weightedBasis_0, softInner_weightedBasis_1]
        fin_cases k <;> simp [weightedBasisSoftFrame, weightedDiagOp_apply]
      simpa only [heq] using hasSum_fintype (fun j : Fin 2 ↦ SoftFiber.of WeightedSoftHilbert a
        (((fun b ↦ softInner x (weightedBasisSoftFrame j) b) • weightedBasisSoftFrame j) a))
    exact congrArg (fun u : WeightedSoftHilbert ↦ u.val.ofLp i)
      (congrArg SoftFiber.val (hsum1.unique hsum2))
  refine ⟨hS, ?_, ?_⟩
  · rw [hS, softOpNorm_weightedDiagOp, weightedSoftWeight_zero]; norm_num
  · rw [hS, softOpNorm_weightedDiagOp, weightedSoftWeight_one]; norm_num
/-- Explicit parameter-varying formula for `canonicalDualSoftFrame ℂ weightedBasisSoftFrame`. -/
theorem canonicalDualSoftFrame_weightedBasisSoftFrame :
    canonicalDualSoftFrame ℂ weightedBasisSoftFrame 0 0 = of !₂[1, 0] ∧
      canonicalDualSoftFrame ℂ weightedBasisSoftFrame 0 1 = of !₂[(3 : ℂ)⁻¹, 0] ∧
      canonicalDualSoftFrame ℂ weightedBasisSoftFrame 1 0 = of !₂[0, (2 : ℂ)⁻¹] ∧
      canonicalDualSoftFrame ℂ weightedBasisSoftFrame 1 1 = of !₂[0, 1] := by
  have hS := softFrameOp_weightedBasisSoftFrame.1
  have hinv : Ring.inverse (softFrameOp ℂ weightedBasisSoftFrame) =
      weightedDiagOp (fun a i ↦ (weightedSoftWeight a i)⁻¹) := by
    have hunit : IsUnit (softFrameOp ℂ weightedBasisSoftFrame) :=
      isSoftFrame_iff_isUnit_softFrameOp.mp isSoftFrameWithBounds_weightedBasisSoftFrame.isSoftFrame
    refine hunit.mul_right_cancel ?_; rw [Ring.inverse_mul_cancel _ hunit, hS]; ext x a i
    have hne : (weightedSoftWeight a i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (weightedSoftWeight_pos a i).ne'
    rw [SoftCLM.one_apply, SoftCLM.mul_apply, weightedDiagOp_apply, weightedDiagOp_apply,
      Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i; fin_cases i <;>
        simp [canonicalDualSoftFrame_apply, hinv, weightedDiagOp_apply, weightedBasisSoftFrame]
/-- `weightedBasisSoftFrame` and its canonical dual form a dual soft frame pair. -/
theorem isDualSoftFramePair_weightedBasisSoftFrame :
    IsDualSoftFramePair ℂ weightedBasisSoftFrame
      (canonicalDualSoftFrame ℂ weightedBasisSoftFrame) :=
  isSoftFrameWithBounds_weightedBasisSoftFrame.isDualSoftFramePair_canonicalDualSoftFrame
/-- Concrete element of `SoftDirectSum ℂ (fun _ : Fin 2 ↦ WeightedSoftHilbert) (Fin 2)`. -/
def weightedDirectSumWitness : SoftDirectSum ℂ (fun _ : Fin 2 ↦ WeightedSoftHilbert) (Fin 2) where
  toFun a := ⟨fun j ↦ match j with
    | 0 => SoftFiber.of WeightedSoftHilbert a (of !₂[1, 0])
    | 1 => SoftFiber.of WeightedSoftHilbert a (of !₂[0, 1]), Memℓp.all _⟩
/-- Parameter-varying soft norms `√3` at `0` and `2` at `1` of `weightedDirectSumWitness`. -/
theorem weightedDirectSumWitness_softNorm :
    SoftDirectSum.softNorm weightedDirectSumWitness 0 = Real.sqrt 3 ∧
      SoftDirectSum.softNorm weightedDirectSumWitness 1 = 2 := by
  have h0sq : SoftDirectSum.softNorm weightedDirectSumWitness 0 ^ 2 = 3 := by
    rw [SoftDirectSum.softNorm_sq_eq_re_softInner, SoftDirectSum.softInner_apply, tsum_fintype,
      Fin.sum_univ_two, softInner_apply, softInner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [weightedDirectSumWitness, weightedSoftWeight_zero]; norm_num
  have h1sq : SoftDirectSum.softNorm weightedDirectSumWitness 1 ^ 2 = 4 := by
    rw [SoftDirectSum.softNorm_sq_eq_re_softInner, SoftDirectSum.softInner_apply, tsum_fintype,
      Fin.sum_univ_two, softInner_apply, softInner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [weightedDirectSumWitness, weightedSoftWeight_one]; norm_num
  refine ⟨?_, ?_⟩
  · have h0 := congrArg Real.sqrt h0sq; rwa [Real.sqrt_sq (SoftDirectSum.softNorm_nonneg _ _)] at h0
  · have h1 := congrArg Real.sqrt h1sq
    rwa [Real.sqrt_sq (SoftDirectSum.softNorm_nonneg _ _),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
/-- Concrete synthesis operator in `SoftDirectSumToSoftCLM` for `weightedBasisSoftFrame`. -/
def weightedFrameSynthesisCLM :
    SoftDirectSumToSoftCLM ℂ (fun _ : Fin 2 ↦ ℂ) WeightedSoftHilbert (Fin 2) where
  toFun g a := ∑ j : Fin 2, ((g a : Fin 2 → SoftFiber ℂ a) j).val • weightedBasisSoftFrame j a
  map_add' g h := by ext a i; simp [Fin.sum_univ_two, add_smul, add_assoc, add_left_comm]
  map_softSmul' α g := by ext a i; simp [Fin.sum_univ_two, mul_smul, smul_add]
  bound' := ⟨fun _ ↦ Real.sqrt 3, fun _ ↦ Real.sqrt_nonneg _, fun g a ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hgn : SoftDirectSum.softNorm g a ^ 2 = ‖((g a : Fin 2 → SoftFiber ℂ a) 0).val‖ ^ 2 +
        ‖((g a : Fin 2 → SoftFiber ℂ a) 1).val‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (g a); rw [h2] at hn
      simpa [SoftDirectSum.softNorm_def, Real.rpow_two, tsum_fintype, Fin.sum_univ_two,
        SoftFiber.norm_def] using hn
    refine (sq_le_sq₀ (softNorm_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (SoftDirectSum.softNorm_nonneg _ _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), hgn, softNorm_sq_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [weightedBasisSoftFrame, val_add, val_smul, val_of, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      mul_zero, add_zero, zero_add]
    nlinarith [weightedSoftWeight_le_three a 0, weightedSoftWeight_le_three a 1,
      sq_nonneg ‖((g a : Fin 2 → SoftFiber ℂ a) 0).val‖,
      sq_nonneg ‖((g a : Fin 2 → SoftFiber ℂ a) 1).val‖]⟩
/-- `weightedFrameSynthesisCLM` composed with its adjoint recovers
`softFrameOp ℂ weightedBasisSoftFrame`. -/
theorem weightedFrameSynthesisCLM_comp_adjoint_eq_softFrameOp :
    weightedFrameSynthesisCLM.compToSoftCLM weightedFrameSynthesisCLM.adjoint =
      softFrameOp ℂ weightedBasisSoftFrame := by
  have hadj : ∀ (x : Fin 2 → WeightedSoftHilbert) (a j : Fin 2),
      ((weightedFrameSynthesisCLM.adjoint x a : Fin 2 → SoftFiber ℂ a) j).val =
        softInner x (weightedBasisSoftFrame j) a := fun x a j ↦ by
    let e : SoftDirectSum ℂ (fun _ : Fin 2 ↦ ℂ) (Fin 2) :=
      SoftDirectSum.single a (lp.single 2 j (SoftFiber.of ℂ a 1))
    have h1 := weightedFrameSynthesisCLM.softInner_adjoint_right e x a
    have hL : softInner (weightedFrameSynthesisCLM e) x a =
        softInner (weightedBasisSoftFrame j) x a := by
      apply softInner_eq_of_apply_eq _ rfl
      change (∑ k : Fin 2, ((e a : Fin 2 → SoftFiber ℂ a) k).val • weightedBasisSoftFrame k a) = _
      rw [Fin.sum_univ_two]; fin_cases j <;> simp [e]
    have hR : SoftDirectSum.softInner e (weightedFrameSynthesisCLM.adjoint x) a =
        starRingEnd ℂ ((weightedFrameSynthesisCLM.adjoint x a : Fin 2 → SoftFiber ℂ a) j).val := by
      rw [SoftDirectSum.softInner_def, show e a = lp.single 2 j (SoftFiber.of ℂ a 1) from
        SoftDirectSum.single_apply_same a _, lp.inner_single_right, SoftFiber.inner_def,
        softInner_self_apply, SoftFiber.val_of, one_mul]
    rw [hL, hR] at h1; simpa [conj_softInner_symm] using (congrArg (starRingEnd ℂ) h1).symm
  rw [softFrameOp_weightedBasisSoftFrame.1]; ext x a i
  change (∑ j : Fin 2, ((weightedFrameSynthesisCLM.adjoint x a : Fin 2 → SoftFiber ℂ a) j).val •
    weightedBasisSoftFrame j a).val.ofLp i = _
  rw [Fin.sum_univ_two, hadj x a 0, hadj x a 1,
    softInner_weightedBasis_0, softInner_weightedBasis_1]
  fin_cases i <;> simp [weightedBasisSoftFrame, weightedDiagOp_apply]

end WeightedSoftHilbert

end PaperLib.InnerProductSpace
