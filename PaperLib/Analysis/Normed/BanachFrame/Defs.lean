module

public import PaperLib.Analysis.SchauderFrame.Basic
public import PaperLib.Analysis.SequenceSpace.BKSpace
public import TauCeti.Analysis.Normed.Lp.Dual

import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Banach Frames, Retro Banach Frames, and Canonical Sequence Spaces

This module develops the foundational theory of Gröchenig Banach frames, tight and exact Banach
frames, the canonical sequence space isometry for total dual sequences, retro Banach frames on
strong duals, and pre-shrinking and shrinking Schauder frames, together with concrete positive and
negative witnesses on `ℓ²(ℕ)` and `ℓ¹(ℕ)`.

## Main definitions

* **Gröchenig Banach frames**: `PaperLib.NormedSpace.IsBanachFrameWithBounds`,
  `PaperLib.NormedSpace.IsBanachFrameWithBounds.analysisCLM`,
  `PaperLib.NormedSpace.IsBanachFrame`, `PaperLib.NormedSpace.IsTightBanachFrameWithBound`,
  `PaperLib.NormedSpace.IsTightBanachFrame`,
  `PaperLib.NormedSpace.IsNormalizedTightBanachFrame`, `PaperLib.NormedSpace.evalSeqLM`,
  `PaperLib.NormedSpace.AdmitsBanachFrame`, `PaperLib.NormedSpace.deleteSeqAt`, and
  `PaperLib.NormedSpace.IsExactBanachFrame`.
* **Canonical sequence space**: `PaperLib.NormedSpace.CanonicalSeqSpace`,
  `PaperLib.NormedSpace.CanonicalSeqSpace.toVec`,
  `PaperLib.NormedSpace.canonicalSeqToSeqLM`, and
  `PaperLib.NormedSpace.canonicalSeqLinearIsometryEquiv`.
* **Retro Banach frames**: `PaperLib.NormedSpace.IsRetroBanachFrameWithBounds`,
  `PaperLib.NormedSpace.IsRetroBanachFrame`, and `PaperLib.NormedSpace.AdmitsRetroBanachFrame`.
* **Pre-shrinking and shrinking Schauder frames**:
  `PaperLib.NormedSpace.IsPreShrinkingSchauderFrame` and
  `PaperLib.NormedSpace.IsShrinkingSchauderFrame`.

## Main results

* `PaperLib.NormedSpace.isBKSpace_canonicalSeqSpace`,
  `PaperLib.NormedSpace.isNormalizedTightBanachFrame_canonicalSeqSpace`,
  `PaperLib.NormedSpace.IsBanachFrame.admitsBanachFrame`,
  `PaperLib.NormedSpace.admitsBanachFrame_iff_forall_eq_zero`,
  `PaperLib.NormedSpace.isExactBanachFrame_iff_exists_ne_zero`,
  `PaperLib.NormedSpace.IsSchauderFrame.eq_zero_of_forall_dual_eq_zero`, and
  `PaperLib.NormedSpace.IsSchauderFrame.admitsBanachFrame`: canonical sequence space isometry,
  totality characterization, and Schauder frame Banach frame existence.
* `PaperLib.NormedSpace.IsRetroBanachFrame.admitsRetroBanachFrame`,
  `PaperLib.NormedSpace.admitsRetroBanachFrame_iff_forall_dual_eq_zero`,
  `PaperLib.NormedSpace.admitsRetroBanachFrame_iff_dense_span`,
  `PaperLib.NormedSpace.admitsRetroBanachFrame_iff_topologicalClosure_span_eq_top`, and
  `PaperLib.NormedSpace.IsSchauderFrame.admitsRetroBanachFrame`: annihilator and Hahn–Banach
  density characterizations for retro Banach frames.
* `PaperLib.NormedSpace.IsShrinkingSchauderFrame.isPreShrinkingSchauderFrame`: shrinking Schauder
  frames are pre-shrinking.
* **Concrete sequence-space witnesses**: `PaperLib.NormedSpace.isNormalizedTightBanachFrame_lp_two`,
  `PaperLib.NormedSpace.isExactBanachFrame_lp_two`,
  `PaperLib.NormedSpace.isShrinkingSchauderFrame_lp_two`,
  `PaperLib.NormedSpace.isRetroBanachFrame_lp_two`,
  `PaperLib.NormedSpace.isUnconditionalSchauderFrame_lp_one`,
  `PaperLib.NormedSpace.isSchauderFrame_lp_one`,
  `PaperLib.NormedSpace.not_isPreShrinkingSchauderFrame_lp_one`, and their `ℝ`-specializations.

## References

* K. Gröchenig, *Describing functions: Atomic decompositions versus frames*, Monatsh. Math. 112
  (1991), 1–42, `doi:10.1007/bf01321715`.
* P. G. Casazza, D. Han, and D. R. Larson, *Frames for Banach spaces*, Contemp. Math. 247 (1999),
  149–182, `doi:10.1090/conm/247/03801`.
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001,
  `doi:10.1007/978-1-4612-0003-1`.
* O. Christensen, *Frames and Bases*, Birkhäuser, 2008, `doi:10.1007/978-0-8176-4678-3`.
* R. Alaifari and P. Grohs, *Phase retrieval in the general setting of continuous frames for
  Banach spaces*, SIAM J. Math. Anal. 49 (2017), 1895–1911, `doi:10.1137/16m1071481`.
-/

public section

open Filter Set Topology
open scoped ENNReal

universe v u w

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-! ### Section 1: Gröchenig Banach frames -/

section BanachFrame

variable (𝕜 : Type v) {E : Type u} {Xd : Type w}
  [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Xd] [NormedSpace 𝕜 Xd]

/-- A system `(fDual, S)` is a **Banach frame** for `E` with respect to a normed sequence space
`(Xd, ι)` (a Banach sequence space once `[CompleteSpace Xd]`) with lower and upper frame bounds
`C, D` (`0 < C ≤ D`) if `(Xd, ι)` is a BK-space and every `x : E` admits a coefficient element
`d : Xd` with coordinates `ι d k = fDual k x`, frame inequality `C * ‖x‖ ≤ ‖d‖ ≤ D * ‖x‖`, and
exact reconstruction `S d = x`. -/
def IsBanachFrameWithBounds (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (fDual : ℕ → StrongDual 𝕜 E)
    (S : Xd →L[𝕜] E) (C D : ℝ) : Prop :=
  SequenceSpace.IsBKSpace ι ∧ 0 < C ∧ C ≤ D ∧
    ∀ x : E, ∃ d : Xd, (∀ k, ι d k = fDual k x) ∧ C * ‖x‖ ≤ ‖d‖ ∧ ‖d‖ ≤ D * ‖x‖ ∧ S d = x

/-- A system `(fDual, S)` is a **Banach frame** for `E` with respect to `(Xd, ι)` if it admits
positive frame bounds `0 < C ≤ D`. -/
def IsBanachFrame (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (fDual : ℕ → StrongDual 𝕜 E) (S : Xd →L[𝕜] E) : Prop :=
  ∃ C D : ℝ, IsBanachFrameWithBounds 𝕜 ι fDual S C D

/-- A system `(fDual, S)` is a **tight Banach frame** with bound `C` if it is a Banach frame with
equal lower and upper bounds `C = D`. -/
def IsTightBanachFrameWithBound (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (fDual : ℕ → StrongDual 𝕜 E)
    (S : Xd →L[𝕜] E) (C : ℝ) : Prop := IsBanachFrameWithBounds 𝕜 ι fDual S C C

/-- A system `(fDual, S)` is a **tight Banach frame** if it is a tight Banach frame for some
positive constant `C`. -/
def IsTightBanachFrame (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (fDual : ℕ → StrongDual 𝕜 E)
    (S : Xd →L[𝕜] E) : Prop := ∃ C : ℝ, IsTightBanachFrameWithBound 𝕜 ι fDual S C

/-- A system `(fDual, S)` is a **normalized tight Banach frame** if it is a tight Banach frame
with frame bound `1`. -/
def IsNormalizedTightBanachFrame (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (fDual : ℕ → StrongDual 𝕜 E)
    (S : Xd →L[𝕜] E) : Prop := IsTightBanachFrameWithBound 𝕜 ι fDual S 1

variable {𝕜} {ι : Xd →ₗ[𝕜] (ℕ → 𝕜)} {fDual : ℕ → StrongDual 𝕜 E} {S : Xd →L[𝕜] E} {C D : ℝ}

lemma isBanachFrameWithBounds_def :
    IsBanachFrameWithBounds 𝕜 ι fDual S C D ↔
      SequenceSpace.IsBKSpace ι ∧ 0 < C ∧ C ≤ D ∧
        ∀ x : E, ∃ d : Xd, (∀ k, ι d k = fDual k x) ∧ C * ‖x‖ ≤ ‖d‖ ∧ ‖d‖ ≤ D * ‖x‖ ∧ S d = x :=
  Iff.rfl

@[grind =] lemma isBanachFrameWithBounds_iff :
    IsBanachFrameWithBounds 𝕜 ι fDual S C D ↔
      SequenceSpace.IsBKSpace ι ∧ 0 < C ∧ C ≤ D ∧
        ∀ x : E, ∃ d : Xd, (∀ k, ι d k = fDual k x) ∧ C * ‖x‖ ≤ ‖d‖ ∧ ‖d‖ ≤ D * ‖x‖ ∧ S d = x :=
  Iff.rfl

/-- The underlying BK-space property of a Banach frame with bounds. -/
theorem IsBanachFrameWithBounds.isBKSpace (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) :
    SequenceSpace.IsBKSpace ι := h.1

/-- Positivity of the lower frame bound `C`. -/
theorem IsBanachFrameWithBounds.lower_pos (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) :
    0 < C := h.2.1

/-- Ordering `C ≤ D` between lower and upper frame bounds. -/
theorem IsBanachFrameWithBounds.bounds_le (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) :
    C ≤ D := h.2.2.1

/-- Positivity of the upper frame bound `D`. -/
theorem IsBanachFrameWithBounds.upper_pos (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) :
    0 < D := h.lower_pos.trans_le h.bounds_le

/-- Existence of the coefficient sequence element in `Xd` for `x : E`. -/
theorem IsBanachFrameWithBounds.exists_seq (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) (x : E) :
    ∃ d : Xd, (∀ k, ι d k = fDual k x) ∧ C * ‖x‖ ≤ ‖d‖ ∧ ‖d‖ ≤ D * ‖x‖ ∧ S d = x := h.2.2.2 x

/-- Monotonicity of Banach frame bounds under relaxing `0 < C' ≤ C` and `D ≤ D'`. -/
theorem IsBanachFrameWithBounds.mono_bounds (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D)
    {C' D' : ℝ} (hC' : 0 < C') (hCC' : C' ≤ C) (hDD' : D ≤ D') :
    IsBanachFrameWithBounds 𝕜 ι fDual S C' D' :=
  ⟨h.isBKSpace, hC', hCC'.trans (h.bounds_le.trans hDD'), fun x ↦ by
    obtain ⟨d, hcoord, hlo, hhi, hS⟩ := h.exists_seq x
    exact ⟨d, hcoord, (mul_le_mul_of_nonneg_right hCC' (norm_nonneg x)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hDD' (norm_nonneg x)), hS⟩⟩

/-- The bounded linear **analysis operator** `E →L[𝕜] Xd` sending each `x : E` to the unique
element `d : Xd` satisfying `∀ k, ι d k = fDual k x`. -/
noncomputable def IsBanachFrameWithBounds.analysisCLM
    (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) : E →L[𝕜] Xd :=
  LinearMap.mkContinuous
    { toFun x := (h.exists_seq x).choose
      map_add' x y := h.isBKSpace.injective <| funext fun k ↦ by
        rw [(h.exists_seq (x + y)).choose_spec.1 k, map_add, ← (h.exists_seq x).choose_spec.1 k,
          ← (h.exists_seq y).choose_spec.1 k, ← Pi.add_apply, ← map_add]
      map_smul' c x := h.isBKSpace.injective <| funext fun k ↦ by
        rw [RingHom.id_apply, (h.exists_seq (c • x)).choose_spec.1 k, map_smul,
          ← (h.exists_seq x).choose_spec.1 k, ← Pi.smul_apply, ← map_smul] }
    D (fun x ↦ (h.exists_seq x).choose_spec.2.2.1)

@[simp, grind =] lemma IsBanachFrameWithBounds.ι_analysisCLM_apply
    (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) (x : E) (k : ℕ) :
    ι (h.analysisCLM x) k = fDual k x := (h.exists_seq x).choose_spec.1 k

/-- Uniqueness of the analysis element in `Xd` determined by coordinate evaluations. -/
theorem IsBanachFrameWithBounds.eq_analysisCLM_of_forall_apply_eq
    (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) {x : E} {d : Xd}
    (hd : ∀ k, ι d k = fDual k x) : d = h.analysisCLM x :=
  h.isBKSpace.injective <| funext fun k ↦ by rw [hd k, h.ι_analysisCLM_apply]

/-- Lower Banach frame inequality `C * ‖x‖ ≤ ‖h.analysisCLM x‖`. -/
theorem IsBanachFrameWithBounds.lower_mul_norm_le (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D)
    (x : E) : C * ‖x‖ ≤ ‖h.analysisCLM x‖ := (h.exists_seq x).choose_spec.2.1

/-- Upper Banach frame inequality `‖h.analysisCLM x‖ ≤ D * ‖x‖`. -/
theorem IsBanachFrameWithBounds.norm_analysisCLM_le (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D)
    (x : E) : ‖h.analysisCLM x‖ ≤ D * ‖x‖ := (h.exists_seq x).choose_spec.2.2.1

/-- The operator norm of the analysis operator is bounded by `D`. -/
theorem IsBanachFrameWithBounds.opNorm_analysisCLM_le
    (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) : ‖h.analysisCLM‖ ≤ D :=
  h.analysisCLM.opNorm_le_bound h.upper_pos.le h.norm_analysisCLM_le

/-- Exact reconstruction `S (h.analysisCLM x) = x` of every vector `x : E`. -/
@[simp, grind =] theorem IsBanachFrameWithBounds.reconstruct
    (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) (x : E) : S (h.analysisCLM x) = x :=
  (h.exists_seq x).choose_spec.2.2.2

/-- The synthesis operator is a left inverse to the analysis operator. -/
@[simp, grind =] theorem IsBanachFrameWithBounds.comp_analysisCLM
    (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) :
    S.comp h.analysisCLM = ContinuousLinearMap.id 𝕜 E := ContinuousLinearMap.ext h.reconstruct

/-- The synthesis operator `S : Xd →L[𝕜] E` of a Banach frame is surjective. -/
theorem IsBanachFrameWithBounds.surjective_synthesis
    (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) : Function.Surjective S :=
  fun x ↦ ⟨h.analysisCLM x, h.reconstruct x⟩

/-- A Banach frame dual sequence separates zero: if `fDual k x = 0` for all `k`, then `x = 0`. -/
theorem IsBanachFrameWithBounds.eq_zero_of_forall_apply_eq_zero
    (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) {x : E} (hx : ∀ k, fDual k x = 0) : x = 0 := by
  have hd : h.analysisCLM x = 0 :=
    h.isBKSpace.injective <| funext fun k ↦ by rw [h.ι_analysisCLM_apply, hx k, map_zero]; rfl
  rw [← h.reconstruct x, hd, map_zero]

lemma isBanachFrame_def :
    IsBanachFrame 𝕜 ι fDual S ↔ ∃ C D : ℝ, IsBanachFrameWithBounds 𝕜 ι fDual S C D := Iff.rfl

@[grind =] lemma isBanachFrame_iff :
    IsBanachFrame 𝕜 ι fDual S ↔ ∃ C D : ℝ, IsBanachFrameWithBounds 𝕜 ι fDual S C D := Iff.rfl

/-- Forgetting explicit bounds turns `IsBanachFrameWithBounds` into `IsBanachFrame`. -/
theorem IsBanachFrameWithBounds.isBanachFrame (h : IsBanachFrameWithBounds 𝕜 ι fDual S C D) :
    IsBanachFrame 𝕜 ι fDual S := ⟨C, D, h⟩

/-- The underlying sequence space of a Banach frame is a BK-space. -/
theorem IsBanachFrame.isBKSpace (h : IsBanachFrame 𝕜 ι fDual S) : SequenceSpace.IsBKSpace ι :=
  let ⟨_, _, hCD⟩ := h; hCD.isBKSpace

/-- The synthesis operator of a Banach frame is surjective. -/
theorem IsBanachFrame.surjective (h : IsBanachFrame 𝕜 ι fDual S) : Function.Surjective S :=
  let ⟨_, _, hCD⟩ := h; hCD.surjective_synthesis

/-- The dual sequence of a Banach frame has trivial common kernel. -/
theorem IsBanachFrame.eq_zero_of_forall_apply_eq_zero (h : IsBanachFrame 𝕜 ι fDual S) {x : E}
    (hx : ∀ k, fDual k x = 0) : x = 0 :=
  let ⟨_, _, hCD⟩ := h; hCD.eq_zero_of_forall_apply_eq_zero hx

lemma isTightBanachFrameWithBound_def :
    IsTightBanachFrameWithBound 𝕜 ι fDual S C ↔ IsBanachFrameWithBounds 𝕜 ι fDual S C C := Iff.rfl

@[grind =] lemma isTightBanachFrameWithBound_iff :
    IsTightBanachFrameWithBound 𝕜 ι fDual S C ↔ IsBanachFrameWithBounds 𝕜 ι fDual S C C := Iff.rfl

/-- Every tight Banach frame with bound `C` is a Banach frame with bounds `C, C`. -/
theorem IsTightBanachFrameWithBound.isBanachFrameWithBounds
    (h : IsTightBanachFrameWithBound 𝕜 ι fDual S C) : IsBanachFrameWithBounds 𝕜 ι fDual S C C := h

/-- For a tight Banach frame with bound `C`, `‖h.analysisCLM x‖ = C * ‖x‖`. -/
theorem IsTightBanachFrameWithBound.norm_analysisCLM_eq
    (h : IsTightBanachFrameWithBound 𝕜 ι fDual S C) (x : E) :
    ‖h.isBanachFrameWithBounds.analysisCLM x‖ = C * ‖x‖ :=
  le_antisymm (h.isBanachFrameWithBounds.norm_analysisCLM_le x)
    (h.isBanachFrameWithBounds.lower_mul_norm_le x)

lemma isTightBanachFrame_def :
    IsTightBanachFrame 𝕜 ι fDual S ↔ ∃ C : ℝ, IsTightBanachFrameWithBound 𝕜 ι fDual S C := Iff.rfl

@[grind =] lemma isTightBanachFrame_iff :
    IsTightBanachFrame 𝕜 ι fDual S ↔ ∃ C : ℝ, IsTightBanachFrameWithBound 𝕜 ι fDual S C := Iff.rfl

/-- Forgetting the tight bound gives `IsTightBanachFrame`. -/
theorem IsTightBanachFrameWithBound.isTightBanachFrame
    (h : IsTightBanachFrameWithBound 𝕜 ι fDual S C) : IsTightBanachFrame 𝕜 ι fDual S := ⟨C, h⟩

/-- Every tight Banach frame is a Banach frame. -/
theorem IsTightBanachFrame.isBanachFrame (h : IsTightBanachFrame 𝕜 ι fDual S) :
    IsBanachFrame 𝕜 ι fDual S := let ⟨C, hC⟩ := h; ⟨C, C, hC⟩

lemma isNormalizedTightBanachFrame_def :
    IsNormalizedTightBanachFrame 𝕜 ι fDual S ↔ IsTightBanachFrameWithBound 𝕜 ι fDual S 1 := Iff.rfl

@[grind =] lemma isNormalizedTightBanachFrame_iff :
    IsNormalizedTightBanachFrame 𝕜 ι fDual S ↔ IsTightBanachFrameWithBound 𝕜 ι fDual S 1 := Iff.rfl

/-- Every normalized tight Banach frame is a tight Banach frame with bound `1`. -/
theorem IsNormalizedTightBanachFrame.isTightBanachFrameWithBound
    (h : IsNormalizedTightBanachFrame 𝕜 ι fDual S) : IsTightBanachFrameWithBound 𝕜 ι fDual S 1 := h

/-- Every normalized tight Banach frame is a tight Banach frame. -/
theorem IsNormalizedTightBanachFrame.isTightBanachFrame
    (h : IsNormalizedTightBanachFrame 𝕜 ι fDual S) : IsTightBanachFrame 𝕜 ι fDual S := ⟨1, h⟩

/-- Every normalized tight Banach frame is a Banach frame. -/
theorem IsNormalizedTightBanachFrame.isBanachFrame
    (h : IsNormalizedTightBanachFrame 𝕜 ι fDual S) : IsBanachFrame 𝕜 ι fDual S :=
  h.isTightBanachFrame.isBanachFrame

/-- For a normalized tight Banach frame, the analysis operator is norm-preserving. -/
theorem IsNormalizedTightBanachFrame.norm_analysisCLM_eq
    (h : IsNormalizedTightBanachFrame 𝕜 ι fDual S) (x : E) :
    ‖h.isTightBanachFrameWithBound.isBanachFrameWithBounds.analysisCLM x‖ = ‖x‖ := by
  simpa using h.isTightBanachFrameWithBound.norm_analysisCLM_eq x

end BanachFrame

/-! ### Section 2: Canonical sequence space isometry and `AdmitsBanachFrame` -/

section CanonicalAndAdmits

section EvalSeqLM

variable (𝕜 : Type v) {E : Type u} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Linear coefficient map `E →ₗ[𝕜] (ℕ → 𝕜)` sending `x` to `fun n ↦ fDual n x`. -/
def evalSeqLM (fDual : ℕ → StrongDual 𝕜 E) : E →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x n := fDual n x
  map_add' x y := funext fun n ↦ map_add (fDual n) x y
  map_smul' c x := funext fun n ↦ map_smul (fDual n) c x

lemma evalSeqLM_def (fDual : ℕ → StrongDual 𝕜 E) (x : E) :
    evalSeqLM 𝕜 fDual x = fun n ↦ fDual n x := by rfl

@[simp, grind =] lemma evalSeqLM_apply (fDual : ℕ → StrongDual 𝕜 E) (x : E) (n : ℕ) :
    evalSeqLM 𝕜 fDual x n = fDual n x := by rfl

/-- `evalSeqLM 𝕜 fDual` is injective whenever `fDual` has trivial common kernel. -/
theorem injective_evalSeqLM {fDual : ℕ → StrongDual 𝕜 E}
    (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0) : Function.Injective (evalSeqLM 𝕜 fDual) :=
  fun x y hxy ↦ sub_eq_zero.mp <| htot (x - y) fun n ↦ by
    have hn := congrFun hxy n; simp only [evalSeqLM_apply] at hn; rw [map_sub, hn, sub_self]

/-- A dual sequence `fDual : ℕ → StrongDual 𝕜 E` **admits a Banach frame** if there exist a Banach
sequence space `(Xd, ι)` and a bounded synthesis operator `S : Xd →L[𝕜] E` forming a Banach frame.
Because any BK-space embeds linearly onto a subspace of `ℕ → 𝕜 : Type v`, quantifying `Xd : Type v`
captures sequence spaces in all universes (see `IsBanachFrame.admitsBanachFrame`). -/
def AdmitsBanachFrame (fDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ (Xd : Type v) (_ : NormedAddCommGroup Xd) (_ : NormedSpace 𝕜 Xd) (_ : CompleteSpace Xd)
    (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (S : Xd →L[𝕜] E), IsBanachFrame 𝕜 ι fDual S

lemma admitsBanachFrame_def (fDual : ℕ → StrongDual 𝕜 E) :
    AdmitsBanachFrame 𝕜 fDual ↔
      ∃ (Xd : Type v) (_ : NormedAddCommGroup Xd) (_ : NormedSpace 𝕜 Xd) (_ : CompleteSpace Xd)
        (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (S : Xd →L[𝕜] E), IsBanachFrame 𝕜 ι fDual S := Iff.rfl

@[grind =] lemma admitsBanachFrame_iff (fDual : ℕ → StrongDual 𝕜 E) :
    AdmitsBanachFrame 𝕜 fDual ↔
      ∃ (Xd : Type v) (_ : NormedAddCommGroup Xd) (_ : NormedSpace 𝕜 Xd) (_ : CompleteSpace Xd)
        (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (S : Xd →L[𝕜] E), IsBanachFrame 𝕜 ι fDual S := Iff.rfl

variable {𝕜} in
/-- If `AdmitsBanachFrame 𝕜 fDual`, then `fDual` separates `0`. -/
theorem AdmitsBanachFrame.eq_zero_of_forall_apply_eq_zero {fDual : ℕ → StrongDual 𝕜 E}
    (h : AdmitsBanachFrame 𝕜 fDual) {x : E} (hx : ∀ k, fDual k x = 0) : x = 0 := by
  obtain ⟨Xd, _, _, _, ι, S, hBF⟩ := h; exact hBF.eq_zero_of_forall_apply_eq_zero hx

end EvalSeqLM

section DeleteAndExact

/-- Delete the `m`-th entry from a sequence `s : ℕ → α`, retaining `s k` for `k < m` and shifting
`s (k + 1)` for `k ≥ m`. -/
def deleteSeqAt {α : Type*} (m : ℕ) (s : ℕ → α) (k : ℕ) : α := if k < m then s k else s (k + 1)

lemma deleteSeqAt_def {α : Type*} (m : ℕ) (s : ℕ → α) (k : ℕ) :
    deleteSeqAt m s k = if k < m then s k else s (k + 1) := by rfl

@[simp, grind =] lemma deleteSeqAt_of_lt {α : Type*} {m k : ℕ} (h : k < m) (s : ℕ → α) :
    deleteSeqAt m s k = s k := by rw [deleteSeqAt_def, ite_eq_left h]

@[simp, grind =] lemma deleteSeqAt_of_ge {α : Type*} {m k : ℕ} (h : m ≤ k) (s : ℕ → α) :
    deleteSeqAt m s k = s (k + 1) := by rw [deleteSeqAt_def, ite_eq_right (not_lt.mpr h)]

/-- The range of `deleteSeqAt m s` is the image of `{n : ℕ | n ≠ m}` under `s`. -/
theorem range_deleteSeqAt {α : Type*} (m : ℕ) (s : ℕ → α) :
    Set.range (deleteSeqAt m s) = s '' {n : ℕ | n ≠ m} := by
  ext y; constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k < m
    · exact ⟨k, hk.ne, (deleteSeqAt_of_lt hk s).symm⟩
    · exact ⟨k + 1, Nat.ne_of_gt (by omega), (deleteSeqAt_of_ge (not_lt.mp hk) s).symm⟩
  · rintro ⟨n, hnm, rfl⟩
    have hnm' : n ≠ m := hnm
    by_cases hn : n < m
    · exact ⟨n, deleteSeqAt_of_lt hn s⟩
    · exact ⟨n - 1, by rw [deleteSeqAt_of_ge (by omega), Nat.sub_add_cancel (by omega)]⟩

/-- Universal quantification over `deleteSeqAt m s` is universal quantification over indices
`n ≠ m`. -/
theorem forall_deleteSeqAt {α : Type*} (m : ℕ) (s : ℕ → α) (P : α → Prop) :
    (∀ k, P (deleteSeqAt m s k)) ↔ ∀ n ≠ m, P (s n) := by
  constructor
  · intro h n hnm
    by_cases hn : n < m
    · simpa [deleteSeqAt_of_lt hn] using h n
    · have hsub := h (n - 1)
      rwa [deleteSeqAt_of_ge (by omega), Nat.sub_add_cancel (by omega)] at hsub
  · intro h k
    by_cases hk : k < m
    · rw [deleteSeqAt_of_lt hk]; exact h k hk.ne
    · rw [deleteSeqAt_of_ge (not_lt.mp hk)]; exact h (k + 1) (by omega)

variable (𝕜 : Type v) {E : Type u} {Xd : Type w}
  [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Xd] [NormedSpace 𝕜 Xd]

/-- A Banach frame `(fDual, S)` is **exact** if removing any single functional `fDual m` destroys
the existence of a Banach frame for `E` over any Banach sequence space. -/
def IsExactBanachFrame (ι : Xd →ₗ[𝕜] (ℕ → 𝕜)) (fDual : ℕ → StrongDual 𝕜 E)
    (S : Xd →L[𝕜] E) : Prop :=
  IsBanachFrame 𝕜 ι fDual S ∧ ∀ m : ℕ, ¬ AdmitsBanachFrame 𝕜 (deleteSeqAt m fDual)

variable {𝕜}

lemma isExactBanachFrame_def {ι : Xd →ₗ[𝕜] (ℕ → 𝕜)} {fDual : ℕ → StrongDual 𝕜 E}
    {S : Xd →L[𝕜] E} :
    IsExactBanachFrame 𝕜 ι fDual S ↔
      IsBanachFrame 𝕜 ι fDual S ∧ ∀ m : ℕ, ¬ AdmitsBanachFrame 𝕜 (deleteSeqAt m fDual) := Iff.rfl

@[grind =] lemma isExactBanachFrame_iff {ι : Xd →ₗ[𝕜] (ℕ → 𝕜)} {fDual : ℕ → StrongDual 𝕜 E}
    {S : Xd →L[𝕜] E} :
    IsExactBanachFrame 𝕜 ι fDual S ↔
      IsBanachFrame 𝕜 ι fDual S ∧ ∀ m : ℕ, ¬ AdmitsBanachFrame 𝕜 (deleteSeqAt m fDual) := Iff.rfl

/-- Every exact Banach frame is a Banach frame. -/
theorem IsExactBanachFrame.isBanachFrame {ι : Xd →ₗ[𝕜] (ℕ → 𝕜)} {fDual : ℕ → StrongDual 𝕜 E}
    {S : Xd →L[𝕜] E} (h : IsExactBanachFrame 𝕜 ι fDual S) : IsBanachFrame 𝕜 ι fDual S := h.1

end DeleteAndExact

section CanonicalSeqSpace

variable (𝕜 : Type v) {E : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The **canonical sequence space** `Z = {{fDual n x} : x ∈ E} ⊆ ℕ → 𝕜` associated to a dual
sequence `fDual` with trivial common kernel `htot`, equipped with the norm `‖{fDual n x}‖ = ‖x‖`
transported from `E`. -/
@[ext]
structure CanonicalSeqSpace (fDual : ℕ → StrongDual 𝕜 E)
    (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0) : Type v where
  /-- The underlying sequence in `LinearMap.range (evalSeqLM 𝕜 fDual)`. -/
  toRange : LinearMap.range (evalSeqLM 𝕜 fDual)

namespace CanonicalSeqSpace

variable {𝕜} {fDual : ℕ → StrongDual 𝕜 E} {htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0}

/-- Zero element of `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance : Zero (CanonicalSeqSpace 𝕜 fDual htot) := ⟨⟨0⟩⟩

/-- Addition on `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance : Add (CanonicalSeqSpace 𝕜 fDual htot) := ⟨fun x y ↦ ⟨x.toRange + y.toRange⟩⟩

/-- Negation on `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance : Neg (CanonicalSeqSpace 𝕜 fDual htot) := ⟨fun x ↦ ⟨-x.toRange⟩⟩

/-- Subtraction on `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance : Sub (CanonicalSeqSpace 𝕜 fDual htot) := ⟨fun x y ↦ ⟨x.toRange - y.toRange⟩⟩

/-- Natural-number scalar multiplication on `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance : SMul ℕ (CanonicalSeqSpace 𝕜 fDual htot) := ⟨fun n x ↦ ⟨n • x.toRange⟩⟩

/-- Integer scalar multiplication on `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance : SMul ℤ (CanonicalSeqSpace 𝕜 fDual htot) := ⟨fun n x ↦ ⟨n • x.toRange⟩⟩

/-- Scalar multiplication on `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance : SMul 𝕜 (CanonicalSeqSpace 𝕜 fDual htot) := ⟨fun c x ↦ ⟨c • x.toRange⟩⟩

/-- `AddCommGroup` structure on `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance instAddCommGroup : AddCommGroup (CanonicalSeqSpace 𝕜 fDual htot) :=
  Function.Injective.addCommGroup CanonicalSeqSpace.toRange (fun _ _ h ↦ CanonicalSeqSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module 𝕜` structure on `CanonicalSeqSpace 𝕜 fDual htot`. -/
instance instModule : Module 𝕜 (CanonicalSeqSpace 𝕜 fDual htot) :=
  Function.Injective.module 𝕜
    { toFun := CanonicalSeqSpace.toRange, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CanonicalSeqSpace.ext h) (fun _ _ ↦ rfl)

private lemma toRange_add (x y : CanonicalSeqSpace 𝕜 fDual htot) :
    (x + y).toRange = x.toRange + y.toRange := rfl

private lemma toRange_neg (x : CanonicalSeqSpace 𝕜 fDual htot) : (-x).toRange = -x.toRange := rfl

private lemma toRange_smul (c : 𝕜) (x : CanonicalSeqSpace 𝕜 fDual htot) :
    (c • x).toRange = c • x.toRange := rfl

/-- Unique preimage in `E` of an element of `CanonicalSeqSpace 𝕜 fDual htot`. -/
noncomputable def toVec (d : CanonicalSeqSpace 𝕜 fDual htot) : E :=
  (LinearEquiv.ofInjective (evalSeqLM 𝕜 fDual) (injective_evalSeqLM 𝕜 htot)).symm d.toRange

/-- `MetricSpace` structure on `CanonicalSeqSpace 𝕜 fDual htot` induced from `E`. -/
noncomputable instance instMetricSpace : MetricSpace (CanonicalSeqSpace 𝕜 fDual htot) :=
  MetricSpace.induced toVec (by
    intro _ _ h
    exact CanonicalSeqSpace.ext <|
      (LinearEquiv.ofInjective (evalSeqLM 𝕜 fDual) (injective_evalSeqLM 𝕜 htot)).symm.injective h)
    inferInstance

/-- `Norm` on `CanonicalSeqSpace 𝕜 fDual htot` given by `‖{fDual n x}‖ = ‖x‖`. -/
noncomputable instance instNorm : Norm (CanonicalSeqSpace 𝕜 fDual htot) := ⟨fun d ↦ ‖d.toVec‖⟩

/-- `NormedAddCommGroup` structure on `CanonicalSeqSpace 𝕜 fDual htot`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (CanonicalSeqSpace 𝕜 fDual htot) where
  dist_eq x y := by
    change dist x.toVec y.toVec = ‖(-x + y).toVec‖; rw [dist_eq_norm_neg_add]; congr 1
    simp only [toVec, toRange_add, toRange_neg, map_add, map_neg]

/-- `NormedSpace 𝕜` structure on `CanonicalSeqSpace 𝕜 fDual htot`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (CanonicalSeqSpace 𝕜 fDual htot) where
  norm_smul_le c x := by
    change ‖(c • x).toVec‖ ≤ ‖c‖ * ‖x.toVec‖
    simp only [toVec, toRange_smul, map_smul]; exact norm_smul_le c x.toVec

/-- `CompleteSpace` on `CanonicalSeqSpace 𝕜 fDual htot` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (CanonicalSeqSpace 𝕜 fDual htot) :=
  let e0 := LinearEquiv.ofInjective (evalSeqLM 𝕜 fDual) (injective_evalSeqLM 𝕜 htot)
  let e : CanonicalSeqSpace 𝕜 fDual htot ≃ᵢ E :=
    { toFun := toVec, invFun := fun x ↦ ⟨e0 x⟩,
      left_inv := fun d ↦ CanonicalSeqSpace.ext (e0.right_inv d.toRange),
      right_inv := e0.left_inv, isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e.completeSpace_iff.mpr inferInstance

end CanonicalSeqSpace

/-- Canonical sequence inclusion `CanonicalSeqSpace 𝕜 fDual htot →ₗ[𝕜] (ℕ → 𝕜)`. -/
def canonicalSeqToSeqLM (fDual : ℕ → StrongDual 𝕜 E)
    (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0) :
    CanonicalSeqSpace 𝕜 fDual htot →ₗ[𝕜] (ℕ → 𝕜) :=
  { toFun d := d.toRange.1, map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Linear isometric equivalence `E ≃ₗᵢ[𝕜] CanonicalSeqSpace 𝕜 fDual htot` sending `x` to its
evaluation sequence `fun n ↦ fDual n x`. -/
noncomputable def canonicalSeqLinearIsometryEquiv (fDual : ℕ → StrongDual 𝕜 E)
    (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0) : E ≃ₗᵢ[𝕜] CanonicalSeqSpace 𝕜 fDual htot :=
  let e0 := LinearEquiv.ofInjective (evalSeqLM 𝕜 fDual) (injective_evalSeqLM 𝕜 htot)
  { toFun x := ⟨e0 x⟩, invFun := CanonicalSeqSpace.toVec, left_inv := e0.left_inv,
    right_inv d := CanonicalSeqSpace.ext (e0.right_inv d.toRange),
    map_add' x y := CanonicalSeqSpace.ext (e0.map_add x y),
    map_smul' c x := CanonicalSeqSpace.ext (e0.map_smul c x),
    norm_map' x := by change ‖e0.symm (e0 x)‖ = ‖x‖; rw [LinearEquiv.symm_apply_apply] }

@[simp, grind =] lemma canonicalSeqToSeqLM_canonicalSeqLinearIsometryEquiv_apply
    (fDual : ℕ → StrongDual 𝕜 E) (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0) (x : E) (n : ℕ) :
    canonicalSeqToSeqLM 𝕜 fDual htot (canonicalSeqLinearIsometryEquiv 𝕜 fDual htot x) n =
      fDual n x := by rfl

/-- Evaluating `canonicalSeqToSeqLM` at `d` equals evaluating `fDual` at the preimage of `d`. -/
theorem canonicalSeqToSeqLM_apply_eq (fDual : ℕ → StrongDual 𝕜 E)
    (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0)
    (d : CanonicalSeqSpace 𝕜 fDual htot) (n : ℕ) :
    canonicalSeqToSeqLM 𝕜 fDual htot d n =
      fDual n ((canonicalSeqLinearIsometryEquiv 𝕜 fDual htot).symm d) := by
  conv_lhs => rw [← (canonicalSeqLinearIsometryEquiv 𝕜 fDual htot).apply_symm_apply d]
  exact canonicalSeqToSeqLM_canonicalSeqLinearIsometryEquiv_apply 𝕜 fDual htot _ n

/-- Coordinate norm bound `‖d n‖ ≤ ‖fDual n‖ * ‖d‖` on `CanonicalSeqSpace`. -/
theorem norm_canonicalSeqToSeqLM_apply_le (fDual : ℕ → StrongDual 𝕜 E)
    (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0)
    (d : CanonicalSeqSpace 𝕜 fDual htot) (n : ℕ) :
    ‖canonicalSeqToSeqLM 𝕜 fDual htot d n‖ ≤ ‖fDual n‖ * ‖d‖ := by
  rw [canonicalSeqToSeqLM_apply_eq]
  exact ((fDual n).le_opNorm _).trans_eq <|
    by rw [(canonicalSeqLinearIsometryEquiv 𝕜 fDual htot).symm.norm_map]

/-- `CanonicalSeqSpace 𝕜 fDual htot` is a BK-space under `canonicalSeqToSeqLM`. -/
theorem isBKSpace_canonicalSeqSpace (fDual : ℕ → StrongDual 𝕜 E)
    (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0) :
    SequenceSpace.IsBKSpace (canonicalSeqToSeqLM 𝕜 fDual htot) where
  injective := fun _ _ h ↦ CanonicalSeqSpace.ext (Subtype.ext h)
  continuous_coord n := by
    have hfn : (fun d : CanonicalSeqSpace 𝕜 fDual htot ↦ canonicalSeqToSeqLM 𝕜 fDual htot d n) =
        fun d ↦ fDual n ((canonicalSeqLinearIsometryEquiv 𝕜 fDual htot).symm d) :=
      funext fun d ↦ canonicalSeqToSeqLM_apply_eq 𝕜 fDual htot d n
    rw [hfn]
    exact (fDual n).continuous.comp (canonicalSeqLinearIsometryEquiv 𝕜 fDual htot).symm.continuous

/-- On a normed space `E`, any dual sequence `fDual` with trivial common kernel forms a normalized
tight Banach frame with respect to `CanonicalSeqSpace 𝕜 fDual htot`. -/
theorem isNormalizedTightBanachFrame_canonicalSeqSpace
    (fDual : ℕ → StrongDual 𝕜 E) (htot : ∀ x : E, (∀ n, fDual n x = 0) → x = 0) :
    IsNormalizedTightBanachFrame 𝕜 (canonicalSeqToSeqLM 𝕜 fDual htot) fDual
      (canonicalSeqLinearIsometryEquiv 𝕜 fDual htot).symm.toLinearIsometry.toContinuousLinearMap :=
  ⟨isBKSpace_canonicalSeqSpace 𝕜 fDual htot, zero_lt_one, le_rfl, fun x ↦
    ⟨canonicalSeqLinearIsometryEquiv 𝕜 fDual htot x,
      fun k ↦ canonicalSeqToSeqLM_canonicalSeqLinearIsometryEquiv_apply 𝕜 fDual htot x k,
      by simp, by simp, by simp⟩⟩

end CanonicalSeqSpace

section UniverseReductionAndChar

/-- Universe-polymorphic introduction for `AdmitsBanachFrame`: a Banach frame over a Banach
sequence space `Xd : Type w` in **any** universe `w` witnesses `AdmitsBanachFrame 𝕜 fDual` by
transporting the Banach norm of `Xd` onto `CanonicalSeqSpace 𝕜 hBK.coordCLM htot : Type v`. -/
theorem IsBanachFrame.admitsBanachFrame {𝕜 : Type v} {E : Type u} {Xd : Type w}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Xd] [NormedSpace 𝕜 Xd] [CompleteSpace Xd]
    {ι : Xd →ₗ[𝕜] (ℕ → 𝕜)} {fDual : ℕ → StrongDual 𝕜 E} {S : Xd →L[𝕜] E}
    (h : IsBanachFrame 𝕜 ι fDual S) : AdmitsBanachFrame 𝕜 fDual := by
  obtain ⟨C, D, hCD⟩ := h; have hBK := hCD.isBKSpace
  have htot : ∀ d : Xd, (∀ n, hBK.coordCLM n d = 0) → d = 0 := fun d hd ↦
    hBK.injective <| funext fun n ↦ by simpa using hd n
  let eLI := canonicalSeqLinearIsometryEquiv 𝕜 hBK.coordCLM htot
  let ι' := canonicalSeqToSeqLM 𝕜 hBK.coordCLM htot
  let S' : CanonicalSeqSpace 𝕜 hBK.coordCLM htot →L[𝕜] E :=
    S.comp eLI.symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨CanonicalSeqSpace 𝕜 hBK.coordCLM htot, inferInstance, inferInstance, inferInstance,
    ι', S', C, D, isBKSpace_canonicalSeqSpace 𝕜 hBK.coordCLM htot, hCD.lower_pos, hCD.bounds_le,
    fun x ↦ ?_⟩
  obtain ⟨d, hcoord, hlo, hhi, hS⟩ := hCD.exists_seq x
  refine ⟨eLI d, fun k ↦ ?_, by simpa using hlo, by simpa using hhi, by simp [S', hS]⟩
  simpa [ι', eLI] using hcoord k

/-- **Characterization of dual sequences admitting a Banach frame**: on a Banach space `E`, a
sequence `fDual : ℕ → StrongDual 𝕜 E` admits a Banach frame if and only if its common kernel is
`{0}`. -/
theorem admitsBanachFrame_iff_forall_eq_zero (𝕜 : Type v) {E : Type u}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (fDual : ℕ → StrongDual 𝕜 E) :
    AdmitsBanachFrame 𝕜 fDual ↔ ∀ x : E, (∀ n, fDual n x = 0) → x = 0 :=
  ⟨fun h _ hx ↦ h.eq_zero_of_forall_apply_eq_zero hx, fun htot ↦
    (isNormalizedTightBanachFrame_canonicalSeqSpace 𝕜 fDual htot).isBanachFrame.admitsBanachFrame⟩

variable {𝕜 : Type v} {E : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a Banach space `E`, a Banach frame `(fDual, S)` is exact if and only if for every `m : ℕ`
there exists a nonzero vector annihilated by `fDual n` for all `n ≠ m`. -/
theorem isExactBanachFrame_iff_exists_ne_zero [CompleteSpace E] {Xd : Type w}
    [NormedAddCommGroup Xd] [NormedSpace 𝕜 Xd]
    {ι : Xd →ₗ[𝕜] (ℕ → 𝕜)} {fDual : ℕ → StrongDual 𝕜 E} {S : Xd →L[𝕜] E} :
    IsExactBanachFrame 𝕜 ι fDual S ↔
      IsBanachFrame 𝕜 ι fDual S ∧ ∀ m : ℕ, ∃ x : E, x ≠ 0 ∧ ∀ n ≠ m, fDual n x = 0 := by
  rw [isExactBanachFrame_def]
  refine and_congr_right' (forall_congr' fun m ↦ ?_)
  rw [admitsBanachFrame_iff_forall_eq_zero]; push Not
  exact exists_congr fun x ↦ by rw [and_comm, forall_deleteSeqAt m fDual (fun φ ↦ φ x = 0)]

/-- The dual sequence of any Schauder frame on a normed space has trivial common kernel. -/
theorem IsSchauderFrame.eq_zero_of_forall_dual_eq_zero {f : ℕ → E} {fDual : ℕ → StrongDual 𝕜 E}
    (hf : IsSchauderFrame 𝕜 f fDual) {x : E} (hx : ∀ n, fDual n x = 0) : x = 0 := by
  have hzero : (fun n ↦ ∑ k ∈ Finset.range n, fDual k x • f k) = fun _ ↦ (0 : E) := by
    ext n; simp [hx]
  exact tendsto_nhds_unique (isSchauderFrame_iff.mp hf x) (hzero ▸ tendsto_const_nhds)

/-- Every Schauder frame on a Banach space admits an associated Banach frame. -/
theorem IsSchauderFrame.admitsBanachFrame [CompleteSpace E] {f : ℕ → E}
    {fDual : ℕ → StrongDual 𝕜 E} (hf : IsSchauderFrame 𝕜 f fDual) : AdmitsBanachFrame 𝕜 fDual :=
  (admitsBanachFrame_iff_forall_eq_zero 𝕜 fDual).mpr fun _ hx ↦
    IsSchauderFrame.eq_zero_of_forall_dual_eq_zero hf hx

end UniverseReductionAndChar

end CanonicalAndAdmits

/-! ### Section 3: Retro Banach frames -/

section RetroBanachFrame

private structure SepUpgrade (F : Type*) where
  val : F

private instance {F : Type*} [Zero F] : Zero (SepUpgrade F) := ⟨⟨0⟩⟩

private instance {F : Type*} [Add F] : Add (SepUpgrade F) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance {F : Type*} [Neg F] : Neg (SepUpgrade F) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance {F : Type*} [Sub F] : Sub (SepUpgrade F) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance {R F : Type*} [SMul R F] : SMul R (SepUpgrade F) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

private instance {F : Type*} [AddCommGroup F] : AddCommGroup (SepUpgrade F) :=
  Function.Injective.addCommGroup SepUpgrade.val (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SepUpgrade.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance {R F : Type*} [Semiring R] [AddCommGroup F] [Module R F] :
    Module R (SepUpgrade F) :=
  Function.Injective.module R
    { toFun := SepUpgrade.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SepUpgrade.mk h) (fun _ _ ↦ rfl)

private noncomputable instance {F : Type*} [SeminormedAddCommGroup F] :
    SeminormedAddCommGroup (SepUpgrade F) :=
  SeminormedAddCommGroup.induced (SepUpgrade F) F
    ({ toFun := SepUpgrade.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : SepUpgrade F →+ F)

private noncomputable instance {𝕜 F : Type*} [NormedField 𝕜] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] : NormedSpace 𝕜 (SepUpgrade F) :=
  _root_.NormedSpace.induced 𝕜 (SepUpgrade F) F
    ({ toFun := SepUpgrade.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      SepUpgrade F →ₗ[𝕜] F)

private instance {F : Type*} [SeminormedAddCommGroup F] [CompleteSpace F] :
    CompleteSpace (SepUpgrade F) :=
  ({ toFun := SepUpgrade.val, invFun := SepUpgrade.mk, left_inv := fun ⟨_⟩ ↦ rfl,
     right_inv := fun _ ↦ rfl, isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl } :
    SepUpgrade F ≃ᵢ F).completeSpace_iff.mpr inferInstance

private theorem admitsBanachFrame_of_norm_eq_zero_imp {𝕜 : Type v} {F : Type u}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hsep : ∀ y : F, ‖y‖ = 0 → y = 0) {gDual : ℕ → StrongDual 𝕜 F}
    (htot : ∀ y : F, (∀ n, gDual n y = 0) → y = 0) : AdmitsBanachFrame 𝕜 gDual := by
  let _ : NormedAddCommGroup (SepUpgrade F) :=
    NormedAddCommGroup.ofSeparation fun ⟨y⟩ hy ↦ congrArg SepUpgrade.mk (hsep y hy)
  let valCLM : SepUpgrade F →L[𝕜] F :=
    LinearMap.mkContinuous
      { toFun := SepUpgrade.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
      fun _ ↦ (one_mul _).symm.le
  have htot' : ∀ u : SepUpgrade F, (∀ n, ((gDual n).comp valCLM) u = 0) → u = 0 := fun ⟨y⟩ hy ↦
    congrArg SepUpgrade.mk (htot y hy)
  obtain ⟨Xd, inst1, inst2, inst3, ι, S', C, D, hBK, hC, hCD, hseq⟩ :=
    (admitsBanachFrame_iff_forall_eq_zero 𝕜 (fun n ↦ (gDual n).comp valCLM)).mpr htot'
  refine ⟨Xd, inst1, inst2, inst3, ι, valCLM.comp S', C, D, hBK, hC, hCD, fun y ↦ ?_⟩
  obtain ⟨d, hcoord, hlo, hhi, hS'⟩ := hseq ⟨y⟩
  exact ⟨d, hcoord, hlo, hhi, by simp [valCLM, hS']⟩

section GeneralField

variable (𝕜 : Type v) {E : Type u} {Zd : Type w}
  [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Zd] [NormedSpace 𝕜 Zd]

/-- A system `(f, Θ)` is a **retro Banach frame** for `StrongDual 𝕜 E` with respect to a normed
sequence space `(Zd, ι)` (a Banach sequence space once `[CompleteSpace Zd]`) and retro frame bounds
`A₀, B₀` (`0 < A₀ ≤ B₀`) if `(inclusionInDoubleDual 𝕜 E ∘ f, Θ)` is a Banach frame with bounds
`A₀, B₀` for `StrongDual 𝕜 E`. -/
def IsRetroBanachFrameWithBounds (ι : Zd →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → E)
    (Θ : Zd →L[𝕜] StrongDual 𝕜 E) (A₀ B₀ : ℝ) : Prop :=
  IsBanachFrameWithBounds 𝕜 ι (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) Θ A₀ B₀

/-- A system `(f, Θ)` is a **retro Banach frame** for `StrongDual 𝕜 E` with respect to `(Zd, ι)` if
it admits positive retro frame bounds `0 < A₀ ≤ B₀`. -/
def IsRetroBanachFrame (ι : Zd →ₗ[𝕜] (ℕ → 𝕜)) (f : ℕ → E) (Θ : Zd →L[𝕜] StrongDual 𝕜 E) : Prop :=
  IsBanachFrame 𝕜 ι (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) Θ

/-- A sequence `f : ℕ → E` **admits a retro Banach frame** for `StrongDual 𝕜 E` if
`fun k ↦ inclusionInDoubleDual 𝕜 E (f k)` admits a Banach frame. -/
def AdmitsRetroBanachFrame (f : ℕ → E) : Prop :=
  AdmitsBanachFrame 𝕜 (fun k ↦ inclusionInDoubleDual 𝕜 E (f k))

variable {𝕜} {ι : Zd →ₗ[𝕜] (ℕ → 𝕜)} {f : ℕ → E} {Θ : Zd →L[𝕜] StrongDual 𝕜 E} {A₀ B₀ : ℝ}

lemma isRetroBanachFrameWithBounds_def :
    IsRetroBanachFrameWithBounds 𝕜 ι f Θ A₀ B₀ ↔
      IsBanachFrameWithBounds 𝕜 ι (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) Θ A₀ B₀ := Iff.rfl

@[grind =] lemma isRetroBanachFrameWithBounds_iff :
    IsRetroBanachFrameWithBounds 𝕜 ι f Θ A₀ B₀ ↔
      IsBanachFrameWithBounds 𝕜 ι (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) Θ A₀ B₀ := Iff.rfl

/-- Explicit dual-functional characterization of `IsRetroBanachFrameWithBounds`. -/
theorem isRetroBanachFrameWithBounds_iff_forall_dual :
    IsRetroBanachFrameWithBounds 𝕜 ι f Θ A₀ B₀ ↔
      SequenceSpace.IsBKSpace ι ∧ 0 < A₀ ∧ A₀ ≤ B₀ ∧
        ∀ φ : StrongDual 𝕜 E, ∃ z : Zd,
          (∀ k, ι z k = φ (f k)) ∧ A₀ * ‖φ‖ ≤ ‖z‖ ∧ ‖z‖ ≤ B₀ * ‖φ‖ ∧ Θ z = φ := by
  simp [isRetroBanachFrameWithBounds_def, isBanachFrameWithBounds_iff]

lemma isRetroBanachFrame_def :
    IsRetroBanachFrame 𝕜 ι f Θ ↔
      IsBanachFrame 𝕜 ι (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) Θ := Iff.rfl

@[grind =] lemma isRetroBanachFrame_iff :
    IsRetroBanachFrame 𝕜 ι f Θ ↔ ∃ A₀ B₀ : ℝ, IsRetroBanachFrameWithBounds 𝕜 ι f Θ A₀ B₀ :=
  Iff.rfl

/-- Forgetting explicit retro frame bounds gives `IsRetroBanachFrame`. -/
theorem IsRetroBanachFrameWithBounds.isRetroBanachFrame
    (h : IsRetroBanachFrameWithBounds 𝕜 ι f Θ A₀ B₀) : IsRetroBanachFrame 𝕜 ι f Θ := ⟨A₀, B₀, h⟩

/-- Universe-polymorphic introduction for `AdmitsRetroBanachFrame` from a Banach sequence space
`Zd` in any universe `w`. -/
theorem IsRetroBanachFrame.admitsRetroBanachFrame [CompleteSpace Zd]
    (h : IsRetroBanachFrame 𝕜 ι f Θ) : AdmitsRetroBanachFrame 𝕜 f :=
  IsBanachFrame.admitsBanachFrame h

lemma admitsRetroBanachFrame_def (f : ℕ → E) :
    AdmitsRetroBanachFrame 𝕜 f ↔ AdmitsBanachFrame 𝕜 (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) :=
  Iff.rfl

@[grind =] lemma admitsRetroBanachFrame_iff (f : ℕ → E) :
    AdmitsRetroBanachFrame 𝕜 f ↔
      ∃ (Zd : Type v) (_ : NormedAddCommGroup Zd) (_ : NormedSpace 𝕜 Zd) (_ : CompleteSpace Zd)
        (ι : Zd →ₗ[𝕜] (ℕ → 𝕜)) (Θ : Zd →L[𝕜] StrongDual 𝕜 E), IsRetroBanachFrame 𝕜 ι f Θ :=
  Iff.rfl

variable (𝕜) in
/-- Over a complete nontrivially normed field `𝕜` (so `StrongDual 𝕜 E` is automatically complete,
without requiring completeness of `E`), `f : ℕ → E` admits a retro Banach frame if and only if no
nonzero `φ : StrongDual 𝕜 E` vanishes on all `f n`. -/
theorem admitsRetroBanachFrame_iff_forall_dual_eq_zero [CompleteSpace 𝕜] (f : ℕ → E) :
    AdmitsRetroBanachFrame 𝕜 f ↔ ∀ φ : StrongDual 𝕜 E, (∀ n, φ (f n) = 0) → φ = 0 :=
  ⟨fun h φ hφ ↦ h.eq_zero_of_forall_apply_eq_zero hφ, fun htot ↦
    admitsBanachFrame_of_norm_eq_zero_imp
      (fun φ hφ ↦ ContinuousLinearMap.ext fun x ↦
        norm_le_zero_iff.mp ((φ.le_opNorm x).trans_eq (by rw [hφ, zero_mul]))) htot⟩

end GeneralField

section RCLikeField

variable (𝕜 : Type v) {E : Type u} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over `ℝ` or `ℂ`, a sequence `f : ℕ → E` in a seminormed space admits a retro Banach frame for
`StrongDual 𝕜 E` if and only if the linear span of `Set.range f` is norm dense in `E`. -/
theorem admitsRetroBanachFrame_iff_dense_span (f : ℕ → E) :
    AdmitsRetroBanachFrame 𝕜 f ↔ Dense (Submodule.span 𝕜 (Set.range f) : Set E) := by
  rw [admitsRetroBanachFrame_iff_forall_dual_eq_zero,
    Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot, Submodule.eq_bot_iff]
  refine forall_congr' fun φ ↦ ?_
  simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply]
  refine imp_congr_left ⟨fun h y hy ↦ ?_, fun h n ↦ h (f n) (Submodule.subset_span ⟨n, rfl⟩)⟩
  have hker : Submodule.span 𝕜 (Set.range f) ≤ LinearMap.ker (φ : E →ₗ[𝕜] 𝕜) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun n ↦ h n)
  exact hker hy

/-- Over `ℝ` or `ℂ`, `f : ℕ → E` admits a retro Banach frame if and only if the closed linear span
of `Set.range f` is `⊤`. -/
theorem admitsRetroBanachFrame_iff_topologicalClosure_span_eq_top (f : ℕ → E) :
    AdmitsRetroBanachFrame 𝕜 f ↔ (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤ := by
  rw [admitsRetroBanachFrame_iff_dense_span, Submodule.dense_iff_topologicalClosure_eq_top]

variable {𝕜} in
/-- Every Schauder frame over `ℝ` or `ℂ` has a primal sequence admitting a retro Banach frame. -/
theorem IsSchauderFrame.admitsRetroBanachFrame {f : ℕ → E} {fDual : ℕ → StrongDual 𝕜 E}
    (hf : IsSchauderFrame 𝕜 f fDual) : AdmitsRetroBanachFrame 𝕜 f :=
  (admitsRetroBanachFrame_iff_topologicalClosure_span_eq_top 𝕜 f).mpr
    hf.topologicalClosure_span_eq_top

end RCLikeField

end RetroBanachFrame

/-! ### Section 4: Pre-shrinking and shrinking Schauder frames -/

section Shrinking

variable (𝕜 : Type v) {E : Type u} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A Schauder frame `(f, fDual)` of `E` is **pre-shrinking** if the closed linear span of the dual
sequence `fDual` equals `StrongDual 𝕜 E`. -/
def IsPreShrinkingSchauderFrame (f : ℕ → E) (fDual : ℕ → StrongDual 𝕜 E) : Prop :=
  IsSchauderFrame 𝕜 f fDual ∧ (Submodule.span 𝕜 (Set.range fDual)).topologicalClosure = ⊤

/-- A Schauder frame `(f, fDual)` of `E` is **shrinking** if `(fDual, inclusionInDoubleDual ∘ f)`
is also a Schauder frame of `StrongDual 𝕜 E`. -/
def IsShrinkingSchauderFrame (f : ℕ → E) (fDual : ℕ → StrongDual 𝕜 E) : Prop :=
  IsSchauderFrame 𝕜 f fDual ∧ IsSchauderFrame 𝕜 fDual (fun k ↦ inclusionInDoubleDual 𝕜 E (f k))

variable {𝕜} {f : ℕ → E} {fDual : ℕ → StrongDual 𝕜 E}

lemma isPreShrinkingSchauderFrame_def :
    IsPreShrinkingSchauderFrame 𝕜 f fDual ↔
      IsSchauderFrame 𝕜 f fDual ∧ (Submodule.span 𝕜 (Set.range fDual)).topologicalClosure = ⊤ :=
  Iff.rfl

@[grind =] lemma isPreShrinkingSchauderFrame_iff :
    IsPreShrinkingSchauderFrame 𝕜 f fDual ↔
      IsSchauderFrame 𝕜 f fDual ∧ (Submodule.span 𝕜 (Set.range fDual)).topologicalClosure = ⊤ :=
  Iff.rfl

/-- Underlying Schauder frame of a pre-shrinking Schauder frame. -/
theorem IsPreShrinkingSchauderFrame.isSchauderFrame (h : IsPreShrinkingSchauderFrame 𝕜 f fDual) :
    IsSchauderFrame 𝕜 f fDual := h.1

/-- Closed-span-of-duals condition of a pre-shrinking Schauder frame. -/
theorem IsPreShrinkingSchauderFrame.topologicalClosure_span_dual_eq_top
    (h : IsPreShrinkingSchauderFrame 𝕜 f fDual) :
    (Submodule.span 𝕜 (Set.range fDual)).topologicalClosure = ⊤ := h.2

/-- For a pre-shrinking Schauder frame, any bidual functional vanishing on all `fDual k` is `0`. -/
theorem IsPreShrinkingSchauderFrame.eq_zero_of_forall_bidual_apply_eq_zero
    (h : IsPreShrinkingSchauderFrame 𝕜 f fDual) {Ψ : StrongDual 𝕜 (StrongDual 𝕜 E)}
    (hΨ : ∀ k, Ψ (fDual k) = 0) : Ψ = 0 := by
  have hle : (Submodule.span 𝕜 (Set.range fDual)).topologicalClosure ≤
      LinearMap.ker (Ψ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hΨ)) Ψ.isClosed_ker
  rw [h.topologicalClosure_span_dual_eq_top] at hle; ext φ; exact hle Submodule.mem_top

lemma isShrinkingSchauderFrame_def :
    IsShrinkingSchauderFrame 𝕜 f fDual ↔
      IsSchauderFrame 𝕜 f fDual ∧
        IsSchauderFrame 𝕜 fDual (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) := Iff.rfl

@[grind =] lemma isShrinkingSchauderFrame_iff :
    IsShrinkingSchauderFrame 𝕜 f fDual ↔
      IsSchauderFrame 𝕜 f fDual ∧
        IsSchauderFrame 𝕜 fDual (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) := Iff.rfl

/-- Explicit partial-sum characterization of `IsShrinkingSchauderFrame`: for every
`φ : StrongDual 𝕜 E`, `∑ k < n, φ (f k) • fDual k → φ` in norm. -/
theorem isShrinkingSchauderFrame_iff_tendsto :
    IsShrinkingSchauderFrame 𝕜 f fDual ↔
      IsSchauderFrame 𝕜 f fDual ∧
        ∀ φ : StrongDual 𝕜 E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, φ (f k) • fDual k) atTop
          (𝓝 φ) := by simp [isShrinkingSchauderFrame_def]

/-- Underlying Schauder frame of a shrinking Schauder frame. -/
theorem IsShrinkingSchauderFrame.isSchauderFrame (h : IsShrinkingSchauderFrame 𝕜 f fDual) :
    IsSchauderFrame 𝕜 f fDual := h.1

/-- Dual Schauder frame property of a shrinking Schauder frame. -/
theorem IsShrinkingSchauderFrame.isSchauderFrame_dual (h : IsShrinkingSchauderFrame 𝕜 f fDual) :
    IsSchauderFrame 𝕜 fDual (fun k ↦ inclusionInDoubleDual 𝕜 E (f k)) := h.2

/-- Norm convergence `∑ k < n, φ (f k) • fDual k → φ` for a shrinking Schauder frame. -/
theorem IsShrinkingSchauderFrame.tendsto_dual (h : IsShrinkingSchauderFrame 𝕜 f fDual)
    (φ : StrongDual 𝕜 E) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, φ (f k) • fDual k) atTop (𝓝 φ) := by
  simpa using isSchauderFrame_iff.mp h.2 φ

/-- Every shrinking Schauder frame is pre-shrinking. -/
theorem IsShrinkingSchauderFrame.isPreShrinkingSchauderFrame
    (h : IsShrinkingSchauderFrame 𝕜 f fDual) : IsPreShrinkingSchauderFrame 𝕜 f fDual :=
  ⟨h.1, h.2.topologicalClosure_span_eq_top⟩

end Shrinking

/-! ### Section 5: Concrete sequence-space witnesses -/

section Witnesses

section LpGeneral

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The standard unit basis on `lp (fun _ : ℕ ↦ 𝕜) 2` forms a normalized tight Banach frame with
respect to `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem isNormalizedTightBanachFrame_lp_two :
    IsNormalizedTightBanachFrame 𝕜 (SequenceSpace.lpToSeqLM 𝕜 2)
      (fun k : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k)
      (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
  ⟨SequenceSpace.isBKSpace_lp 𝕜 2, zero_lt_one, le_rfl, fun x ↦
    ⟨x, fun _ ↦ by simp, by simp, by simp, rfl⟩⟩

/-- Positive witness: the standard coordinate functionals on `lp (fun _ : ℕ ↦ 𝕜) 2` form an
**exact Banach frame**; deleting index `m` leaves the `m`-th unit vector in the common kernel. -/
theorem isExactBanachFrame_lp_two :
    IsExactBanachFrame 𝕜 (SequenceSpace.lpToSeqLM 𝕜 2)
      (fun k : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k)
      (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  rw [isExactBanachFrame_iff_exists_ne_zero]
  refine ⟨(isNormalizedTightBanachFrame_lp_two 𝕜).isBanachFrame, fun m ↦ ?_⟩
  refine ⟨lp.single 2 m (1 : 𝕜), fun h0 ↦ one_ne_zero (α := 𝕜) ?_, fun n hnm ↦ ?_⟩
  · simpa using congrArg (fun v : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ v m) h0
  · simp [lp.evalCLM_apply, lp.single_apply, hnm.symm]

/-- Positive witness: the standard unit basis on `lp (fun _ : ℕ ↦ 𝕜) 2` is a **shrinking Schauder
frame**. -/
theorem isShrinkingSchauderFrame_lp_two :
    IsShrinkingSchauderFrame 𝕜 (fun k : ℕ ↦ lp.single (2 : ℝ≥0∞) k (1 : 𝕜))
      (fun k : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k) := by
  rw [isShrinkingSchauderFrame_iff_tendsto]
  refine ⟨isSchauderFrame_lp_two 𝕜, fun φ ↦ ?_⟩
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hDe : ∀ k : ℕ, lp.dualEquiv 𝕜 ℕ 2 2 h2 (lp.single 2 k (1 : 𝕜)) =
      lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 k := fun k ↦ by
    ext x; rw [lp.dualEquiv_apply, lp.evalCLM_apply]; simp [lp.single_apply, Pi.single_apply]
  have ha := isSchauderFrame_iff.mp (isSchauderFrame_lp_two 𝕜) ((lp.dualEquiv 𝕜 ℕ 2 2 h2).symm φ)
  have hmap := ((lp.dualEquiv 𝕜 ℕ 2 2 h2).continuous.tendsto
    ((lp.dualEquiv 𝕜 ℕ 2 2 h2).symm φ)).comp ha
  rw [(lp.dualEquiv 𝕜 ℕ 2 2 h2).apply_symm_apply] at hmap
  refine hmap.congr fun n ↦ ?_
  simp only [Function.comp_apply, map_sum, map_smul, lp.evalCLM_apply, lp.dualEquiv_symm_apply, hDe]

/-- Positive witness: the standard unit vectors on `lp (fun _ : ℕ ↦ 𝕜) 2` form a **retro Banach
frame** for `StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)` via `lp.dualEquiv`. -/
theorem isRetroBanachFrame_lp_two :
    IsRetroBanachFrame 𝕜 (SequenceSpace.lpToSeqLM 𝕜 2)
      (fun k : ℕ ↦ lp.single (2 : ℝ≥0∞) k (1 : 𝕜))
      (lp.dualEquiv 𝕜 ℕ 2 2 (by norm_num)).toLinearIsometry.toContinuousLinearMap := by
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine ⟨1, 1, isRetroBanachFrameWithBounds_iff_forall_dual.mpr
    ⟨SequenceSpace.isBKSpace_lp 𝕜 2, zero_lt_one, le_rfl, fun φ ↦ ?_⟩⟩
  refine ⟨(lp.dualEquiv 𝕜 ℕ 2 2 h2).symm φ, fun k ↦ ?_, by simp, by simp,
    (lp.dualEquiv 𝕜 ℕ 2 2 h2).apply_symm_apply φ⟩
  simp [SequenceSpace.lpToSeqLM_apply, lp.dualEquiv_symm_apply]

/-- Positive witness: the standard unit vectors and coordinate evaluations form an unconditional
Schauder frame on `lp (fun _ : ℕ ↦ 𝕜) 1`. -/
theorem isUnconditionalSchauderFrame_lp_one :
    IsUnconditionalSchauderFrame 𝕜 (fun k : ℕ ↦ lp.single (1 : ℝ≥0∞) k (1 : 𝕜))
      (fun k : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k) :=
  isUnconditionalSchauderFrame_iff.mpr fun x ↦ by
    simpa only [lp.evalCLM_apply, ← lp.single_smul, smul_eq_mul, mul_one] using
      lp.hasSum_single (E := fun _ : ℕ ↦ 𝕜) (p := 1) ENNReal.one_ne_top x

/-- Positive witness: the standard unit vectors and coordinate evaluations form a Schauder frame on
`lp (fun _ : ℕ ↦ 𝕜) 1`. -/
theorem isSchauderFrame_lp_one :
    IsSchauderFrame 𝕜 (fun k : ℕ ↦ lp.single (1 : ℝ≥0∞) k (1 : 𝕜))
      (fun k : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k) :=
  (isUnconditionalSchauderFrame_lp_one 𝕜).isSchauderFrame

/-- Negative witness: the standard unit Schauder frame on `lp (fun _ : ℕ ↦ 𝕜) 1` is **not**
pre-shrinking, separated from `span (range evalCLM)` at distance `≥ 1` by the sum functional
`x ↦ ∑' k, x k`. -/
theorem not_isPreShrinkingSchauderFrame_lp_one :
    ¬ IsPreShrinkingSchauderFrame 𝕜 (fun k : ℕ ↦ lp.single (1 : ℝ≥0∞) k (1 : 𝕜))
      (fun k : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k) := by
  rintro ⟨_, htop⟩
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun k ↦ lp.single 1 k (1 : 𝕜)
  let eDual : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := fun k ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k
  let u : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  let φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top u
  have hφ : ∀ n : ℕ, φ (e n) = 1 := fun n ↦ by simp [φ, u, e, lp.dualEquiv_apply_single]
  have hvan : ∀ g ∈ Submodule.span 𝕜 (Set.range eDual), ∃ N : ℕ, ∀ n ≥ N, g (e n) = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨k, rfl⟩
      exact ⟨k + 1, fun n hn ↦ by
        have hnk : k ≠ n := by omega
        simp [eDual, e, lp.evalCLM_apply, lp.single_apply, hnk]⟩
    · exact ⟨0, fun _ _ ↦ rfl⟩
    · rintro g₁ g₂ _ _ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
      exact ⟨max N₁ N₂, fun n hn ↦ by
        simp [hN₁ n ((le_max_left N₁ N₂).trans hn), hN₂ n ((le_max_right N₁ N₂).trans hn)]⟩
    · rintro c g _ ⟨N, hN⟩; exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩
  have hmem : φ ∈ closure (Submodule.span 𝕜 (Set.range eDual) :
      Set (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))) := by
    rw [← Submodule.topologicalClosure_coe, htop]; trivial
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hmem 1 zero_lt_one
  obtain ⟨N, hN⟩ := hvan g hg
  have hge : (1 : ℝ) ≤ ‖φ - g‖ := by
    simpa [sub_apply, e, hφ N, hN N le_rfl] using (φ - g).norm_apply_lp_single_le N
  rw [dist_eq_norm] at hdist; linarith

end LpGeneral

section RealSpecializations

/-- Concrete witness on `ℓ²(ℕ, ℝ)`: the standard unit basis is a shrinking Schauder frame. -/
theorem isShrinkingSchauderFrame_lp_two_real :
    IsShrinkingSchauderFrame ℝ (fun k : ℕ ↦ lp.single (2 : ℝ≥0∞) k (1 : ℝ))
      (fun k : ℕ ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k) := isShrinkingSchauderFrame_lp_two ℝ

/-- Concrete witness on `ℓ²(ℕ, ℝ)`: the standard coordinate functionals form an exact Banach
frame. -/
theorem isExactBanachFrame_lp_two_real :
    IsExactBanachFrame ℝ (SequenceSpace.lpToSeqLM ℝ 2)
      (fun k : ℕ ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k)
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := isExactBanachFrame_lp_two ℝ

/-- Concrete witness on `ℓ²(ℕ, ℝ)`: the standard unit basis forms a retro Banach frame. -/
theorem isRetroBanachFrame_lp_two_real :
    IsRetroBanachFrame ℝ (SequenceSpace.lpToSeqLM ℝ 2)
      (fun k : ℕ ↦ lp.single (2 : ℝ≥0∞) k (1 : ℝ))
      (lp.dualEquiv ℝ ℕ 2 2 (by norm_num)).toLinearIsometry.toContinuousLinearMap :=
  isRetroBanachFrame_lp_two ℝ

/-- Concrete witness on `ℓ¹(ℕ, ℝ)`: the standard unit basis is a Schauder frame. -/
theorem isSchauderFrame_lp_one_real :
    IsSchauderFrame ℝ (fun k : ℕ ↦ lp.single (1 : ℝ≥0∞) k (1 : ℝ))
      (fun k : ℕ ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k) := isSchauderFrame_lp_one ℝ

/-- Concrete separation witness on `ℓ¹(ℕ, ℝ)`: the standard unit Schauder frame is not
pre-shrinking. -/
theorem not_isPreShrinkingSchauderFrame_lp_one_real :
    ¬ IsPreShrinkingSchauderFrame ℝ (fun k : ℕ ↦ lp.single (1 : ℝ≥0∞) k (1 : ℝ))
      (fun k : ℕ ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k) :=
  not_isPreShrinkingSchauderFrame_lp_one ℝ

end RealSpecializations

end Witnesses

end PaperLib.NormedSpace
