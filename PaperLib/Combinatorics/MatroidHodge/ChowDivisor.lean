module

public import PaperLib.Combinatorics.MatroidHodge.ChowRing
public import PaperLib.Combinatorics.MatroidHodge.TruncPolyTensor
public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chow Ring Divisor Restriction and Gysin Pushforward Maps

Constructs the minor helpers, proper-flat bijections for `M ↾ G` and `M ／ G`, the canonical
divisor restriction algebra homomorphism `chowDivisorMap G`, the Gysin pushforward map
`chowGysinMap G`, the self-intersection identity `chowFlatClass_mul_self`, and the projection
formula `mul_chowGysinMap`.

## Main declarations
- `Matroid.restrictProperFlat_loopless`, `Matroid.contractProperFlat_loopless`,
  `Matroid.restrictProperFlat_rank`, `Matroid.contractProperFlat_rank`,
  `Matroid.ProperFlat.restrictEmb`, `Matroid.ProperFlat.restrictOfLt`,
  `Matroid.ProperFlat.contractEmb`, `Matroid.ProperFlat.contractOfGt`:
  minor helpers and proper-flat bijections for `M ↾ G` and `M ／ G`.
- `Matroid.chowDivisorMap`, `Matroid.chowGysinMap`, `Matroid.chowFlatClass_mul_self`,
  `Matroid.mul_chowGysinMap`: divisor homomorphism, Gysin pushforward, and projection formula.
-/

@[expose] public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

/-! ### 1. Minor Helpers and Proper-Flat Bijections for `M ↾ G` and `M ／ G` -/

section MinorHelpers
variable {α : Type*}

/-- Every graded piece `chowPiece ℝ M k` of a finite matroid `M` is finite-dimensional over `ℝ`. -/
lemma finiteDimensional_chowPiece (M : Matroid α) [M.Finite] (k : ℕ) :
    FiniteDimensional ℝ (chowPiece ℝ M k) := by
  have hfin : {x : ChowRing ℝ M | ∃ s : Finset M.ProperFlat,
      IsChain (· ≤ ·) (s : Set M.ProperFlat) ∧ s.card = k ∧
        x = chowFlagMonomial ℝ M s}.Finite :=
    ((Set.toFinite (Set.univ : Set (Finset M.ProperFlat))).image
      (chowFlagMonomial ℝ M)).subset fun _ ⟨s, _, _, hEq⟩ ↦ ⟨s, Set.mem_univ s, hEq.symm⟩
  rw [chowPiece_eq_span_flagMonomials]; exact FiniteDimensional.span_of_finite ℝ hfin

/-- For a loopless matroid `M`, restriction to any subset `X ⊆ M.E` is loopless. -/
lemma restrict_loopless (M : Matroid α) [M.Loopless] {X : Set α} (hX : X ⊆ M.E) :
    (M ↾ X).Loopless :=
  loopless_iff_forall_not_isLoop.mpr fun e _ hloop ↦ by
    have ⟨heX, hor⟩ := restrict_isLoop_iff.mp hloop
    exact hor.elim (M.not_isLoop e) fun hne ↦ hne (hX heX)

/-- For a finite matroid `M` and proper flat `G`, `M ↾ G` is finite. -/
instance restrictProperFlat_finite (M : Matroid α) [M.Finite] (G : M.ProperFlat) :
    (M ↾ (G : Set α)).Finite :=
  ⟨by rw [restrict_ground_eq]; exact M.ground_finite.subset G.subset_ground⟩

/-- For a loopless matroid `M` and proper flat `G`, `M ↾ G` is loopless. -/
instance restrictProperFlat_loopless (M : Matroid α) [M.Loopless] (G : M.ProperFlat) :
    (M ↾ (G : Set α)).Loopless :=
  restrict_loopless M G.subset_ground

/-- For any matroid `M` and flat `G`, the contraction `M ／ G` is loopless. -/
lemma contractFlat_loopless (M : Matroid α) (G : M.Flat) : (M ／ (G : Set α)).Loopless := by
  have h := minor_interval_loopless M (le_top : G ≤ ⊤)
  rwa [Flat.coe_top, restrict_ground_eq_self] at h

/-- For any matroid `M` and proper flat `G`, `M ／ G` is loopless. -/
instance contractProperFlat_loopless (M : Matroid α) (G : M.ProperFlat) :
    (M ／ (G : Set α)).Loopless :=
  contractFlat_loopless M G.carrier

/-- Rank of `M ↾ F` for a flat `F : M.Flat` equals `M.rk F`. -/
lemma restrictFlat_rank (M : Matroid α) (F : M.Flat) :
    (M ↾ (F : Set α)).rank = M.rk (F : Set α) := by
  rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Set.Subset.rfl]

/-- Rank of `M ↾ G` for `G : M.ProperFlat` equals `M.rk G`. -/
lemma restrictProperFlat_rank (M : Matroid α) (G : M.ProperFlat) :
    (M ↾ (G : Set α)).rank = M.rk (G : Set α) :=
  restrictFlat_rank M G.carrier

/-- Rank of `M ／ G` for `G : M.Flat` equals `M.rank - M.rk G`. -/
lemma contractFlat_rank (M : Matroid α) [RankFinite M] (G : M.Flat) :
    (M ／ (G : Set α)).rank = M.rank - M.rk (G : Set α) := by
  have h := minor_interval_rank M (le_top : G ≤ ⊤)
  rwa [Flat.coe_top, restrict_ground_eq_self, rk_ground] at h

/-- Rank of `M ／ G` for `G : M.ProperFlat` equals `M.rank - M.rk G`. -/
lemma contractProperFlat_rank (M : Matroid α) [RankFinite M] (G : M.ProperFlat) :
    (M ／ (G : Set α)).rank = M.rank - M.rk (G : Set α) :=
  contractFlat_rank M G.carrier

/-- In a loopless matroid, every element of `M.E` lies in `M.E \ M.loops`. -/
lemma mem_sdiff_loops_of_loopless {M : Matroid α} [M.Loopless] {e : α} (he : e ∈ M.E) :
    e ∈ M.E \ M.loops :=
  ⟨he, M.not_isLoop e⟩

/-- Characterization of flats of `M ↾ F` for a flat `F : M.Flat`. -/
lemma restrictFlat_isFlat_iff (M : Matroid α) (F : M.Flat) {X : Set α} :
    (M ↾ (F : Set α)).IsFlat X ↔ X ⊆ (F : Set α) ∧ M.IsFlat X := by
  refine ⟨fun hX ↦ ?_, fun ⟨hXF, hX⟩ ↦ ?_⟩
  · have hXF : X ⊆ (F : Set α) := by simpa [restrict_ground_eq] using hX.subset_ground
    have hcl : M.closure X ⊆ (F : Set α) := F.closure_coe ▸ M.closure_subset_closure hXF
    refine ⟨hXF, isFlat_iff_closure_eq.mpr ?_⟩
    have h1 := hX.closure
    rw [restrict_closure_eq M hXF F.subset_ground, inter_eq_self_of_subset_left hcl] at h1
    exact h1
  · rw [isFlat_iff_closure_eq, restrict_closure_eq M hXF F.subset_ground, hX.closure,
      inter_eq_self_of_subset_left hXF]

/-- Characterization of flats of `M ／ G` for a flat `G : M.Flat`. -/
lemma contractFlat_isFlat_iff (M : Matroid α) (G : M.Flat) {X : Set α} :
    (M ／ (G : Set α)).IsFlat X ↔ X ⊆ M.E \ (G : Set α) ∧ M.IsFlat (X ∪ (G : Set α)) := by
  have h := minor_interval_isFlat_iff M (le_top : G ≤ ⊤) (X := X)
  rwa [Flat.coe_top, restrict_ground_eq_self] at h

/-- Embed a proper flat of `M ↾ G` into `M.ProperFlat` (strictly below `G`). -/
def ProperFlat.restrictEmb {M : Matroid α} [M.Loopless] (G : M.ProperFlat)
    (K : (M ↾ (G : Set α)).ProperFlat) : M.ProperFlat :=
  have hK := (restrictFlat_isFlat_iff M G.carrier).mp K.carrier.isFlat
  have hbot : (⊥ : M.Flat) < ⟨(K : Set α), hK.2⟩ := by
    change M.loops ⊂ (K : Set α)
    have hKb : (M ↾ (G : Set α)).loops ⊂ (K : Set α) := K.bot_lt
    rwa [loops_eq_empty, ← M.loops_eq_empty] at hKb
  have hltG : (⟨(K : Set α), hK.2⟩ : M.Flat) < G.carrier := by
    change (K : Set α) ⊂ (G : Set α)
    have hKt : (K : Set α) ⊂ (M ↾ (G : Set α)).E := K.lt_top
    rwa [restrict_ground_eq] at hKt
  ⟨⟨(K : Set α), hK.2⟩, hbot, hltG.trans G.lt_top⟩

@[simp] lemma ProperFlat.coe_restrictEmb {M : Matroid α} [M.Loopless] (G : M.ProperFlat)
    (K : (M ↾ (G : Set α)).ProperFlat) :
    ((G.restrictEmb K : M.ProperFlat) : Set α) = (K : Set α) := rfl

lemma ProperFlat.restrictEmb_lt {M : Matroid α} [M.Loopless] (G : M.ProperFlat)
    (K : (M ↾ (G : Set α)).ProperFlat) : G.restrictEmb K < G := by
  change (K : Set α) ⊂ (G : Set α)
  have hKt : (K : Set α) ⊂ (M ↾ (G : Set α)).E := K.lt_top
  rwa [restrict_ground_eq] at hKt

lemma ProperFlat.restrictEmb_le_iff {M : Matroid α} [M.Loopless] (G : M.ProperFlat)
    {K₁ K₂ : (M ↾ (G : Set α)).ProperFlat} :
    G.restrictEmb K₁ ≤ G.restrictEmb K₂ ↔ K₁ ≤ K₂ := Iff.rfl

lemma ProperFlat.restrictEmb_injective {M : Matroid α} [M.Loopless] (G : M.ProperFlat) :
    Function.Injective (ProperFlat.restrictEmb G) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (fun F : M.ProperFlat ↦ (F : Set α)) h)

/-- Restrict a proper flat `F < G` of `M` to a proper flat of `M ↾ G`. -/
def ProperFlat.restrictOfLt {M : Matroid α} [M.Loopless] {F G : M.ProperFlat} (hFG : F < G) :
    (M ↾ (G : Set α)).ProperFlat :=
  have hF : (M ↾ (G : Set α)).IsFlat (F : Set α) :=
    (restrictFlat_isFlat_iff M G.carrier).mpr ⟨hFG.le, F.carrier.isFlat⟩
  have hbot : (⊥ : (M ↾ (G : Set α)).Flat) < ⟨(F : Set α), hF⟩ := by
    change (M ↾ (G : Set α)).loops ⊂ (F : Set α)
    have hFb : M.loops ⊂ (F : Set α) := F.bot_lt
    rwa [loops_eq_empty, ← (M ↾ (G : Set α)).loops_eq_empty] at hFb
  have htop : (⟨(F : Set α), hF⟩ : (M ↾ (G : Set α)).Flat) < ⊤ := by
    change (F : Set α) ⊂ (M ↾ (G : Set α)).E
    rw [restrict_ground_eq]; exact hFG
  ⟨⟨(F : Set α), hF⟩, hbot, htop⟩

@[simp] lemma ProperFlat.coe_restrictOfLt {M : Matroid α} [M.Loopless] {F G : M.ProperFlat}
    (hFG : F < G) : ((ProperFlat.restrictOfLt hFG : (M ↾ (G : Set α)).ProperFlat) : Set α) =
      (F : Set α) := rfl

@[simp] lemma ProperFlat.restrictEmb_restrictOfLt {M : Matroid α} [M.Loopless]
    {F G : M.ProperFlat} (hFG : F < G) :
    G.restrictEmb (ProperFlat.restrictOfLt hFG) = F :=
  SetLike.coe_injective rfl

@[simp] lemma ProperFlat.restrictOfLt_restrictEmb {M : Matroid α} [M.Loopless] (G : M.ProperFlat)
    (K : (M ↾ (G : Set α)).ProperFlat) :
    ProperFlat.restrictOfLt (G.restrictEmb_lt K) = K :=
  SetLike.coe_injective rfl

/-- Embed a proper flat of `M ／ G` into `M.ProperFlat` (strictly above `G`). -/
def ProperFlat.contractEmb {M : Matroid α} (G : M.ProperFlat)
    (K : (M ／ (G : Set α)).ProperFlat) : M.ProperFlat :=
  have hK := (contractFlat_isFlat_iff M G.carrier).mp K.carrier.isFlat
  have hKne : (K : Set α).Nonempty := by
    have hKb : (M ／ (G : Set α)).loops ⊂ (K : Set α) := K.bot_lt
    rw [loops_eq_empty] at hKb
    exact nonempty_iff_ne_empty.mpr hKb.ne'
  have hGlt : G.carrier < ⟨(K : Set α) ∪ (G : Set α), hK.2⟩ := by
    change (G : Set α) ⊂ (K : Set α) ∪ (G : Set α)
    refine ssubset_iff_subset_ne.mpr ⟨subset_union_right, fun hEq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hKne
    exact (hK.1 hx).2 (hEq ▸ Or.inl hx)
  have htop : (⟨(K : Set α) ∪ (G : Set α), hK.2⟩ : M.Flat) < ⊤ := by
    change (K : Set α) ∪ (G : Set α) ⊂ M.E
    have hKt : (K : Set α) ⊂ (M ／ (G : Set α)).E := K.lt_top
    rw [contract_ground] at hKt
    obtain ⟨y, hyEG, hyK⟩ := exists_of_ssubset hKt
    refine ssubset_iff_subset_ne.mpr
      ⟨union_subset (hK.1.trans Set.sdiff_subset) G.subset_ground, fun hEq ↦ ?_⟩
    have hyUG : y ∈ (K : Set α) ∪ (G : Set α) := hEq.symm ▸ hyEG.1
    exact hyUG.elim hyK hyEG.2
  ⟨⟨(K : Set α) ∪ (G : Set α), hK.2⟩, G.bot_lt.trans hGlt, htop⟩

@[simp] lemma ProperFlat.coe_contractEmb {M : Matroid α} (G : M.ProperFlat)
    (K : (M ／ (G : Set α)).ProperFlat) :
    ((G.contractEmb K : M.ProperFlat) : Set α) = (K : Set α) ∪ (G : Set α) := rfl

lemma ProperFlat.lt_contractEmb {M : Matroid α} (G : M.ProperFlat)
    (K : (M ／ (G : Set α)).ProperFlat) : G < G.contractEmb K := by
  change (G : Set α) ⊂ (K : Set α) ∪ (G : Set α)
  have hK := (contractFlat_isFlat_iff M G.carrier).mp K.carrier.isFlat
  have hKb : (M ／ (G : Set α)).loops ⊂ (K : Set α) := K.bot_lt
  rw [loops_eq_empty] at hKb
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hKb.ne'
  exact ssubset_iff_subset_ne.mpr ⟨subset_union_right, fun hEq ↦ (hK.1 hx).2 (hEq ▸ Or.inl hx)⟩

lemma ProperFlat.contractEmb_le_iff {M : Matroid α} (G : M.ProperFlat)
    {K₁ K₂ : (M ／ (G : Set α)).ProperFlat} :
    G.contractEmb K₁ ≤ G.contractEmb K₂ ↔ K₁ ≤ K₂ := by
  have hK₁ := (contractFlat_isFlat_iff M G.carrier).mp K₁.carrier.isFlat
  refine ⟨fun h x hx ↦ ?_, fun h ↦ union_subset_union_left _ h⟩
  exact (h (Or.inl hx)).resolve_right (hK₁.1 hx).2

lemma ProperFlat.contractEmb_injective {M : Matroid α} (G : M.ProperFlat) :
    Function.Injective (ProperFlat.contractEmb G) :=
  fun _ _ h ↦ le_antisymm ((ProperFlat.contractEmb_le_iff G).mp h.le)
    ((ProperFlat.contractEmb_le_iff G).mp h.ge)

/-- Contract a proper flat `F > G` of `M` to a proper flat of `M ／ G`. -/
def ProperFlat.contractOfGt {M : Matroid α} {G F : M.ProperFlat} (hGF : G < F) :
    (M ／ (G : Set α)).ProperFlat :=
  have hF : (M ／ (G : Set α)).IsFlat ((F : Set α) \ (G : Set α)) :=
    (contractFlat_isFlat_iff M G.carrier).mpr
      ⟨Set.sdiff_subset_sdiff_left F.subset_ground,
        (Set.sdiff_union_of_subset hGF.le).symm ▸ F.carrier.isFlat⟩
  have hbot : (⊥ : (M ／ (G : Set α)).Flat) < ⟨(F : Set α) \ (G : Set α), hF⟩ := by
    change (M ／ (G : Set α)).loops ⊂ (F : Set α) \ (G : Set α)
    rw [loops_eq_empty]
    obtain ⟨x, hxF, hxG⟩ := exists_of_ssubset hGF
    exact ssubset_iff_subset_ne.mpr
      ⟨Set.empty_subset _,
        (Set.nonempty_iff_ne_empty.mp
          (⟨x, hxF, hxG⟩ : ((F : Set α) \ (G : Set α)).Nonempty)).symm⟩
  have htop : (⟨(F : Set α) \ (G : Set α), hF⟩ : (M ／ (G : Set α)).Flat) < ⊤ := by
    change (F : Set α) \ (G : Set α) ⊂ (M ／ (G : Set α)).E
    rw [contract_ground]
    obtain ⟨y, hyE, hyF⟩ := exists_of_ssubset F.lt_top
    exact ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset_sdiff_left F.subset_ground, fun hEq ↦
      hyF ((hEq ▸ (show y ∈ M.E \ (G : Set α) from ⟨hyE, fun hyG ↦ hyF (hGF.le hyG)⟩)).1)⟩
  ⟨⟨(F : Set α) \ (G : Set α), hF⟩, hbot, htop⟩

@[simp] lemma ProperFlat.coe_contractOfGt {M : Matroid α} {G F : M.ProperFlat} (hGF : G < F) :
    ((ProperFlat.contractOfGt hGF : (M ／ (G : Set α)).ProperFlat) : Set α) =
      (F : Set α) \ (G : Set α) := rfl

@[simp] lemma ProperFlat.contractEmb_contractOfGt {M : Matroid α} {G F : M.ProperFlat}
    (hGF : G < F) : G.contractEmb (ProperFlat.contractOfGt hGF) = F :=
  SetLike.coe_injective (Set.sdiff_union_of_subset hGF.le)

@[simp] lemma ProperFlat.contractOfGt_contractEmb {M : Matroid α} (G : M.ProperFlat)
    (K : (M ／ (G : Set α)).ProperFlat) :
    ProperFlat.contractOfGt (G.lt_contractEmb K) = K := by
  have hK := (contractFlat_isFlat_iff M G.carrier).mp K.carrier.isFlat
  apply SetLike.coe_injective
  change ((K : Set α) ∪ (G : Set α)) \ (G : Set α) = (K : Set α)
  ext x
  exact ⟨fun ⟨hx, hxG⟩ ↦ hx.resolve_right hxG, fun hx ↦ ⟨Or.inl hx, (hK.1 hx).2⟩⟩

lemma ProperFlat.rk_restrictEmb {M : Matroid α} [M.Loopless] (G : M.ProperFlat)
    (K : (M ↾ (G : Set α)).ProperFlat) :
    (M ↾ (G : Set α)).rk (K : Set α) = M.rk ((G.restrictEmb K : M.ProperFlat) : Set α) := by
  rw [ProperFlat.coe_restrictEmb]
  exact restrict_rk_eq M (show (K : Set α) ⊆ (G : Set α) from (G.restrictEmb_lt K).le)

lemma ProperFlat.rk_contractEmb {M : Matroid α} [RankFinite M] (G : M.ProperFlat)
    (K : (M ／ (G : Set α)).ProperFlat) :
    (M ／ (G : Set α)).rk (K : Set α) + M.rk (G : Set α) =
      M.rk ((G.contractEmb K : M.ProperFlat) : Set α) := by
  rw [ProperFlat.coe_contractEmb]
  exact M.contract_rk_add_rk_eq (G : Set α) (K : Set α)

end MinorHelpers

/-! ### 2. Divisor Restriction Map `chowDivisorMap` and Gysin Pushforward `chowGysinMap` -/

section DivisorAndGysin
variable {α : Type*}

/-- Generator image defining the divisor restriction map `φ_G : A(M) → A(M ↾ G) ⊗ A(M ／ G)`. -/
noncomputable def chowDivisorGen {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) (F : M.ProperFlat) :
    ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α)) := by
  classical
  exact if hlt : F < G then
    chowFlatClass ℝ (M ↾ (G : Set α)) (ProperFlat.restrictOfLt hlt) ⊗ₜ[ℝ] 1
  else if hgt : G < F then
    1 ⊗ₜ[ℝ] chowFlatClass ℝ (M ／ (G : Set α)) (ProperFlat.contractOfGt hgt)
  else if F = G then
    -(bergmanBetaClass ℝ (M ↾ (G : Set α)) ⊗ₜ[ℝ] 1) -
      (1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (G : Set α)))
  else 0

private lemma chowDivisorGen_of_lt {M : Matroid α} [M.Finite] [M.Loopless]
    {F G : M.ProperFlat} (h : F < G) :
    chowDivisorGen G F =
      chowFlatClass ℝ (M ↾ (G : Set α)) (ProperFlat.restrictOfLt h) ⊗ₜ[ℝ] 1 := by
  classical simp [chowDivisorGen, h]

private lemma chowDivisorGen_of_gt {M : Matroid α} [M.Finite] [M.Loopless]
    {F G : M.ProperFlat} (h : G < F) :
    chowDivisorGen G F =
      1 ⊗ₜ[ℝ] chowFlatClass ℝ (M ／ (G : Set α)) (ProperFlat.contractOfGt h) := by
  classical simp [chowDivisorGen, not_lt_of_gt h, h]

private lemma chowDivisorGen_self {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat) :
    chowDivisorGen G G =
      -(bergmanBetaClass ℝ (M ↾ (G : Set α)) ⊗ₜ[ℝ] 1) -
        (1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (G : Set α))) := by
  classical simp [chowDivisorGen]

private lemma chowDivisorGen_of_incomp {M : Matroid α} [M.Finite] [M.Loopless]
    {F G : M.ProperFlat} (h : AreIncomparableFlats F G) : chowDivisorGen G F = 0 := by
  classical
  have h1 : ¬ F < G := fun hlt ↦ h.1 hlt.le
  have h2 : ¬ G < F := fun hgt ↦ h.2 hgt.le
  have h3 : F ≠ G := fun hEq ↦ h.1 hEq.le
  simp [chowDivisorGen, h1, h2, h3]

private lemma aeval_chowDivisorGen_incidence {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) {e : α} (he : e ∈ M.E) :
    MvPolynomial.aeval (chowDivisorGen G) (chowIncidenceForm ℝ M e) =
      1 ⊗ₜ[ℝ] bergmanBetaClass ℝ (M ／ (G : Set α)) := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ↾ (G : Set α)).ProperFlat
  let _ := Fintype.ofFinite (M ／ (G : Set α)).ProperFlat
  rw [chowIncidenceForm_eq_sum, map_sum]
  simp_rw [MvPolynomial.aeval_X]
  by_cases heG : e ∈ (G : Set α)
  · have hsum_lt : ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α) ∧ F < G,
        chowDivisorGen G F = bergmanBetaClass ℝ (M ↾ (G : Set α)) ⊗ₜ[ℝ] 1 := by
      have he1 : e ∈ (M ↾ (G : Set α)).E \ (M ↾ (G : Set α)).loops :=
        mem_sdiff_loops_of_loopless (by simpa [restrict_ground_eq] using heG)
      rw [← chowBetaClass_eq_bergmanBetaClass ℝ he1, chowBetaClass_def, chowIncidenceForm_eq_sum,
        map_sum, TensorProduct.sum_tmul]
      refine Finset.sum_bij (fun F hF ↦ ProperFlat.restrictOfLt (Finset.mem_filter.mp hF).2.2)
        (fun F hF ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩)
        (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
          have := congrArg (ProperFlat.restrictEmb G) hEq
          simpa using this)
        (fun K hK ↦ ⟨G.restrictEmb K, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hK).2, G.restrictEmb_lt K⟩, by simp⟩)
        (fun F hF ↦ chowDivisorGen_of_lt (Finset.mem_filter.mp hF).2.2)
    have hsum_gt : ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α) ∧ G < F,
        chowDivisorGen G F =
        1 ⊗ₜ[ℝ] (bergmanBetaClass ℝ (M ／ (G : Set α)) +
          bergmanAlphaClass ℝ (M ／ (G : Set α))) := by
      obtain ⟨b, hbE, hbG⟩ := exists_of_ssubset G.lt_top
      have hne2 : ((M ／ (G : Set α)).E \ (M ／ (G : Set α)).loops).Nonempty :=
        ⟨b, mem_sdiff_loops_of_loopless (by simpa [contract_ground] using ⟨hbE, hbG⟩)⟩
      rw [bergmanBetaClass_add_bergmanAlphaClass ℝ hne2, TensorProduct.tmul_sum]
      refine Finset.sum_bij (fun F hF ↦ ProperFlat.contractOfGt (Finset.mem_filter.mp hF).2.2)
        (fun _ _ ↦ by simp)
        (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
          have := congrArg (ProperFlat.contractEmb G) hEq
          simpa using this)
        (fun K _ ↦ ⟨G.contractEmb K, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr heG, G.lt_contractEmb K⟩, by simp⟩)
        (fun F hF ↦ chowDivisorGen_of_gt (Finset.mem_filter.mp hF).2.2)
    have hpart : ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α), chowDivisorGen G F =
        (∑ F : M.ProperFlat with e ∈ (F.carrier : Set α) ∧ F < G, chowDivisorGen G F) +
        chowDivisorGen G G +
        (∑ F : M.ProperFlat with e ∈ (F.carrier : Set α) ∧ G < F, chowDivisorGen G F) := by
      have hzero : ∀ F : M.ProperFlat, e ∈ (F.carrier : Set α) →
          ¬ F < G → F ≠ G → ¬ G < F → chowDivisorGen G F = 0 := fun F _ h1 h2 h3 ↦
        chowDivisorGen_of_incomp ⟨fun hle ↦ (eq_or_lt_of_le hle).elim h2 h1,
          fun hle ↦ (eq_or_lt_of_le hle).elim (Ne.symm h2) h3⟩
      have hGsum : chowDivisorGen G G = ∑ F : M.ProperFlat,
          if F = G then chowDivisorGen G F else 0 := by simp
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, hGsum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have heG' : e ∈ G := heG
      by_cases heF : e ∈ F
      · by_cases hlt : F < G
        · have hne : F ≠ G := hlt.ne
          have hngt : ¬ G < F := not_lt_of_gt hlt
          simp [heF, hlt, hne, hngt]
        · by_cases hEq : F = G
          · subst hEq; simp [heG']
          · by_cases hgt : G < F
            · simp [heF, hlt, hEq, hgt]
            · simp [heF, hlt, hEq, hgt, hzero F heF hlt hEq hgt]
      · have hne : F ≠ G := fun hEq ↦ heF (hEq ▸ heG')
        simp [heF, hne]
    rw [hpart, hsum_lt, hsum_gt, chowDivisorGen_self, TensorProduct.tmul_add]
    abel
  · have he2 : e ∈ (M ／ (G : Set α)).E \ (M ／ (G : Set α)).loops :=
      mem_sdiff_loops_of_loopless (by simpa [contract_ground] using ⟨he, heG⟩)
    rw [← chowBetaClass_eq_bergmanBetaClass ℝ he2, chowBetaClass_def, chowIncidenceForm_eq_sum,
      map_sum, TensorProduct.tmul_sum]
    have hfilt : ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α), chowDivisorGen G F =
        ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α) ∧ G < F, chowDivisorGen G F := by
      symm
      refine Finset.sum_subset (fun F hF ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩) fun F hF hnot ↦ ?_
      have heF : e ∈ (F.carrier : Set α) := (Finset.mem_filter.mp hF).2
      have hngt : ¬ G < F := fun hgt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF, hgt⟩)
      have hnle : ¬ F ≤ G := fun hle ↦ heG (hle heF)
      exact chowDivisorGen_of_incomp ⟨hnle, fun hle ↦
        (eq_or_lt_of_le hle).elim (fun hEq ↦ hnle hEq.ge) hngt⟩
    rw [hfilt]
    refine Finset.sum_bij (fun F hF ↦ ProperFlat.contractOfGt (Finset.mem_filter.mp hF).2.2)
      (fun F hF ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1, heG⟩)
      (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
        have := congrArg (ProperFlat.contractEmb G) hEq; simpa using this)
      (fun K hK ↦ ⟨G.contractEmb K, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hK).2, G.lt_contractEmb K⟩, by simp⟩)
      (fun F hF ↦ chowDivisorGen_of_gt (Finset.mem_filter.mp hF).2.2)

/-- **Divisor Restriction Map**
`φ_G : ChowRing ℝ M →ₐ[ℝ] ChowRing ℝ (M ↾ G) ⊗[ℝ] ChowRing ℝ (M ／ G)`. -/
noncomputable def chowDivisorMap {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat) :
    ChowRing ℝ M →ₐ[ℝ] ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α)) :=
  Ideal.Quotient.liftₐ (chowIdeal ℝ M) (MvPolynomial.aeval (chowDivisorGen G)) fun p hp ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add]
    have hu0 : MvPolynomial.aeval (chowDivisorGen G) u = 0 := Submodule.span_induction
      (fun _ ⟨F₁, F₂, hinc, hEq⟩ ↦ by
        rw [hEq, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        by_cases h1lt : F₁ < G
        · by_cases h2lt : F₂ < G
          · rw [chowDivisorGen_of_lt h1lt, chowDivisorGen_of_lt h2lt,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul,
              chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ (M := M ↾ (G : Set α))
                ⟨fun hle ↦ hinc.1 hle, fun hle ↦ hinc.2 hle⟩, TensorProduct.zero_tmul]
          · by_cases h2ge : G ≤ F₂
            · exact absurd (h1lt.le.trans h2ge) hinc.1
            · rw [chowDivisorGen_of_incomp ⟨fun hle ↦
                (eq_or_lt_of_le hle).elim (fun hEq ↦ h2ge hEq.ge) h2lt, h2ge⟩, mul_zero]
        · by_cases h1gt : G < F₁
          · by_cases h2gt : G < F₂
            · rw [chowDivisorGen_of_gt h1gt, chowDivisorGen_of_gt h2gt,
                Algebra.TensorProduct.tmul_mul_tmul, one_mul,
                chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ (M := M ／ (G : Set α))
                  ⟨fun hle ↦ hinc.1 (by
                      have h := (ProperFlat.contractEmb_le_iff G).mpr hle
                      simpa using h),
                    fun hle ↦ hinc.2 (by
                      have h := (ProperFlat.contractEmb_le_iff G).mpr hle
                      simpa using h)⟩,
                TensorProduct.tmul_zero]
            · by_cases h2le : F₂ ≤ G
              · exact absurd (h2le.trans h1gt.le) hinc.2
              · rw [chowDivisorGen_of_incomp ⟨h2le, fun hle ↦
                  (eq_or_lt_of_le hle).elim (fun hEq ↦ h2le hEq.ge) h2gt⟩, mul_zero]
          · by_cases h1eq : F₁ = G
            · subst h1eq
              rw [chowDivisorGen_of_incomp hinc.symm, mul_zero]
            · rw [chowDivisorGen_of_incomp ⟨fun hle ↦ (eq_or_lt_of_le hle).elim h1eq h1lt,
                fun hle ↦ (eq_or_lt_of_le hle).elim (Ne.symm h1eq) h1gt⟩, zero_mul])
      (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hu
    have hv0 : MvPolynomial.aeval (chowDivisorGen G) v = 0 := Submodule.span_induction
      (fun _ ⟨e₁, he₁, e₂, he₂, hEq⟩ ↦ by
        rw [hEq, map_sub, aeval_chowDivisorGen_incidence G he₁.1,
          aeval_chowDivisorGen_incidence G he₂.1, sub_self])
      (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hv
    rw [hu0, hv0, add_zero]

@[simp] lemma chowDivisorMap_chowFlatClass_of_lt {M : Matroid α} [M.Finite] [M.Loopless]
    {F G : M.ProperFlat} (h : F < G) :
    chowDivisorMap G (chowFlatClass ℝ M F) =
      chowFlatClass ℝ (M ↾ (G : Set α)) (ProperFlat.restrictOfLt h) ⊗ₜ[ℝ] 1 := by
  change MvPolynomial.aeval (chowDivisorGen G) (MvPolynomial.X F) = _
  rw [MvPolynomial.aeval_X, chowDivisorGen_of_lt h]

@[simp] lemma chowDivisorMap_chowFlatClass_of_gt {M : Matroid α} [M.Finite] [M.Loopless]
    {F G : M.ProperFlat} (h : G < F) :
    chowDivisorMap G (chowFlatClass ℝ M F) =
      1 ⊗ₜ[ℝ] chowFlatClass ℝ (M ／ (G : Set α)) (ProperFlat.contractOfGt h) := by
  change MvPolynomial.aeval (chowDivisorGen G) (MvPolynomial.X F) = _
  rw [MvPolynomial.aeval_X, chowDivisorGen_of_gt h]

@[simp] lemma chowDivisorMap_chowFlatClass_self {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) :
    chowDivisorMap G (chowFlatClass ℝ M G) =
      -(bergmanBetaClass ℝ (M ↾ (G : Set α)) ⊗ₜ[ℝ] 1) -
        (1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (G : Set α))) := by
  change MvPolynomial.aeval (chowDivisorGen G) (MvPolynomial.X G) = _
  rw [MvPolynomial.aeval_X, chowDivisorGen_self G]

lemma chowDivisorMap_chowFlatClass_of_incomp {M : Matroid α} [M.Finite] [M.Loopless]
    {F G : M.ProperFlat} (h : AreIncomparableFlats F G) :
    chowDivisorMap G (chowFlatClass ℝ M F) = 0 := by
  change MvPolynomial.aeval (chowDivisorGen G) (MvPolynomial.X F) = _
  rw [MvPolynomial.aeval_X, chowDivisorGen_of_incomp h]

@[simp] lemma chowDivisorMap_bergmanBetaClass {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) :
    chowDivisorMap G (bergmanBetaClass ℝ M) =
      1 ⊗ₜ[ℝ] bergmanBetaClass ℝ (M ／ (G : Set α)) := by
  obtain ⟨e, _, he⟩ := G.exists_mem_sdiff_loops
  rw [← chowBetaClass_eq_bergmanBetaClass ℝ he, chowBetaClass_def]
  exact aeval_chowDivisorGen_incidence G he.1

@[simp] lemma chowDivisorMap_bergmanAlphaClass {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) :
    chowDivisorMap G (bergmanAlphaClass ℝ M) =
      bergmanAlphaClass ℝ (M ↾ (G : Set α)) ⊗ₜ[ℝ] 1 := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ↾ (G : Set α)).ProperFlat
  obtain ⟨e, heG, he⟩ := G.exists_mem_sdiff_loops
  have he1 : e ∈ (M ↾ (G : Set α)).E \ (M ↾ (G : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [restrict_ground_eq] using heG)
  rw [← chowAlphaClass_eq_bergmanAlphaClass ℝ he, ← chowAlphaClass_eq_bergmanAlphaClass ℝ he1,
    chowAlphaClass_def, chowAlphaClass_def, chowComplForm_eq_sum, chowComplForm_eq_sum]
  change MvPolynomial.aeval (chowDivisorGen G) _ = _
  rw [map_sum, map_sum, TensorProduct.sum_tmul]
  simp_rw [MvPolynomial.aeval_X]
  have hfilt : ∑ F : M.ProperFlat with e ∉ (F.carrier : Set α), chowDivisorGen G F =
      ∑ F : M.ProperFlat with e ∉ (F.carrier : Set α) ∧ F < G, chowDivisorGen G F := by
    symm
    refine Finset.sum_subset (fun F hF ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩) fun F hF hnot ↦ ?_
    have heF : e ∉ (F.carrier : Set α) := (Finset.mem_filter.mp hF).2
    have hnlt : ¬ F < G := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF, hlt⟩)
    have hnge : ¬ G ≤ F := fun hle ↦ heF (hle heG)
    exact chowDivisorGen_of_incomp ⟨fun hle ↦
      (eq_or_lt_of_le hle).elim (fun hEq ↦ hnge hEq.ge) hnlt, hnge⟩
  rw [hfilt]
  refine Finset.sum_bij (fun F hF ↦ ProperFlat.restrictOfLt (Finset.mem_filter.mp hF).2.2)
    (fun F hF ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩)
    (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
      have := congrArg (ProperFlat.restrictEmb G) hEq; simpa using this)
    (fun K hK ↦ ⟨G.restrictEmb K, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hK).2, G.restrictEmb_lt K⟩, by simp⟩)
    (fun F hF ↦ chowDivisorGen_of_lt (Finset.mem_filter.mp hF).2.2)

/-- `chowDivisorMap G` preserves grading degree `k`. -/
lemma chowDivisorMap_mem_tensorPiece {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) {k : ℕ} {x : ChowRing ℝ M} (hx : x ∈ chowPiece ℝ M k) :
    chowDivisorMap G x ∈
      tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))) k := by
  have hgen : ∀ F : M.ProperFlat, chowDivisorMap G (chowFlatClass ℝ M F) ∈
      tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))) 1 := by
    intro F
    by_cases hlt : F < G
    · rw [chowDivisorMap_chowFlatClass_of_lt hlt]
      exact tmul_mem_tensorPiece_of_eq (add_zero 1)
        (chowFlatClass_mem_chowPiece_one ℝ _ _) SetLike.GradedOne.one_mem
    · by_cases hgt : G < F
      · rw [chowDivisorMap_chowFlatClass_of_gt hgt]
        exact tmul_mem_tensorPiece_of_eq (zero_add 1)
          SetLike.GradedOne.one_mem (chowFlatClass_mem_chowPiece_one ℝ _ _)
      · by_cases hEq : F = G
        · subst hEq
          rw [chowDivisorMap_chowFlatClass_self]
          exact Submodule.sub_mem _
            (Submodule.neg_mem _ (tmul_mem_tensorPiece_of_eq (add_zero 1)
              (bergmanBetaClass_mem_chowPiece_one ℝ _) SetLike.GradedOne.one_mem))
            (tmul_mem_tensorPiece_of_eq (zero_add 1)
              SetLike.GradedOne.one_mem (bergmanAlphaClass_mem_chowPiece_one ℝ _))
        · rw [chowDivisorMap_chowFlatClass_of_incomp
            ⟨fun hle ↦ (eq_or_lt_of_le hle).elim hEq hlt,
             fun hle ↦ (eq_or_lt_of_le hle).elim (Ne.symm hEq) hgt⟩]
          exact Submodule.zero_mem _
  have hprod : ∀ s : Finset M.ProperFlat,
      (∏ F ∈ s, chowDivisorMap G (chowFlatClass ℝ M F)) ∈
        tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))) s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.prod_empty, Finset.card_empty]
      exact SetLike.GradedOne.one_mem
    | cons F t hFt ih =>
      rw [Finset.prod_cons, Finset.card_cons]
      have h := SetLike.GradedMul.mul_mem (hgen F) ih
      rwa [add_comm] at h
  rw [chowPiece_eq_span_flagMonomials] at hx
  refine Submodule.span_induction
    (p := fun y _ ↦ chowDivisorMap G y ∈
      tensorPiece (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α))) k)
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨s, _, rfl, rfl⟩
  rw [chowFlagMonomial_def, map_prod]
  exact hprod s

/-- Polynomial evaluation on the left factor defining `chowGysinMap`. -/
noncomputable def gysinLeftPoly {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) : MvPolynomial (M ↾ (G : Set α)).ProperFlat ℝ →ₐ[ℝ] ChowRing ℝ M :=
  MvPolynomial.aeval fun K ↦ chowFlatClass ℝ M (G.restrictEmb K)

/-- Polynomial evaluation on the right factor defining `chowGysinMap`. -/
noncomputable def gysinRightPoly {M : Matroid α} [M.Finite]
    (G : M.ProperFlat) : MvPolynomial (M ／ (G : Set α)).ProperFlat ℝ →ₐ[ℝ] ChowRing ℝ M :=
  MvPolynomial.aeval fun K ↦ chowFlatClass ℝ M (G.contractEmb K)

private lemma gysinLeftPoly_mul_eq_zero {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) {p : MvPolynomial (M ↾ (G : Set α)).ProperFlat ℝ}
    (hp : p ∈ chowIdeal ℝ (M ↾ (G : Set α))) :
    gysinLeftPoly G p * chowFlatClass ℝ M G = 0 := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ↾ (G : Set α)).ProperFlat
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add, add_mul]
  have hu0 : gysinLeftPoly G u * chowFlatClass ℝ M G = 0 := Submodule.span_induction
    (fun _ ⟨K₁, K₂, hinc, hEq⟩ ↦ by
      rw [hEq, map_mul, gysinLeftPoly, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ (M := M)
          ⟨fun hle ↦ hinc.1 hle, fun hle ↦ hinc.2 hle⟩, zero_mul])
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, add_mul, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [smul_eq_mul, map_mul, mul_assoc, hx, mul_zero]) hu
  have hinc_eq : ∀ e ∈ (G : Set α),
      gysinLeftPoly G (chowIncidenceForm ℝ (M ↾ (G : Set α)) e) * chowFlatClass ℝ M G =
      chowBetaClass ℝ M e * chowFlatClass ℝ M G -
        (chowFlatClass ℝ M G * chowFlatClass ℝ M G +
          ∑ F : M.ProperFlat with G < F, chowFlatClass ℝ M F * chowFlatClass ℝ M G) := by
    intro e heG
    rw [chowBetaClass_def, chowIncidenceForm_eq_sum, chowIncidenceForm_eq_sum,
      map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [← chowFlatClass_def]
    have hsplit : ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α),
        chowFlatClass ℝ M F * chowFlatClass ℝ M G =
        (∑ F : M.ProperFlat with e ∈ (F.carrier : Set α) ∧ F < G,
          chowFlatClass ℝ M F * chowFlatClass ℝ M G) +
        (chowFlatClass ℝ M G * chowFlatClass ℝ M G +
          ∑ F : M.ProperFlat with G < F, chowFlatClass ℝ M F * chowFlatClass ℝ M G) := by
      have hGsum : chowFlatClass ℝ M G * chowFlatClass ℝ M G =
          ∑ F : M.ProperFlat, if F = G then chowFlatClass ℝ M F * chowFlatClass ℝ M G else 0 := by
        simp
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, hGsum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      by_cases hlt : F < G
      · simp [hlt, hlt.ne, not_lt_of_gt hlt]
      · by_cases hEq : F = G
        · subst hEq; have heG' : e ∈ F := heG; simp [heG']
        · by_cases hgt : G < F
          · have heF : e ∈ F := hgt.le heG
            simp [heF, hlt, hEq, hgt]
          · have hzero : chowFlatClass ℝ M F * chowFlatClass ℝ M G = 0 :=
              chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ
                ⟨fun hle ↦ (eq_or_lt_of_le hle).elim hEq hlt,
                 fun hle ↦ (eq_or_lt_of_le hle).elim (Ne.symm hEq) hgt⟩
            simp [hlt, hEq, hgt, hzero]
    have hbij : ∑ K : (M ↾ (G : Set α)).ProperFlat with e ∈ (K.carrier : Set α),
        gysinLeftPoly G (MvPolynomial.X K) * chowFlatClass ℝ M G =
        ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α) ∧ F < G,
          chowFlatClass ℝ M F * chowFlatClass ℝ M G :=
      Finset.sum_bij (fun K _ ↦ G.restrictEmb K)
        (fun K hK ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hK).2, G.restrictEmb_lt K⟩)
        (fun _ _ _ _ h ↦ ProperFlat.restrictEmb_injective G h)
        (fun F hF ↦ ⟨ProperFlat.restrictOfLt (Finset.mem_filter.mp hF).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩, by simp⟩)
        (fun K _ ↦ by simp [gysinLeftPoly])
    rw [hbij, hsplit]; abel
  have hv0 : gysinLeftPoly G v * chowFlatClass ℝ M G = 0 := Submodule.span_induction
    (fun _ ⟨e₁, he₁, e₂, he₂, hEq⟩ ↦ by
      have he₁G : e₁ ∈ (G : Set α) := by simpa [restrict_ground_eq] using he₁.1
      have he₂G : e₂ ∈ (G : Set α) := by simpa [restrict_ground_eq] using he₂.1
      rw [hEq, map_sub, sub_mul, hinc_eq e₁ he₁G, hinc_eq e₂ he₂G,
        chowBetaClass_eq_of_mem_sdiff_loops ℝ
          (mem_sdiff_loops_of_loopless (G.subset_ground he₁G))
          (mem_sdiff_loops_of_loopless (G.subset_ground he₂G)), sub_self])
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, add_mul, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [smul_eq_mul, map_mul, mul_assoc, hx, mul_zero]) hv
  rw [hu0, hv0, add_zero]

private lemma gysinRightPoly_mul_eq_zero {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) {q : MvPolynomial (M ／ (G : Set α)).ProperFlat ℝ}
    (hq : q ∈ chowIdeal ℝ (M ／ (G : Set α))) :
    gysinRightPoly G q * chowFlatClass ℝ M G = 0 := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ／ (G : Set α)).ProperFlat
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hq
  rw [map_add, add_mul]
  have hu0 : gysinRightPoly G u * chowFlatClass ℝ M G = 0 := Submodule.span_induction
    (fun _ ⟨K₁, K₂, hinc, hEq⟩ ↦ by
      rw [hEq, map_mul, gysinRightPoly, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ (M := M)
          ⟨fun hle ↦ hinc.1 ((ProperFlat.contractEmb_le_iff G).mp hle),
           fun hle ↦ hinc.2 ((ProperFlat.contractEmb_le_iff G).mp hle)⟩, zero_mul])
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, add_mul, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [smul_eq_mul, map_mul, mul_assoc, hx, mul_zero]) hu
  have hinc_eq : ∀ e ∈ M.E \ (G : Set α),
      gysinRightPoly G (chowIncidenceForm ℝ (M ／ (G : Set α)) e) * chowFlatClass ℝ M G =
      chowBetaClass ℝ M e * chowFlatClass ℝ M G := by
    intro e he
    rw [chowBetaClass_def, chowIncidenceForm_eq_sum, chowIncidenceForm_eq_sum,
      map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [← chowFlatClass_def]
    have hfilt : ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α),
        chowFlatClass ℝ M F * chowFlatClass ℝ M G =
        ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α) ∧ G < F,
          chowFlatClass ℝ M F * chowFlatClass ℝ M G := by
      symm
      refine Finset.sum_subset (fun F hF ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩) fun F hF hnot ↦ ?_
      have heF : e ∈ (F.carrier : Set α) := (Finset.mem_filter.mp hF).2
      have hngt : ¬ G < F := fun hgt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF, hgt⟩)
      have hnle : ¬ F ≤ G := fun hle ↦ he.2 (hle heF)
      exact chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ
        ⟨hnle, fun hle ↦ (eq_or_lt_of_le hle).elim (fun hEq ↦ hnle hEq.ge) hngt⟩
    rw [hfilt]
    exact Finset.sum_bij (fun K _ ↦ G.contractEmb K)
      (fun K hK ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hK).2, G.lt_contractEmb K⟩)
      (fun _ _ _ _ h ↦ ProperFlat.contractEmb_injective G h)
      (fun F hF ↦ ⟨ProperFlat.contractOfGt (Finset.mem_filter.mp hF).2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1, he.2⟩, by simp⟩)
      (fun K _ ↦ by simp [gysinRightPoly])
  have hv0 : gysinRightPoly G v * chowFlatClass ℝ M G = 0 := Submodule.span_induction
    (fun _ ⟨e₁, he₁, e₂, he₂, hEq⟩ ↦ by
      have he₁' : e₁ ∈ M.E \ (G : Set α) := by simpa [contract_ground] using he₁.1
      have he₂' : e₂ ∈ M.E \ (G : Set α) := by simpa [contract_ground] using he₂.1
      rw [hEq, map_sub, sub_mul, hinc_eq e₁ he₁', hinc_eq e₂ he₂',
        chowBetaClass_eq_of_mem_sdiff_loops ℝ
          (mem_sdiff_loops_of_loopless he₁'.1) (mem_sdiff_loops_of_loopless he₂'.1), sub_self])
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, add_mul, hx, hy, add_zero])
    (fun a _ _ hx ↦ by rw [smul_eq_mul, map_mul, mul_assoc, hx, mul_zero]) hv
  rw [hu0, hv0, add_zero]

/-- **Gysin Pushforward Map** `ChowRing ℝ (M ↾ G) ⊗[ℝ] ChowRing ℝ (M ／ G) →ₗ[ℝ] ChowRing ℝ M`. -/
noncomputable def chowGysinMap {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat) :
    ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α)) →ₗ[ℝ] ChowRing ℝ M :=
  let liftR (p : MvPolynomial (M ↾ (G : Set α)).ProperFlat ℝ) :
      ChowRing ℝ (M ／ (G : Set α)) →ₗ[ℝ] ChowRing ℝ M :=
    { toFun := Quot.lift (fun q ↦ gysinLeftPoly G p * gysinRightPoly G q * chowFlatClass ℝ M G)
        fun q₁ q₂ hrel ↦ by
          have hmem : q₁ - q₂ ∈ chowIdeal ℝ (M ／ (G : Set α)) :=
            (Submodule.quotientRel_def (chowIdeal ℝ (M ／ (G : Set α)))).mp hrel
          have h0 := gysinRightPoly_mul_eq_zero G hmem
          have h1 : gysinLeftPoly G p * (gysinRightPoly G q₁ * chowFlatClass ℝ M G) -
              gysinLeftPoly G p * (gysinRightPoly G q₂ * chowFlatClass ℝ M G) = 0 := by
            rw [← mul_sub, ← sub_mul, ← map_sub, h0, mul_zero]
          have h2 := sub_eq_zero.mp h1
          simpa only [mul_assoc] using h2
      map_add' := fun x y ↦ Quot.inductionOn x fun q₁ ↦ Quot.inductionOn y fun q₂ ↦ by
        change gysinLeftPoly G p * gysinRightPoly G (q₁ + q₂) * chowFlatClass ℝ M G = _
        rw [map_add]; ring
      map_smul' := fun r x ↦ Quot.inductionOn x fun q ↦ by
        change gysinLeftPoly G p * gysinRightPoly G (r • q) * chowFlatClass ℝ M G = _
        rw [map_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  let liftLR : ChowRing ℝ (M ↾ (G : Set α)) →ₗ[ℝ]
      (ChowRing ℝ (M ／ (G : Set α)) →ₗ[ℝ] ChowRing ℝ M) :=
    { toFun := Quot.lift liftR fun p₁ p₂ hrel ↦ LinearMap.ext fun y ↦ Quot.inductionOn y fun q ↦ by
        have hmem : p₁ - p₂ ∈ chowIdeal ℝ (M ↾ (G : Set α)) :=
          (Submodule.quotientRel_def (chowIdeal ℝ (M ↾ (G : Set α)))).mp hrel
        have h0 := gysinLeftPoly_mul_eq_zero G hmem
        change gysinLeftPoly G p₁ * gysinRightPoly G q * chowFlatClass ℝ M G =
          gysinLeftPoly G p₂ * gysinRightPoly G q * chowFlatClass ℝ M G
        have h1 : (gysinLeftPoly G p₁ * chowFlatClass ℝ M G -
            gysinLeftPoly G p₂ * chowFlatClass ℝ M G) * gysinRightPoly G q = 0 := by
          rw [← sub_mul, ← map_sub, h0, zero_mul]
        exact sub_eq_zero.mp (by linear_combination h1)
      map_add' := fun x y ↦ Quot.inductionOn x fun p₁ ↦ Quot.inductionOn y fun p₂ ↦
        LinearMap.ext fun z ↦ Quot.inductionOn z fun q ↦ by
          change gysinLeftPoly G (p₁ + p₂) * gysinRightPoly G q * chowFlatClass ℝ M G =
            gysinLeftPoly G p₁ * gysinRightPoly G q * chowFlatClass ℝ M G +
            gysinLeftPoly G p₂ * gysinRightPoly G q * chowFlatClass ℝ M G
          rw [map_add]; ring
      map_smul' := fun r x ↦ Quot.inductionOn x fun p ↦
        LinearMap.ext fun z ↦ Quot.inductionOn z fun q ↦ by
          change gysinLeftPoly G (r • p) * gysinRightPoly G q * chowFlatClass ℝ M G =
            r • (gysinLeftPoly G p * gysinRightPoly G q * chowFlatClass ℝ M G)
          rw [map_smul, smul_mul_assoc, smul_mul_assoc] }
  TensorProduct.lift liftLR

private lemma chowGysinMap_mk_tmul_mk {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat)
    (p : MvPolynomial (M ↾ (G : Set α)).ProperFlat ℝ)
    (q : MvPolynomial (M ／ (G : Set α)).ProperFlat ℝ) :
    chowGysinMap G (Ideal.Quotient.mk (chowIdeal ℝ (M ↾ (G : Set α))) p ⊗ₜ[ℝ]
        Ideal.Quotient.mk (chowIdeal ℝ (M ／ (G : Set α))) q) =
      gysinLeftPoly G p * gysinRightPoly G q * chowFlatClass ℝ M G := rfl

@[simp] lemma chowGysinMap_one_tmul_one {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat) :
    chowGysinMap G ((1 : ChowRing ℝ (M ↾ (G : Set α))) ⊗ₜ[ℝ]
      (1 : ChowRing ℝ (M ／ (G : Set α)))) = chowFlatClass ℝ M G := by
  change gysinLeftPoly G 1 * gysinRightPoly G 1 * chowFlatClass ℝ M G = _
  simp [map_one]

lemma chowGysinMap_flagMonomial_tmul {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat)
    (s₁ : Finset (M ↾ (G : Set α)).ProperFlat) (s₂ : Finset (M ／ (G : Set α)).ProperFlat) :
    chowGysinMap G (chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ]
        chowFlagMonomial ℝ (M ／ (G : Set α)) s₂) =
      (∏ K ∈ s₁, chowFlatClass ℝ M (G.restrictEmb K)) *
        (∏ K ∈ s₂, chowFlatClass ℝ M (G.contractEmb K)) * chowFlatClass ℝ M G := by
  have h1 : chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ =
      Ideal.Quotient.mk (chowIdeal ℝ (M ↾ (G : Set α))) (∏ K ∈ s₁, MvPolynomial.X K) := by
    simp [chowFlagMonomial_def, chowFlatClass_def]
  have h2 : chowFlagMonomial ℝ (M ／ (G : Set α)) s₂ =
      Ideal.Quotient.mk (chowIdeal ℝ (M ／ (G : Set α))) (∏ K ∈ s₂, MvPolynomial.X K) := by
    simp [chowFlagMonomial_def, chowFlatClass_def]
  rw [h1, h2, chowGysinMap_mk_tmul_mk, map_prod, map_prod]
  simp [gysinLeftPoly, gysinRightPoly]

/-- `chowGysinMap G` shifts degree by `+1`: `tensorPiece k → chowPiece (k + 1)`. -/
lemma chowGysinMap_mem_chowPiece {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat)
    {k : ℕ} {z : ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α))}
    (hz : z ∈ tensorPiece (chowPiece ℝ (M ↾ (G : Set α)))
      (chowPiece ℝ (M ／ (G : Set α))) k) :
    chowGysinMap G z ∈ chowPiece ℝ M (k + 1) := by
  have hp1 : ∀ s₁ : Finset (M ↾ (G : Set α)).ProperFlat,
      (∏ K ∈ s₁, chowFlatClass ℝ M (G.restrictEmb K)) ∈ chowPiece ℝ M s₁.card := fun s₁ ↦ by
    induction s₁ using Finset.cons_induction with
    | empty => simpa using SetLike.GradedOne.one_mem
    | cons K t hKt ih =>
      rw [Finset.prod_cons, Finset.card_cons]
      have h := SetLike.GradedMul.mul_mem
        (chowFlatClass_mem_chowPiece_one ℝ M (G.restrictEmb K)) ih
      rwa [add_comm] at h
  have hp2 : ∀ s₂ : Finset (M ／ (G : Set α)).ProperFlat,
      (∏ K ∈ s₂, chowFlatClass ℝ M (G.contractEmb K)) ∈ chowPiece ℝ M s₂.card := fun s₂ ↦ by
    induction s₂ using Finset.cons_induction with
    | empty => simpa using SetLike.GradedOne.one_mem
    | cons K t hKt ih =>
      rw [Finset.prod_cons, Finset.card_cons]
      have h := SetLike.GradedMul.mul_mem
        (chowFlatClass_mem_chowPiece_one ℝ M (G.contractEmb K)) ih
      rwa [add_comm] at h
  refine Submodule.span_induction
    (p := fun u _ ↦ chowGysinMap G u ∈ chowPiece ℝ M (k + 1))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hz
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  rw [chowPiece_eq_span_flagMonomials] at ha hb
  refine Submodule.span_induction
    (p := fun u _ ↦ chowGysinMap G (u ⊗ₜ[ℝ] b) ∈ chowPiece ℝ M (k + 1))
    ?_ (by rw [TensorProduct.zero_tmul, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by
      rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h₁ ↦ by
      rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ r h₁) ha
  rintro _ ⟨s₁, _, rfl, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ chowGysinMap G (chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ] v) ∈
      chowPiece ℝ M (k + 1))
    ?_ (by rw [TensorProduct.tmul_zero, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by
      rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h₁ ↦ by
      rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ r h₁) hb
  rintro _ ⟨s₂, _, rfl, rfl⟩
  rw [chowGysinMap_flagMonomial_tmul]
  have h := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (hp1 s₁) (hp2 s₂))
    (chowFlatClass_mem_chowPiece_one ℝ M G)
  rwa [hij] at h

/-- Self-intersection formula:
`x_G * x_G = chowGysinMap G (-(β_{M ↾ G} ⊗ₜ 1) - (1 ⊗ₜ α_{M ／ G}))`. -/
lemma chowFlatClass_mul_self {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat) :
    chowFlatClass ℝ M G * chowFlatClass ℝ M G =
      chowGysinMap G (-(bergmanBetaClass ℝ (M ↾ (G : Set α)) ⊗ₜ[ℝ] 1) -
        (1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (G : Set α)))) := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ↾ (G : Set α)).ProperFlat
  let _ := Fintype.ofFinite (M ／ (G : Set α)).ProperFlat
  obtain ⟨a, haG, ha⟩ := G.exists_mem_sdiff_loops
  obtain ⟨b, hbE, hbG⟩ := exists_of_ssubset G.lt_top
  have hb : b ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless hbE
  have ha1 : a ∈ (M ↾ (G : Set α)).E \ (M ↾ (G : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [restrict_ground_eq] using haG)
  have hb2 : b ∈ (M ／ (G : Set α)).E \ (M ／ (G : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [contract_ground] using ⟨hbE, hbG⟩)
  rw [← chowBetaClass_eq_bergmanBetaClass ℝ ha1, ← chowAlphaClass_eq_bergmanAlphaClass ℝ hb2,
    map_sub, map_neg, chowBetaClass_def, chowAlphaClass_def,
    show (1 : ChowRing ℝ (M ／ (G : Set α))) = Ideal.Quotient.mk _ 1 from rfl,
    show (1 : ChowRing ℝ (M ↾ (G : Set α))) = Ideal.Quotient.mk _ 1 from rfl,
    chowGysinMap_mk_tmul_mk, chowGysinMap_mk_tmul_mk, map_one, map_one, mul_one, one_mul]
  have hrel : (chowBetaClass ℝ M a - chowBetaClass ℝ M b) * chowFlatClass ℝ M G = 0 := by
    rw [chowBetaClass_eq_of_mem_sdiff_loops ℝ ha hb, sub_self, zero_mul]
  have hlhs : (chowBetaClass ℝ M a - chowBetaClass ℝ M b) * chowFlatClass ℝ M G =
      chowFlatClass ℝ M G * chowFlatClass ℝ M G +
        gysinLeftPoly G (chowIncidenceForm ℝ (M ↾ (G : Set α)) a) * chowFlatClass ℝ M G +
        gysinRightPoly G (chowComplForm ℝ (M ／ (G : Set α)) b) * chowFlatClass ℝ M G := by
    rw [chowBetaClass_def, chowBetaClass_def, chowIncidenceForm_eq_sum, chowIncidenceForm_eq_sum,
      chowIncidenceForm_eq_sum, chowComplForm_eq_sum, map_sum, map_sum, map_sum, map_sum,
      sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [← chowFlatClass_def]
    have hL : ∑ K : (M ↾ (G : Set α)).ProperFlat with a ∈ (K.carrier : Set α),
        gysinLeftPoly G (MvPolynomial.X K) * chowFlatClass ℝ M G =
        ∑ F : M.ProperFlat with a ∈ (F.carrier : Set α) ∧ F < G,
          chowFlatClass ℝ M F * chowFlatClass ℝ M G :=
      Finset.sum_bij (fun K _ ↦ G.restrictEmb K)
        (fun K hK ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hK).2, G.restrictEmb_lt K⟩)
        (fun _ _ _ _ h ↦ ProperFlat.restrictEmb_injective G h)
        (fun F hF ↦ ⟨ProperFlat.restrictOfLt (Finset.mem_filter.mp hF).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩, by simp⟩)
        (fun K _ ↦ by simp [gysinLeftPoly])
    have hR : ∑ K : (M ／ (G : Set α)).ProperFlat with b ∉ (K.carrier : Set α),
        gysinRightPoly G (MvPolynomial.X K) * chowFlatClass ℝ M G =
        ∑ F : M.ProperFlat with b ∉ (F.carrier : Set α) ∧ G < F,
          chowFlatClass ℝ M F * chowFlatClass ℝ M G :=
      Finset.sum_bij (fun K _ ↦ G.contractEmb K)
        (fun K hK ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun hmem ↦ hmem.elim (Finset.mem_filter.mp hK).2 hbG,
            G.lt_contractEmb K⟩)
        (fun _ _ _ _ h ↦ ProperFlat.contractEmb_injective G h)
        (fun F hF ↦ ⟨ProperFlat.contractOfGt (Finset.mem_filter.mp hF).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hF).2.1 h.1⟩,
          by simp⟩)
        (fun K _ ↦ by simp [gysinRightPoly])
    rw [hL, hR]
    have hGsum : chowFlatClass ℝ M G * chowFlatClass ℝ M G =
        ∑ F : M.ProperFlat, if F = G then chowFlatClass ℝ M F * chowFlatClass ℝ M G else 0 := by
      simp
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, hGsum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    by_cases hlt : F < G
    · have hbF : b ∉ F := fun h ↦ hbG (hlt.le h)
      simp [hlt, hlt.ne, not_lt_of_gt hlt, hbF]
    · by_cases hEq : F = G
      · subst hEq
        have haG' : a ∈ F := haG
        have hbG' : b ∉ F := hbG
        simp [haG', hbG']
      · by_cases hgt : G < F
        · have haF : a ∈ F := hgt.le haG
          by_cases hbF : b ∈ F <;> simp [haF, hbF, hlt, hEq, hgt]
        · have h0 : chowFlatClass ℝ M F * chowFlatClass ℝ M G = 0 :=
            chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ
              ⟨fun hle ↦ (eq_or_lt_of_le hle).elim hEq hlt,
               fun hle ↦ (eq_or_lt_of_le hle).elim (Ne.symm hEq) hgt⟩
          simp [hlt, hEq, hgt, h0]
  rw [hlhs] at hrel
  linear_combination hrel

/-- **Projection Formula**: `a * chowGysinMap G z = chowGysinMap G (chowDivisorMap G a * z)`. -/
theorem mul_chowGysinMap {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat)
    (a : ChowRing ℝ M)
    (z : ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α))) :
    a * chowGysinMap G z = chowGysinMap G (chowDivisorMap G a * z) := by
  have hgen : ∀ (F : M.ProperFlat) (w : ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ]
      ChowRing ℝ (M ／ (G : Set α))),
      chowFlatClass ℝ M F * chowGysinMap G w =
        chowGysinMap G (chowDivisorMap G (chowFlatClass ℝ M F) * w) := by
    intro F w
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | tmul x y =>
      refine Quot.inductionOn x fun p ↦ Quot.inductionOn y fun q ↦ ?_
      change chowFlatClass ℝ M F *
          chowGysinMap G (Ideal.Quotient.mk _ p ⊗ₜ[ℝ] Ideal.Quotient.mk _ q) =
        chowGysinMap G (chowDivisorMap G (chowFlatClass ℝ M F) *
          (Ideal.Quotient.mk _ p ⊗ₜ[ℝ] Ideal.Quotient.mk _ q))
      by_cases hlt : F < G
      · rw [chowDivisorMap_chowFlatClass_of_lt hlt,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, chowFlatClass_def, chowFlatClass_def,
          ← map_mul, chowGysinMap_mk_tmul_mk, chowGysinMap_mk_tmul_mk, map_mul]
        simp [gysinLeftPoly, chowFlatClass_def, mul_assoc]
      · by_cases hgt : G < F
        · rw [chowDivisorMap_chowFlatClass_of_gt hgt,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, chowFlatClass_def, chowFlatClass_def,
            ← map_mul, chowGysinMap_mk_tmul_mk, chowGysinMap_mk_tmul_mk, map_mul]
          simp only [gysinRightPoly, MvPolynomial.aeval_X, ProperFlat.contractEmb_contractOfGt,
            chowFlatClass_def]
          ring
        · by_cases hEq : F = G
          · rcases hEq with rfl
            rw [chowDivisorMap_chowFlatClass_self]
            have hself := chowFlatClass_mul_self F
            obtain ⟨a₀, ha₀G, ha₀⟩ := F.exists_mem_sdiff_loops
            obtain ⟨b₀, hb₀E, hb₀G⟩ := exists_of_ssubset F.lt_top
            have ha1 : a₀ ∈ (M ↾ (F : Set α)).E \ (M ↾ (F : Set α)).loops :=
              mem_sdiff_loops_of_loopless (by simpa [restrict_ground_eq] using ha₀G)
            have hb2 : b₀ ∈ (M ／ (F : Set α)).E \ (M ／ (F : Set α)).loops :=
              mem_sdiff_loops_of_loopless (by simpa [contract_ground] using ⟨hb₀E, hb₀G⟩)
            rw [← chowBetaClass_eq_bergmanBetaClass ℝ ha1,
              ← chowAlphaClass_eq_bergmanAlphaClass ℝ hb2,
              chowBetaClass_def, chowAlphaClass_def] at hself ⊢
            rw [sub_mul, neg_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul, ← map_mul,
              map_sub, map_neg, chowGysinMap_mk_tmul_mk, chowGysinMap_mk_tmul_mk,
              chowGysinMap_mk_tmul_mk, map_mul, map_mul]
            rw [map_sub, map_neg,
              show (1 : ChowRing ℝ (M ／ (F : Set α))) = Ideal.Quotient.mk _ 1 from rfl,
              show (1 : ChowRing ℝ (M ↾ (F : Set α))) = Ideal.Quotient.mk _ 1 from rfl,
              chowGysinMap_mk_tmul_mk, chowGysinMap_mk_tmul_mk,
              map_one, map_one, mul_one, one_mul] at hself
            calc chowFlatClass ℝ M F *
                  (gysinLeftPoly F p * gysinRightPoly F q * chowFlatClass ℝ M F)
                = gysinLeftPoly F p * gysinRightPoly F q *
                    (chowFlatClass ℝ M F * chowFlatClass ℝ M F) := by ring
              _ = gysinLeftPoly F p * gysinRightPoly F q *
                    (-(gysinLeftPoly F (chowIncidenceForm ℝ (M ↾ (F : Set α)) a₀) *
                        chowFlatClass ℝ M F) -
                      gysinRightPoly F (chowComplForm ℝ (M ／ (F : Set α)) b₀) *
                        chowFlatClass ℝ M F) := by rw [hself]
              _ = _ := by ring
          · have hinc : AreIncomparableFlats F G :=
              ⟨fun hle ↦ (eq_or_lt_of_le hle).elim hEq hlt,
               fun hle ↦ (eq_or_lt_of_le hle).elim (Ne.symm hEq) hgt⟩
            rw [chowDivisorMap_chowFlatClass_of_incomp hinc, zero_mul, map_zero,
              chowGysinMap_mk_tmul_mk]
            calc chowFlatClass ℝ M F *
                  (gysinLeftPoly G p * gysinRightPoly G q * chowFlatClass ℝ M G)
                = gysinLeftPoly G p * gysinRightPoly G q *
                    (chowFlatClass ℝ M F * chowFlatClass ℝ M G) := by ring
              _ = 0 := by rw [chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ hinc, mul_zero]
  refine Quot.inductionOn a fun r ↦ ?_
  change Ideal.Quotient.mk (chowIdeal ℝ M) r * chowGysinMap G z =
    chowGysinMap G (chowDivisorMap G (Ideal.Quotient.mk (chowIdeal ℝ M) r) * z)
  induction r using MvPolynomial.induction_on generalizing z with
  | C c =>
    change algebraMap ℝ (ChowRing ℝ M) c * chowGysinMap G z =
      chowGysinMap G (chowDivisorMap G (algebraMap ℝ (ChowRing ℝ M) c) * z)
    rw [AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | add r₁ r₂ h₁ h₂ =>
    rw [map_add, add_mul, map_add, add_mul, map_add, h₁, h₂]
  | mul_X r F hr =>
    rw [map_mul, ← chowFlatClass_def, mul_assoc, hgen F z, hr, map_mul (chowDivisorMap G),
      mul_assoc]

end DivisorAndGysin

end Matroid
