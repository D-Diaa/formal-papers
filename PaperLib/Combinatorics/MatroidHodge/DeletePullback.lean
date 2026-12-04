module

public import PaperLib.Combinatorics.MatroidHodge.ChowDegree
public import PaperLib.Combinatorics.MatroidHodge.ProjectiveBundle
public import PaperLib.Combinatorics.MatroidHodge.SubmodCone
public import PaperLib.Combinatorics.MatroidHodge.TruncPolyTensor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Deletion Pullback and Coloop Projective Bundle for Matroid Chow Rings

Constructs the deletion pullback `chowDeletePullback M i` from `ChowRing ℝ (M ＼ {i})` to
`ChowRing ℝ M` and the coloop projective-bundle map `chowColoopLift`, proving degree preservation
for non-coloops, vanishing for coloops, and exact degree compatibility for the coloop projective
bundle.
-/

@[expose] public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

/-! ### 1. Transport, Deletion/Coloop Combinatorics, and Canonical Flat Maps -/

section DeletionCombinatorics
variable {α : Type*}

/-- Transport `ChowRing ℝ M₁ ≃ₐ[ℝ] ChowRing ℝ M₂` along `M₁ = M₂`. -/
noncomputable def chowRingEquivOfEq {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (h : M₁ = M₂) : ChowRing ℝ M₁ ≃ₐ[ℝ] ChowRing ℝ M₂ := by
  subst h; exact AlgEquiv.refl

@[simp]
lemma chowRingEquivOfEq_rfl (M : Matroid α) [M.Finite] (x : ChowRing ℝ M) :
    chowRingEquivOfEq (rfl : M = M) x = x := rfl

lemma chowRingEquivOfEq_mem_chowPiece {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (h : M₁ = M₂) {k : ℕ} {x : ChowRing ℝ M₁} (hx : x ∈ chowPiece ℝ M₁ k) :
    chowRingEquivOfEq h x ∈ chowPiece ℝ M₂ k := by
  subst h; exact hx

lemma chowRingEquivOfEq_bergmanBeta {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (h : M₁ = M₂) :
    chowRingEquivOfEq h (bergmanBetaClass ℝ M₁) = bergmanBetaClass ℝ M₂ := by
  subst h; rfl

lemma chowDegFull_chowRingEquivOfEq {M₁ M₂ : Matroid α} [M₁.Finite] [M₁.Loopless]
    [M₂.Finite] [M₂.Loopless] (h : M₁ = M₂) {d : ℕ} (hd₁ : M₁.rank = d + 1)
    (hd₂ : M₂.rank = d + 1) (x : ChowRing ℝ M₁) :
    chowDegFull M₂ hd₂ (chowRingEquivOfEq h x) = chowDegFull M₁ hd₁ x := by
  subst h; rfl

/-- Deleting a single element from a finite matroid yields a finite matroid. -/
instance deleteSingle_finite (M : Matroid α) [M.Finite] (i : α) :
    (M ＼ ({i} : Set α)).Finite :=
  ⟨by rw [delete_ground]; exact M.ground_finite.subset Set.sdiff_subset⟩

/-- Deleting a single element from a loopless matroid yields a loopless matroid. -/
instance deleteSingle_loopless (M : Matroid α) [M.Loopless] (i : α) :
    (M ＼ ({i} : Set α)).Loopless :=
  restrict_loopless M Set.sdiff_subset

/-- Flats of `M ＼ {i}` are subsets `G ⊆ M.E \ {i}` with `M.closure G \ {i} = G`. -/
lemma deleteSingle_isFlat_iff (M : Matroid α) (i : α) {G : Set α} :
    (M ＼ ({i} : Set α)).IsFlat G ↔ G ⊆ M.E \ {i} ∧ M.closure G \ {i} = G := by
  refine ⟨fun hG ↦ ?_, fun ⟨hsub, hcl⟩ ↦ ?_⟩
  · have hsub : G ⊆ M.E \ {i} := by simpa [delete_ground] using hG.subset_ground
    have hdisj : Disjoint G ({i} : Set α) :=
      Set.disjoint_singleton_right.mpr fun hi ↦ (hsub hi).2 rfl
    refine ⟨hsub, ?_⟩
    have hc := hG.closure
    rwa [delete_closure_eq_of_disjoint M hdisj] at hc
  · have hdisj : Disjoint G ({i} : Set α) :=
      Set.disjoint_singleton_right.mpr fun hi ↦ (hsub hi).2 rfl
    rw [isFlat_iff_closure_eq, delete_closure_eq_of_disjoint M hdisj, hcl]

/-- Deleting `{i}` from any flat `F` of `M` yields a flat of `M ＼ {i}`. -/
lemma deleteSingle_isFlat_sdiff (M : Matroid α) (i : α) {F : Set α} (hF : M.IsFlat F) :
    (M ＼ ({i} : Set α)).IsFlat (F \ {i}) := by
  rw [deleteSingle_isFlat_iff]
  refine ⟨sdiff_subset_sdiff_left hF.subset_ground, Subset.antisymm ?_ ?_⟩
  · exact sdiff_subset_sdiff_left ((M.closure_subset_closure Set.sdiff_subset).trans hF.closure.le)
  · intro x hx
    exact ⟨M.subset_closure (F \ {i}) (Set.sdiff_subset.trans hF.subset_ground) hx, hx.2⟩

/-- Rank of a subset `X ⊆ M.E \ {i}` in `M ＼ {i}` equals its rank in `M`. -/
lemma deleteSingle_rk_eq (M : Matroid α) (i : α) {X : Set α} (hX : X ⊆ M.E \ {i}) :
    (M ＼ ({i} : Set α)).rk X = M.rk X := by
  rw [delete_eq_restrict, restrict_rk_eq M hX]

/-- Deleting a non-coloop preserves the matroid rank. -/
lemma deleteSingle_rank_of_not_isColoop (M : Matroid α) {i : α}
    (hnc : ¬ M.IsColoop i) : (M ＼ ({i} : Set α)).rank = M.rank := by
  have hcl : M.closure (M.E \ {i}) = M.E := by
    by_contra hne; exact hnc (isColoop_iff_sdiff_closure.mpr hne)
  rw [← rk_ground, delete_ground, deleteSingle_rk_eq M i Subset.rfl, ← rk_closure_eq, hcl,
    rk_ground]

/-- Deleting a coloop drops the matroid rank by `1`. -/
lemma deleteSingle_rank_of_isColoop (M : Matroid α) [M.Finite] {i : α}
    (hc : M.IsColoop i) : (M ＼ ({i} : Set α)).rank + 1 = M.rank := by
  have hiE : i ∈ M.E := hc.mem_ground
  have hnotcl : i ∉ M.closure (M.E \ {i}) :=
    (isColoop_iff_notMem_closure_compl hiE).mp hc
  have hins : insert i (M.E \ {i}) = M.E := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.elim (· ▸ hiE) And.left, fun hx ↦ ?_⟩
    by_cases hxi : x = i
    · exact Or.inl hxi
    · exact Or.inr ⟨hx, hxi⟩
  have heRk : M.eRk M.E = M.eRk (M.E \ {i}) + 1 := by
    have h := M.eRk_insert_eq_add_one (X := M.E \ {i}) ⟨hiE, hnotcl⟩
    rwa [hins] at h
  have h1 : M.rk M.E = M.rk (M.E \ {i}) + 1 := by
    rwa [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _),
      ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at heRk
  rw [← rk_ground, delete_ground, deleteSingle_rk_eq M i Subset.rfl, ← rk_ground, h1]

/-- For a coloop `i` with `(M.E \ {i}).Nonempty`, the hyperplane `M.E \ {i}` is a proper flat. -/
def coloopHyperplane {M : Matroid α} [M.Loopless] {i : α} (hc : M.IsColoop i)
    (hHne : (M.E \ {i}).Nonempty) : M.ProperFlat where
  carrier :=
    { carrier := M.E \ {i}
      isFlat := by
        have hnotcl : i ∉ M.closure (M.E \ {i}) :=
          (isColoop_iff_notMem_closure_compl hc.mem_ground).mp hc
        rw [isFlat_iff_closure_eq]
        refine Subset.antisymm (fun x hx ↦ ⟨M.closure_subset_ground _ hx, fun hxi ↦ ?_⟩)
          (M.subset_closure _ Set.sdiff_subset)
        exact hnotcl (hxi ▸ hx) }
  bot_lt := by
    obtain ⟨a, ha⟩ := hHne
    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have h1 : (M.E \ {i}) = ∅ := by
      have := congrArg (fun F : M.Flat ↦ (F : Set α)) hEq.symm
      simpa [Flat.coe_bot, loops_eq_empty] using this
    exact (h1 ▸ ha : a ∈ (∅ : Set α))
  lt_top := by
    refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    have h1 : (M.E \ {i}) = M.E := by
      have := congrArg (fun F : M.Flat ↦ (F : Set α)) hEq
      simpa [Flat.coe_top] using this
    exact ((h1.symm ▸ hc.mem_ground : i ∈ M.E \ {i}).2 rfl)

@[simp]
lemma coe_coloopHyperplane {M : Matroid α} [M.Loopless] {i : α} (hc : M.IsColoop i)
    (hHne : (M.E \ {i}).Nonempty) : (coloopHyperplane hc hHne : Set α) = M.E \ {i} := rfl

/-- Canonical equality `M ＼ {i} = M ↾ (coloopHyperplane hc hHne : Set α)`. -/
lemma deleteSingle_eq_restrict_coloopHyperplane {M : Matroid α} [M.Loopless] {i : α}
    (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty) :
    M ＼ ({i} : Set α) = M ↾ (coloopHyperplane hc hHne : Set α) := rfl

/-- Closure in `M` of any proper flat `G` of `M ＼ {i}` is a proper flat of `M`. -/
def closureProperFlat {M : Matroid α} [M.Loopless] (i : α)
    (G : (M ＼ ({i} : Set α)).ProperFlat) : M.ProperFlat where
  carrier := Flat.ofClosure M (G : Set α)
  bot_lt := by
    obtain ⟨a, haG, _⟩ := G.exists_mem_sdiff_loops
    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have h1 : M.closure (G : Set α) = ∅ := by
      have := congrArg (fun F : M.Flat ↦ (F : Set α)) hEq.symm
      simpa [Flat.coe_bot, loops_eq_empty] using this
    have haCl : a ∈ M.closure (G : Set α) := M.subset_closure (G : Set α)
      (G.subset_ground.trans (by rw [delete_ground]; exact Set.sdiff_subset)) haG
    exact (h1 ▸ haCl : a ∈ (∅ : Set α))
  lt_top := by
    obtain ⟨b, hbE', hbG⟩ := exists_of_ssubset G.lt_top
    rw [Flat.coe_top, delete_ground] at hbE'
    have hcl : M.closure (G : Set α) \ {i} = (G : Set α) :=
      ((deleteSingle_isFlat_iff M i).mp G.carrier.isFlat).2
    refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    have h1 : M.closure (G : Set α) = M.E := by
      have := congrArg (fun F : M.Flat ↦ (F : Set α)) hEq
      simpa [Flat.coe_top] using this
    have hb_mem : b ∈ M.closure (G : Set α) \ {i} := ⟨h1.symm ▸ hbE'.1, hbE'.2⟩
    exact hbG (hcl ▸ hb_mem)

@[simp]
lemma coe_closureProperFlat {M : Matroid α} [M.Loopless] (i : α)
    (G : (M ＼ ({i} : Set α)).ProperFlat) :
    (closureProperFlat i G : Set α) = M.closure (G : Set α) := rfl

lemma closureProperFlat_sdiff {M : Matroid α} [M.Loopless] (i : α)
    (G : (M ＼ ({i} : Set α)).ProperFlat) :
    (closureProperFlat i G : Set α) \ {i} = (G : Set α) :=
  ((deleteSingle_isFlat_iff M i).mp G.carrier.isFlat).2

lemma closureProperFlat_rk {M : Matroid α} [M.Loopless] (i : α)
    (G : (M ＼ ({i} : Set α)).ProperFlat) :
    M.rk (closureProperFlat i G : Set α) = (M ＼ ({i} : Set α)).rk (G : Set α) := by
  have hsub : (G : Set α) ⊆ M.E \ {i} := by simpa [delete_ground] using G.subset_ground
  rw [coe_closureProperFlat, rk_closure_eq, deleteSingle_rk_eq M i hsub]

/-- Every proper flat `F` of `M` satisfying `F \ {i} = G` equals either `M.closure G` or
`insert i G`. -/
lemma properFlat_sdiff_eq_iff {M : Matroid α} (i : α)
    (G : (M ＼ ({i} : Set α)).ProperFlat) (F : M.ProperFlat) :
    (F : Set α) \ {i} = (G : Set α) ↔
      (F : Set α) = M.closure (G : Set α) ∨ (F : Set α) = insert i (G : Set α) := by
  have hGsub : (G : Set α) ⊆ M.E \ {i} := by simpa [delete_ground] using G.subset_ground
  have hiG : i ∉ (G : Set α) := fun h ↦ (hGsub h).2 rfl
  have hcl : M.closure (G : Set α) \ {i} = (G : Set α) :=
    ((deleteSingle_isFlat_iff M i).mp G.carrier.isFlat).2
  refine ⟨fun hEq ↦ ?_, fun hOr ↦ ?_⟩
  · have hGF : (G : Set α) ⊆ (F : Set α) := hEq ▸ Set.sdiff_subset
    have hclF : M.closure (G : Set α) ⊆ (F : Set α) := by
      change M.closure (G : Set α) ⊆ F.carrier.carrier
      rw [← F.carrier.isFlat.closure]
      exact M.closure_subset_closure hGF
    by_cases hiF : i ∈ (F : Set α)
    · right; ext x
      simp only [Set.mem_insert_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (· ▸ hiF) (fun h ↦ hGF h)⟩
      by_cases hxi : x = i
      · exact Or.inl hxi
      · exact Or.inr (hEq ▸ ⟨hx, hxi⟩)
    · left; refine Subset.antisymm (fun x hx ↦ ?_) hclF
      have hxi : x ≠ i := fun h ↦ hiF (h ▸ hx)
      have hxG : x ∈ (G : Set α) := hEq ▸ ⟨hx, hxi⟩
      exact M.subset_closure (G : Set α) (hGsub.trans Set.sdiff_subset) hxG
  · rcases hOr with hF | hF
    · rw [hF, hcl]
    · rw [hF]; ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim (fun h ↦ absurd h hne) id,
        fun hx ↦ ⟨Or.inr hx, fun h ↦ hiG (h ▸ hx)⟩⟩

end DeletionCombinatorics

/-! ### 2. Deletion Pullback, Non-Coloop Degree Preservation, and Coloop Projective Bundle -/

section DeletionPullback
variable {α : Type*}

/-- Canonical graded `ℝ`-algebra pullback `π_i^*` from `ChowRing ℝ (M ＼ {i})` to
`ChowRing ℝ M`, sending `x_G ↦ ∑_{F \ {i} = G} x_F`. -/
noncomputable def chowDeletePullback (M : Matroid α) [M.Finite] [M.Loopless] (i : α) :
    ChowRing ℝ (M ＼ ({i} : Set α)) →ₐ[ℝ] ChowRing ℝ M := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ＼ ({i} : Set α)).ProperFlat
  let φ : MvPolynomial (M ＼ ({i} : Set α)).ProperFlat ℝ →ₐ[ℝ] ChowRing ℝ M :=
    MvPolynomial.aeval fun G ↦
      ∑ F ∈ Finset.univ.filter (fun F : M.ProperFlat ↦ (F : Set α) \ {i} = (G : Set α)),
        chowFlatClass ℝ M F
  refine Ideal.Quotient.liftₐ (chowIdeal ℝ (M ＼ ({i} : Set α))) φ ?_
  intro p hp
  rw [chowIdeal_def, Submodule.mem_sup] at hp
  obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hp
  rw [map_add]
  have h1 : φ p₁ = 0 := by
    refine Submodule.span_induction (p := fun q _ ↦ φ q = 0) ?_ (map_zero φ)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp₁
    rintro _ ⟨G₁, G₂, hinc, rfl⟩
    simp only [φ, map_mul, MvPolynomial.aeval_X, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun F₁ hF₁ ↦ Finset.sum_eq_zero fun F₂ hF₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hF₁).2
    have h2 := (Finset.mem_filter.mp hF₂).2
    refine chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ ⟨fun hle ↦ hinc.1 ?_,
      fun hle ↦ hinc.2 ?_⟩
    · change (G₁ : Set α) ⊆ (G₂ : Set α)
      rw [← h1, ← h2]; exact sdiff_subset_sdiff_left hle
    · change (G₂ : Set α) ⊆ (G₁ : Set α)
      rw [← h1, ← h2]; exact sdiff_subset_sdiff_left hle
  have h2 : φ p₂ = 0 := by
    have hinc_eval : ∀ e ∈ (M ＼ ({i} : Set α)).E \ (M ＼ ({i} : Set α)).loops,
        φ (chowIncidenceForm ℝ (M ＼ ({i} : Set α)) e) =
          bergmanBetaClass ℝ M -
            ∑ F ∈ Finset.univ.filter (fun F : M.ProperFlat ↦ (F : Set α) = M.E \ {i}),
              chowFlatClass ℝ M F := by
      intro e he
      have heE' : e ∈ M.E \ {i} := by simpa [delete_ground] using he.1
      have heM : e ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless heE'.1
      rw [chowIncidenceForm_eq_sum, map_sum]
      have hLHS : ∑ G ∈ Finset.univ.filter
            (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦ e ∈ (G.carrier : Set α)),
            φ (MvPolynomial.X G) =
          ∑ F ∈ Finset.univ.filter
            (fun F : M.ProperFlat ↦ e ∈ (F : Set α) ∧ (F : Set α) ≠ M.E \ {i}),
            chowFlatClass ℝ M F := by
        simp only [φ, MvPolynomial.aeval_X]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun F hF ↦ ?_) (fun _ _ ↦ rfl)
        · obtain ⟨hG, hF⟩ := Finset.mem_sigma.mp hp
          have heG : e ∈ (p.1 : Set α) := (Finset.mem_filter.mp hG).2
          have hFs : (p.2 : Set α) \ {i} = (p.1 : Set α) := (Finset.mem_filter.mp hF).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFs ▸ heG).1, fun hHEq ↦ ?_⟩
          have htop : (p.1 : Set α) = (M ＼ ({i} : Set α)).E := by
            rw [← hFs, hHEq, delete_ground]; ext x; simp only [Set.mem_sdiff]; tauto
          exact p.1.lt_top.ne (SetLike.coe_injective (by simpa [Flat.coe_top] using htop))
        · obtain ⟨_, hF₁⟩ := Finset.mem_sigma.mp hp₁
          obtain ⟨_, hF₂⟩ := Finset.mem_sigma.mp hp₂
          have hs₁ := (Finset.mem_filter.mp hF₁).2
          have hs₂ := (Finset.mem_filter.mp hF₂).2
          have hGeq : p₁.1 = p₂.1 := SetLike.coe_injective (by rw [← hs₁, ← hs₂, hEq])
          cases p₁; cases p₂; dsimp only at hEq hGeq; subst hEq; subst hGeq; rfl
        · obtain ⟨_, heF, hFne⟩ := Finset.mem_filter.mp hF
          let G : (M ＼ ({i} : Set α)).ProperFlat :=
            { carrier := ⟨(F : Set α) \ {i}, deleteSingle_isFlat_sdiff M i F.carrier.isFlat⟩
              bot_lt := by
                refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                have h0 : (F : Set α) \ {i} = ∅ := by
                  have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq.symm
                  simpa [Flat.coe_bot, loops_eq_empty] using this
                have hem : e ∈ (F : Set α) \ {i} := ⟨heF, heE'.2⟩
                exact (h0 ▸ hem : e ∈ (∅ : Set α))
              lt_top := by
                refine lt_of_le_of_ne le_top fun hEq ↦ ?_
                have htop : (F : Set α) \ {i} = M.E \ {i} := by
                  have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
                  simpa [Flat.coe_top, delete_ground] using this
                by_cases hiF : i ∈ (F : Set α)
                · have hFE : (F : Set α) = M.E := by
                    ext x; refine ⟨fun hx ↦ F.subset_ground hx, fun hx ↦ ?_⟩
                    by_cases hxi : x = i
                    · exact hxi ▸ hiF
                    · exact (htop.symm ▸ (show x ∈ M.E \ {i} from ⟨hx, hxi⟩)).1
                  exact F.lt_top.ne (SetLike.coe_injective (by simpa [Flat.coe_top] using hFE))
                · exact hFne (by
                    rw [← htop]; ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
                    exact ⟨fun hx ↦ ⟨hx, fun h ↦ hiF (h ▸ hx)⟩, And.left⟩) }
          exact ⟨⟨G, F⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨heF, heE'.2⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩
      rw [hLHS, ← chowBetaClass_eq_bergmanBetaClass ℝ heM, chowBetaClass_def,
        chowIncidenceForm_eq_sum, map_sum]
      simp_rw [← chowFlatClass_def]
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      simp only [ProperFlat.coe_carrier]
      by_cases hH : (F : Set α) = M.E \ {i}
      · have he1 : e ∈ M.E := heE'.1
        have he2 : e ≠ i := heE'.2
        simp [hH, he1, he2]
      · by_cases heF : e ∈ (F : Set α) <;> simp [hH, heF]
    refine Submodule.span_induction (p := fun q _ ↦ φ q = 0) ?_ (map_zero φ)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp₂
    rintro _ ⟨e₁, he₁, e₂, he₂, rfl⟩
    rw [map_sub, hinc_eval e₁ he₁, hinc_eval e₂ he₂, sub_self]
  rw [h1, h2, add_zero]

lemma chowDeletePullback_chowFlatClass (M : Matroid α) [M.Finite] [M.Loopless] (i : α)
    (G : (M ＼ ({i} : Set α)).ProperFlat) :
    let _ := Fintype.ofFinite M.ProperFlat
    chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) =
      ∑ F ∈ Finset.univ.filter (fun F : M.ProperFlat ↦ (F : Set α) \ {i} = (G : Set α)),
        chowFlatClass ℝ M F := by
  classical
  dsimp only
  let _ := Fintype.ofFinite M.ProperFlat
  change (MvPolynomial.aeval fun G' : (M ＼ ({i} : Set α)).ProperFlat ↦
    ∑ F ∈ Finset.univ.filter (fun F : M.ProperFlat ↦ (F : Set α) \ {i} = (G' : Set α)),
      chowFlatClass ℝ M F) (MvPolynomial.X G) = _
  rw [MvPolynomial.aeval_X]

lemma chowDeletePullback_mem_chowPiece (M : Matroid α) [M.Finite] [M.Loopless] (i : α)
    {k : ℕ} {x : ChowRing ℝ (M ＼ ({i} : Set α))}
    (hx : x ∈ chowPiece ℝ (M ＼ ({i} : Set α)) k) :
    chowDeletePullback M i x ∈ chowPiece ℝ M k := by
  classical
  rw [chowPiece_eq_span_flagMonomials] at hx
  refine Submodule.span_induction (p := fun y _ ↦ chowDeletePullback M i y ∈ chowPiece ℝ M k)
    ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨s, _, rfl, rfl⟩
  rw [chowFlagMonomial_def, map_prod]
  let _ := Fintype.ofFinite M.ProperFlat
  have h1 : ∀ G, chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) ∈
      chowPiece ℝ M 1 := fun G ↦ by
    rw [chowDeletePullback_chowFlatClass]
    exact Submodule.sum_mem _ fun F _ ↦ chowFlatClass_mem_chowPiece_one ℝ M F
  have hprod : ∀ t : Finset (M ＼ ({i} : Set α)).ProperFlat,
      (∏ G ∈ t, chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) G)) ∈
        chowPiece ℝ M t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using SetLike.GradedOne.one_mem (A := chowPiece ℝ M)
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact SetLike.GradedMul.mul_mem (h1 a) ih
  exact hprod s

/-- Action of `chowDeletePullback` on `chowSubmodClass (M ＼ {i}) c'` when `c' ∅ = 0` and
`c' (M.E \ {i}) = 0`. -/
lemma chowDeletePullback_chowSubmodClass (M : Matroid α) [M.Finite] [M.Loopless] (i : α)
    {c' : Set α → ℝ} (hc0 : c' ∅ = 0) (hcE : c' (M.E \ {i}) = 0) :
    chowDeletePullback M i (chowSubmodClass (M ＼ ({i} : Set α)) c') =
      chowSubmodClass M (fun A ↦ c' (A \ {i})) := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ＼ ({i} : Set α)).ProperFlat
  rw [chowSubmodClass_def, chowSubmodClass_def, map_sum]
  simp_rw [map_smul, chowDeletePullback_chowFlatClass, Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Eq.symm (Finset.sum_bij_ne_zero (fun F _ hne ↦ ⟨⟨⟨(F : Set α) \ {i},
      deleteSingle_isFlat_sdiff M i F.carrier.isFlat⟩, ?_, ?_⟩, F⟩)
    (fun F _ hne ↦ ?_) (fun F₁ _ _ F₂ _ _ hEq ↦ congrArg Sigma.snd hEq)
    (fun p hp _ ↦ ?_) (fun F _ hne ↦ rfl))
  · refine lt_of_le_of_ne bot_le fun hEq ↦ hne ?_
    have h0 : (F : Set α) \ {i} = ∅ := by
      have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq.symm
      simpa [Flat.coe_bot, loops_eq_empty] using this
    rw [h0, hc0, zero_smul]
  · refine lt_of_le_of_ne le_top fun hEq ↦ hne ?_
    have hE : (F : Set α) \ {i} = M.E \ {i} := by
      have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
      simpa [Flat.coe_top, delete_ground] using this
    rw [hE, hcE, zero_smul]
  · exact Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · obtain ⟨_, hF⟩ := Finset.mem_sigma.mp hp
    have hFs : (p.2 : Set α) \ {i} = (p.1 : Set α) := (Finset.mem_filter.mp hF).2
    refine ⟨p.2, Finset.mem_univ _, ?_, ?_⟩
    · intro h0
      exact absurd (by rw [← hFs]; exact h0 : c' (p.1 : Set α) • chowFlatClass ℝ M p.2 = 0)
        (by assumption)
    · cases p; dsimp only at hFs ⊢
      refine Sigma.ext ?_ (heq_of_eq rfl)
      exact SetLike.coe_injective hFs

/-- For a non-coloop `i`, `π_i^*` sends `β_{M ＼ {i}}` to `β_M`. -/
lemma chowDeletePullback_bergmanBeta_of_not_isColoop (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hnc : ¬ M.IsColoop i) (hE' : (M.E \ {i}).Nonempty) :
    chowDeletePullback M i (bergmanBetaClass ℝ (M ＼ ({i} : Set α))) =
      bergmanBetaClass ℝ M := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ＼ ({i} : Set α)).ProperFlat
  obtain ⟨e, he⟩ := hE'
  have he' : e ∈ (M ＼ ({i} : Set α)).E \ (M ＼ ({i} : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [delete_ground] using he)
  have heM : e ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless he.1
  have hnotFlat : ∀ F : M.ProperFlat, (F : Set α) ≠ M.E \ {i} := by
    intro F hEq
    apply hnc
    rw [isColoop_iff_sdiff_closure, ← hEq]
    change M.closure F.carrier.carrier ≠ M.E
    rw [F.carrier.isFlat.closure]
    intro h
    have h' : (F : Set α) = M.E := h
    exact F.lt_top.ne (SetLike.coe_injective (by simpa [Flat.coe_top] using h'))
  rw [← chowBetaClass_eq_bergmanBetaClass ℝ he', ← chowBetaClass_eq_bergmanBetaClass ℝ heM,
    chowBetaClass_def, chowBetaClass_def, chowIncidenceForm_eq_sum, chowIncidenceForm_eq_sum]
  simp_rw [map_sum, ← chowFlatClass_def, chowDeletePullback_chowFlatClass]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    (fun F hF ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hG, hF⟩ := Finset.mem_sigma.mp hp
    have heG : e ∈ (p.1 : Set α) := (Finset.mem_filter.mp hG).2
    have hFs : (p.2 : Set α) \ {i} = (p.1 : Set α) := (Finset.mem_filter.mp hF).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFs ▸ heG).1⟩
  · obtain ⟨_, hF₁⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨_, hF₂⟩ := Finset.mem_sigma.mp hp₂
    have hs₁ := (Finset.mem_filter.mp hF₁).2
    have hs₂ := (Finset.mem_filter.mp hF₂).2
    have hGeq : p₁.1 = p₂.1 := SetLike.coe_injective (by rw [← hs₁, ← hs₂, hEq])
    cases p₁; cases p₂; dsimp only at hEq hGeq; subst hEq; subst hGeq; rfl
  · have heF : e ∈ (F : Set α) := (Finset.mem_filter.mp hF).2
    let G : (M ＼ ({i} : Set α)).ProperFlat :=
      { carrier := ⟨(F : Set α) \ {i}, deleteSingle_isFlat_sdiff M i F.carrier.isFlat⟩
        bot_lt := by
          refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
          have h0 : (F : Set α) \ {i} = ∅ := by
            have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq.symm
            simpa [Flat.coe_bot, loops_eq_empty] using this
          exact (h0 ▸ (show e ∈ (F : Set α) \ {i} from ⟨heF, he.2⟩) : e ∈ (∅ : Set α))
        lt_top := by
          refine lt_of_le_of_ne le_top fun hEq ↦ ?_
          have htop : (F : Set α) \ {i} = M.E \ {i} := by
            have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
            simpa [Flat.coe_top, delete_ground] using this
          by_cases hiF : i ∈ (F : Set α)
          · have hFE : (F : Set α) = M.E := by
              ext x; refine ⟨fun hx ↦ F.subset_ground hx, fun hx ↦ ?_⟩
              by_cases hxi : x = i
              · exact hxi ▸ hiF
              · exact (htop.symm ▸ (show x ∈ M.E \ {i} from ⟨hx, hxi⟩)).1
            exact F.lt_top.ne (SetLike.coe_injective (by simpa [Flat.coe_top] using hFE))
          · exact hnotFlat F (by
              rw [← htop]; ext x
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨fun hx ↦ ⟨hx, fun h ↦ hiF (h ▸ hx)⟩, And.left⟩) }
    exact ⟨⟨G, F⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨heF, he.2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩

/-- For a coloop `i` with `(M.E \ {i}).Nonempty`, `π_i^*` sends `β_{M ＼ {i}}` to
`β_M - x_{coloopHyperplane}`. -/
lemma chowDeletePullback_bergmanBeta_of_isColoop (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty) :
    chowDeletePullback M i (bergmanBetaClass ℝ (M ＼ ({i} : Set α))) =
      bergmanBetaClass ℝ M - chowFlatClass ℝ M (coloopHyperplane hc hHne) := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ＼ ({i} : Set α)).ProperFlat
  have ⟨e, he⟩ := hHne
  have he' : e ∈ (M ＼ ({i} : Set α)).E \ (M ＼ ({i} : Set α)).loops :=
    mem_sdiff_loops_of_loopless (by simpa [delete_ground] using he)
  have heM : e ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless he.1
  let H := coloopHyperplane hc hHne
  rw [← chowBetaClass_eq_bergmanBetaClass ℝ he', ← chowBetaClass_eq_bergmanBetaClass ℝ heM,
    chowBetaClass_def, chowBetaClass_def, chowIncidenceForm_eq_sum, chowIncidenceForm_eq_sum]
  simp_rw [map_sum, ← chowFlatClass_def, chowDeletePullback_chowFlatClass]
  rw [Finset.sum_sigma']
  have hLHS : ∑ p ∈ (Finset.univ.filter fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
        e ∈ (G.carrier : Set α)).sigma
      (fun G ↦ Finset.univ.filter fun F : M.ProperFlat ↦ (F : Set α) \ {i} = (G : Set α)),
        chowFlatClass ℝ M p.2 =
      ∑ F ∈ Finset.univ.filter (fun F : M.ProperFlat ↦ e ∈ (F : Set α) ∧ F ≠ H),
        chowFlatClass ℝ M F := by
    refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
      (fun F hF ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨hG, hF⟩ := Finset.mem_sigma.mp hp
      have heG : e ∈ (p.1 : Set α) := (Finset.mem_filter.mp hG).2
      have hFs : (p.2 : Set α) \ {i} = (p.1 : Set α) := (Finset.mem_filter.mp hF).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFs ▸ heG).1, fun hEqH ↦ ?_⟩
      have htop : (p.1 : Set α) = (M ＼ ({i} : Set α)).E := by
        rw [← hFs, hEqH, coe_coloopHyperplane, delete_ground]; ext x
        simp only [Set.mem_sdiff]; tauto
      exact p.1.lt_top.ne (SetLike.coe_injective (by simpa [Flat.coe_top] using htop))
    · obtain ⟨_, hF₁⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨_, hF₂⟩ := Finset.mem_sigma.mp hp₂
      have hs₁ := (Finset.mem_filter.mp hF₁).2
      have hs₂ := (Finset.mem_filter.mp hF₂).2
      have hGeq : p₁.1 = p₂.1 := SetLike.coe_injective (by rw [← hs₁, ← hs₂, hEq])
      cases p₁; cases p₂; dsimp only at hEq hGeq; subst hEq; subst hGeq; rfl
    · obtain ⟨_, heF, hFH⟩ := Finset.mem_filter.mp hF
      let G : (M ＼ ({i} : Set α)).ProperFlat :=
        { carrier := ⟨(F : Set α) \ {i}, deleteSingle_isFlat_sdiff M i F.carrier.isFlat⟩
          bot_lt := by
            refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
            have h0 : (F : Set α) \ {i} = ∅ := by
              have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq.symm
              simpa [Flat.coe_bot, loops_eq_empty] using this
            have hem : e ∈ (F : Set α) \ {i} := ⟨heF, he.2⟩
            exact (h0 ▸ hem : e ∈ (∅ : Set α))
          lt_top := by
            refine lt_of_le_of_ne le_top fun hEq ↦ ?_
            have htop : (F : Set α) \ {i} = M.E \ {i} := by
              have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
              simpa [Flat.coe_top, delete_ground] using this
            by_cases hiF : i ∈ (F : Set α)
            · have hFE : (F : Set α) = M.E := by
                ext x; refine ⟨fun hx ↦ F.subset_ground hx, fun hx ↦ ?_⟩
                by_cases hxi : x = i
                · exact hxi ▸ hiF
                · exact (htop.symm ▸ (show x ∈ M.E \ {i} from ⟨hx, hxi⟩)).1
              exact F.lt_top.ne (SetLike.coe_injective (by simpa [Flat.coe_top] using hFE))
            · exact hFH (SetLike.coe_injective (by
                rw [coe_coloopHyperplane, ← htop]; ext x
                simp only [Set.mem_sdiff, Set.mem_singleton_iff]
                exact ⟨fun hx ↦ ⟨hx, fun h ↦ hiF (h ▸ hx)⟩, And.left⟩)) }
      exact ⟨⟨G, F⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨heF, he.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩
  rw [hLHS]
  have hHsum : chowFlatClass ℝ M H =
      ∑ F : M.ProperFlat, if F = H then chowFlatClass ℝ M F else 0 := by simp
  rw [Finset.sum_filter, Finset.sum_filter, hHsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [ProperFlat.coe_carrier]
  by_cases hFH : F = H
  · subst hFH; have heH : e ∈ H := he; simp [heH]
  · by_cases heF : e ∈ (F : Set α) <;> simp [hFH, heF]

/-- **Non-Coloop Degree Preservation**: when `(M ＼ {i}).rank = M.rank = d + 1`,
`chowDeletePullback M i` preserves `chowDegFull`. -/
theorem chowDegFull_chowDeletePullback_of_not_isColoop (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} {d : ℕ} (hd : M.rank = d + 1)
    (hd' : (M ＼ ({i} : Set α)).rank = d + 1) (y : ChowRing ℝ (M ＼ ({i} : Set α))) :
    chowDegFull M hd (chowDeletePullback M i y) = chowDegFull (M ＼ ({i} : Set α)) hd' y := by
  classical
  have hhom : ∀ (k : ℕ) (x : ChowRing ℝ (M ＼ ({i} : Set α))),
      x ∈ chowPiece ℝ (M ＼ ({i} : Set α)) k →
      chowDegFull M hd (chowDeletePullback M i x) = chowDegFull (M ＼ ({i} : Set α)) hd' x := by
    intro k x hx
    by_cases hkd : k = d
    · subst k
      rw [chowPiece_eq_span_flagMonomials] at hx
      refine Submodule.span_induction (p := fun z _ ↦
          chowDegFull M hd (chowDeletePullback M i z) = chowDegFull (M ＼ ({i} : Set α)) hd' z)
        ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, map_add, ha, hb])
        (fun r _ _ ha ↦ by rw [map_smul, map_smul, map_smul, ha]) hx
      rintro _ ⟨s, hs, hcard, rfl⟩
      rw [chowDegFull_flagMonomial (M ＼ ({i} : Set α)) hd' hs hcard]
      let _ := Fintype.ofFinite M.ProperFlat
      let S : (M ＼ ({i} : Set α)).ProperFlat → Finset M.ProperFlat := fun G ↦
        Finset.univ.filter fun F : M.ProperFlat ↦ (F : Set α) \ {i} = (G : Set α)
      have hpull : chowDeletePullback M i (chowFlagMonomial ℝ (M ＼ ({i} : Set α)) s) =
          ∑ f ∈ s.pi S, ∏ G ∈ s.attach, chowFlatClass ℝ M (f G.1 G.2) := by
        rw [chowFlagMonomial_def, map_prod]
        simp_rw [chowDeletePullback_chowFlatClass]
        rw [Finset.prod_sum]
      let f₀ : ∀ G ∈ s, M.ProperFlat := fun G _ ↦ closureProperFlat i G
      have hf₀_mem : f₀ ∈ s.pi S := Finset.mem_pi.mpr fun G _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, closureProperFlat_sdiff i G⟩
      have hother : ∀ f ∈ s.pi S, f ≠ f₀ →
          (∏ G ∈ s.attach, chowFlatClass ℝ M (f G.1 G.2)) = 0 := by
        intro f hf hne
        by_cases hch : ∀ G₁ : {x // x ∈ s}, ∀ G₂ : {x // x ∈ s},
            f G₁.1 G₁.2 ≤ f G₂.1 G₂.2 ∨ f G₂.1 G₂.2 ≤ f G₁.1 G₁.2
        · exfalso
          have hstrict : ∀ G₁ : {x // x ∈ s}, ∀ G₂ : {x // x ∈ s},
              G₁.1 < G₂.1 → f G₁.1 G₁.2 < f G₂.1 G₂.2 := by
            intro G₁ G₂ hlt
            have hs₁ : (f G₁.1 G₁.2 : Set α) \ {i} = (G₁.1 : Set α) :=
              (Finset.mem_filter.mp (Finset.mem_pi.mp hf G₁.1 G₁.2)).2
            have hs₂ : (f G₂.1 G₂.2 : Set α) \ {i} = (G₂.1 : Set α) :=
              (Finset.mem_filter.mp (Finset.mem_pi.mp hf G₂.1 G₂.2)).2
            rcases hch G₁ G₂ with hle | hle
            · refine lt_of_le_of_ne hle fun hEq ↦ hlt.ne (SetLike.coe_injective ?_)
              rw [← hs₁, ← hs₂, hEq]
            · exact absurd (show (G₂.1 : Set α) ⊆ (G₁.1 : Set α) by
                rw [← hs₁, ← hs₂]; exact sdiff_subset_sdiff_left hle) (not_le_of_gt hlt)
          have hcl_le : ∀ G : {x // x ∈ s}, closureProperFlat i G.1 ≤ f G.1 G.2 := by
            intro G
            have hsG : (f G.1 G.2 : Set α) \ {i} = (G.1 : Set α) :=
              (Finset.mem_filter.mp (Finset.mem_pi.mp hf G.1 G.2)).2
            change M.closure (G.1 : Set α) ⊆ (f G.1 G.2).carrier.carrier
            rw [← (f G.1 G.2).carrier.isFlat.closure]
            exact M.closure_subset_closure (hsG ▸ Set.sdiff_subset)
          have hrk_eq : ∀ G : {x // x ∈ s},
              M.rk (f G.1 G.2 : Set α) = M.rk (closureProperFlat i G.1 : Set α) := by
            intro G
            let t : Finset M.ProperFlat := s.attach.image fun x ↦ f x.1 x.2
            have ht_chain : IsChain (· ≤ ·) (t : Set M.ProperFlat) := by
              intro F₁ hF₁ F₂ hF₂ _
              obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hF₁
              obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hF₂
              exact hch x₁ x₂
            have hf_inj : Set.InjOn (fun x : {x // x ∈ s} ↦ f x.1 x.2) (s.attach : Set _) := by
              intro x₁ _ x₂ _ hEq
              dsimp only at hEq
              have hs₁ : (f x₁.1 x₁.2 : Set α) \ {i} = (x₁.1 : Set α) :=
                (Finset.mem_filter.mp (Finset.mem_pi.mp hf x₁.1 x₁.2)).2
              have hs₂ : (f x₂.1 x₂.2 : Set α) \ {i} = (x₂.1 : Set α) :=
                (Finset.mem_filter.mp (Finset.mem_pi.mp hf x₂.1 x₂.2)).2
              exact Subtype.ext (SetLike.coe_injective (by rw [← hs₁, ← hs₂, hEq]))
            have ht_card : t.card = d := by
              rw [Finset.card_image_of_injOn hf_inj, Finset.card_attach, hcard]
            have hrk_f : ∀ x : {x // x ∈ s},
                M.rk (f x.1 x.2 : Set α) =
                  (s.filter fun H ↦ H < x.1).card + 1 := by
              intro x
              have himg_t : t.image (fun F : M.ProperFlat ↦ M.rk (F : Set α)) =
                  Finset.Icc 1 d := by
                refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
                · obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hr
                  exact Finset.mem_Icc.mpr ⟨F.one_le_rk, by have := F.rk_lt_rank; omega⟩
                · rw [Finset.card_image_of_injOn (chain_rk_injOn ht_chain), ht_card,
                    Nat.card_Icc]; omega
              have hlt_bij : (t.filter fun F ↦ F < f x.1 x.2).card =
                  (s.filter fun H ↦ H < x.1).card := by
                refine Finset.card_bij (fun F hF ↦ ?_) ?_ ?_ ?_
                · exact (Finset.mem_image.mp (Finset.mem_filter.mp hF).1).choose.1
                · intro F hF
                  obtain ⟨hFt, hFlt⟩ := Finset.mem_filter.mp hF
                  set y := (Finset.mem_image.mp hFt).choose
                  have hy : f y.1 y.2 = F := (Finset.mem_image.mp hFt).choose_spec.2
                  refine Finset.mem_filter.mpr ⟨y.2, ?_⟩
                  rcases hs.total y.2 x.2 with hle | hle
                  · exact lt_of_le_of_ne hle fun hEq ↦ hFlt.ne (by
                      have hyx : y = x := Subtype.ext hEq
                      rw [← hy, hyx])
                  · rcases eq_or_lt_of_le hle with hEq | hgt
                    · have hyx : y = x := Subtype.ext hEq.symm
                      exact absurd (by rw [← hy, hyx]) hFlt.ne
                    · exact absurd (hy ▸ hstrict x y hgt) (not_lt_of_gt hFlt)
                · intro F₁ hF₁ F₂ hF₂ hEq
                  have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hF₁).1).choose_spec.2
                  have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hF₂).1).choose_spec.2
                  have hy12 : (Finset.mem_image.mp (Finset.mem_filter.mp hF₁).1).choose =
                      (Finset.mem_image.mp (Finset.mem_filter.mp hF₂).1).choose :=
                    Subtype.ext hEq
                  rw [← h1, ← h2, hy12]
                · intro H hH
                  obtain ⟨hHs, hHlt⟩ := Finset.mem_filter.mp hH
                  refine ⟨f H hHs, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                    ⟨⟨H, hHs⟩, Finset.mem_attach _ _, rfl⟩,
                    hstrict ⟨H, hHs⟩ x hHlt⟩, ?_⟩
                  have hmem : f H hHs ∈ t :=
                    Finset.mem_image.mpr ⟨⟨H, hHs⟩, Finset.mem_attach _ _, rfl⟩
                  have hspec := (Finset.mem_image.mp hmem).choose_spec.2
                  exact congrArg Subtype.val
                    (hf_inj (x₁ := (Finset.mem_image.mp hmem).choose) (Finset.mem_attach _ _)
                      (x₂ := ⟨H, hHs⟩) (Finset.mem_attach _ _) hspec)
              have hlt_rk : (t.filter fun F ↦ F < f x.1 x.2).card =
                  M.rk (f x.1 x.2 : Set α) - 1 := by
                have hsub : (t.filter fun F ↦ F < f x.1 x.2).image
                    (fun F : M.ProperFlat ↦ M.rk (F : Set α)) =
                    Finset.Icc 1 (M.rk (f x.1 x.2 : Set α) - 1) := by
                  ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
                  refine ⟨fun ⟨F, ⟨_, hlt⟩, hr⟩ ↦ ?_, fun ⟨hr1, hr2⟩ ↦ ?_⟩
                  · subst hr
                    have hlt' := ProperFlat.rk_lt_rk_of_lt hlt
                    exact ⟨F.one_le_rk, by omega⟩
                  · have hrIcc : r ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr
                      ⟨hr1, by have := (f x.1 x.2).rk_lt_rank; omega⟩
                    rw [← himg_t] at hrIcc
                    obtain ⟨F, hFt, hrF⟩ := Finset.mem_image.mp hrIcc
                    refine ⟨F, ⟨hFt, ?_⟩, hrF⟩
                    have hfx_t : f x.1 x.2 ∈ t := Finset.mem_image.mpr
                      ⟨x, Finset.mem_attach _ _, rfl⟩
                    rcases ht_chain.total hFt hfx_t with hle | hle
                    · exact lt_of_le_of_ne hle fun hEq ↦ by subst hEq; omega
                    · have hle' := M.rk_mono hle; omega
                have hcard_eq := congrArg Finset.card hsub
                rw [Finset.card_image_of_injOn
                    ((chain_rk_injOn ht_chain).mono fun _ h ↦ (Finset.mem_filter.mp h).1),
                  Nat.card_Icc] at hcard_eq
                omega
              have h1le := (f x.1 x.2).one_le_rk
              omega
            have hrk_s : ∀ x : {x // x ∈ s},
                (M ＼ ({i} : Set α)).rk (x.1 : Set α) =
                  (s.filter fun H ↦ H < x.1).card + 1 := by
              intro x
              have himg_s : s.image (fun H : (M ＼ ({i} : Set α)).ProperFlat ↦
                    (M ＼ ({i} : Set α)).rk (H : Set α)) = Finset.Icc 1 d := by
                refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
                · obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hr
                  exact Finset.mem_Icc.mpr ⟨H.one_le_rk, by have := H.rk_lt_rank; omega⟩
                · rw [Finset.card_image_of_injOn (chain_rk_injOn hs), hcard, Nat.card_Icc]; omega
              have hsub : (s.filter fun H ↦ H < x.1).image
                  (fun H : (M ＼ ({i} : Set α)).ProperFlat ↦
                    (M ＼ ({i} : Set α)).rk (H : Set α)) =
                  Finset.Icc 1 ((M ＼ ({i} : Set α)).rk (x.1 : Set α) - 1) := by
                ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
                refine ⟨fun ⟨H, ⟨_, hlt⟩, hr⟩ ↦ ?_, fun ⟨hr1, hr2⟩ ↦ ?_⟩
                · subst hr
                  have hlt' := ProperFlat.rk_lt_rk_of_lt hlt
                  exact ⟨H.one_le_rk, by omega⟩
                · have hrIcc : r ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr
                    ⟨hr1, by have := x.1.rk_lt_rank; omega⟩
                  rw [← himg_s] at hrIcc
                  obtain ⟨H, hHs, hrH⟩ := Finset.mem_image.mp hrIcc
                  refine ⟨H, ⟨hHs, ?_⟩, hrH⟩
                  rcases hs.total hHs x.2 with hle | hle
                  · exact lt_of_le_of_ne hle fun hEq ↦ by subst hEq; omega
                  · have hle' := (M ＼ ({i} : Set α)).rk_mono hle; omega
              have hcard_eq := congrArg Finset.card hsub
              rw [Finset.card_image_of_injOn
                  ((chain_rk_injOn hs).mono fun _ h ↦ (Finset.mem_filter.mp h).1),
                Nat.card_Icc] at hcard_eq
              have h1le := x.1.one_le_rk
              omega
            rw [hrk_f G, closureProperFlat_rk, hrk_s G]
          apply hne; funext G hG
          have hle := hcl_le ⟨G, hG⟩
          have heq_rk := hrk_eq ⟨G, hG⟩
          rcases eq_or_lt_of_le hle with hEq | hlt
          · exact hEq.symm
          · exact absurd (ProperFlat.rk_lt_rk_of_lt hlt) (by omega)
        · push Not at hch
          obtain ⟨G₁, G₂, h1, h2⟩ := hch
          have hneG : G₁ ≠ G₂ := fun hEq ↦ h1 (hEq ▸ le_rfl)
          have hmul0 :
              chowFlatClass ℝ M (f G₁.1 G₁.2) * chowFlatClass ℝ M (f G₂.1 G₂.2) = 0 :=
            chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ ⟨h1, h2⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach s G₁),
            ← Finset.mul_prod_erase _ _
              (Finset.mem_erase.mpr ⟨hneG.symm, Finset.mem_attach s G₂⟩),
            ← mul_assoc, hmul0, zero_mul]
      rw [hpull, Finset.sum_eq_single_of_mem f₀ hf₀_mem hother]
      have hcl_inj :
          Set.InjOn (closureProperFlat i) (s : Set (M ＼ ({i} : Set α)).ProperFlat) := by
        intro G₁ _ G₂ _ hEq
        exact SetLike.coe_injective (by
          rw [← closureProperFlat_sdiff i G₁, ← closureProperFlat_sdiff i G₂, hEq])
      have hprod_eq : (∏ G ∈ s.attach, chowFlatClass ℝ M (f₀ G.1 G.2)) =
          chowFlagMonomial ℝ M (s.image (closureProperFlat i)) := by
        rw [chowFlagMonomial_def, Finset.prod_image hcl_inj]
        exact Finset.prod_attach s (fun G ↦ chowFlatClass ℝ M (closureProperFlat i G))
      have himg_chain : IsChain (· ≤ ·)
          ((s.image (closureProperFlat i) : Finset M.ProperFlat) : Set M.ProperFlat) := by
        intro F₁ hF₁ F₂ hF₂ _
        obtain ⟨G₁, hG₁, rfl⟩ := Finset.mem_image.mp hF₁
        obtain ⟨G₂, hG₂, rfl⟩ := Finset.mem_image.mp hF₂
        rcases hs.total hG₁ hG₂ with hle | hle
        · exact Or.inl (M.closure_subset_closure hle)
        · exact Or.inr (M.closure_subset_closure hle)
      have himg_card : (s.image (closureProperFlat i)).card = d := by
        rw [Finset.card_image_of_injOn hcl_inj, hcard]
      rw [hprod_eq, chowDegFull_flagMonomial M hd himg_chain himg_card]
    · rw [chowDegFull_eq_zero_of_ne M hd hkd (chowDeletePullback_mem_chowPiece M i hx),
        chowDegFull_eq_zero_of_ne (M ＼ ({i} : Set α)) hd' hkd hx]
  let _ := gradedAlgebraChowPiece ℝ (M ＼ ({i} : Set α))
  have hdecomp := DirectSum.sum_support_decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y
  rw [← hdecomp, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hhom k _ (SetLike.coe_mem _)

/-- On a coloop `i` (`M.rank = d + 1`, `1 ≤ d`), `chowDegFull M hd` vanishes identically on the
image of `chowDeletePullback M i`. -/
lemma chowDegFull_chowDeletePullback_of_isColoop (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) {d : ℕ} (hd : M.rank = d + 1) (hpos : 1 ≤ d)
    (y : ChowRing ℝ (M ＼ ({i} : Set α))) :
    chowDegFull M hd (chowDeletePullback M i y) = 0 := by
  classical
  have hrk' : (M ＼ ({i} : Set α)).rank = d := by
    have := deleteSingle_rank_of_isColoop M hc; omega
  let _ := gradedAlgebraChowPiece ℝ (M ＼ ({i} : Set α))
  have hdecomp := DirectSum.sum_support_decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y
  rw [← hdecomp, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkd : k = d
  · subst k
    have hbot : chowPiece ℝ (M ＼ ({i} : Set α)) d = ⊥ :=
      chowPiece_eq_bot_of_rank_le (R := ℝ) (by omega) (by omega)
    set z : ChowRing ℝ (M ＼ ({i} : Set α)) :=
      ((DirectSum.decompose (chowPiece ℝ (M ＼ ({i} : Set α))) y d :
        chowPiece ℝ (M ＼ ({i} : Set α)) d) : ChowRing ℝ (M ＼ ({i} : Set α)))
    have hmem : z ∈ chowPiece ℝ (M ＼ ({i} : Set α)) d := SetLike.coe_mem _
    have hz : z = 0 := by rwa [hbot, Submodule.mem_bot] at hmem
    rw [hz, map_zero, map_zero]
  · exact chowDegFull_eq_zero_of_ne M hd hkd
      (chowDeletePullback_mem_chowPiece M i (SetLike.coe_mem _))

/-- For a coloop `i` with `(M.E \ {i}).Nonempty`, restricting `π_i^*(y)` to the coloop hyperplane
`H = coloopHyperplane hc hHne` gives `(eH y) ⊗ₜ 1`. -/
lemma chowDivisorMap_coloopHyperplane_deletePullback (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty)
    (y : ChowRing ℝ (M ＼ ({i} : Set α))) :
    chowDivisorMap (coloopHyperplane hc hHne) (chowDeletePullback M i y) =
      chowRingEquivOfEq (deleteSingle_eq_restrict_coloopHyperplane hc hHne) y ⊗ₜ[ℝ] 1 := by
  classical
  let H := coloopHyperplane hc hHne
  let eH := chowRingEquivOfEq (deleteSingle_eq_restrict_coloopHyperplane hc hHne)
  let _ := Fintype.ofFinite M.ProperFlat
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C r =>
    change chowDivisorMap H (chowDeletePullback M i (algebraMap ℝ _ r)) =
      eH (algebraMap ℝ _ r) ⊗ₜ[ℝ] 1
    rw [AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes,
      Algebra.TensorProduct.algebraMap_apply]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, TensorProduct.add_tmul, h₁, h₂]
  | mul_X p G hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    let G' : (M ↾ (H : Set α)).ProperFlat := G
    have hGeq : eH (Ideal.Quotient.mk (chowIdeal ℝ (M ＼ ({i} : Set α))) (MvPolynomial.X G)) =
        chowFlatClass ℝ (M ↾ (H : Set α)) G' := rfl
    have hgen : chowDivisorMap H
          (chowDeletePullback M i
            (Ideal.Quotient.mk (chowIdeal ℝ (M ＼ ({i} : Set α))) (MvPolynomial.X G))) =
        chowFlatClass ℝ (M ↾ (H : Set α)) G' ⊗ₜ[ℝ] 1 := by
      change chowDivisorMap H
        (chowDeletePullback M i (chowFlatClass ℝ (M ＼ ({i} : Set α)) G)) = _
      rw [chowDeletePullback_chowFlatClass, map_sum]
      have hG_lt : H.restrictEmb G' < H := H.restrictEmb_lt G'
      have hG_mem : H.restrictEmb G' ∈ Finset.univ.filter
          (fun F : M.ProperFlat ↦ (F : Set α) \ {i} = (G : Set α)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ProperFlat.coe_restrictEmb]
        have hsub : (G : Set α) ⊆ M.E \ {i} := by simpa [delete_ground] using G.subset_ground
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨And.left, fun hx ↦ ⟨hx, (hsub hx).2⟩⟩
      rw [Finset.sum_eq_single_of_mem (H.restrictEmb G') hG_mem]
      · rw [chowDivisorMap_chowFlatClass_of_lt hG_lt, ProperFlat.restrictOfLt_restrictEmb]
      · intro F hF hne
        have hFs : (F : Set α) \ {i} = (G : Set α) := (Finset.mem_filter.mp hF).2
        have hinc : AreIncomparableFlats F H := by
          have hiF : i ∈ (F : Set α) := by
            by_contra hiF
            apply hne; apply SetLike.coe_injective
            rw [ProperFlat.coe_restrictEmb]
            change (F : Set α) = (G : Set α)
            rw [← hFs]; ext x
            simp only [Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨fun hx ↦ ⟨hx, fun h ↦ hiF (h ▸ hx)⟩, And.left⟩
          refine ⟨fun hle ↦ (hle hiF).2 rfl, fun hle ↦ ?_⟩
          have hsub : (M.E \ {i}) ⊆ (G : Set α) := by
            rw [← hFs]; intro x hx; exact ⟨hle hx, hx.2⟩
          exact G.lt_top.ne (SetLike.coe_injective (Subset.antisymm
            (by simpa [Flat.coe_top, delete_ground] using G.subset_ground)
            (by simpa [Flat.coe_top, delete_ground] using hsub)))
        exact chowDivisorMap_chowFlatClass_of_incomp hinc
    rw [hgen, hGeq, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- On a coloop `i`, `π_i^*(y) * x_H = chowGysinMap H ((eH y) ⊗ₜ 1)`. -/
lemma chowDeletePullback_mul_coloopHyperplane (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty)
    (y : ChowRing ℝ (M ＼ ({i} : Set α))) :
    chowDeletePullback M i y * chowFlatClass ℝ M (coloopHyperplane hc hHne) =
      chowGysinMap (coloopHyperplane hc hHne)
        (chowRingEquivOfEq (deleteSingle_eq_restrict_coloopHyperplane hc hHne) y
          ⊗ₜ[ℝ] 1) := by
  let H := coloopHyperplane hc hHne
  rw [← chowGysinMap_one_tmul_one H, mul_chowGysinMap,
    chowDivisorMap_coloopHyperplane_deletePullback,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]

/-- Self-intersection relation for the coloop hyperplane:
`x_H * x_H = π_i^*(-β_{M ＼ {i}}) * x_H`. -/
lemma coloopHyperplane_mul_self (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty) :
    chowFlatClass ℝ M (coloopHyperplane hc hHne) *
        chowFlatClass ℝ M (coloopHyperplane hc hHne) =
      chowDeletePullback M i (-bergmanBetaClass ℝ (M ＼ ({i} : Set α))) *
        chowFlatClass ℝ M (coloopHyperplane hc hHne) := by
  set H := coloopHyperplane hc hHne
  have hrkR : (M ／ (H : Set α)).rank = 1 := by
    rw [contractProperFlat_rank, coe_coloopHyperplane]
    have h1 := deleteSingle_rank_of_isColoop M hc
    rw [← rk_ground, delete_ground, deleteSingle_rk_eq M i Subset.rfl] at h1
    omega
  have hα0 : bergmanAlphaClass ℝ (M ／ (H : Set α)) = 0 := by
    have hmem := bergmanAlphaClass_mem_chowPiece_one ℝ (M ／ (H : Set α))
    rwa [chowPiece_eq_bot_of_rank_le (R := ℝ) (by omega) (by omega), Submodule.mem_bot] at hmem
  rw [chowFlatClass_mul_self H, hα0, TensorProduct.tmul_zero, sub_zero,
    chowDeletePullback_mul_coloopHyperplane]
  simp only [map_neg, TensorProduct.neg_tmul, chowRingEquivOfEq_bergmanBeta]
  rfl

/-- Projective bundle algebra lift `ProjBundle (-β_{M ＼ {i}}) →ₐ[ℝ] ChowRing ℝ M` for a
coloop `i`. -/
noncomputable def chowColoopLift (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty) :
    ProjBundle (-bergmanBetaClass ℝ (M ＼ ({i} : Set α))) →ₐ[ℝ] ChowRing ℝ M :=
  projBundleLift (chowDeletePullback M i) (chowFlatClass ℝ M (coloopHyperplane hc hHne))
    (coloopHyperplane_mul_self M hc hHne)

@[simp]
lemma chowColoopLift_apply (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty)
    (x : ProjBundle (-bergmanBetaClass ℝ (M ＼ ({i} : Set α)))) :
    chowColoopLift M hc hHne x =
      chowDeletePullback M i x.fst +
        chowDeletePullback M i x.snd * chowFlatClass ℝ M (coloopHyperplane hc hHne) := rfl

lemma chowColoopLift_mem_chowPiece (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty)
    {k : ℕ} {x : ProjBundle (-bergmanBetaClass ℝ (M ＼ ({i} : Set α)))}
    (hx : x ∈ projBundlePiece (chowPiece ℝ (M ＼ ({i} : Set α)))
      (Submodule.neg_mem _ (bergmanBetaClass_mem_chowPiece_one ℝ (M ＼ ({i} : Set α)))) k) :
    chowColoopLift M hc hHne x ∈ chowPiece ℝ M k := by
  cases k with
  | zero =>
    rw [chowColoopLift_apply, hx.2, map_zero, zero_mul, add_zero]
    exact chowDeletePullback_mem_chowPiece M i hx.1
  | succ k =>
    rw [chowColoopLift_apply]
    refine Submodule.add_mem _ (chowDeletePullback_mem_chowPiece M i hx.1) ?_
    exact SetLike.GradedMul.mul_mem (chowDeletePullback_mem_chowPiece M i hx.2)
      (chowFlatClass_mem_chowPiece_one ℝ M _)

/-- **Coloop Degree Compatibility**: `chowDegFull M hd (chowColoopLift x)` equals
`chowDegFull (M ＼ {i}) hd' x.snd`. -/
theorem chowDegFull_chowColoopLift (M : Matroid α) [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty)
    {d' : ℕ} (hd : M.rank = (d' + 1) + 1) (hd' : (M ＼ ({i} : Set α)).rank = d' + 1)
    (x : ProjBundle (-bergmanBetaClass ℝ (M ＼ ({i} : Set α)))) :
    chowDegFull M hd (chowColoopLift M hc hHne x) =
      chowDegFull (M ＼ ({i} : Set α)) hd' x.snd := by
  let H := coloopHyperplane hc hHne
  rw [chowColoopLift_apply, map_add,
    chowDegFull_chowDeletePullback_of_isColoop M hc hd (by omega) x.fst,
    zero_add, chowDeletePullback_mul_coloopHyperplane, chowDegFull_chowGysinMap M hd H,
    tensorMulLinear_tmul]
  have hrkH : M.rk (H : Set α) = d' + 1 := by
    rw [coe_coloopHyperplane, ← deleteSingle_rk_eq M i Subset.rfl, ← delete_ground,
      rk_ground, hd']
  have h1 : chowDegFull (M ／ (H : Set α))
      (d := M.rank - M.rk (H : Set α) - 1)
      (by rw [contractProperFlat_rank]; have := H.rk_lt_rank; omega) 1 = 1 := by
    have h0 : M.rank - M.rk (H : Set α) - 1 = 0 := by omega
    have hempty : (1 : ChowRing ℝ (M ／ (H : Set α))) =
        chowFlagMonomial ℝ (M ／ (H : Set α)) ∅ := by
      simp [chowFlagMonomial_def]
    rw [hempty]
    exact chowDegFull_flagMonomial _ _ (by simp) (by simp [h0])
  rw [h1, mul_one]
  have hdL : (M ↾ (H : Set α)).rank = d' + 1 := by
    rw [restrictProperFlat_rank, hrkH]
  have hcast : ∀ (d₁ d₂ : ℕ) (h₁ : (M ↾ (H : Set α)).rank = d₁ + 1)
      (h₂ : (M ↾ (H : Set α)).rank = d₂ + 1) (w : ChowRing ℝ (M ↾ (H : Set α))),
      d₁ = d₂ →
        chowDegFull (M ↾ (H : Set α)) h₁ w = chowDegFull (M ↾ (H : Set α)) h₂ w := by
    rintro d₁ _ h₁ h₂ w rfl; rfl
  rw [hcast _ _ _ hdL _ (by omega),
    chowDegFull_chowRingEquivOfEq (deleteSingle_eq_restrict_coloopHyperplane hc hHne)
      hd' hdL x.snd]

end DeletionPullback

/-! ### 3. Bridge between `chowDegFull` and `tensorDegFull` -/

section DegreeBridge
variable {α : Type*}

attribute [local instance] gradedAlgebraChowPiece

/-- `chowDegFull` agrees with `chowDeg` composed with the top-degree graded projection. -/
lemma chowDegFull_eq_chowDeg_gradedProj (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) (x : ChowRing ℝ M) :
    chowDegFull M hd x = chowDeg M hd (gradedProj (chowPiece ℝ M) d x) := by
  classical
  have hdec : x = ∑ k ∈ (DirectSum.decompose (chowPiece ℝ M) x).support,
      ((DirectSum.decompose (chowPiece ℝ M) x k : chowPiece ℝ M k) : ChowRing ℝ M) :=
    (DirectSum.sum_support_decompose (chowPiece ℝ M) x).symm
  conv_lhs => rw [hdec]
  rw [map_sum]
  by_cases hd_mem : d ∈ (DirectSum.decompose (chowPiece ℝ M) x).support
  · rw [Finset.sum_eq_single d]
    · rfl
    · intro k _ hkd
      exact chowDegFull_eq_zero_of_ne M hd hkd (DirectSum.decompose (chowPiece ℝ M) x k).2
    · intro h; exact (h hd_mem).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : gradedProj (chowPiece ℝ M) d x = 0 := by
        change DirectSum.decompose (chowPiece ℝ M) x d = 0
        simpa [DFinsupp.mem_support_toFun] using hd_mem
      rw [h0, map_zero]
    · intro k hk
      have hkd : k ≠ d := fun h ↦ hd_mem (h ▸ hk)
      exact chowDegFull_eq_zero_of_ne M hd hkd (DirectSum.decompose (chowPiece ℝ M) x k).2

/-- `tensorMulLinear` of two `chowDegFull` functionals equals `tensorDegFull` of `chowDeg`. -/
lemma tensorMulLinear_chowDegFull_eq_tensorDegFull
    (M₁ M₂ : Matroid α) [M₁.Finite] [M₁.Loopless] [M₂.Finite] [M₂.Loopless]
    {d₁ d₂ : ℕ} (hd₁ : M₁.rank = d₁ + 1) (hd₂ : M₂.rank = d₂ + 1)
    (z : ChowRing ℝ M₁ ⊗[ℝ] ChowRing ℝ M₂) :
    tensorMulLinear (chowDegFull M₁ hd₁) (chowDegFull M₂ hd₂) z =
      tensorDegFull (chowPiece ℝ M₁) (chowPiece ℝ M₂)
        (chowDeg M₁ hd₁) (chowDeg M₂ hd₂) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a b =>
    rw [tensorMulLinear_tmul, tensorDegFull_tmul,
      chowDegFull_eq_chowDeg_gradedProj M₁ hd₁ a,
      chowDegFull_eq_chowDeg_gradedProj M₂ hd₂ b]

end DegreeBridge

end Matroid
