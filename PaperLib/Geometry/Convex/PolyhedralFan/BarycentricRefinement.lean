module

public import PaperLib.Geometry.Convex.PolyhedralFan.SimplicialCoordinates
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Barycentric Refinement of Polyhedral Fans and Maximal-Cone Measure Decomposition

Barycentric triangulation (`Convex.PolyhedralFan.barycentricRefinement`) of arbitrary real
polyhedral fans under standard Lean axioms, chain linear independence and unique barycentric
representation, ray generators, completeness and refinement in finite-dimensional spaces,
full-dimensional maximal-cone structure, and Haar measure-zero and Bochner integral decomposition
results.

## Main declarations

- **Barycentric refinement**:
  `Convex.PolyhedralFan.posCones`, `Convex.PolyhedralFan.barycenter`,
  `Convex.PolyhedralFan.barycenter_mem_cone`, `Convex.PolyhedralFan.barycenter_ne_zero`,
  `Convex.PolyhedralFan.linearIndependent_barycenter_of_isChain`,
  `Convex.PolyhedralFan.barycentric_representation_unique`,
  `Convex.PolyhedralFan.barycentricRefinement`,
  `Convex.PolyhedralFan.mem_barycentricRefinement_cones`,
  `Convex.PolyhedralFan.isSimplicial_barycentricRefinement`,
  `Convex.PolyhedralFan.hasRayGenerators_barycentricRefinement`,
  `Convex.PolyhedralFan.exists_hasRayGenerators_barycentricRefinement`.
- **Finite-dimensional properties**:
  `Convex.PolyhedralFan.barycenter_mem_intrinsicInterior`,
  `Convex.PolyhedralFan.refines_barycentricRefinement`,
  `Convex.PolyhedralFan.support_barycentricRefinement`,
  `Convex.PolyhedralFan.isComplete_barycentricRefinement`.
- **Maximal cones & Haar measure-zero decomposition**:
  `Convex.PolyhedralFan.maximalCones`, `Convex.PolyhedralFan.mem_maximalCones`,
  `Convex.PolyhedralFan.maximalCone_ray_structure`,
  `Convex.PolyhedralFan.volume_eq_zero_of_span_ne_top`,
  `Convex.PolyhedralFan.volume_nonMaximalCones_eq_zero`,
  `Convex.PolyhedralFan.volume_inter_maximalCones_eq_zero`,
  `Convex.PolyhedralFan.iUnion_maximalCones_eq_univ`,
  `Convex.PolyhedralFan.volume_eq_sum_restrict_maximalCones`,
  `Convex.PolyhedralFan.integral_eq_sum_maximalCones`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace Convex.PolyhedralFan

section BarycentricAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The set of nonzero cones of a polyhedral fan `Δ`. -/
def posCones (Δ : PolyhedralFan E) : Set (PointedCone ℝ E) :=
  {σ ∈ Δ.cones | σ ≠ ⊥}

/-- Definitional unfolding of `PolyhedralFan.posCones`. -/
theorem posCones_def (Δ : PolyhedralFan E) :
    Δ.posCones = {σ ∈ Δ.cones | σ ≠ ⊥} := rfl

/-- Membership in `PolyhedralFan.posCones`. -/
@[simp, grind =]
theorem mem_posCones {Δ : PolyhedralFan E} {σ : PointedCone ℝ E} :
    σ ∈ Δ.posCones ↔ σ ∈ Δ.cones ∧ σ ≠ ⊥ := Iff.rfl

/-- Canonical interior barycenter of a nonzero cone `σ ∈ Δ.posCones`: the sum of the nonzero
vectors in a chosen finite generating set of `σ`. -/
noncomputable def barycenter (Δ : PolyhedralFan E)
    (σ : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) : E := by
  classical
  exact ∑ v ∈ (Δ.isFG σ.2.1).choose.filter (· ≠ 0), v

/-- The barycenter `Δ.barycenter σ` belongs to the cone `σ.1`. -/
theorem barycenter_mem_cone (Δ : PolyhedralFan E)
    (σ : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) :
    Δ.barycenter σ ∈ σ.1 := by
  classical
  unfold barycenter
  refine σ.1.sum_mem fun v hv ↦ ?_
  have hv_gen : v ∈ ((Δ.isFG σ.2.1).choose : Set E) := (Finset.mem_filter.mp hv).1
  rw [← (Δ.isFG σ.2.1).choose_spec]
  exact PointedCone.subset_hull hv_gen

private lemma mem_of_barycenter_mem_face (Δ : PolyhedralFan E)
    (σ : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) {τ : PointedCone ℝ E}
    (hτσ : τ.IsFaceOf σ.1) (hb : Δ.barycenter σ ∈ τ) : σ.1 ≤ τ := by
  classical
  let s₀ := (Δ.isFG σ.2.1).choose.filter (· ≠ 0)
  have hsum : ∑ v ∈ s₀, v ∈ τ := by simpa [barycenter] using hb
  have hmem_s₀ : ∀ v ∈ s₀, v ∈ τ := by
    intro v hv
    have hv_σ : v ∈ σ.1 := by
      rw [← (Δ.isFG σ.2.1).choose_spec]
      exact PointedCone.subset_hull (Finset.mem_filter.mp hv).1
    have hrest_σ : ∑ u ∈ s₀.erase v, u ∈ σ.1 := σ.1.sum_mem fun u hu ↦ by
      rw [← (Δ.isFG σ.2.1).choose_spec]
      exact PointedCone.subset_hull (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).1
    have hadd : v + ∑ u ∈ s₀.erase v, u ∈ τ := by
      rwa [Finset.add_sum_erase s₀ (fun u ↦ u) hv]
    exact (hτσ.add_mem_iff_mem hv_σ hrest_σ).mp hadd |>.1
  rw [← (Δ.isFG σ.2.1).choose_spec, Submodule.span_le]
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0; exact τ.zero_mem
  · exact hmem_s₀ v (Finset.mem_filter.mpr ⟨hv, hv0⟩)

/-- Every nonzero cone's barycenter is nonzero. -/
theorem barycenter_ne_zero (Δ : PolyhedralFan E)
    (σ : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) :
    Δ.barycenter σ ≠ 0 := by
  intro h0
  have hle : σ.1 ≤ ⊥ := Δ.mem_of_barycenter_mem_face σ (Δ.salient σ.2.1).bot_isFaceOf
    (h0 ▸ (⊥ : PointedCone ℝ E).zero_mem)
  exact σ.2.2 (le_bot_iff.mp hle)

private lemma exists_max_of_isChain (Δ : PolyhedralFan E)
    (S : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥})
    (hS : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1) (S : Set _))
    (hSne : S.Nonempty) :
    ∃ m ∈ S, ∀ a ∈ S, a.1 ≤ m.1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hSne Finset.not_nonempty_empty
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, Finset.mem_insert_self a ∅, fun b hb ↦ by rw [Finset.mem_singleton.mp hb]⟩
    · obtain ⟨m, hm, hmax⟩ := ih (hS.mono (by simp)) hsne
      have hne_am : a ≠ m := fun h ↦ has (h ▸ hm)
      rcases hS (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)) hne_am with hle | hle
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hle
        · exact hmax b hbs
      · refine ⟨a, Finset.mem_insert_self a s, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact le_rfl
        · exact (hmax b hbs).trans hle

private lemma sum_coe_eq {α : Type*} (T : Finset α) [DecidablePred (· ∈ T)]
    (b : T → ℝ) (g : α → E) :
    ∑ σ : T, b σ • g σ.1 = ∑ x ∈ T, (if hx : x ∈ T then b ⟨x, hx⟩ else 0) • g x := by
  have h : (∑ x ∈ T, (if hx : x ∈ T then b ⟨x, hx⟩ else 0) • g x) =
      ∑ σ : T, (if hx : σ.1 ∈ T then b ⟨σ.1, hx⟩ else 0) • g σ.1 :=
    (Finset.sum_coe_sort T fun x ↦ (if hx : x ∈ T then b ⟨x, hx⟩ else 0) • g x).symm
  rw [h]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [σ.2]

/-- **Chain linear independence**: the barycenters of any finite chain of nonzero cones of `Δ` are
`ℝ`-linearly independent. -/
theorem linearIndependent_barycenter_of_isChain (Δ : PolyhedralFan E)
    (S : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥})
    (hS : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1)
      (S : Set _)) :
    LinearIndependent ℝ (fun σ : S ↦ Δ.barycenter σ.1) := by
  classical
  have aux : ∀ n : ℕ, ∀ T : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥},
      T.card ≤ n →
      IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1) (T : Set _) →
      LinearIndependent ℝ (fun σ : T ↦ Δ.barycenter σ.1) := by
    intro n
    induction n with
    | zero =>
      intro T hcard _
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
      exact linearIndependent_empty_type
    | succ n ih =>
      intro T hcard hT
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · exact linearIndependent_empty_type
      obtain ⟨m, hmT, hm_max⟩ := Δ.exists_max_of_isChain T hT hTne
      let T' := T.erase m
      have hT'_card : (T.erase m).card ≤ n := by
        have := Finset.card_erase_lt_of_mem hmT; omega
      have hT'_chain : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦
          a.1 ≤ b.1) (T' : Set _) :=
        hT.mono (by simp [T'])
      have hIH := ih T' hT'_card hT'_chain
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcm_zero : c ⟨m, hmT⟩ = 0 := by
        by_contra hne
        have hpos_case (d : T → ℝ) (hd_sum : ∑ σ : T, d σ • Δ.barycenter σ.1 = 0)
            (hdm : 0 < d ⟨m, hmT⟩) : False := by
          let f : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} → ℝ :=
            fun x ↦ if hx : x ∈ T then d ⟨x, hx⟩ else 0
          have hsum_eq : d ⟨m, hmT⟩ • Δ.barycenter m + ∑ x ∈ T', f x • Δ.barycenter x = 0 := by
            rw [sum_coe_eq T d Δ.barycenter, ← Finset.add_sum_erase T _ hmT] at hd_sum
            simpa [f, hmT, T'] using hd_sum
          rcases T'.eq_empty_or_nonempty with hT'e | hT'ne
          · rw [hT'e, Finset.sum_empty, add_zero] at hsum_eq
            rcases smul_eq_zero.mp hsum_eq with h | h
            · linarith
            · exact Δ.barycenter_ne_zero m h
          · obtain ⟨m', hm'T', hm'_max⟩ := Δ.exists_max_of_isChain T' hT'_chain hT'ne
            have hm'T : m' ∈ T := Finset.mem_of_mem_erase hm'T'
            have hm'_ne : m' ≠ m := (Finset.mem_erase.mp hm'T').1
            have hface : m'.1.IsFaceOf m.1 := Δ.isFaceOf_of_le m.2.1 m'.2.1 (hm_max m' hm'T)
            let Tpos := T'.filter fun x ↦ 0 < f x
            let Tneg := T'.filter fun x ↦ f x < 0
            have hT'_split : ∑ x ∈ T', f x • Δ.barycenter x =
                ∑ x ∈ Tpos, f x • Δ.barycenter x - ∑ x ∈ Tneg, (-f x) • Δ.barycenter x := by
              have hunion : T' = Tpos ∪ Tneg ∪ T'.filter (fun x ↦ f x = 0) := by
                ext x; simp only [Tpos, Tneg, Finset.mem_union, Finset.mem_filter]
                exact ⟨fun hx ↦ (lt_trichotomy (f x) 0).elim
                    (fun h ↦ Or.inl (Or.inr ⟨hx, h⟩))
                    (fun h ↦ h.elim (fun h ↦ Or.inr ⟨hx, h⟩) (fun h ↦ Or.inl (Or.inl ⟨hx, h⟩))),
                  by rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx⟩
              have hdisj1 : Disjoint Tpos Tneg :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
              have hdisj2 : Disjoint (Tpos ∪ Tneg) (T'.filter fun x ↦ f x = 0) :=
                Finset.disjoint_left.mpr fun x h1 h2 ↦ by
                  simp only [Finset.mem_union, Finset.mem_filter, Tpos, Tneg] at h1 h2
                  rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
              have hzero : ∑ x ∈ T'.filter (fun x ↦ f x = 0), f x • Δ.barycenter x = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, zero_smul]
              rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hzero, add_zero,
                sub_eq_add_neg, ← Finset.sum_neg_distrib]
              congr 1; exact Finset.sum_congr rfl fun x _ ↦ by simp [neg_smul]
            have hsplit : d ⟨m, hmT⟩ • Δ.barycenter m + ∑ x ∈ Tpos, f x • Δ.barycenter x =
                ∑ x ∈ Tneg, (-f x) • Δ.barycenter x := by
              rw [hT'_split] at hsum_eq
              exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_assoc] using hsum_eq)
            have hrhs_mem : ∑ x ∈ Tneg, (-f x) • Δ.barycenter x ∈ m'.1 :=
              m'.1.sum_mem fun x hx ↦ PointedCone.smul_mem _
                (by linarith [(Finset.mem_filter.mp hx).2])
                (hm'_max x (Finset.mem_filter.mp hx).1 (Δ.barycenter_mem_cone x))
            have hpos_mem : ∑ x ∈ Tpos, f x • Δ.barycenter x ∈ m.1 :=
              m.1.sum_mem fun x hx ↦ PointedCone.smul_mem _
                (Finset.mem_filter.mp hx).2.le
                (hm_max x (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
                  (Δ.barycenter_mem_cone x))
            have hb_mem : Δ.barycenter m ∈ m'.1 :=
              hface.mem_of_smul_add_mem (Δ.barycenter_mem_cone m) hpos_mem hdm
                (hsplit ▸ hrhs_mem)
            exact hm'_ne (Subtype.ext (le_antisymm (hm_max m' hm'T)
              (Δ.mem_of_barycenter_mem_face m hface hb_mem)))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine hpos_case (-c) ?_ (by simp [hlt])
          simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
        · exact hpos_case c hc hgt
      have hc'_sum : ∑ σ : T', c ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩ • Δ.barycenter σ.1 = 0 := by
        rw [sum_coe_eq T c Δ.barycenter, ← Finset.add_sum_erase T _ hmT] at hc
        simp only [hmT, ↓reduceDIte, hcm_zero, zero_smul, zero_add] at hc
        rw [sum_coe_eq (T.erase m) _ Δ.barycenter]
        refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans hc
        simp [Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1]
      have hcz := Fintype.linearIndependent_iff.mp hIH
        (fun σ : T' ↦ c ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩) hc'_sum
      intro σ
      by_cases hσm : σ.1 = m
      · have : σ = ⟨m, hmT⟩ := Subtype.ext hσm; rwa [this]
      · exact hcz ⟨σ.1, Finset.mem_erase.mpr ⟨hσm, σ.2⟩⟩
  exact aux S.card S le_rfl hS

/-- **Unique barycentric representation**: if two finite chains `S₁, S₂` of nonzero cones of `Δ`
represent the same vector as strictly positive combinations of their barycenters, then `S₁ = S₂`
and the coefficients agree. -/
theorem barycentric_representation_unique (Δ : PolyhedralFan E)
    (S₁ S₂ : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥})
    (hS₁ : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1)
      (S₁ : Set _))
    (hS₂ : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1)
      (S₂ : Set _))
    (a₁ : S₁ → ℝ) (a₂ : S₂ → ℝ) (ha₁ : ∀ σ, 0 < a₁ σ) (ha₂ : ∀ τ, 0 < a₂ τ)
    (heq : ∑ σ : S₁, a₁ σ • Δ.barycenter σ.1 = ∑ τ : S₂, a₂ τ • Δ.barycenter τ.1) :
    S₁ = S₂ ∧ ∀ σ (h₁ : σ ∈ S₁) (h₂ : σ ∈ S₂), a₁ ⟨σ, h₁⟩ = a₂ ⟨σ, h₂⟩ := by
  classical
  have aux : ∀ n : ℕ, ∀ T₁ T₂ : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥},
      T₁.card + T₂.card ≤ n →
      IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1) (T₁ : Set _) →
      IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1) (T₂ : Set _) →
      ∀ (b₁ : T₁ → ℝ) (b₂ : T₂ → ℝ), (∀ σ, 0 < b₁ σ) → (∀ τ, 0 < b₂ τ) →
      ∑ σ : T₁, b₁ σ • Δ.barycenter σ.1 = ∑ τ : T₂, b₂ τ • Δ.barycenter τ.1 →
      T₁ = T₂ ∧ ∀ σ (h₁ : σ ∈ T₁) (h₂ : σ ∈ T₂), b₁ ⟨σ, h₁⟩ = b₂ ⟨σ, h₂⟩ := by
    intro n
    induction n with
    | zero =>
      intro T₁ T₂ hcard _ _ b₁ b₂ _ _ _
      have h1 : T₁ = ∅ := Finset.card_eq_zero.mp (by omega)
      have h2 : T₂ = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h1; subst h2
      exact ⟨rfl, fun _ h₁ _ ↦ False.elim (Finset.notMem_empty _ h₁)⟩
    | succ n ih =>
      intro T₁ T₂ hcard hT₁ hT₂ b₁ b₂ hb₁ hb₂ hsum
      have split_max (T : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥})
          (b : T → ℝ) (m : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) (hm : m ∈ T) :
          ∑ σ : T, b σ • Δ.barycenter σ.1 = b ⟨m, hm⟩ • Δ.barycenter m +
            ∑ σ : T.erase m, b ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩ • Δ.barycenter σ.1 := by
        rw [sum_coe_eq T b Δ.barycenter, sum_coe_eq (T.erase m) _ Δ.barycenter,
          ← Finset.add_sum_erase T _ hm]
        simp only [hm, ↓reduceDIte]
        congr 1
        exact Finset.sum_congr rfl fun x hx ↦ by
          simp [Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1]
      rcases T₁.eq_empty_or_nonempty with rfl | hT₁ne
      · rcases T₂.eq_empty_or_nonempty with rfl | hT₂ne
        · exact ⟨rfl, fun _ h₁ _ ↦ False.elim (Finset.notMem_empty _ h₁)⟩
        · obtain ⟨m, hm, _⟩ := Δ.exists_max_of_isChain T₂ hT₂ hT₂ne
          have hli := Fintype.linearIndependent_iff.mp
            (Δ.linearIndependent_barycenter_of_isChain T₂ hT₂) b₂ (by simpa using hsum.symm)
          exact absurd (hli ⟨m, hm⟩) (hb₂ ⟨m, hm⟩).ne'
      · rcases T₂.eq_empty_or_nonempty with rfl | hT₂ne
        · obtain ⟨m, hm, _⟩ := Δ.exists_max_of_isChain T₁ hT₁ hT₁ne
          have hli := Fintype.linearIndependent_iff.mp
            (Δ.linearIndependent_barycenter_of_isChain T₁ hT₁) b₁ (by simpa using hsum)
          exact absurd (hli ⟨m, hm⟩) (hb₁ ⟨m, hm⟩).ne'
        · obtain ⟨m₁, hm₁, hm₁_max⟩ := Δ.exists_max_of_isChain T₁ hT₁ hT₁ne
          obtain ⟨m₂, hm₂, hm₂_max⟩ := Δ.exists_max_of_isChain T₂ hT₂ hT₂ne
          have hmem₁ : ∑ σ : T₁, b₁ σ • Δ.barycenter σ.1 ∈ m₁.1 :=
            m₁.1.sum_mem fun σ _ ↦
              PointedCone.smul_mem _ (hb₁ σ).le (hm₁_max σ.1 σ.2 (Δ.barycenter_mem_cone σ.1))
          have hmem₂ : ∑ τ : T₂, b₂ τ • Δ.barycenter τ.1 ∈ m₂.1 :=
            m₂.1.sum_mem fun τ _ ↦
              PointedCone.smul_mem _ (hb₂ τ).le (hm₂_max τ.1 τ.2 (Δ.barycenter_mem_cone τ.1))
          have hx_inf : ∑ σ : T₁, b₁ σ • Δ.barycenter σ.1 ∈ m₁.1 ⊓ m₂.1 :=
            ⟨hmem₁, hsum ▸ hmem₂⟩
          have hm₁_le_inf : m₁.1 ≤ m₁.1 ⊓ m₂.1 := by
            have hrest : ∑ σ : T₁.erase m₁,
                b₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩ • Δ.barycenter σ.1 ∈ m₁.1 :=
              m₁.1.sum_mem fun σ _ ↦ PointedCone.smul_mem _
                (hb₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩).le
                (hm₁_max σ.1 (Finset.mem_of_mem_erase σ.2) (Δ.barycenter_mem_cone σ.1))
            have hb_inf : Δ.barycenter m₁ ∈ m₁.1 ⊓ m₂.1 :=
              (Δ.inf_isFaceOf_left m₁.2.1 m₂.2.1).mem_of_smul_add_mem
                (Δ.barycenter_mem_cone m₁) hrest (hb₁ ⟨m₁, hm₁⟩)
                ((split_max T₁ b₁ m₁ hm₁) ▸ hx_inf)
            exact Δ.mem_of_barycenter_mem_face m₁ (Δ.inf_isFaceOf_left m₁.2.1 m₂.2.1) hb_inf
          have hm₂_le_inf : m₂.1 ≤ m₁.1 ⊓ m₂.1 := by
            have hrest : ∑ τ : T₂.erase m₂,
                b₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩ • Δ.barycenter τ.1 ∈ m₂.1 :=
              m₂.1.sum_mem fun τ _ ↦ PointedCone.smul_mem _
                (hb₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩).le
                (hm₂_max τ.1 (Finset.mem_of_mem_erase τ.2) (Δ.barycenter_mem_cone τ.1))
            have hb_inf : Δ.barycenter m₂ ∈ m₁.1 ⊓ m₂.1 :=
              (Δ.inf_isFaceOf_right m₁.2.1 m₂.2.1).mem_of_smul_add_mem
                (Δ.barycenter_mem_cone m₂) hrest (hb₂ ⟨m₂, hm₂⟩)
                ((split_max T₂ b₂ m₂ hm₂) ▸ (hsum ▸ hx_inf))
            exact Δ.mem_of_barycenter_mem_face m₂ (Δ.inf_isFaceOf_right m₁.2.1 m₂.2.1) hb_inf
          have hm_eq : m₁ = m₂ :=
            Subtype.ext (le_antisymm (hm₁_le_inf.trans inf_le_right) (hm₂_le_inf.trans inf_le_left))
          subst hm_eq
          have hcoeff_eq : b₁ ⟨m₁, hm₁⟩ = b₂ ⟨m₁, hm₂⟩ := by
            have hnot_lt (U₁ U₂ : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥})
                (hU₁ : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦
                  a.1 ≤ b.1) (U₁ : Set _))
                (hU₂ : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦
                  a.1 ≤ b.1) (U₂ : Set _))
                (hmU₁ : m₁ ∈ U₁) (hmU₂ : m₁ ∈ U₂)
                (hmU₁_max : ∀ a ∈ U₁, a.1 ≤ m₁.1) (hmU₂_max : ∀ a ∈ U₂, a.1 ≤ m₁.1)
                (c₁ : U₁ → ℝ) (c₂ : U₂ → ℝ) (hc₁ : ∀ σ, 0 < c₁ σ) (hc₂ : ∀ τ, 0 < c₂ τ)
                (hcsum : ∑ σ : U₁, c₁ σ • Δ.barycenter σ.1 = ∑ τ : U₂, c₂ τ • Δ.barycenter τ.1)
                (hlt : c₁ ⟨m₁, hmU₁⟩ < c₂ ⟨m₁, hmU₂⟩) : False := by
              rw [split_max U₁ c₁ m₁ hmU₁, split_max U₂ c₂ m₁ hmU₂] at hcsum
              have hsub : ∑ σ : U₁.erase m₁,
                  c₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩ • Δ.barycenter σ.1 =
                  (c₂ ⟨m₁, hmU₂⟩ - c₁ ⟨m₁, hmU₁⟩) • Δ.barycenter m₁ +
                    ∑ τ : U₂.erase m₁,
                      c₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩ • Δ.barycenter τ.1 := by
                have h := congrArg (· - c₁ ⟨m₁, hmU₁⟩ • Δ.barycenter m₁) hcsum
                simp only [add_sub_cancel_left] at h
                rw [h, sub_smul]
                abel
              rcases (U₁.erase m₁).eq_empty_or_nonempty with hU₁e | hU₁ne
              · have hzero_lhs : ∑ σ : U₁.erase m₁,
                    c₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩ • Δ.barycenter σ.1 = 0 :=
                  Finset.sum_eq_zero fun σ _ ↦ False.elim (by
                    have hmem := σ.2; simp [hU₁e] at hmem)
                rw [hzero_lhs] at hsub
                let g : U₂ → ℝ := fun τ ↦ if τ.1 = m₁ then c₂ ⟨m₁, hmU₂⟩ - c₁ ⟨m₁, hmU₁⟩ else c₂ τ
                have hzero : ∑ τ : U₂, g τ • Δ.barycenter τ.1 = 0 := by
                  rw [split_max U₂ g m₁ hmU₂]
                  have hcongr : ∑ τ : U₂.erase m₁,
                      g ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩ • Δ.barycenter τ.1 =
                      ∑ τ : U₂.erase m₁,
                        c₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩ • Δ.barycenter τ.1 :=
                    Finset.sum_congr rfl fun τ _ ↦ by
                      simp only [g, (Finset.mem_erase.mp τ.2).1, ↓reduceIte]
                  have hg_m : g ⟨m₁, hmU₂⟩ = c₂ ⟨m₁, hmU₂⟩ - c₁ ⟨m₁, hmU₁⟩ := by
                    simp [g]
                  rw [hg_m, hcongr, ← hsub]
                have hli := Fintype.linearIndependent_iff.mp
                  (Δ.linearIndependent_barycenter_of_isChain U₂ hU₂) g hzero
                have hm_val : g ⟨m₁, hmU₂⟩ = 0 := hli ⟨m₁, hmU₂⟩
                simp only [g, ↓reduceIte] at hm_val
                linarith
              · have hU₁'_chain : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦
                    a.1 ≤ b.1) ((U₁.erase m₁ : Finset _) : Set _) := hU₁.mono (by simp)
                obtain ⟨m', hm'U₁, hm'_max⟩ :=
                  Δ.exists_max_of_isChain (U₁.erase m₁) hU₁'_chain hU₁ne
                have hm'U : m' ∈ U₁ := Finset.mem_of_mem_erase hm'U₁
                have hm'_ne : m' ≠ m₁ := (Finset.mem_erase.mp hm'U₁).1
                have hface : m'.1.IsFaceOf m₁.1 :=
                  Δ.isFaceOf_of_le m₁.2.1 m'.2.1 (hmU₁_max m' hm'U)
                have hlhs_mem : ∑ σ : U₁.erase m₁,
                    c₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩ • Δ.barycenter σ.1 ∈ m'.1 :=
                  m'.1.sum_mem fun σ _ ↦ PointedCone.smul_mem _
                    (hc₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩).le
                    (hm'_max σ.1 σ.2 (Δ.barycenter_mem_cone σ.1))
                have hrhs_rest : ∑ τ : U₂.erase m₁,
                    c₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩ • Δ.barycenter τ.1 ∈ m₁.1 :=
                  m₁.1.sum_mem fun τ _ ↦ PointedCone.smul_mem _
                    (hc₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩).le
                    (hmU₂_max τ.1 (Finset.mem_of_mem_erase τ.2) (Δ.barycenter_mem_cone τ.1))
                have hb_mem : Δ.barycenter m₁ ∈ m'.1 :=
                  hface.mem_of_smul_add_mem (Δ.barycenter_mem_cone m₁) hrhs_rest
                    (sub_pos.mpr hlt) (hsub ▸ hlhs_mem)
                exact hm'_ne (Subtype.ext (le_antisymm (hmU₁_max m' hm'U)
                  (Δ.mem_of_barycenter_mem_face m₁ hface hb_mem)))
            rcases lt_trichotomy (b₁ ⟨m₁, hm₁⟩) (b₂ ⟨m₁, hm₂⟩) with hlt | heq' | hgt
            · exact absurd hlt (fun h ↦
                hnot_lt T₁ T₂ hT₁ hT₂ hm₁ hm₂ hm₁_max hm₂_max b₁ b₂ hb₁ hb₂ hsum h)
            · exact heq'
            · exact absurd hgt (fun h ↦
                hnot_lt T₂ T₁ hT₂ hT₁ hm₂ hm₁ hm₂_max hm₁_max b₂ b₁ hb₂ hb₁ hsum.symm h)
          have hsum_erase : ∑ σ : T₁.erase m₁,
              b₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩ • Δ.barycenter σ.1 =
              ∑ τ : T₂.erase m₁,
                b₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩ • Δ.barycenter τ.1 := by
            rw [split_max T₁ b₁ m₁ hm₁, split_max T₂ b₂ m₁ hm₂, hcoeff_eq] at hsum
            exact add_left_cancel hsum
          have hcard_erase : (T₁.erase m₁).card + (T₂.erase m₁).card ≤ n := by
            have h1 := Finset.card_erase_lt_of_mem hm₁
            have h2 := Finset.card_erase_lt_of_mem hm₂
            omega
          obtain ⟨hTeq, hceq⟩ := ih (T₁.erase m₁) (T₂.erase m₁) hcard_erase (hT₁.mono (by simp))
            (hT₂.mono (by simp)) (fun σ ↦ b₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩)
            (fun τ ↦ b₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩)
            (fun σ ↦ hb₁ ⟨σ.1, Finset.mem_of_mem_erase σ.2⟩)
            (fun τ ↦ hb₂ ⟨τ.1, Finset.mem_of_mem_erase τ.2⟩) hsum_erase
          have hT12 : T₁ = T₂ := by
            rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, hTeq]
          refine ⟨hT12, fun σ h₁ h₂ ↦ ?_⟩
          by_cases hσm : σ = m₁
          · subst hσm; exact hcoeff_eq
          · exact hceq σ (Finset.mem_erase.mpr ⟨hσm, h₁⟩) (Finset.mem_erase.mpr ⟨hσm, h₂⟩)
  exact aux (S₁.card + S₂.card) S₁ S₂ le_rfl hS₁ hS₂ a₁ a₂ ha₁ ha₂ heq

private lemma inf_hull_barycenter_eq (Δ : PolyhedralFan E)
    (S₁ S₂ : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥})
    (hS₁ : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1)
      (S₁ : Set _))
    (hS₂ : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1)
      (S₂ : Set _)) :
    PointedCone.hull ℝ (Δ.barycenter '' (S₁ : Set _)) ⊓
        PointedCone.hull ℝ (Δ.barycenter '' (S₂ : Set _)) =
      PointedCone.hull ℝ (Δ.barycenter '' ((S₁ ∩ S₂ : Finset _) : Set _)) := by
  classical
  refine le_antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    (le_inf (Submodule.span_mono (Set.image_mono (by simp)))
      (Submodule.span_mono (Set.image_mono (by simp))))
  have extract (S : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥})
      (hx : x ∈ PointedCone.hull ℝ (Δ.barycenter '' (S : Set _))) :
      ∃ S' ⊆ S, ∃ a : S' → ℝ, (∀ σ, 0 < a σ) ∧ ∑ σ : S', a σ • Δ.barycenter σ.1 = x := by
    have himg : Δ.barycenter '' (S : Set _) = Set.range (fun σ : S ↦ Δ.barycenter σ.1) := by
      ext y; simp
    rw [himg, ← Set.image_univ] at hx
    obtain ⟨c, -, hc_nn, hcx⟩ := PointedCone.mem_hull_image_iff_linearCombination.mp hx
    let S' := S.filter fun σ ↦ if h : σ ∈ S then 0 < c ⟨σ, h⟩ else False
    refine ⟨S', Finset.filter_subset _ S,
      fun σ ↦ c ⟨σ.1, Finset.filter_subset _ S σ.2⟩,
      fun σ ↦ by simpa [Finset.filter_subset _ S σ.2] using (Finset.mem_filter.mp σ.2).2, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hcx
    have hsum1 : ∑ σ ∈ S', (if h : σ ∈ S then c ⟨σ, h⟩ else 0) • Δ.barycenter σ =
        ∑ σ ∈ S, (if h : σ ∈ S then c ⟨σ, h⟩ else 0) • Δ.barycenter σ := by
      refine Finset.sum_subset (Finset.filter_subset _ S) fun σ hσ hσ' ↦ ?_
      have hc0 : c ⟨σ, hσ⟩ = 0 :=
        le_antisymm (not_lt.mp fun hlt ↦ hσ' (Finset.mem_filter.mpr ⟨hσ, by simp [hσ, hlt]⟩))
          (hc_nn ⟨σ, hσ⟩)
      simp [hσ, hc0]
    have hcongr : ∑ x ∈ S', (if hx : x ∈ S' then c ⟨x, Finset.filter_subset _ S hx⟩ else 0) •
        Δ.barycenter x = ∑ σ ∈ S', (if h : σ ∈ S then c ⟨σ, h⟩ else 0) • Δ.barycenter σ :=
      Finset.sum_congr rfl fun σ hσ ↦ by simp [hσ, Finset.filter_subset _ S hσ]
    rw [sum_coe_eq S' _ Δ.barycenter, hcongr, hsum1, ← sum_coe_eq S c Δ.barycenter, hcx]
  obtain ⟨S₁', hS₁'sub, a₁, ha₁, hsum₁⟩ := extract S₁ hx₁
  obtain ⟨S₂', hS₂'sub, a₂, ha₂, hsum₂⟩ := extract S₂ hx₂
  obtain ⟨hS_eq, -⟩ := Δ.barycentric_representation_unique S₁' S₂'
    (hS₁.mono (by simp [hS₁'sub])) (hS₂.mono (by simp [hS₂'sub])) a₁ a₂ ha₁ ha₂
    (hsum₁.trans hsum₂.symm)
  rw [← hsum₁]
  refine Submodule.sum_mem _ fun σ _ ↦ PointedCone.smul_mem _ (ha₁ σ).le
    (PointedCone.subset_hull
      ⟨σ.1, Finset.mem_inter.mpr ⟨hS₁'sub σ.2, hS₂'sub (hS_eq ▸ σ.2)⟩, rfl⟩)

private lemma isFaceOf_hull_subset_of_isChain (Δ : PolyhedralFan E)
    (S₁ S₂ : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥})
    (hS₁ : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1)
      (S₁ : Set _))
    (hsub : S₂ ⊆ S₁) :
    (PointedCone.hull ℝ (Δ.barycenter '' (S₂ : Set _))).IsFaceOf
      (PointedCone.hull ℝ (Δ.barycenter '' (S₁ : Set _))) := by
  have h1 : PointedCone.hull ℝ (Δ.barycenter '' (S₁ : Set _)) =
      PointedCone.hull ℝ (Set.range fun σ : S₁ ↦ Δ.barycenter σ.1) := by
    congr 1; ext x; simp
  have h2 : Δ.barycenter '' (S₂ : Set _) =
      (fun σ : S₁ ↦ Δ.barycenter σ.1) '' {σ : S₁ | σ.1 ∈ S₂} := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨⟨σ, hsub hσ⟩, hσ, rfl⟩
    · rintro ⟨⟨σ, _⟩, hmem, rfl⟩; exact ⟨σ, hmem, rfl⟩
  rw [h2]
  exact PointedCone.isFaceOf_hull_image (Δ.linearIndependent_barycenter_of_isChain S₁ hS₁) h1 _

private lemma isChain_empty_finset (Δ : PolyhedralFan E) :
    IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1)
      ((∅ : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) : Set _) := by
  intro a ha; simp at ha

private lemma isChain_singleton_finset (Δ : PolyhedralFan E)
    (σ : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) :
    IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1)
      (({σ} : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) : Set _) := by
  intro a ha b hb hab
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
  exact absurd (ha.trans hb.symm) hab

/-- The **barycentric refinement** `Δ.barycentricRefinement` of an arbitrary polyhedral fan `Δ`
in a real vector space `E`, whose cones are generated by chains of nonzero cones of `Δ`. -/
noncomputable def barycentricRefinement (Δ : PolyhedralFan E) : PolyhedralFan E where
  cones := {τ | ∃ S : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥},
    IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1) (S : Set _) ∧
      τ = PointedCone.hull ℝ (Δ.barycenter '' (S : Set _))}
  finite_cones := by
    let _ : Finite {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} :=
      (Δ.finite_cones.subset (t := {σ | σ ∈ Δ.cones ∧ σ ≠ ⊥}) fun _ h ↦ h.1).to_subtype
    let f : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} → PointedCone ℝ E :=
      fun S ↦ PointedCone.hull ℝ (Δ.barycenter '' (S : Set _))
    exact (Set.finite_range f).subset fun _ ⟨S, _, h⟩ ↦ ⟨S, h.symm⟩
  isFG := by
    classical
    rintro _ ⟨S, _, rfl⟩
    exact ⟨S.image Δ.barycenter, by rw [Finset.coe_image]⟩
  salient := by
    rintro _ ⟨S, hS, rfl⟩
    have himg : Δ.barycenter '' (S : Set _) = Set.range (fun σ : S ↦ Δ.barycenter σ.1) := by
      ext x; simp
    rw [himg]
    exact PointedCone.salient_hull_range (Δ.linearIndependent_barycenter_of_isChain S hS)
  mem_of_isFaceOf := by
    classical
    rintro _ τ ⟨S, hS, rfl⟩ hτ
    have hτeq := hτ.eq_hull_inter_of_eq_hull (s := Δ.barycenter '' (S : Set _)) rfl
    let S' := S.filter fun σ ↦ Δ.barycenter σ ∈ τ
    refine ⟨S', hS.mono fun _ hx ↦ (Finset.mem_filter.mp hx).1, ?_⟩
    rw [hτeq]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter, S']
    exact ⟨fun ⟨⟨σ, hσ, h⟩, hx⟩ ↦ ⟨σ, ⟨hσ, h ▸ hx⟩, h⟩,
      fun ⟨σ, ⟨hσ, hx⟩, h⟩ ↦ ⟨⟨σ, hσ, h⟩, h ▸ hx⟩⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩
    rw [Δ.inf_hull_barycenter_eq S₁ S₂ hS₁ hS₂]
    exact Δ.isFaceOf_hull_subset_of_isChain S₁ (S₁ ∩ S₂) hS₁ Finset.inter_subset_left

/-- Membership in `Δ.barycentricRefinement.cones`. -/
@[simp, grind =]
theorem mem_barycentricRefinement_cones {Δ : PolyhedralFan E} {τ : PointedCone ℝ E} :
    τ ∈ Δ.barycentricRefinement.cones ↔
      ∃ S : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥},
        IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1) (S : Set _) ∧
          τ = PointedCone.hull ℝ (Δ.barycenter '' (S : Set _)) := Iff.rfl

/-- `Δ.barycentricRefinement` is always simplicial (without finite-dimensionality). -/
theorem isSimplicial_barycentricRefinement (Δ : PolyhedralFan E) :
    Δ.barycentricRefinement.IsSimplicial := by
  rintro _ ⟨S, hS, rfl⟩
  refine ⟨Δ.barycenter '' (S : Set _), (S.finite_toSet.image _), ?_, rfl⟩
  have hli := Δ.linearIndependent_barycenter_of_isChain S hS
  have himg : Set.range (fun σ : S ↦ Δ.barycenter σ.1) = Δ.barycenter '' (S : Set _) := by
    ext x; simp
  rw [← himg]
  exact hli.linearIndepOn_id

/-- `Δ.barycenter` is a ray-generating family for `Δ.barycentricRefinement`. -/
theorem hasRayGenerators_barycentricRefinement (Δ : PolyhedralFan E) :
    Δ.barycentricRefinement.HasRayGenerators Δ.barycenter := by
  classical
  refine ⟨Δ.barycenter_ne_zero, ?_, ?_, ?_⟩
  · intro σ₁ σ₂ heq
    dsimp only at heq
    have hmem : Δ.barycenter σ₁ ∈ PointedCone.hull ℝ ({Δ.barycenter σ₂} : Set E) := by
      rw [← heq]; exact PointedCone.subset_hull (Set.mem_singleton _)
    obtain ⟨c, hc0, hceq⟩ := PointedCone.mem_hull_singleton.mp hmem
    have hcpos : 0 < c := lt_of_le_of_ne hc0 fun h ↦ by
      rw [← h, zero_smul] at hceq; exact Δ.barycenter_ne_zero σ₁ hceq.symm
    have hsum : ∑ τ : ({σ₁} : Finset _), (1 : ℝ) • Δ.barycenter τ.1 =
        ∑ τ : ({σ₂} : Finset _), c • Δ.barycenter τ.1 := by
      simpa using hceq.symm
    have huniq := Δ.barycentric_representation_unique {σ₁} {σ₂}
      (isChain_singleton_finset Δ σ₁) (isChain_singleton_finset Δ σ₂)
      (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_pos) (fun _ ↦ hcpos) hsum
    exact Finset.singleton_injective huniq.1
  · rintro _ ⟨S, hS, rfl⟩
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨σ, PointedCone.subset_hull ⟨σ, hσ, rfl⟩, h⟩, ?_⟩
    rintro ⟨σ₀, hmem, rfl⟩
    have himg : Δ.barycenter '' (S : Set _) = Set.range (fun σ : S ↦ Δ.barycenter σ.1) := by
      ext y; simp
    rw [himg, ← Set.image_univ] at hmem
    obtain ⟨c, -, hc0, hcsum⟩ := PointedCone.mem_hull_image_iff_linearCombination.mp hmem
    let S' := S.filter fun σ ↦ if h : σ ∈ S then 0 < c ⟨σ, h⟩ else False
    have hS'_sum : ∑ σ : S',
        c ⟨σ.1, Finset.filter_subset _ S σ.2⟩ • Δ.barycenter σ.1 =
        ∑ τ : ({σ₀} : Finset _), (1 : ℝ) • Δ.barycenter τ.1 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hcsum
      simp only [Finset.univ_unique, Finset.default_singleton, one_smul, Finset.sum_singleton]
      have h1 : ∑ σ ∈ S', (if h : σ ∈ S then c ⟨σ, h⟩ else 0) • Δ.barycenter σ =
          ∑ σ ∈ S, (if h : σ ∈ S then c ⟨σ, h⟩ else 0) • Δ.barycenter σ := by
        refine Finset.sum_subset (Finset.filter_subset _ S) fun σ hσ hσ' ↦ ?_
        have hc0' : c ⟨σ, hσ⟩ = 0 := le_antisymm
          (not_lt.mp fun h ↦ hσ' (Finset.mem_filter.mpr ⟨hσ, by simp [hσ, h]⟩)) (hc0 ⟨σ, hσ⟩)
        simp [hσ, hc0']
      have hcongr : ∑ x ∈ S', (if hx : x ∈ S' then c ⟨x, Finset.filter_subset _ S hx⟩ else 0) •
          Δ.barycenter x = ∑ σ ∈ S', (if h : σ ∈ S then c ⟨σ, h⟩ else 0) • Δ.barycenter σ :=
        Finset.sum_congr rfl fun σ hσ ↦ by simp [hσ, Finset.filter_subset _ S hσ]
      rw [sum_coe_eq S' _ Δ.barycenter, hcongr, h1, ← sum_coe_eq S c Δ.barycenter, hcsum]
    have huniq := Δ.barycentric_representation_unique S' {σ₀}
      (hS.mono fun _ hx ↦ Finset.filter_subset _ S hx)
      (isChain_singleton_finset Δ σ₀)
      (fun σ ↦ c ⟨σ.1, Finset.filter_subset _ S σ.2⟩) (fun _ ↦ 1)
      (fun σ ↦ by simpa [Finset.filter_subset _ S σ.2] using (Finset.mem_filter.mp σ.2).2)
      (fun _ ↦ one_pos) hS'_sum
    have hmem_S' : σ₀ ∈ S' := by rw [huniq.1]; exact Finset.mem_singleton_self _
    exact ⟨σ₀, (Finset.mem_filter.mp hmem_S').1, rfl⟩
  · intro σ
    exact ⟨{σ}, isChain_singleton_finset Δ σ, by simp⟩

/-- Existential finite-indexed version of `hasRayGenerators_barycentricRefinement`. -/
theorem exists_hasRayGenerators_barycentricRefinement (Δ : PolyhedralFan E) :
    ∃ (n : ℕ) (v : Fin n → E), Δ.barycentricRefinement.HasRayGenerators v := by
  let _ : Finite {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} :=
    (Δ.finite_cones.subset (t := {σ | σ ∈ Δ.cones ∧ σ ≠ ⊥}) fun _ h ↦ h.1).to_subtype
  let e := Finite.equivFin {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}
  refine ⟨_, Δ.barycenter ∘ e.symm, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := Δ.hasRayGenerators_barycentricRefinement
  refine ⟨fun i ↦ h1 (e.symm i), fun i j hij ↦ e.symm.injective (h2 hij), fun τ hτ ↦ ?_,
    fun i ↦ h4 (e.symm i)⟩
  conv_lhs => rw [h3 τ hτ]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨e σ, by simpa using hσ, by simpa using h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨e.symm i, hi, h⟩⟩

end BarycentricAlgebra

section BarycentricFinDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, the barycenter `Δ.barycenter σ` lies in the
relative interior `intrinsicInterior ℝ (σ.1 : Set E)`. -/
theorem barycenter_mem_intrinsicInterior (Δ : PolyhedralFan E)
    (σ : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥}) :
    Δ.barycenter σ ∈ intrinsicInterior ℝ (σ.1 : Set E) := by
  obtain ⟨τ, ⟨hτσ, hτint⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (Δ.isFG σ.2.1)
      (Δ.barycenter_mem_cone σ)
  have hle := Δ.mem_of_barycenter_mem_face σ hτσ (intrinsicInterior_subset hτint)
  rwa [le_antisymm hτσ.le hle] at hτint

private lemma exists_dual_pos_of_salient (ω : PointedCone ℝ E) (hfg : ω.FG)
    (hsal : (ω : ConvexCone ℝ E).Salient) {b : E} (hb : b ∈ ω) (hb0 : b ≠ 0) :
    ∃ φ : Module.Dual ℝ E, (∀ x ∈ ω, 0 ≤ φ x) ∧ 0 < φ b := by
  classical
  obtain ⟨Ψ, hΨ⟩ := PointedCone.fg_iff_dualFG.mp hfg
  have hmem (φ : Module.Dual ℝ E) (hφ : φ ∈ Ψ) : ∀ x ∈ ω, 0 ≤ φ x := by
    intro x hx
    have : x ∈ PointedCone.dual LinearMap.id (Ψ : Set (Module.Dual ℝ E)) := hΨ ▸ hx
    simpa using this hφ
  by_contra hnone
  push Not at hnone
  have hneg : -b ∈ ω := by
    rw [← hΨ]
    intro φ hφ
    have h0 := hmem φ (Finset.mem_coe.mp hφ) b hb
    have hle := hnone φ (hmem φ (Finset.mem_coe.mp hφ))
    simpa [LinearMap.id_apply] using show 0 ≤ -φ b by linarith
  exact hsal b hb hb0 hneg

/-- Every cone of `Δ` is a union of cones of `Δ.barycentricRefinement` contained in it:
`Δ.barycentricRefinement.Refines Δ`. -/
theorem refines_barycentricRefinement (Δ : PolyhedralFan E) :
    Δ.barycentricRefinement.Refines Δ := by
  classical
  have key : ∀ n : ℕ, ∀ ω ∈ Δ.cones, Module.finrank ℝ (Submodule.span ℝ (ω : Set E)) ≤ n →
      ∀ x ∈ ω, ∃ S : Finset {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥},
        IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1) (S : Set _) ∧
        (∀ σ ∈ S, σ.1 ≤ ω) ∧
        x ∈ PointedCone.hull ℝ (Δ.barycenter '' (S : Set _)) := by
    intro n
    induction n with
    | zero =>
      intro ω _ hdim x hx
      have hspan0 : Submodule.span ℝ (ω : Set E) = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      have hx0 : x = 0 := (Submodule.mem_bot ℝ).mp (hspan0 ▸ Submodule.subset_span hx)
      subst hx0
      exact ⟨∅, isChain_empty_finset Δ,
        fun _ h ↦ False.elim (Finset.notMem_empty _ h), Submodule.zero_mem _⟩
    | succ n ih =>
      intro ω hω hdim x hx
      by_cases hω_bot : ω = ⊥
      · subst hω_bot
        rw [(Submodule.mem_bot ℝ).mp hx]
        exact ⟨∅, isChain_empty_finset Δ,
          fun _ h ↦ False.elim (Finset.notMem_empty _ h), Submodule.zero_mem _⟩
      let ω₀ : {σ : PointedCone ℝ E // σ ∈ Δ.cones ∧ σ ≠ ⊥} := ⟨ω, hω, hω_bot⟩
      let b : E := Δ.barycenter ω₀
      obtain ⟨φ, hφ_nn, hφ_pos⟩ :=
        exists_dual_pos_of_salient ω (Δ.isFG hω) (Δ.salient hω)
          (Δ.barycenter_mem_cone ω₀) (Δ.barycenter_ne_zero ω₀)
      let Tset : Set ℝ := {t : ℝ | 0 ≤ t ∧ x - t • b ∈ ω}
      have hT_closed : IsClosed Tset := by
        have hω_closed : IsClosed (ω : Set E) := PointedCone.FG.isClosed (Δ.isFG hω)
        have hcont : Continuous (fun t : ℝ ↦ x - t • b) :=
          continuous_const.sub (continuous_id.smul continuous_const)
        exact isClosed_Ici.inter (hω_closed.preimage hcont)
      have hT_cpt : IsCompact Tset := IsCompact.of_isClosed_subset isCompact_Icc hT_closed
        fun t ht ↦ ⟨ht.1, by
          have := hφ_nn _ ht.2
          rw [map_sub, map_smul, smul_eq_mul] at this
          exact (le_div_iff₀ hφ_pos).mpr (by linarith)⟩
      have h0T : (0 : ℝ) ∈ Tset := ⟨le_rfl, by simpa using hx⟩
      obtain ⟨t₀, ht₀, ht₀_max⟩ := hT_cpt.exists_isMaxOn ⟨0, h0T⟩ continuousOn_id
      let y : E := x - t₀ • b
      have hyω : y ∈ ω := ht₀.2
      have hy_not_int : y ∉ intrinsicInterior ℝ (ω : Set E) := by
        intro hyint
        have hyint' := (TauCeti.mem_intrinsicInterior_iff_eventually).mp hyint
        have hb_aff : b ∈ affineSpan ℝ (ω : Set E) :=
          subset_affineSpan ℝ _ (Δ.barycenter_mem_cone ω₀)
        have h0_aff : (0 : E) ∈ affineSpan ℝ (ω : Set E) :=
          subset_affineSpan ℝ _ ω.zero_mem
        have hline_aff (δ : ℝ) : y - δ • b ∈ affineSpan ℝ (ω : Set E) := by
          have h1 : y - δ • b = (-δ) • (b -ᵥ 0) +ᵥ y := by
            rw [vsub_eq_sub, sub_zero, vadd_eq_add, neg_smul, sub_eq_add_neg, add_comm]
          rw [h1]
          exact AffineSubspace.vadd_mem_of_mem_direction
            ((affineSpan ℝ (ω : Set E)).direction.smul_mem (-δ)
              (AffineSubspace.vsub_mem_direction hb_aff h0_aff))
            hyint'.1
        have htend : Filter.Tendsto (fun δ : ℝ ↦ y - δ • b) (𝓝 (0 : ℝ)) (𝓝 y) := by
          have hcont : Continuous (fun δ : ℝ ↦ y - δ • b) :=
            continuous_const.sub (continuous_id.smul continuous_const)
          simpa using hcont.continuousAt (x := (0 : ℝ)).tendsto
        obtain ⟨δ, hδpos, hδmem⟩ :=
          ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))).and
            ((htend.mono_left nhdsWithin_le_nhds).eventually hyint'.2)).exists
        have hδ_T : t₀ + δ ∈ Tset := by
          refine ⟨by linarith [ht₀.1, mem_Ioi.mp hδpos], ?_⟩
          have heq : x - (t₀ + δ) • b = y - δ • b := by simp only [y, add_smul]; abel
          rw [heq]
          exact hδmem (hline_aff δ)
        have hle : t₀ + δ ≤ t₀ := ht₀_max hδ_T
        linarith [mem_Ioi.mp hδpos]
      obtain ⟨τ, ⟨hτω, hyτ⟩, -⟩ :=
        PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (Δ.isFG hω) hyω
      have hτ_ne : τ ≠ ω := fun h ↦ hy_not_int (h ▸ hyτ)
      have hτ_mem : τ ∈ Δ.cones := Δ.mem_of_isFaceOf hω hτω
      have hspan_lt : Module.finrank ℝ (Submodule.span ℝ (τ : Set E)) <
          Module.finrank ℝ (Submodule.span ℝ (ω : Set E)) := by
        have hspan_le : Submodule.span ℝ (τ : Set E) ≤ Submodule.span ℝ (ω : Set E) :=
          Submodule.span_mono hτω.le
        have hspan_ne : Submodule.span ℝ (τ : Set E) ≠ Submodule.span ℝ (ω : Set E) := by
          intro heq
          obtain ⟨f, _, hτ_eq⟩ :=
            PointedCone.IsFaceOf.exists_nonneg_linear_inf_ker hτω (Δ.isFG hω)
          have hf0_τ : ∀ z ∈ τ, f z = 0 := fun z hz ↦ (hτ_eq ▸ hz).2
          have hf0_span : Submodule.span ℝ (τ : Set E) ≤ LinearMap.ker f :=
            Submodule.span_le.mpr hf0_τ
          rw [heq] at hf0_span
          have hω_le : ω ≤ τ := by
            rw [← hτ_eq]
            exact fun z hz ↦ ⟨hz, hf0_span (Submodule.subset_span hz)⟩
          exact hτ_ne (le_antisymm hτω.le hω_le)
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hspan_le hspan_ne)
      obtain ⟨S', hS'_chain, hS'_le, hyS'⟩ :=
        ih τ hτ_mem (by omega) y (intrinsicInterior_subset hyτ)
      refine ⟨insert ω₀ S', ?_, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact Or.inr ((hS'_le b hb).trans hτω.le)
        · exact Or.inl ((hS'_le a ha).trans hτω.le)
        · exact hS'_chain ha hb hab
      · intro σ hσ
        rcases Finset.mem_insert.mp hσ with rfl | hσ'
        · exact le_rfl
        · exact (hS'_le σ hσ').trans hτω.le
      · have hx_eq : x = t₀ • b + y := by simp [y]
        rw [hx_eq]
        exact Submodule.add_mem _ (PointedCone.smul_mem _ ht₀.1
            (PointedCone.subset_hull ⟨ω₀, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩))
          (Submodule.span_mono (Set.image_mono (by simp)) hyS')
  rw [refines_iff]
  intro ω hω
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun _ h ↦ h.2)
  obtain ⟨S, hS_chain, hS_le, hxS⟩ :=
    key (Module.finrank ℝ (Submodule.span ℝ (ω : Set E))) ω hω le_rfl x hx
  refine Set.mem_biUnion ⟨⟨S, hS_chain, rfl⟩, ?_⟩ hxS
  rw [Submodule.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  exact hS_le σ hσ (Δ.barycenter_mem_cone σ)

/-- When `Δ.cones.Nonempty`, `Δ.barycentricRefinement` has the same support as `Δ`. -/
theorem support_barycentricRefinement {Δ : PolyhedralFan E} (hne : Δ.cones.Nonempty) :
    Δ.barycentricRefinement.support = Δ.support := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) Δ.refines_barycentricRefinement.support_subset
  obtain ⟨_, ⟨S, hS, rfl⟩, hxS⟩ := Δ.barycentricRefinement.mem_support.mp hx
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · obtain ⟨σ, hσ⟩ := hne
    have hx0 : x = 0 := by simpa using hxS
    exact hx0 ▸ Δ.subset_support hσ σ.zero_mem
  · obtain ⟨m, _, hm_max⟩ := Δ.exists_max_of_isChain S hS hSne
    refine Δ.subset_support m.2.1 ?_
    have hsub : PointedCone.hull ℝ (Δ.barycenter '' (S : Set _)) ≤ m.1 := by
      rw [Submodule.span_le]
      rintro _ ⟨σ, hσ, rfl⟩
      exact hm_max σ hσ (Δ.barycenter_mem_cone σ)
    exact hsub hxS

/-- If `Δ` is complete, then `Δ.barycentricRefinement` is complete. -/
theorem isComplete_barycentricRefinement {Δ : PolyhedralFan E} (hΔ : Δ.IsComplete) :
    Δ.barycentricRefinement.IsComplete := by
  obtain ⟨σ, hσ, -⟩ := Δ.isComplete_iff.mp hΔ 0
  rw [isComplete_def, support_barycentricRefinement ⟨σ, hσ⟩]
  rwa [isComplete_def] at hΔ

end BarycentricFinDim

section MaximalConesBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite set of full-dimensional (`Submodule.span ℝ (σ : Set E) = ⊤`) cones of `Δ`. -/
noncomputable def maximalCones (Δ : PolyhedralFan E) : Finset (PointedCone ℝ E) := by
  classical
  exact Δ.finite_cones.toFinset.filter fun σ ↦ Submodule.span ℝ (σ : Set E) = ⊤

/-- Membership in `PolyhedralFan.maximalCones`. -/
@[simp, grind =]
theorem mem_maximalCones {Δ : PolyhedralFan E} {σ : PointedCone ℝ E} :
    σ ∈ Δ.maximalCones ↔ σ ∈ Δ.cones ∧ Submodule.span ℝ (σ : Set E) = ⊤ := by
  classical
  simp [maximalCones]

private lemma span_coe_hull_eq_span (s : Set E) :
    Submodule.span ℝ (PointedCone.hull ℝ s : Set E) = Submodule.span ℝ s := by
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
    (Submodule.span_mono PointedCone.subset_hull)
  exact Submodule.span_induction (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ha ↦ Submodule.smul_mem _ (c : ℝ) ha) hx

end MaximalConesBasic

section MaximalConesRayStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every full-dimensional cone of a simplicial fan with ray generators `v` has exactly
`Module.finrank ℝ E` linearly independent active ray generators spanning `⊤` and `σ`. -/
theorem maximalCone_ray_structure {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.maximalCones) :
    (activeRays v σ).card = Module.finrank ℝ E ∧
      LinearIndependent ℝ (fun i : activeRays v σ ↦ v i.1) ∧
      Submodule.span ℝ ((fun i : activeRays v σ ↦ v i.1) '' Set.univ) = ⊤ ∧
      σ = PointedCone.hull ℝ ((fun i : activeRays v σ ↦ v i.1) '' Set.univ) := by
  have hσ_mem : σ ∈ Δ.cones := (mem_maximalCones.mp hσ).1
  have hσ_span : Submodule.span ℝ (σ : Set E) = ⊤ := (mem_maximalCones.mp hσ).2
  have hli := hv.linearIndependent_activeRays hSimp hσ_mem
  have hhull : σ = PointedCone.hull ℝ ((fun i : activeRays v σ ↦ v i.1) '' Set.univ) := by
    convert hv.cone_eq_hull hσ_mem using 2
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, mem_activeRays_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h⟩⟩
  have hspan_top : Submodule.span ℝ ((fun i : activeRays v σ ↦ v i.1) '' Set.univ) = ⊤ := by
    have hsp : Submodule.span ℝ (σ : Set E) =
        Submodule.span ℝ ((fun i : activeRays v σ ↦ v i.1) '' Set.univ) := by
      conv_lhs => rw [hhull]
      exact span_coe_hull_eq_span _
    rw [← hsp, hσ_span]
  have hcard_ge : Module.finrank ℝ E ≤ (activeRays v σ).card := by
    have hfe := finrank_span_eq_card hli
    have hsp : Submodule.span ℝ (Set.range fun i : activeRays v σ ↦ v i.1) = ⊤ := by
      simpa [Set.image_univ] using hspan_top
    rw [hsp, finrank_top, Fintype.card_coe] at hfe
    exact hfe.le
  have hcard_le : (activeRays v σ).card ≤ Module.finrank ℝ E :=
    hv.card_activeRays_le_finrank hSimp hσ_mem
  exact ⟨le_antisymm hcard_le hcard_ge, hli, hspan_top, hhull⟩

end MaximalConesRayStructure

section MaximalConesAndMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every set (in particular any cone `τ ∈ Δ.cones`) whose `ℝ`-span is not `⊤` has Lebesgue
volume `0`. -/
theorem volume_eq_zero_of_span_ne_top {s : Set E} (hs : Submodule.span ℝ s ≠ ⊤) :
    volume s = 0 :=
  measure_mono_null Submodule.subset_span (Measure.addHaar_submodule volume (Submodule.span ℝ s) hs)

/-- The union of all lower-dimensional cones (`Submodule.span ℝ (σ : Set E) ≠ ⊤`) of `Δ` has
Lebesgue volume `0`. -/
theorem volume_nonMaximalCones_eq_zero (Δ : PolyhedralFan E) :
    volume (⋃ σ ∈ {σ ∈ Δ.cones | Submodule.span ℝ (σ : Set E) ≠ ⊤}, (σ : Set E)) = 0 := by
  classical
  let s : Finset (PointedCone ℝ E) :=
    Δ.finite_cones.toFinset.filter fun σ ↦ Submodule.span ℝ (σ : Set E) ≠ ⊤
  have heq : (⋃ σ ∈ {σ ∈ Δ.cones | Submodule.span ℝ (σ : Set E) ≠ ⊤}, (σ : Set E)) =
      ⋃ σ ∈ s, (σ : Set E) := by
    ext x; simp [s]
  rw [heq]
  have hsum0 : ∑ σ ∈ s, volume (σ : Set E) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ volume_eq_zero_of_span_ne_top (Finset.mem_filter.mp hσ).2
  exact nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le s _).trans_eq hsum0)

/-- Any two distinct cones in `Δ.maximalCones` intersect in a proper linear subspace, hence have
`volume ((σ₁ : Set E) ∩ (σ₂ : Set E)) = 0`. -/
theorem volume_inter_maximalCones_eq_zero {Δ : PolyhedralFan E} {σ₁ σ₂ : PointedCone ℝ E}
    (hσ₁ : σ₁ ∈ Δ.maximalCones) (hσ₂ : σ₂ ∈ Δ.maximalCones) (hne : σ₁ ≠ σ₂) :
    volume ((σ₁ : Set E) ∩ (σ₂ : Set E)) = 0 := by
  have h1 := mem_maximalCones.mp hσ₁
  have h2 := mem_maximalCones.mp hσ₂
  have hspan_ne : Submodule.span ℝ ((σ₁ ⊓ σ₂ : PointedCone ℝ E) : Set E) ≠ ⊤ := by
    intro htop
    have hface₁ := Δ.inf_isFaceOf_left h1.1 h2.1
    have hface₂ := Δ.inf_isFaceOf_right h1.1 h2.1
    have hinf_eq (σ : PointedCone ℝ E) (hσ : σ ∈ Δ.cones) (hface : (σ₁ ⊓ σ₂).IsFaceOf σ) :
        σ₁ ⊓ σ₂ = σ := by
      by_contra hne_inf
      obtain ⟨f, _, hf_eq⟩ := PointedCone.IsFaceOf.exists_nonneg_linear_inf_ker hface (Δ.isFG hσ)
      have hf0 : Submodule.span ℝ ((σ₁ ⊓ σ₂ : PointedCone ℝ E) : Set E) ≤ LinearMap.ker f :=
        Submodule.span_le.mpr fun z hz ↦ (hf_eq ▸ hz).2
      rw [htop] at hf0
      have hle : σ ≤ σ₁ ⊓ σ₂ := by
        rw [← hf_eq]
        exact fun z hz ↦ ⟨hz, hf0 Submodule.mem_top⟩
      exact hne_inf (le_antisymm hface.le hle)
    exact hne ((hinf_eq σ₁ h1.1 hface₁).symm.trans (hinf_eq σ₂ h2.1 hface₂))
  exact volume_eq_zero_of_span_ne_top hspan_ne

/-- If `Δ` is complete, the union of its full-dimensional cones `Δ.maximalCones` is `Set.univ`. -/
theorem iUnion_maximalCones_eq_univ {Δ : PolyhedralFan E} (hΔ : Δ.IsComplete) :
    (⋃ σ ∈ Δ.maximalCones, (σ : Set E)) = Set.univ := by
  let U : Set E := ⋃ σ ∈ Δ.maximalCones, (σ : Set E)
  have hU_closed : IsClosed U :=
    isClosed_biUnion_finset fun σ hσ ↦ PointedCone.FG.isClosed (Δ.isFG (mem_maximalCones.mp hσ).1)
  by_contra hne
  have hopen : IsOpen Uᶜ := hU_closed.isOpen_compl
  have hne_compl : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    hne (Set.compl_empty_iff.mp h)
  have hpos : 0 < volume Uᶜ := hopen.measure_pos volume hne_compl
  have hsub : Uᶜ ⊆ ⋃ σ ∈ {σ ∈ Δ.cones | Submodule.span ℝ (σ : Set E) ≠ ⊤}, (σ : Set E) := by
    intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := Δ.isComplete_iff.mp hΔ x
    have hne_top : Submodule.span ℝ (σ : Set E) ≠ ⊤ := fun htop ↦
      hx (Set.mem_biUnion (mem_maximalCones.mpr ⟨hσ, htop⟩) hxσ)
    exact Set.mem_iUnion₂.mpr ⟨σ, ⟨hσ, hne_top⟩, hxσ⟩
  have hzero : volume Uᶜ = 0 :=
    measure_mono_null hsub (Δ.volume_nonMaximalCones_eq_zero)
  exact hpos.ne' hzero

/-- Measure decomposition of `volume` across `Δ.maximalCones` for a complete fan `Δ`. -/
theorem volume_eq_sum_restrict_maximalCones {Δ : PolyhedralFan E} (hΔ : Δ.IsComplete) :
    (volume : Measure E) = ∑ σ ∈ Δ.maximalCones, (volume : Measure E).restrict (σ : Set E) := by
  classical
  ext A hA
  have hsum_apply (t : Finset (PointedCone ℝ E)) :
      (∑ σ ∈ t, (volume : Measure E).restrict (σ : Set E)) A =
        ∑ σ ∈ t, (volume : Measure E).restrict (σ : Set E) A := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert σ s hσs ih => simp [Finset.sum_insert hσs, ih]
  rw [hsum_apply]
  have hmeas : ∀ σ ∈ Δ.maximalCones, MeasurableSet (σ : Set E) := fun σ hσ ↦
    (PointedCone.FG.isClosed (Δ.isFG (mem_maximalCones.mp hσ).1)).measurableSet
  have hdisj : Set.Pairwise (Δ.maximalCones : Set (PointedCone ℝ E))
      (fun σ₁ σ₂ ↦ AEDisjoint volume (A ∩ (σ₁ : Set E)) (A ∩ (σ₂ : Set E))) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    change volume ((A ∩ (σ₁ : Set E)) ∩ (A ∩ (σ₂ : Set E))) = 0
    have hsub : (A ∩ (σ₁ : Set E)) ∩ (A ∩ (σ₂ : Set E)) ⊆ (σ₁ : Set E) ∩ (σ₂ : Set E) :=
      fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
    exact measure_mono_null hsub (Δ.volume_inter_maximalCones_eq_zero hσ₁ hσ₂ hne)
  have hsum := measure_biUnion_finset₀ hdisj fun σ hσ ↦ (hA.inter (hmeas σ hσ)).nullMeasurableSet
  have hinter : (⋃ σ ∈ Δ.maximalCones, A ∩ (σ : Set E)) = A := by
    rw [← Set.inter_iUnion₂, Δ.iUnion_maximalCones_eq_univ hΔ, Set.inter_univ]
  rw [hinter] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Measure.restrict_apply hA, Set.inter_comm]

/-- Bochner integral decomposition over `Δ.maximalCones` for a complete fan `Δ`. -/
theorem integral_eq_sum_maximalCones {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Δ : PolyhedralFan E} (hΔ : Δ.IsComplete) {f : E → F} (hf : Integrable f) :
    ∫ x, f x = ∑ σ ∈ Δ.maximalCones, ∫ x in (σ : Set E), f x := by
  classical
  have aux : ∀ t : Finset (PointedCone ℝ E),
      (t : Set (PointedCone ℝ E)) ⊆ (Δ.maximalCones : Set (PointedCone ℝ E)) →
      ∫ x in ⋃ σ ∈ t, (σ : Set E), f x = ∑ σ ∈ t, ∫ x in (σ : Set E), f x := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert σ s hσs ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hσs]
      have hs_sub : (s : Set (PointedCone ℝ E)) ⊆ (Δ.maximalCones : Set (PointedCone ℝ E)) :=
        (Finset.coe_subset.mpr (Finset.subset_insert σ s)).trans ht
      have hdisj : AEDisjoint volume (σ : Set E) (⋃ τ ∈ s, (τ : Set E)) := by
        change volume ((σ : Set E) ∩ ⋃ τ ∈ s, (τ : Set E)) = 0
        rw [Set.inter_iUnion₂]
        have hsum0 : ∑ τ ∈ s, volume ((σ : Set E)∩ (τ : Set E)) = 0 :=
          Finset.sum_eq_zero fun τ hτ ↦
            Δ.volume_inter_maximalCones_eq_zero (ht (Finset.mem_insert_self σ s))
              (hs_sub hτ) (fun h ↦ hσs (h ▸ hτ))
        exact nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le s _).trans_eq hsum0)
      have hmeas : NullMeasurableSet (⋃ τ ∈ s, (τ : Set E)) volume :=
        (Finset.measurableSet_biUnion s fun τ hτ ↦
          (PointedCone.FG.isClosed (Δ.isFG (mem_maximalCones.mp (hs_sub hτ)).1)).measurableSet
          ).nullMeasurableSet
      rw [setIntegral_union₀ hdisj hmeas hf.integrableOn hf.integrableOn, ih hs_sub]
  have heq := aux Δ.maximalCones Subset.rfl
  rwa [Δ.iUnion_maximalCones_eq_univ hΔ, setIntegral_univ] at heq

end MaximalConesAndMeasure

end Convex.PolyhedralFan
