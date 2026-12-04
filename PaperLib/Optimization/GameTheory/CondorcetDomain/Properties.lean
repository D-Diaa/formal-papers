module

public import PaperLib.Optimization.GameTheory.CondorcetDomain.TripleDomains
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Structural Properties and Covering Graphs of Condorcet Domains

This module develops standard structural properties and covering graphs of Condorcet domains on
top of `LinearOrdering`, `Basic`, and `TripleDomains` under standard Lean axioms:

1. **Structural domain properties**: `IsMaximal`, `IsAmple`, `IsCopious`, `HasMaximalWidth`, and
   `isAmple_of_isCopious`, together with maximality, ampleness, and copiousness of canonical
   three-alternative domains (`isMaximal_neverTripleDomain`, `isCopious_neverTripleDomain`,
   `isAmple_neverTripleDomain`).
2. **Single-peaked domains**: `IsArrowSinglePeaked`, `blackSinglePeaked`, `IsBlackSinglePeaked`,
   maximal width, Condorcet property, ampleness, copiousness (`isCopious_blackSinglePeaked`),
   and maximality (`isMaximal_blackSinglePeaked`).
3. **Single-crossing domains and covering graphs**: `IsSingleCrossing` (with `IsCondorcet`
   implication), `IsBetween`, and `coveringGraph`.

## Main definitions

- `PaperLib.CondorcetDomain.IsMaximal`, `PaperLib.CondorcetDomain.IsAmple`,
  `PaperLib.CondorcetDomain.IsCopious`, `PaperLib.CondorcetDomain.HasMaximalWidth`
- `PaperLib.CondorcetDomain.IsArrowSinglePeaked`, `PaperLib.CondorcetDomain.blackSinglePeaked`,
  `PaperLib.CondorcetDomain.IsBlackSinglePeaked`
- `PaperLib.CondorcetDomain.IsSingleCrossing`, `PaperLib.CondorcetDomain.IsBetween`,
  `PaperLib.CondorcetDomain.coveringGraph`

## Main results

- `PaperLib.CondorcetDomain.isAmple_of_isCopious`,
  `PaperLib.CondorcetDomain.isCopious_neverTripleDomain`,
  `PaperLib.CondorcetDomain.isAmple_neverTripleDomain`,
  `PaperLib.CondorcetDomain.isMaximal_neverTripleDomain`
- `PaperLib.CondorcetDomain.isCopious_blackSinglePeaked`,
  `PaperLib.CondorcetDomain.isMaximal_blackSinglePeaked`

## References

- P. C. Fishburn, *Acyclic sets of linear orders*, Social Choice and Welfare 14 (1996), 113–124,
  DOI: 10.1007/s003550050055.
- C. Puppe and A. Slinko, *Condorcet domains, median graphs and the single-crossing property*,
  Economic Theory 67 (2019), 285–318, DOI: 10.1007/s00199-017-1084-6.
-/

public section

namespace PaperLib.CondorcetDomain

section DomainProperties

variable {α β : Type*}

/-- A Condorcet domain `D` is **maximal** if no ordering outside `D` can be added. -/
def IsMaximal (D : Set (LinearOrdering α)) : Prop :=
  IsCondorcet D ∧ ∀ w : LinearOrdering α, IsCondorcet (insert w D) → w ∈ D

/-- Definitional unfolding of `IsMaximal`. -/
theorem isMaximal_def (D : Set (LinearOrdering α)) :
    IsMaximal D ↔ IsCondorcet D ∧ ∀ w : LinearOrdering α, IsCondorcet (insert w D) → w ∈ D := by
  unfold IsMaximal; rfl

/-- Every maximal Condorcet domain is a Condorcet domain. -/
theorem IsMaximal.isCondorcet {D : Set (LinearOrdering α)} (hD : IsMaximal D) :
    IsCondorcet D := ((isMaximal_def D).mp hD).1

/-- Transport along an equivalence preserves maximality. -/
theorem isMaximal_image_map_iff (e : α ≃ β) (D : Set (LinearOrdering α)) :
    IsMaximal (LinearOrdering.map e '' D) ↔ IsMaximal D := by
  rw [isMaximal_def, isMaximal_def, isCondorcet_image_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · have himg : LinearOrdering.map e '' insert w D =
        insert (w.map e) (LinearOrdering.map e '' D) := Set.image_insert_eq
    have hw' := h (w.map e) (himg ▸ (isCondorcet_image_map_iff e (insert w D)).mpr hw)
    rcases hw' with ⟨w', hw', heq⟩
    exact (LinearOrdering.map_injective e heq) ▸ hw'
  · have himg : LinearOrdering.map e.symm '' insert u (LinearOrdering.map e '' D) =
        insert (u.map e.symm) D := by
      rw [Set.image_insert_eq, Set.image_image]
      congr 1; ext w; simp [LinearOrdering.map_trans]
    have hu' := h (u.map e.symm)
      (himg ▸ (isCondorcet_image_map_iff e.symm _).mpr hu)
    exact ⟨u.map e.symm, hu', by rw [LinearOrdering.map_trans]; simp⟩

/-- Image of a maximal Condorcet domain under an equivalence is maximal. -/
theorem IsMaximal.image_map {D : Set (LinearOrdering α)} (hD : IsMaximal D) (e : α ≃ β) :
    IsMaximal (LinearOrdering.map e '' D) := (isMaximal_image_map_iff e D).mpr hD

/-- Reversing every ordering in a domain preserves maximality. -/
theorem isMaximal_image_reverse_iff (D : Set (LinearOrdering α)) :
    IsMaximal (LinearOrdering.reverse '' D) ↔ IsMaximal D := by
  rw [isMaximal_def, isMaximal_def, isCondorcet_image_reverse_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · have himg : LinearOrdering.reverse '' insert w D =
        insert w.reverse (LinearOrdering.reverse '' D) := Set.image_insert_eq
    have hw' := h w.reverse (himg ▸ (isCondorcet_image_reverse_iff (insert w D)).mpr hw)
    rcases hw' with ⟨w', hw', heq⟩
    exact (LinearOrdering.reverse_injective heq) ▸ hw'
  · have himg : LinearOrdering.reverse '' insert u (LinearOrdering.reverse '' D) =
        insert u.reverse D := by
      rw [Set.image_insert_eq, Set.image_image]
      congr 1; ext w; simp
    have hu' := h u.reverse (himg ▸ (isCondorcet_image_reverse_iff _).mpr hu)
    exact ⟨u.reverse, hu', u.reverse_reverse⟩

/-- A domain `D` is **ample** if every ordered pair `(a, b)` of distinct alternatives is
realized. -/
def IsAmple (D : Set (LinearOrdering α)) : Prop := ∀ a b : α, a ≠ b → ∃ w ∈ D, w.lt a b

/-- Definitional unfolding of `IsAmple`. -/
theorem isAmple_def (D : Set (LinearOrdering α)) :
    IsAmple D ↔ ∀ a b : α, a ≠ b → ∃ w ∈ D, w.lt a b := by
  unfold IsAmple; rfl

/-- Ampleness is upward closed. -/
theorem IsAmple.mono {D₁ D₂ : Set (LinearOrdering α)} (hsub : D₁ ⊆ D₂) (hD : IsAmple D₁) :
    IsAmple D₂ := fun a b hab ↦ by
  obtain ⟨w, hw, hlt⟩ := hD a b hab
  exact ⟨w, hsub hw, hlt⟩

private theorem eraseAlt_eq_restrictSet {α : Type*} (a : α) (D : Set (LinearOrdering α)) :
    eraseAlt a D = restrictSet {x | x ≠ a} D := by
  ext u; rw [mem_eraseAlt, mem_restrictSet]
  have hre : ∀ w : LinearOrdering α, w.restrict {x | x ≠ a} = w.erase a := fun w ↦
    LinearOrdering.ext_lt fun x y ↦
      (LinearOrdering.restrict_lt {x | x ≠ a} w x y).trans (LinearOrdering.erase_lt a w x y).symm
  exact ⟨fun ⟨w, hw, hw'⟩ ↦ ⟨w, hw, (hre w).trans hw'⟩,
    fun ⟨w, hw, hw'⟩ ↦ ⟨w, hw, (hre w).symm.trans hw'⟩⟩

/-- Restricting an ample domain to any subset yields an ample domain. -/
theorem IsAmple.restrictSet {D : Set (LinearOrdering α)} (hD : IsAmple D) (S : Set α) :
    IsAmple (restrictSet S D) := fun a b hab ↦ by
  obtain ⟨w, hw, hlt⟩ := hD a.1 b.1 (Subtype.coe_ne_coe.mpr hab)
  exact ⟨w.restrict S, (mem_restrictSet S D _).mpr ⟨w, hw, rfl⟩, by simpa using hlt⟩

/-- Deleting an alternative from an ample domain yields an ample domain. -/
theorem IsAmple.eraseAlt {D : Set (LinearOrdering α)} (hD : IsAmple D) (a : α) :
    IsAmple (eraseAlt a D) := by
  rw [eraseAlt_eq_restrictSet]
  exact hD.restrictSet {x | x ≠ a}

/-- A domain `D` is **copious** if its restriction to every distinct triple has cardinality `4`. -/
def IsCopious (D : Set (LinearOrdering α)) : Prop :=
  ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → (restrictSet ({a, b, c} : Set α) D).encard = 4

/-- Definitional unfolding of `IsCopious`. -/
theorem isCopious_def (D : Set (LinearOrdering α)) :
    IsCopious D ↔
      ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → (restrictSet ({a, b, c} : Set α) D).encard = 4 := by
  unfold IsCopious; rfl

/-- Restricting a copious domain to any subset yields a copious domain. -/
theorem IsCopious.restrictSet {D : Set (LinearOrdering α)} (hD : IsCopious D) (S : Set α) :
    IsCopious (PaperLib.CondorcetDomain.restrictSet S D) := by
  classical
  intro a b c hab hac hbc
  let T : Set α := {a.1, b.1, c.1}
  let TS : Set S := {a, b, c}
  let e : TS ≃ T :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by rcases hx with rfl | rfl | rfl <;> simp [T]⟩
      invFun := fun ⟨y, _⟩ ↦
        if y = a.1 then ⟨a, by simp [TS]⟩
        else if y = b.1 then ⟨b, by simp [TS]⟩
        else ⟨c, by simp [TS]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases hx with rfl | rfl | rfl
        · simp
        · simp [Subtype.coe_ne_coe.mpr hab.symm]
        · simp [Subtype.coe_ne_coe.mpr hac.symm, Subtype.coe_ne_coe.mpr hbc.symm]
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases hy with rfl | rfl | rfl
        · simp
        · simp [Subtype.coe_ne_coe.mpr hab.symm]
        · simp [Subtype.coe_ne_coe.mpr hac.symm, Subtype.coe_ne_coe.mpr hbc.symm] }
  have hval : ∀ z : T, (e.symm z).1.1 = z.1 := fun z ↦ congrArg Subtype.val (e.apply_symm_apply z)
  have himg : LinearOrdering.map e ''
      PaperLib.CondorcetDomain.restrictSet TS (PaperLib.CondorcetDomain.restrictSet S D) =
      PaperLib.CondorcetDomain.restrictSet T D := by
    ext u; simp only [Set.mem_image, mem_restrictSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      ext ⟨p, hp⟩ ⟨q, hq⟩
      simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, hval ⟨p, hp⟩, hval ⟨q, hq⟩]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(w.restrict S).restrict TS, ⟨w.restrict S, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
      ext ⟨p, hp⟩ ⟨q, hq⟩
      simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, hval ⟨p, hp⟩, hval ⟨q, hq⟩]
  rw [← (LinearOrdering.map_injective e).encard_image, himg]
  exact hD a.1 b.1 c.1 (Subtype.coe_ne_coe.mpr hab)
    (Subtype.coe_ne_coe.mpr hac) (Subtype.coe_ne_coe.mpr hbc)

/-- Deleting an alternative from a copious domain yields a copious domain. -/
theorem IsCopious.eraseAlt {D : Set (LinearOrdering α)} (hD : IsCopious D) (a : α) :
    IsCopious (eraseAlt a D) := by
  rw [eraseAlt_eq_restrictSet]
  exact IsCopious.restrictSet hD {x | x ≠ a}

/-- A domain `D` has **maximal width** if it contains a pair of mutually reversed orderings. -/
def HasMaximalWidth (D : Set (LinearOrdering α)) : Prop := ∃ w ∈ D, w.reverse ∈ D

/-- Definitional unfolding of `HasMaximalWidth`. -/
theorem hasMaximalWidth_def (D : Set (LinearOrdering α)) :
    HasMaximalWidth D ↔ ∃ w ∈ D, w.reverse ∈ D := by
  unfold HasMaximalWidth; rfl

private noncomputable def equivFin3 {γ : Type*} {a b c : γ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hcov : ∀ y : γ, y = a ∨ y = b ∨ y = c) : Fin 3 ≃ γ where
  toFun i := match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  invFun y := let _ := Classical.propDecidable; if y = a then 0 else if y = b then 1 else 2
  left_inv i := by
    let _ := Classical.propDecidable
    fin_cases i
    · simp
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm]
  right_inv y := by
    let _ := Classical.propDecidable
    rcases hcov y with rfl | rfl | rfl
    · simp
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm]

/-- Any copious domain on a type with at least three elements is ample. -/
theorem isAmple_of_isCopious {D : Set (LinearOrdering α)} (hD : IsCopious D)
    (hcard : 3 ≤ ENat.card α) : IsAmple D := by
  classical
  intro a b hab
  have hex : ∃ c : α, c ≠ a ∧ c ≠ b := by
    by_contra hnone; push Not at hnone
    have huniv : (Set.univ : Set α) ⊆ ({a, b} : Set α) := fun c _ ↦ by
      by_cases hca : c = a <;> [exact Or.inl hca; exact Or.inr (hnone c hca)]
    have hpair : ({a, b} : Set α).encard ≤ 2 := by
      refine (Set.encard_insert_le {b} a).trans ?_
      rw [Set.encard_singleton]; decide
    exact absurd (hcard.trans ((Set.encard_univ α).symm ▸
      (Set.encard_le_encard huniv).trans hpair)) (by decide)
  rcases hex with ⟨c, hca, hcb⟩
  let S : Set α := {a, b, c}
  have hcop : (restrictSet S D).encard = 4 := hD a b c hab hca.symm hcb.symm
  let a' : S := ⟨a, by simp [S]⟩; let b' : S := ⟨b, by simp [S]⟩; let c' : S := ⟨c, by simp [S]⟩
  have hcov : ∀ x : S, x = a' ∨ x = b' ∨ x = c' := fun ⟨x, hx⟩ ↦ by
    rcases hx with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr rfl)]
  let e := equivFin3 (mt (congrArg Subtype.val) hab) (mt (congrArg Subtype.val) hca.symm)
    (mt (congrArg Subtype.val) hcb.symm) hcov
  have hcardLO : Fintype.card (LinearOrdering S) = 6 := by
    rw [LinearOrdering.card_linearOrdering, Fintype.card_eq.mpr ⟨e.symm⟩, Fintype.card_fin]; decide
  let A : Set (LinearOrdering S) := {u | u.lt a' b'}
  let B : Set (LinearOrdering S) := {u | u.lt b' a'}
  have hdisj : Disjoint A B := Set.disjoint_iff.mpr fun u ⟨h₁, h₂⟩ ↦ u.asymm h₁ h₂
  have hunion : A ∪ B = Set.univ := by
    ext u; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact u.lt_or_gt_of_ne (mt (congrArg Subtype.val) hab)
  have hAB : A.encard = B.encard := Set.encard_congr
    { toFun := fun u ↦ ⟨u.1.reverse, by
        change u.1.reverse.lt b' a'; rw [LinearOrdering.reverse_lt]; exact u.2⟩,
      invFun := fun u ↦ ⟨u.1.reverse, by
        change u.1.reverse.lt a' b'; rw [LinearOrdering.reverse_lt]; exact u.2⟩,
      left_inv := fun u ↦ Subtype.ext u.1.reverse_reverse,
      right_inv := fun u ↦ Subtype.ext u.1.reverse_reverse }
  have hsum : A.encard + B.encard = 6 := by
    rw [← Set.encard_union_eq hdisj, hunion, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      hcardLO]; rfl
  have hB3 : B.encard = 3 := by
    cases hBe : B.encard with
    | top => simp [hAB, hBe] at hsum
    | coe n =>
        rw [hAB, hBe] at hsum; norm_cast at hsum
        have : n = 3 := by omega
        subst this; rfl
  by_contra hno; push Not at hno
  have hsubB : restrictSet S D ⊆ B := by
    rintro u hu
    rcases (mem_restrictSet S D u).mp hu with ⟨w, hw, rfl⟩
    simpa [B] using (w.lt_or_gt_of_ne hab).resolve_left (hno w hw)
  have hle3 : (restrictSet S D).encard ≤ 3 := (Set.encard_le_encard hsubB).trans hB3.le
  rw [hcop] at hle3; exact absurd hle3 (by decide)

private theorem triple_eq_univ_of_cov {a b c a' b' c' : β} (hab' : a' ≠ b') (hac' : a' ≠ c')
    (hbc' : b' ≠ c') (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) :
    ({a', b', c'} : Set β) = Set.univ := by
  ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases hcov y with rfl | rfl | rfl <;> rcases hcov a' with ha | ha | ha <;>
    rcases hcov b' with hb | hb | hb <;> rcases hcov c' with hc | hc | hc <;> simp_all

/-- Every `neverTripleDomain` on a 3-element type is copious. -/
theorem isCopious_neverTripleDomain {a b c x : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) (k : RankPos) :
    IsCopious (neverTripleDomain x a b c k) := by
  intro a' b' c' hab' hac' hbc'
  have hS : ({a', b', c'} : Set β) = Set.univ := triple_eq_univ_of_cov hab' hac' hbc' hcov
  let e : ({a', b', c'} : Set β) ≃ β :=
    ⟨Subtype.val, fun y ↦ ⟨y, hS ▸ Set.mem_univ y⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have himg : LinearOrdering.map e '' restrictSet ({a', b', c'} : Set β)
      (neverTripleDomain x a b c k) = neverTripleDomain x a b c k := by
    ext w; simp only [Set.mem_image, mem_restrictSet]
    refine ⟨?_, fun hw ↦ ⟨w.restrict ({a', b', c'} : Set β), ⟨w, hw, rfl⟩,
      by ext u v; simp [e]⟩⟩
    rintro ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩; convert hw₀; ext u v; simp [e]
  rw [← (LinearOrdering.map_injective e).encard_image, himg]
  exact encard_neverTripleDomain_eq_four hab hac hbc hcov k

/-- Every `neverTripleDomain` on a 3-element type is ample. -/
theorem isAmple_neverTripleDomain {a b c x : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) (k : RankPos) :
    IsAmple (neverTripleDomain x a b c k) := by
  refine isAmple_of_isCopious (isCopious_neverTripleDomain hab hac hbc hcov k) ?_
  rw [ENat.card_congr (equivFin3 hab hac hbc hcov).symm, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]; simp

/-- Every `neverTripleDomain` on a 3-element type is a maximal Condorcet domain. -/
theorem isMaximal_neverTripleDomain {a b c x : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) (k : RankPos) :
    IsMaximal (neverTripleDomain x a b c k) := by
  refine ⟨isCondorcet_neverTripleDomain hcov k, fun w hw ↦ ?_⟩
  have _ := Fintype.ofEquiv (Fin 3) (equivFin3 hab hac hbc hcov)
  have hle : (insert w (neverTripleDomain x a b c k)).encard ≤ 4 :=
    encard_le_four_of_isCondorcet_triple hw hab hac hbc hcov
  have heq : neverTripleDomain x a b c k = insert w (neverTripleDomain x a b c k) := by
    refine (Set.toFinite _).eq_of_subset_of_encard_le' (Set.subset_insert w _) ?_
    rw [encard_neverTripleDomain_eq_four hab hac hbc hcov k]; exact hle
  rw [heq]; exact Set.mem_insert w _

/-- `triple31 a b c` is a maximal Condorcet domain on any 3-element type `{a, b, c}`. -/
theorem isMaximal_triple31 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsMaximal (triple31 a b c) := by
  rw [triple31_def]; exact isMaximal_neverTripleDomain hab hac hbc hcov .first

/-- `triple32 a b c` is a maximal Condorcet domain on any 3-element type `{a, b, c}`. -/
theorem isMaximal_triple32 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsMaximal (triple32 a b c) := by
  rw [triple32_def]; exact isMaximal_neverTripleDomain hab hac hbc hcov .second

/-- `triple33 a b c` is a maximal Condorcet domain on any 3-element type `{a, b, c}`. -/
theorem isMaximal_triple33 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsMaximal (triple33 a b c) := by
  rw [triple33_def]; exact isMaximal_neverTripleDomain hab hac hbc hcov .third

/-- `triple31 a b c` is ample on any 3-element type `{a, b, c}`. -/
theorem isAmple_triple31 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsAmple (triple31 a b c) := by
  rw [triple31_def]; exact isAmple_neverTripleDomain hab hac hbc hcov .first

/-- `triple32 a b c` is ample on any 3-element type `{a, b, c}`. -/
theorem isAmple_triple32 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsAmple (triple32 a b c) := by
  rw [triple32_def]; exact isAmple_neverTripleDomain hab hac hbc hcov .second

/-- `triple33 a b c` is ample on any 3-element type `{a, b, c}`. -/
theorem isAmple_triple33 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsAmple (triple33 a b c) := by
  rw [triple33_def]; exact isAmple_neverTripleDomain hab hac hbc hcov .third

/-- `triple31 a b c` is copious on any 3-element type `{a, b, c}`. -/
theorem isCopious_triple31 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsCopious (triple31 a b c) := by
  rw [triple31_def]; exact isCopious_neverTripleDomain hab hac hbc hcov .first

/-- `triple32 a b c` is copious on any 3-element type `{a, b, c}`. -/
theorem isCopious_triple32 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsCopious (triple32 a b c) := by
  rw [triple32_def]; exact isCopious_neverTripleDomain hab hac hbc hcov .second

/-- `triple33 a b c` is copious on any 3-element type `{a, b, c}`. -/
theorem isCopious_triple33 {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : β, y = a ∨ y = b ∨ y = c) : IsCopious (triple33 a b c) := by
  rw [triple33_def]; exact isCopious_neverTripleDomain hab hac hbc hcov .third

end DomainProperties

/-! ### Arrow and Black single-peaked domains -/

section SinglePeaked

variable {α : Type*}

/-- Arrow's triple-wise single-peakedness condition. -/
def IsArrowSinglePeaked (D : Set (LinearOrdering α)) : Prop :=
  ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
    ∃ x ∈ ({a, b, c} : Set α), SatisfiesNever D x a b c .third

/-- Definitional unfolding of `IsArrowSinglePeaked`. -/
theorem isArrowSinglePeaked_def (D : Set (LinearOrdering α)) :
    IsArrowSinglePeaked D ↔
      ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
        ∃ x ∈ ({a, b, c} : Set α), SatisfiesNever D x a b c .third := by
  unfold IsArrowSinglePeaked; rfl

/-- Every Arrow single-peaked domain is a Condorcet domain. -/
theorem IsArrowSinglePeaked.isCondorcet {D : Set (LinearOrdering α)}
    (hD : IsArrowSinglePeaked D) : IsCondorcet D := by
  rw [isCondorcet_iff_forall_hasNeverCondition]
  intro a b c hab hac hbc
  obtain ⟨x, hx, hk⟩ := hD a b c hab hac hbc
  rw [hasNeverCondition_def]; exact ⟨x, hx, .third, hk⟩

/-- Arrow single-peakedness is downward closed. -/
theorem IsArrowSinglePeaked.mono {D₁ D₂ : Set (LinearOrdering α)} (hsub : D₁ ⊆ D₂)
    (hD : IsArrowSinglePeaked D₂) : IsArrowSinglePeaked D₁ := by
  intro a b c hab hac hbc
  obtain ⟨x, hx, hk⟩ := hD a b c hab hac hbc
  exact ⟨x, hx, satisfiesNever_of_subset hsub hk⟩

/-- Black's single-peaked domain with respect to a linear spectrum `spec : LinearOrdering α`. -/
def blackSinglePeaked (spec : LinearOrdering α) : Set (LinearOrdering α) :=
  {w : LinearOrdering α | ∀ a b c : α, spec.lt a b → spec.lt b c →
    ¬AtTripleRank w b a b c .third}

/-- Definitional unfolding of `blackSinglePeaked`. -/
theorem blackSinglePeaked_def (spec : LinearOrdering α) :
    blackSinglePeaked spec =
      {w : LinearOrdering α | ∀ a b c : α, spec.lt a b → spec.lt b c →
        ¬AtTripleRank w b a b c .third} := by
  unfold blackSinglePeaked; rfl

/-- Membership characterization for `blackSinglePeaked`. -/
@[simp]
theorem mem_blackSinglePeaked (spec w : LinearOrdering α) :
    w ∈ blackSinglePeaked spec ↔
      ∀ a b c : α, spec.lt a b → spec.lt b c → ¬AtTripleRank w b a b c .third := by
  rw [blackSinglePeaked_def]; rfl

/-- A domain `D` is **Black single-peaked** if it lies inside `blackSinglePeaked spec`. -/
def IsBlackSinglePeaked (D : Set (LinearOrdering α)) : Prop :=
  ∃ spec : LinearOrdering α, D ⊆ blackSinglePeaked spec

/-- Definitional unfolding of `IsBlackSinglePeaked`. -/
theorem isBlackSinglePeaked_def (D : Set (LinearOrdering α)) :
    IsBlackSinglePeaked D ↔ ∃ spec : LinearOrdering α, D ⊆ blackSinglePeaked spec := by
  unfold IsBlackSinglePeaked; rfl

/-- Every spectrum belongs to its own Black single-peaked domain. -/
theorem spec_mem_blackSinglePeaked (spec : LinearOrdering α) :
    spec ∈ blackSinglePeaked spec := by
  rw [mem_blackSinglePeaked]
  exact fun _ _ c _ hbc hat ↦
    spec.asymm hbc (((atTripleRank_third_iff _ _ _ _ _).mp hat).2 c (by simp)
      (spec.ne_of_lt hbc).symm)

/-- The reverse of a spectrum belongs to its Black single-peaked domain. -/
theorem reverse_mem_blackSinglePeaked (spec : LinearOrdering α) :
    spec.reverse ∈ blackSinglePeaked spec := by
  rw [mem_blackSinglePeaked]
  exact fun a _ _ hab _ hat ↦
    spec.asymm hab ((LinearOrdering.reverse_lt spec _ _).mp
      (((atTripleRank_third_iff _ _ _ _ _).mp hat).2 a (by simp) (spec.ne_of_lt hab)))

/-- Reversing the spectrum leaves `blackSinglePeaked` unchanged. -/
theorem blackSinglePeaked_reverse (spec : LinearOrdering α) :
    blackSinglePeaked spec.reverse = blackSinglePeaked spec := by
  ext w; simp only [mem_blackSinglePeaked, LinearOrdering.reverse_lt]
  have hset : ∀ x y z : α, ({x, y, z} : Set α) = ({z, y, x} : Set α) := fun x y z ↦ by
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  constructor <;> intro h a b c hab hbc hat <;>
    exact h c b a hbc hab ((atTripleRank_congr_set w b (hset a b c) RankPos.third).mp hat)

/-- Every Black single-peaked domain `blackSinglePeaked spec` has maximal width. -/
theorem hasMaximalWidth_blackSinglePeaked (spec : LinearOrdering α) :
    HasMaximalWidth (blackSinglePeaked spec) :=
  ⟨spec, spec_mem_blackSinglePeaked spec, reverse_mem_blackSinglePeaked spec⟩

private theorem triple_set_eq_of_mem {α : Type*} {a b c x y z : α}
    (hx : x ∈ ({a, b, c} : Set α)) (hy : y ∈ ({a, b, c} : Set α)) (hz : z ∈ ({a, b, c} : Set α))
    (hxy : y ≠ x) (hxz : z ≠ x) (hyz : y ≠ z) :
    ({a, b, c} : Set α) = ({y, x, z} : Set α) := by
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz ⊢
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all <;> tauto

/-- Every Black single-peaked domain is Arrow single-peaked. -/
theorem IsBlackSinglePeaked.isArrowSinglePeaked {D : Set (LinearOrdering α)}
    (hD : IsBlackSinglePeaked D) : IsArrowSinglePeaked D := by
  rcases hD with ⟨spec, hsub⟩
  intro a b c hab hac hbc
  obtain ⟨x, hx⟩ := existsUnique_mem_atTripleRank spec hab hac hbc .second
  rcases (atTripleRank_second_iff _ _ _ _ _).mp hx.1 with
    ⟨hxmem, y, hy, z, hz, hyx, hzx, hyz, hyxLt, hxzLt⟩
  refine ⟨x, hxmem, (satisfiesNever_def _ _ _ _ _ _).mpr fun w hw hat ↦ ?_⟩
  rw [atTripleRank_congr_set w x
    (triple_set_eq_of_mem hxmem hy hz hyx hzx hyz) RankPos.third] at hat
  exact (mem_blackSinglePeaked spec w).mp (hsub hw) y x z hyxLt hxzLt hat

/-- Every Black single-peaked domain is a Condorcet domain. -/
theorem IsBlackSinglePeaked.isCondorcet {D : Set (LinearOrdering α)}
    (hD : IsBlackSinglePeaked D) : IsCondorcet D := hD.isArrowSinglePeaked.isCondorcet

/-- `blackSinglePeaked spec` is a Condorcet domain. -/
theorem isCondorcet_blackSinglePeaked (spec : LinearOrdering α) :
    IsCondorcet (blackSinglePeaked spec) := IsBlackSinglePeaked.isCondorcet ⟨spec, le_rfl⟩

/-- `blackSinglePeaked spec` is ample. -/
theorem isAmple_blackSinglePeaked (spec : LinearOrdering α) :
    IsAmple (blackSinglePeaked spec) := by
  intro a b hab
  rcases spec.lt_or_gt_of_ne hab with h | h
  · exact ⟨spec, spec_mem_blackSinglePeaked spec, h⟩
  · exact ⟨spec.reverse, reverse_mem_blackSinglePeaked spec,
      (LinearOrdering.reverse_lt spec a b).mpr h⟩

private def tierOrder {γ : Type*} (tier : γ → Fin 3) (intra : Fin 3 → LinearOrdering γ) :
    LinearOrdering γ where
  toLT := ⟨fun x y ↦ tier x < tier y ∨ (tier x = tier y ∧ (intra (tier x)).lt x y)⟩
  isStrictTotalOrder :=
    { irrefl := fun x h ↦ h.elim (lt_irrefl _) fun ⟨_, h'⟩ ↦ (intra (tier x)).irrefl x h'
      trans := by
        rintro x y z (hxy | ⟨txy, hxy⟩) (hyz | ⟨tyz, hyz⟩)
        · exact Or.inl (lt_trans hxy hyz)
        · exact Or.inl (tyz ▸ hxy)
        · exact Or.inl (txy.symm ▸ hyz)
        · exact Or.inr ⟨txy.trans tyz, (intra (tier x)).trans hxy (by simpa [txy] using hyz)⟩
      trichotomous := by
        intro x y hxy hyx
        rcases lt_trichotomy (tier x) (tier y) with hlt | heq | hgt
        · exact False.elim (hxy (Or.inl hlt))
        · rcases (intra (tier x)).trichotomous x y with h | rfl | h
          · exact absurd (Or.inr ⟨heq, h⟩) hxy
          · rfl
          · exact absurd (Or.inr ⟨heq.symm, by simpa [heq] using h⟩) hyx
        · exact False.elim (hyx (Or.inl hgt)) }

private theorem blackSinglePeaked_exists_left_chain (spec : LinearOrdering α)
    {y x z : α} (hyx : spec.lt y x) (hxz : spec.lt x z)
    {u : LinearOrdering ({y, x, z} : Set α)}
    (hxy_u : u.lt ⟨x, by simp⟩ ⟨y, by simp⟩) (hyz_u : u.lt ⟨y, by simp⟩ ⟨z, by simp⟩) :
    ∃ w ∈ blackSinglePeaked spec, w.restrict {y, x, z} = u := by
  classical
  let S : Set α := {y, x, z}
  let y' : S := ⟨y, by simp [S]⟩; let x' : S := ⟨x, by simp [S]⟩; let z' : S := ⟨z, by simp [S]⟩
  let tier : α → Fin 3 := fun s ↦ if spec.lt x s then 1 else if spec.lt s y then 2 else 0
  let intra : Fin 3 → LinearOrdering α := fun i ↦ if i = 1 then spec else spec.reverse
  refine ⟨tierOrder tier intra, (mem_blackSinglePeaked spec _).mpr fun a b c hab hbc hat ↦ ?_,
    ?_⟩
  · have hat' := ((atTripleRank_third_iff _ _ _ _ _).mp hat).2
    have checkL : ∀ s t : α, spec.lt s t → spec.lt t x ∨ t = x →
        tier t < tier s ∨ (tier t = tier s ∧ intra (tier t) = spec.reverse) := by
      intro s t hst htx
      have hsx : spec.lt s x := htx.elim (spec.trans hst) (fun h ↦ h ▸ hst)
      have hntx : ¬spec.lt x t := htx.elim spec.asymm (fun h ↦ h ▸ spec.irrefl x)
      by_cases hsy : spec.lt s y
      · by_cases hty : spec.lt t y
        · exact Or.inr ⟨by simp [tier, spec.asymm hsx, hntx, hsy, hty],
            by simp [tier, hntx, hty, intra]⟩
        · exact Or.inl (by simp [tier, spec.asymm hsx, hntx, hsy, hty])
      · have hnty : ¬spec.lt t y := fun h ↦ hsy (spec.trans hst h)
        exact Or.inr ⟨by simp [tier, spec.asymm hsx, hntx, hsy, hnty],
          by simp [tier, hntx, hnty, intra]⟩
    rcases spec.trichotomous b x with hbx | rfl | hxb
    · rcases checkL a b hab (Or.inl hbx) with hlt | ⟨heq, hintra⟩
      · exact (tierOrder tier intra).asymm (Or.inl hlt) (hat' a (by simp) (spec.ne_of_lt hab))
      · exact (tierOrder tier intra).asymm (Or.inr ⟨heq, by simpa [hintra] using hab⟩)
          (hat' a (by simp) (spec.ne_of_lt hab))
    · rcases checkL a b hab (Or.inr rfl) with hlt | ⟨heq, hintra⟩
      · exact (tierOrder tier intra).asymm (Or.inl hlt) (hat' a (by simp) (spec.ne_of_lt hab))
      · exact (tierOrder tier intra).asymm (Or.inr ⟨heq, by simpa [hintra] using hab⟩)
          (hat' a (by simp) (spec.ne_of_lt hab))
    · have hxc : spec.lt x c := spec.trans hxb hbc
      have htb : tier b = 1 := by simp [tier, hxb]
      have htc : tier c = 1 := by simp [tier, hxc]
      have hltbc : (tierOrder tier intra).lt b c :=
        Or.inr ⟨htb.trans htc.symm, by simp [htb, intra, hbc]⟩
      exact (tierOrder tier intra).asymm hltbc (hat' c (by simp) (spec.ne_of_lt hbc).symm)
  · have hcov : ∀ v : S, v = y' ∨ v = x' ∨ v = z' := fun ⟨v, hv⟩ ↦ by
      rcases hv with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
        exact Or.inr (Or.inr rfl)]
    have htx : tier x = 0 := by simp [tier, spec.irrefl, spec.asymm hyx]
    have hty : tier y = 0 := by simp [tier, spec.asymm hyx, spec.irrefl]
    have htz : tier z = 1 := by simp [tier, hxz]
    have wxy : (tierOrder tier intra).lt x y :=
      Or.inr ⟨htx.trans hty.symm, by simp [htx, intra, hyx]⟩
    have wyz : (tierOrder tier intra).lt y z := Or.inl (by simp [hty, htz])
    have wxz : (tierOrder tier intra).lt x z := (tierOrder tier intra).trans wxy wyz
    have uxz : u.lt x' z' := u.trans hxy_u hyz_u
    ext p' q'; simp only [LinearOrdering.restrict_lt]
    rcases hcov p' with rfl | rfl | rfl <;> rcases hcov q' with rfl | rfl | rfl <;>
      dsimp only [y', x', z']
    · exact iff_of_false ((tierOrder tier intra).irrefl y) (u.irrefl y')
    · exact iff_of_false ((tierOrder tier intra).asymm wxy) (u.asymm hxy_u)
    · exact iff_of_true wyz hyz_u
    · exact iff_of_true wxy hxy_u
    · exact iff_of_false ((tierOrder tier intra).irrefl x) (u.irrefl x')
    · exact iff_of_true wxz uxz
    · exact iff_of_false ((tierOrder tier intra).asymm wyz) (u.asymm hyz_u)
    · exact iff_of_false ((tierOrder tier intra).asymm wxz) (u.asymm uxz)
    · exact iff_of_false ((tierOrder tier intra).irrefl z) (u.irrefl z')

private theorem blackSinglePeaked_exists_of_not_third (spec : LinearOrdering α)
    {y x z : α} (hyx : spec.lt y x) (hxz : spec.lt x z)
    {u : LinearOrdering ({y, x, z} : Set α)}
    (hu : ¬AtTripleRank u ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨x, by simp⟩ ⟨z, by simp⟩ .third) :
    ∃ w ∈ blackSinglePeaked spec, w.restrict {y, x, z} = u := by
  let S : Set α := {y, x, z}
  let y' : S := ⟨y, by simp [S]⟩; let x' : S := ⟨x, by simp [S]⟩; let z' : S := ⟨z, by simp [S]⟩
  have hyz : spec.lt y z := spec.trans hyx hxz
  have hyx_ne : y' ≠ x' := mt (congrArg Subtype.val) (spec.ne_of_lt hyx)
  have hxz_ne : x' ≠ z' := mt (congrArg Subtype.val) (spec.ne_of_lt hxz)
  have hyz_ne : y' ≠ z' := mt (congrArg Subtype.val) (spec.ne_of_lt hyz)
  have hcov : ∀ v : S, v = y' ∨ v = x' ∨ v = z' := fun ⟨v, hv⟩ ↦ by
    rcases hv with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr rfl)]
  have hnot : u.lt x' y' ∨ u.lt x' z' := by
    by_contra hboth; push Not at hboth; apply hu
    refine (atTripleRank_third_iff _ _ _ _ _).mpr ⟨by simp, fun v hv hne ↦ ?_⟩
    rcases hv with rfl | rfl | rfl
    · exact (u.lt_or_gt_of_ne hyx_ne).resolve_right hboth.1
    · exact absurd rfl hne
    · exact (u.lt_or_gt_of_ne hxz_ne.symm).resolve_right hboth.2
  have hspec_match : ∀ (w : LinearOrdering α),
      (w.lt y x ↔ u.lt y' x') → (w.lt x z ↔ u.lt x' z') → (w.lt y z ↔ u.lt y' z') →
      w.restrict S = u := by
    intro w h1 h2 h3; ext p' q'; simp only [LinearOrdering.restrict_lt]
    have hxy' := (w.lt_iff_not_lt_of_ne (spec.ne_of_lt hyx).symm).trans
      ((not_congr h1).trans (u.lt_iff_not_lt_of_ne hyx_ne.symm).symm)
    have hzx' := (w.lt_iff_not_lt_of_ne (spec.ne_of_lt hxz).symm).trans
      ((not_congr h2).trans (u.lt_iff_not_lt_of_ne hxz_ne.symm).symm)
    have hzy' := (w.lt_iff_not_lt_of_ne (spec.ne_of_lt hyz).symm).trans
      ((not_congr h3).trans (u.lt_iff_not_lt_of_ne hyz_ne.symm).symm)
    rcases hcov p' with rfl | rfl | rfl <;> rcases hcov q' with rfl | rfl | rfl <;>
      dsimp only [y', x', z']
    · exact iff_of_false (w.irrefl y) (u.irrefl y')
    · exact h1
    · exact h3
    · exact hxy'
    · exact iff_of_false (w.irrefl x) (u.irrefl x')
    · exact h2
    · exact hzy'
    · exact hzx'
    · exact iff_of_false (w.irrefl z) (u.irrefl z')
  rcases u.lt_or_gt_of_ne hyx_ne with hyx_u | hxy_u
  · rcases u.lt_or_gt_of_ne hxz_ne with hxz_u | hzx_u
    · exact ⟨spec, spec_mem_blackSinglePeaked spec, hspec_match spec
        (iff_of_true hyx hyx_u) (iff_of_true hxz hxz_u) (iff_of_true hyz (u.trans hyx_u hxz_u))⟩
    · exact False.elim (hnot.elim (fun h ↦ u.asymm hyx_u h) (fun h ↦ u.asymm hzx_u h))
  · rcases u.lt_or_gt_of_ne hxz_ne with hxz_u | hzx_u
    · rcases u.lt_or_gt_of_ne hyz_ne with hyz_u | hzy_u
      · exact blackSinglePeaked_exists_left_chain spec hyx hxz hxy_u hyz_u
      · let S' : Set α := {z, x, y}
        have hS' : S' = S := by
          ext v; simp only [S', S, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        let eS : S' ≃ S :=
          ⟨fun v ↦ ⟨v.1, hS' ▸ v.2⟩, fun v ↦ ⟨v.1, hS'.symm ▸ v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        obtain ⟨w, hw, hweq⟩ := blackSinglePeaked_exists_left_chain spec.reverse
          ((LinearOrdering.reverse_lt spec z x).mpr hxz)
          ((LinearOrdering.reverse_lt spec x y).mpr hyx)
          (u := u.map eS.symm) (by simpa [eS] using hxz_u) (by simpa [eS] using hzy_u)
        rw [blackSinglePeaked_reverse] at hw
        refine ⟨w, hw, ?_⟩; ext p' q'
        simpa [eS] using congrArg (fun m : LinearOrdering S' ↦ m.lt (eS.symm p') (eS.symm q')) hweq
    · exact ⟨spec.reverse, reverse_mem_blackSinglePeaked spec, hspec_match spec.reverse
        (iff_of_false (by simp [spec.asymm hyx]) (fun h ↦ u.asymm hxy_u h))
        (iff_of_false (by simp [spec.asymm hxz]) (fun h ↦ u.asymm hzx_u h))
        (iff_of_false (by simp [spec.asymm hyz]) (fun h ↦ u.asymm (u.trans hzx_u hxy_u) h))⟩

/-- `blackSinglePeaked spec` is copious. -/
theorem isCopious_blackSinglePeaked (spec : LinearOrdering α) :
    IsCopious (blackSinglePeaked spec) := by
  intro a b c hab hac hbc
  obtain ⟨x, hx⟩ := existsUnique_mem_atTripleRank spec hab hac hbc .second
  rcases (atTripleRank_second_iff _ _ _ _ _).mp hx.1 with
    ⟨hxmem, y, hy, z, hz, hyx_ne, hzx_ne, hyz_ne, hyx, hxz⟩
  let S : Set α := {a, b, c}
  have hset : ({y, x, z} : Set α) = S :=
    (triple_set_eq_of_mem hxmem hy hz hyx_ne hzx_ne hyz_ne).symm
  have hsub : restrictSet ({y, x, z} : Set α) (blackSinglePeaked spec) =
      neverTripleDomain (α := ({y, x, z} : Set α))
        ⟨x, by simp⟩ ⟨y, by simp⟩ ⟨x, by simp⟩ ⟨z, by simp⟩ .third := by
    ext u; simp only [mem_restrictSet, mem_neverTripleDomain]
    refine ⟨?_, fun hu ↦ blackSinglePeaked_exists_of_not_third spec hyx hxz hu⟩
    rintro ⟨w, hw, rfl⟩ hat
    exact (mem_blackSinglePeaked spec w).mp hw y x z hyx hxz
      ((atTripleRank_restrict_iff _ _ _ _ _ _ _).mp hat)
  have hcov : ∀ v : ({y, x, z} : Set α), v = ⟨y, by simp⟩ ∨ v = ⟨x, by simp⟩ ∨ v = ⟨z, by simp⟩ :=
    by rintro ⟨v, rfl | rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr rfl)]
  have henc : (restrictSet ({y, x, z} : Set α) (blackSinglePeaked spec)).encard = 4 := by
    rw [hsub]; exact encard_neverTripleDomain_eq_four
      (mt (congrArg Subtype.val) hyx_ne) (mt (congrArg Subtype.val) hyz_ne)
      (mt (congrArg Subtype.val) hzx_ne.symm) hcov .third
  let eS : ({y, x, z} : Set α) ≃ S :=
    ⟨fun v ↦ ⟨v.1, hset ▸ v.2⟩, fun v ↦ ⟨v.1, hset.symm ▸ v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heqS : restrictSet S (blackSinglePeaked spec) =
      LinearOrdering.map eS '' restrictSet ({y, x, z} : Set α) (blackSinglePeaked spec) := by
    ext u; simp only [Set.mem_image, mem_restrictSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.restrict {y, x, z}, ⟨w, hw, rfl⟩, by ext ⟨p, hp⟩ ⟨q, hq⟩; simp [eS]⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by ext ⟨p, hp⟩ ⟨q, hq⟩; simp [eS]⟩
  change (restrictSet S (blackSinglePeaked spec)).encard = 4
  rw [heqS, (LinearOrdering.map_injective eS).encard_image, henc]

/-- `blackSinglePeaked spec` is a maximal Condorcet domain. -/
theorem isMaximal_blackSinglePeaked (spec : LinearOrdering α) :
    IsMaximal (blackSinglePeaked spec) := by
  refine ⟨isCondorcet_blackSinglePeaked spec, fun w hw ↦ ?_⟩
  by_contra hnot; rw [mem_blackSinglePeaked] at hnot; push Not at hnot
  rcases hnot with ⟨a, b, c, hab, hbc, hat⟩
  have hab_ne := spec.ne_of_lt hab
  have hac_ne := spec.ne_of_lt (spec.trans hab hbc)
  have hbc_ne := spec.ne_of_lt hbc
  rw [isCondorcet_iff_forall_hasNeverCondition] at hw
  obtain ⟨x, hx, k, hk⟩ := (hasNeverCondition_def _ _ _ _).mp (hw a b c hab_ne hac_ne hbc_ne)
  let S : Set α := {a, b, c}
  have hcov : ∀ v : S, v = ⟨a, by simp [S]⟩ ∨ v = ⟨b, by simp [S]⟩ ∨ v = ⟨c, by simp [S]⟩ := by
    rintro ⟨v, rfl | rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr rfl)]
  have hrest_sub : restrictSet S (insert w (blackSinglePeaked spec)) ⊆
      neverTripleDomain (α := S)
        ⟨x, hx⟩ ⟨a, by simp [S]⟩ ⟨b, by simp [S]⟩ ⟨c, by simp [S]⟩ k := by
    intro u hu; rw [mem_restrictSet] at hu; rcases hu with ⟨w', hw', rfl⟩
    rw [mem_neverTripleDomain, atTripleRank_restrict_iff]
    exact (satisfiesNever_def _ _ _ _ _ _).mp hk w' hw'
  have hcop : (restrictSet S (blackSinglePeaked spec)).encard = 4 :=
    isCopious_blackSinglePeaked spec a b c hab_ne hac_ne hbc_ne
  have hnever_enc : (neverTripleDomain (α := S)
      ⟨x, hx⟩ ⟨a, by simp [S]⟩ ⟨b, by simp [S]⟩ ⟨c, by simp [S]⟩ k).encard = 4 :=
    encard_neverTripleDomain_eq_four (mt (congrArg Subtype.val) hab_ne)
      (mt (congrArg Subtype.val) hac_ne) (mt (congrArg Subtype.val) hbc_ne) hcov k
  have hblack_sub : restrictSet S (blackSinglePeaked spec) ⊆
      restrictSet S (insert w (blackSinglePeaked spec)) := by
    intro u hu; rw [mem_restrictSet] at hu ⊢
    rcases hu with ⟨w', hw', rfl⟩; exact ⟨w', Set.mem_insert_of_mem w hw', rfl⟩
  have heq : restrictSet S (blackSinglePeaked spec) =
      restrictSet S (insert w (blackSinglePeaked spec)) := by
    have _ := Fintype.ofEquiv (Fin 3) (equivFin3 (mt (congrArg Subtype.val) hab_ne)
      (mt (congrArg Subtype.val) hac_ne) (mt (congrArg Subtype.val) hbc_ne) hcov)
    exact (Set.toFinite _).eq_of_subset_of_encard_le' hblack_sub
      (by rw [hcop]; exact (Set.encard_le_encard hrest_sub).trans hnever_enc.le)
  have hw_in : w.restrict S ∈ restrictSet S (blackSinglePeaked spec) := by
    rw [heq, mem_restrictSet]; exact ⟨w, Set.mem_insert w _, rfl⟩
  rw [mem_restrictSet] at hw_in; rcases hw_in with ⟨w', hw', hweq⟩
  have h1 : AtTripleRank (w.restrict S) ⟨b, by simp [S]⟩
      ⟨a, by simp [S]⟩ ⟨b, by simp [S]⟩ ⟨c, by simp [S]⟩ RankPos.third :=
    (atTripleRank_restrict_iff S w ⟨b, by simp [S]⟩ ⟨a, by simp [S]⟩
      ⟨b, by simp [S]⟩ ⟨c, by simp [S]⟩ RankPos.third).mpr hat
  rw [← hweq, atTripleRank_restrict_iff] at h1
  exact (mem_blackSinglePeaked spec w').mp hw' a b c hab hbc h1

end SinglePeaked

/-! ### Single-crossing domains, betweenness, and covering graphs -/

section SingleCrossingAndGraphs

variable {α : Type*}

/-- A domain `D` is **single-crossing** if there is a linear order `r` on `D` with interval
comparison sets. -/
def IsSingleCrossing (D : Set (LinearOrdering α)) : Prop :=
  ∃ r : LinearOrdering D,
    ∀ a b : α, a ≠ b → ∀ u v w : D,
      r.lt u v → r.lt v w → (u.1.lt a b ↔ w.1.lt a b) → (u.1.lt a b ↔ v.1.lt a b)

/-- Definitional unfolding of `IsSingleCrossing`. -/
theorem isSingleCrossing_def (D : Set (LinearOrdering α)) :
    IsSingleCrossing D ↔
      ∃ r : LinearOrdering D,
        ∀ a b : α, a ≠ b → ∀ u v w : D,
          r.lt u v → r.lt v w → (u.1.lt a b ↔ w.1.lt a b) → (u.1.lt a b ↔ v.1.lt a b) := by
  unfold IsSingleCrossing; rfl

/-- Single-crossing domains are downward closed. -/
theorem IsSingleCrossing.mono {D₁ D₂ : Set (LinearOrdering α)} (hsub : D₁ ⊆ D₂)
    (hD : IsSingleCrossing D₂) : IsSingleCrossing D₁ := by
  rcases hD with ⟨r, hr⟩
  refine ⟨(r.restrict {u : D₂ | u.1 ∈ D₁}).map
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩, invFun := fun u ↦ ⟨⟨u.1, hsub u.2⟩, u.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }, ?_⟩
  intro a b hab u v w huv hvw heq
  exact hr a b hab ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ ⟨w.1, hsub w.2⟩
    (by simpa using huv) (by simpa using hvw) heq

private theorem mem_triple_distinct_local {a b c x u v z : α}
    (hx : x ∈ ({a, b, c} : Set α)) (hu : u ∈ ({a, b, c} : Set α)) (hv : v ∈ ({a, b, c} : Set α))
    (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v) (hz : z ∈ ({a, b, c} : Set α)) :
    z = x ∨ z = u ∨ z = v := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hu hv hz
  rcases hx with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> simp_all

private theorem not_hasNever_implies_three_cycles_local {D : Set (LinearOrdering α)}
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hNot : ¬HasNeverCondition D a b c) :
    ((∃ w₁ ∈ D, w₁.lt a b ∧ w₁.lt b c) ∧ (∃ w₂ ∈ D, w₂.lt b c ∧ w₂.lt c a) ∧
        (∃ w₃ ∈ D, w₃.lt c a ∧ w₃.lt a b)) ∨
      ((∃ w₁ ∈ D, w₁.lt a c ∧ w₁.lt c b) ∧ (∃ w₂ ∈ D, w₂.lt c b ∧ w₂.lt b a) ∧
        (∃ w₃ ∈ D, w₃.lt b a ∧ w₃.lt a c)) := by
  have hreal : ∀ x ∈ ({a, b, c} : Set α), ∀ k : RankPos, ∃ w ∈ D, AtTripleRank w x a b c k := by
    intro x hx k; by_contra hnone; push Not at hnone
    exact hNot ((hasNeverCondition_def D a b c).mpr
      ⟨x, hx, k, (satisfiesNever_def D x a b c k).mpr fun w hw ↦ hnone w hw⟩)
  have hbranch : ∀ {x y z : α}, x ∈ ({a, b, c} : Set α) → y ∈ ({a, b, c} : Set α) →
      z ∈ ({a, b, c} : Set α) → x ≠ y → x ≠ z → y ≠ z →
      (¬∃ w ∈ D, w.lt x y ∧ w.lt y z) →
      (∃ w₁ ∈ D, w₁.lt x z ∧ w₁.lt z y) ∧ (∃ w₂ ∈ D, w₂.lt z y ∧ w₂.lt y x) ∧
        (∃ w₃ ∈ D, w₃.lt y x ∧ w₃.lt x z) := by
    intro x y z hx hy hz hxy hxz hyz hno
    obtain ⟨w₁, hw₁, h1⟩ := hreal x hx .first
    obtain ⟨w₂, hw₂, h2⟩ := hreal y hy .second
    obtain ⟨w₃, hw₃, h3⟩ := hreal z hz .third
    rw [atTripleRank_first_iff] at h1
    rw [atTripleRank_second_iff] at h2
    rw [atTripleRank_third_iff] at h3
    rcases h2 with ⟨_, u, hu, v, hv, hux, hvx, huv, huw, hwv⟩
    have hu_eq := (mem_triple_distinct_local hy hx hz hxy hyz.symm hxz hu).resolve_left hux
    have hv_eq := (mem_triple_distinct_local hy hx hz hxy hyz.symm hxz hv).resolve_left hvx
    refine ⟨⟨w₁, hw₁, h1.2 z hz hxz.symm, (w₁.lt_or_gt_of_ne hyz).elim
      (fun h ↦ False.elim (hno ⟨w₁, hw₁, h1.2 y hy hxy.symm, h⟩)) id⟩,
      ⟨w₂, hw₂, ?_, ?_⟩,
      ⟨w₃, hw₃, (w₃.lt_or_gt_of_ne hxy).elim
        (fun h ↦ False.elim (hno ⟨w₃, hw₃, h, h3.2 y hy hyz⟩)) id, h3.2 x hx hxz⟩⟩
    · rcases hu_eq with rfl | rfl
      · rcases hv_eq with rfl | rfl
        · exact absurd rfl huv
        · exact False.elim (hno ⟨w₂, hw₂, huw, hwv⟩)
      · exact huw
    · rcases hv_eq with rfl | rfl
      · exact hwv
      · rcases hu_eq with rfl | rfl
        · exact False.elim (hno ⟨w₂, hw₂, huw, hwv⟩)
        · exact absurd rfl huv
  by_cases h_abc : ∃ w ∈ D, w.lt a b ∧ w.lt b c
  · by_cases h_bca : ∃ w ∈ D, w.lt b c ∧ w.lt c a
    · by_cases h_cab : ∃ w ∈ D, w.lt c a ∧ w.lt a b
      · exact Or.inl ⟨h_abc, h_bca, h_cab⟩
      · obtain ⟨hcba, hbac, hacb⟩ :=
          hbranch (by simp) (by simp) (by simp) hac.symm hbc.symm hab h_cab
        exact Or.inr ⟨hacb, hcba, hbac⟩
    · obtain ⟨hbac, hacb, hcba⟩ :=
        hbranch (by simp) (by simp) (by simp) hbc hab.symm hac.symm h_bca
      exact Or.inr ⟨hacb, hcba, hbac⟩
  · exact Or.inr (hbranch (by simp) (by simp) (by simp) hab hac hbc h_abc)

/-- Every single-crossing domain is a Condorcet domain. -/
theorem IsSingleCrossing.isCondorcet {D : Set (LinearOrdering α)}
    (hD : IsSingleCrossing D) : IsCondorcet D := by
  rw [isCondorcet_iff_forall_hasNeverCondition]; rcases hD with ⟨r, hr⟩
  intro a b c hab hac hbc; by_contra hNot
  have hnot_mid : ∀ u v w : D, ∀ p q : α, p ≠ q → u.1.lt p q → w.1.lt p q → v.1.lt q p →
      ¬(r.lt u v ∧ r.lt v w ∨ r.lt w v ∧ r.lt v u) := by
    rintro u v w p q hpq hu hw hv (⟨huv, hvw⟩ | ⟨hwv, hvu⟩)
    · exact v.1.asymm ((hr p q hpq u v w huv hvw (iff_of_true hu hw)).mp hu) hv
    · exact v.1.asymm ((hr p q hpq w v u hwv hvu (iff_of_true hw hu)).mp hw) hv
  have hcyc : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z →
      (∃ w₁ ∈ D, w₁.lt x y ∧ w₁.lt y z) → (∃ w₂ ∈ D, w₂.lt y z ∧ w₂.lt z x) →
      (∃ w₃ ∈ D, w₃.lt z x ∧ w₃.lt x y) → False := by
    rintro x y z hxy hxz hyz ⟨w₁, hw₁, h1a, h1b⟩ ⟨w₂, hw₂, h2a, h2b⟩ ⟨w₃, hw₃, h3a, h3b⟩
    let u₁ : D := ⟨w₁, hw₁⟩; let u₂ : D := ⟨w₂, hw₂⟩; let u₃ : D := ⟨w₃, hw₃⟩
    have h12 : u₁ ≠ u₂ := fun h ↦ w₁.asymm h1a
      (by have hw : w₁ = w₂ := congrArg Subtype.val h; rw [hw]; exact w₂.trans h2a h2b)
    have h23 : u₂ ≠ u₃ := fun h ↦ w₂.asymm h2a
      (by have hw : w₂ = w₃ := congrArg Subtype.val h; rw [hw]; exact w₃.trans h3a h3b)
    have h13 : u₁ ≠ u₃ := fun h ↦ w₁.asymm (w₁.trans h1a h1b)
      (by have hw : w₁ = w₃ := congrArg Subtype.val h; rw [hw]; exact h3a)
    obtain ⟨m, hm⟩ := existsUnique_mem_atTripleRank r h12 h13 h23 .second
    rcases (atTripleRank_second_iff _ _ _ _ _).mp hm.1 with
      ⟨hmmem, p, hp, q, hq, _, _, _, hpm_lt, hmq_lt⟩
    rcases hmmem with rfl | rfl | rfl
    · have hmem : p = u₂ ∧ q = u₃ ∨ p = u₃ ∧ q = u₂ := by
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> tauto
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_mid u₂ u₁ u₃ z x hxz.symm h2b h3a (w₁.trans h1a h1b)
          (Or.inl ⟨hpm_lt, hmq_lt⟩)
      · exact hnot_mid u₂ u₁ u₃ z x hxz.symm h2b h3a (w₁.trans h1a h1b)
          (Or.inr ⟨hpm_lt, hmq_lt⟩)
    · have hmem : p = u₁ ∧ q = u₃ ∨ p = u₃ ∧ q = u₁ := by
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> tauto
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_mid u₁ u₂ u₃ x y hxy h1a h3b (w₂.trans h2a h2b)
          (Or.inl ⟨hpm_lt, hmq_lt⟩)
      · exact hnot_mid u₁ u₂ u₃ x y hxy h1a h3b (w₂.trans h2a h2b)
          (Or.inr ⟨hpm_lt, hmq_lt⟩)
    · have hmem : p = u₁ ∧ q = u₂ ∨ p = u₂ ∧ q = u₁ := by
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> tauto
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_mid u₁ u₃ u₂ y z hyz h1b h2a (w₃.trans h3a h3b)
          (Or.inl ⟨hpm_lt, hmq_lt⟩)
      · exact hnot_mid u₁ u₃ u₂ y z hyz h1b h2a (w₃.trans h3a h3b)
          (Or.inr ⟨hpm_lt, hmq_lt⟩)
  rcases not_hasNever_implies_three_cycles_local hab hac hbc hNot with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hcyc a b c hab hac hbc h1 h2 h3
  · exact hcyc a c b hac hab hbc.symm h1 h2 h3

/-- Ternary betweenness relation on linear orderings. -/
def IsBetween (u v w : LinearOrdering α) : Prop :=
  ∀ x y : α, (u.lt x y ↔ w.lt x y) → (u.lt x y ↔ v.lt x y)

/-- Definitional unfolding of `IsBetween`. -/
theorem isBetween_def (u v w : LinearOrdering α) :
    IsBetween u v w ↔ ∀ x y : α, (u.lt x y ↔ w.lt x y) → (u.lt x y ↔ v.lt x y) := by
  unfold IsBetween; rfl

/-- The left endpoint lies between itself and any right endpoint. -/
theorem isBetween_self_left (u w : LinearOrdering α) : IsBetween u u w := by
  rw [isBetween_def]; exact fun _ _ _ ↦ Iff.rfl

/-- The right endpoint lies between any left endpoint and itself. -/
theorem isBetween_self_right (u w : LinearOrdering α) : IsBetween u w w := by
  rw [isBetween_def]; exact fun _ _ h ↦ h

/-- Symmetry of `IsBetween` in its endpoints. -/
theorem isBetween_symm {u v w : LinearOrdering α} : IsBetween u v w ↔ IsBetween w v u := by
  rw [isBetween_def, isBetween_def]
  exact ⟨fun h x y hxy ↦ hxy.trans (h x y hxy.symm), fun h x y hxy ↦ hxy.trans (h x y hxy.symm)⟩

/-- Only `u` itself lies between `u` and `u`. -/
theorem eq_of_isBetween_self {u v : LinearOrdering α} (h : IsBetween u v u) : v = u := by
  rw [isBetween_def] at h; ext x y; exact (h x y Iff.rfl).symm

/-- Reversing all three orderings preserves `IsBetween`. -/
theorem isBetween_reverse_iff (u v w : LinearOrdering α) :
    IsBetween u.reverse v.reverse w.reverse ↔ IsBetween u v w := by
  rw [isBetween_def, isBetween_def]
  exact ⟨fun h x y hxy ↦ by
      simpa [LinearOrdering.reverse_lt] using
        h y x (by simpa [LinearOrdering.reverse_lt] using hxy),
    fun h x y hxy ↦ by
      simpa [LinearOrdering.reverse_lt] using
        h y x (by simpa [LinearOrdering.reverse_lt] using hxy)⟩

/-- The **covering graph** of `D`, joining distinct `u, v ∈ D` without strict intermediates. -/
def coveringGraph (D : Set (LinearOrdering α)) : SimpleGraph D where
  Adj u v := u ≠ v ∧ ∀ w : D, IsBetween u.1 w.1 v.1 → w = u ∨ w = v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun w hw ↦ (h.2 w (isBetween_symm.mp hw)).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `coveringGraph D`. -/
theorem coveringGraph_adj_iff (D : Set (LinearOrdering α)) (u v : D) :
    (coveringGraph D).Adj u v ↔ u ≠ v ∧ ∀ w : D, IsBetween u.1 w.1 v.1 → w = u ∨ w = v := by
  unfold coveringGraph; rfl

end SingleCrossingAndGraphs

end PaperLib.CondorcetDomain

end
