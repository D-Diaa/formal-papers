module

public import PaperLib.Optimization.SONC.MediatedSeq
public import Mathlib.Data.Finsupp.SMul

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Mediated Sets, Parity Preservation, and Line Segments

Reusable infrastructure for rational mediated sets over `σ →₀ ℚ` along affine segments supporting
sums of binomial squares (SOBS) decompositions of sums of nonnegative circuit polynomials (SONC):

1. **Canonical integer embedding and rational mediated sets**: `Optimization.SONC.natVecToRat`,
   `Optimization.SONC.IsRatMediatedSet`, `Optimization.SONC.ratAvgSet`, and witness-triple lists
   `Optimization.SONC.IsRatMedTripleList` with append-resolution and cardinality bounds.
2. **Coordinate parity and denominator divisibility**: `Optimization.SONC.HasOddDenom`,
   `Optimization.SONC.HasEvenNum`, `exists_odd_common_denom`, and common-denominator divisibility
   along rational affine segments (`denom_dvd_of_aff_comb`).
3. **Line-segment rational mediated sets**: `Optimization.SONC.lMedTriples`,
   `Optimization.SONC.lMedSet`, `Optimization.SONC.oddLMedTriples`, and
   `Optimization.SONC.oddLMedSet`, with quadratic-logarithmic cardinality bounds and parity
   preservation away from `β`.

## Main declarations

* `Optimization.SONC.natVecToRat`, `Optimization.SONC.IsRatMediatedSet`,
  `Optimization.SONC.ratAvgSet`, `Optimization.SONC.IsRatMedTripleList`.
* `Optimization.SONC.HasOddDenom`, `Optimization.SONC.HasEvenNum`,
  `Optimization.SONC.exists_odd_common_denom`, `Optimization.SONC.denom_dvd_of_aff_comb`.
* `Optimization.SONC.affPt`, `Optimization.SONC.lMedTriples`, `Optimization.SONC.lMedSet`,
  `Optimization.SONC.oddLMedTriples`, `Optimization.SONC.oddLMedSet`,
  `Optimization.SONC.oddLMedTriples_spec`, `Optimization.SONC.oddLMedSet_spec`.
-/

public section

namespace Optimization.SONC

/-! ### 1. Integer exponent embedding and rational mediated sets -/

section NatVecAndPredicates

variable {σ : Type*}

/-- Embed a finitely supported natural-number multi-index `α : σ →₀ ℕ` into `σ →₀ ℚ`. -/
@[expose]
noncomputable def natVecToRat (α : σ →₀ ℕ) : σ →₀ ℚ :=
  Finsupp.mapRange Nat.cast Nat.cast_zero α

@[simp, grind =]
theorem natVecToRat_apply (α : σ →₀ ℕ) (i : σ) : natVecToRat α i = (α i : ℚ) := rfl

theorem natVecToRat_injective : Function.Injective (natVecToRat (σ := σ)) := by
  intro α β h
  ext i
  exact Nat.cast_injective (DFunLike.congr_fun h i)

@[simp]
theorem natVecToRat_zero : natVecToRat (0 : σ →₀ ℕ) = 0 := by
  ext i; simp

@[simp]
theorem natVecToRat_add (α β : σ →₀ ℕ) :
    natVecToRat (α + β) = natVecToRat α + natVecToRat β := by
  ext i; simp

@[simp]
theorem natVecToRat_nsmul (k : ℕ) (α : σ →₀ ℕ) :
    natVecToRat (k • α) = (k : ℚ) • natVecToRat α := by
  ext i; simp

theorem natVecToRat_nonneg (α : σ →₀ ℕ) (i : σ) : 0 ≤ natVecToRat α i := by
  simp

/-- A finite set `M : Finset (σ →₀ ℚ)` is a `T`-rational mediated set if `T ⊆ M` and every
element `u ∈ M` lies in `T` or is the midpoint `(v + w) / 2` of two distinct elements
`v ≠ w` in `M`. -/
@[expose]
def IsRatMediatedSet (T M : Finset (σ →₀ ℚ)) : Prop :=
  T ⊆ M ∧ ∀ u ∈ M, u ∈ T ∨ ∃ v ∈ M, ∃ w ∈ M, v ≠ w ∧ (2 : ℚ) • u = v + w

theorem isRatMediatedSet_def (T M : Finset (σ →₀ ℚ)) :
    IsRatMediatedSet T M ↔
      T ⊆ M ∧ ∀ u ∈ M, u ∈ T ∨ ∃ v ∈ M, ∃ w ∈ M, v ≠ w ∧ (2 : ℚ) • u = v + w :=
  Iff.rfl

theorem isRatMediatedSet_iff (T M : Finset (σ →₀ ℚ)) :
    IsRatMediatedSet T M ↔
      T ⊆ M ∧ ∀ u ∈ M, u ∈ T ∨ ∃ v ∈ M, ∃ w ∈ M, v ≠ w ∧ (2 : ℚ) • u = v + w :=
  Iff.rfl

lemma IsRatMediatedSet.subset {T M : Finset (σ →₀ ℚ)} (h : IsRatMediatedSet T M) : T ⊆ M :=
  h.1

lemma IsRatMediatedSet.exists_avg {T M : Finset (σ →₀ ℚ)} (h : IsRatMediatedSet T M)
    {u : σ →₀ ℚ} (hu : u ∈ M) (huT : u ∉ T) :
    ∃ v ∈ M, ∃ w ∈ M, v ≠ w ∧ (2 : ℚ) • u = v + w :=
  (h.2 u hu).resolve_left huT

/-- The set `A~(M) = { (v + w) / 2 | v, w ∈ M, v ≠ w }` of rational midpoints of distinct pairs
in `M`. -/
@[expose]
noncomputable def ratAvgSet [DecidableEq σ] (M : Finset (σ →₀ ℚ)) : Finset (σ →₀ ℚ) :=
  M.biUnion fun v => (M.filter (· ≠ v)).image fun w => (1 / 2 : ℚ) • (v + w)

theorem mem_ratAvgSet_iff [DecidableEq σ] {M : Finset (σ →₀ ℚ)} {u : σ →₀ ℚ} :
    u ∈ ratAvgSet M ↔ ∃ v ∈ M, ∃ w ∈ M, v ≠ w ∧ (2 : ℚ) • u = v + w := by
  simp only [ratAvgSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, hv, w, ⟨hw, hne⟩, rfl⟩
    refine ⟨v, hv, w, hw, hne.symm, ?_⟩
    rw [smul_smul]
    norm_num
  · rintro ⟨v, hv, w, hw, hne, hsum⟩
    refine ⟨v, hv, w, ⟨hw, hne.symm⟩, ?_⟩
    rw [← hsum, smul_smul]
    norm_num

theorem isRatMediatedSet_iff_subset_ratAvgSet [DecidableEq σ] {T M : Finset (σ →₀ ℚ)} :
    IsRatMediatedSet T M ↔ T ⊆ M ∧ M ⊆ ratAvgSet M ∪ T := by
  rw [isRatMediatedSet_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h u hu
    rcases h u hu with huT | havg
    · exact Finset.mem_union_right _ huT
    · exact Finset.mem_union_left _ (mem_ratAvgSet_iff.mpr havg)
  · intro h u hu
    rcases Finset.mem_union.mp (h hu) with havg | huT
    · exact Or.inr (mem_ratAvgSet_iff.mp havg)
    · exact Or.inl huT

/-- A list `L` of rational triples `(u, v, w)` forms a `T`-rational mediated witness list if every
triple satisfies `v ≠ w` and `(2 : ℚ) • u = v + w`, and every `v` and `w` lies in `T` or appears
as a midpoint `t'.1` in `L`. -/
@[expose]
def IsRatMedTripleList (T : Finset (σ →₀ ℚ))
    (L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))) : Prop :=
  (∀ t ∈ L, t.2.1 ≠ t.2.2 ∧ (2 : ℚ) • t.1 = t.2.1 + t.2.2) ∧
  (∀ t ∈ L, t.2.1 ∈ T ∨ ∃ t' ∈ L, t'.1 = t.2.1) ∧
  (∀ t ∈ L, t.2.2 ∈ T ∨ ∃ t' ∈ L, t'.1 = t.2.2)

theorem isRatMedTripleList_def (T : Finset (σ →₀ ℚ))
    (L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))) :
    IsRatMedTripleList T L ↔
      (∀ t ∈ L, t.2.1 ≠ t.2.2 ∧ (2 : ℚ) • t.1 = t.2.1 + t.2.2) ∧
      (∀ t ∈ L, t.2.1 ∈ T ∨ ∃ t' ∈ L, t'.1 = t.2.1) ∧
      (∀ t ∈ L, t.2.2 ∈ T ∨ ∃ t' ∈ L, t'.1 = t.2.2) :=
  Iff.rfl

theorem isRatMedTripleList_iff (T : Finset (σ →₀ ℚ))
    (L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))) :
    IsRatMedTripleList T L ↔
      (∀ t ∈ L, t.2.1 ≠ t.2.2 ∧ (2 : ℚ) • t.1 = t.2.1 + t.2.2) ∧
      (∀ t ∈ L, t.2.1 ∈ T ∨ ∃ t' ∈ L, t'.1 = t.2.1) ∧
      (∀ t ∈ L, t.2.2 ∈ T ∨ ∃ t' ∈ L, t'.1 = t.2.2) :=
  Iff.rfl

lemma IsRatMedTripleList.prop {T : Finset (σ →₀ ℚ)}
    {L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))} (hL : IsRatMedTripleList T L)
    {t : (σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)} (ht : t ∈ L) :
    t.2.1 ≠ t.2.2 ∧ (2 : ℚ) • t.1 = t.2.1 + t.2.2 :=
  hL.1 t ht

lemma IsRatMedTripleList.left_resolved {T : Finset (σ →₀ ℚ)}
    {L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))} (hL : IsRatMedTripleList T L)
    {t : (σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)} (ht : t ∈ L) :
    t.2.1 ∈ T ∨ ∃ t' ∈ L, t'.1 = t.2.1 :=
  hL.2.1 t ht

lemma IsRatMedTripleList.right_resolved {T : Finset (σ →₀ ℚ)}
    {L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))} (hL : IsRatMedTripleList T L)
    {t : (σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)} (ht : t ∈ L) :
    t.2.2 ∈ T ∨ ∃ t' ∈ L, t'.1 = t.2.2 :=
  hL.2.2 t ht

theorem isRatMediatedSet_union_toFinset_of_isRatMedTripleList [DecidableEq σ]
    {T : Finset (σ →₀ ℚ)} {L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))}
    (hL : IsRatMedTripleList T L) :
    IsRatMediatedSet T (T ∪ (L.map Prod.fst).toFinset) := by
  let M : Finset (σ →₀ ℚ) := T ∪ (L.map Prod.fst).toFinset
  have hmem : ∀ x : σ →₀ ℚ, (x ∈ T ∨ ∃ t' ∈ L, t'.1 = x) → x ∈ M := by
    rintro x (hxT | ⟨t', ht', rfl⟩)
    · exact Finset.mem_union_left _ hxT
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht'))
  refine ⟨Finset.subset_union_left, ?_⟩
  intro u hu
  rcases Finset.mem_union.mp hu with huT | huL
  · exact Or.inl huT
  · rcases List.mem_map.mp (List.mem_toFinset.mp huL) with ⟨t, ht, rfl⟩
    have hprop := hL.prop ht
    exact Or.inr ⟨t.2.1, hmem _ (hL.left_resolved ht), t.2.2, hmem _ (hL.right_resolved ht),
      hprop.1, hprop.2⟩

theorem card_union_toFinset_le [DecidableEq σ] (T : Finset (σ →₀ ℚ))
    (L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))) :
    (T ∪ (L.map Prod.fst).toFinset).card ≤ T.card + L.length := by
  calc
    (T ∪ (L.map Prod.fst).toFinset).card ≤ T.card + (L.map Prod.fst).toFinset.card :=
      Finset.card_union_le _ _
    _ ≤ T.card + (L.map Prod.fst).length := by
      gcongr; exact List.toFinset_card_le _
    _ = T.card + L.length := by rw [List.length_map]

lemma IsRatMedTripleList.mono {T₁ T₂ : Finset (σ →₀ ℚ)}
    {L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))} (hsub : T₁ ⊆ T₂)
    (hL : IsRatMedTripleList T₁ L) : IsRatMedTripleList T₂ L := by
  refine ⟨fun t ht => hL.prop ht, fun t ht => ?_, fun t ht => ?_⟩
  · rcases hL.left_resolved ht with hT | hL'
    · exact Or.inl (hsub hT)
    · exact Or.inr hL'
  · rcases hL.right_resolved ht with hT | hL'
    · exact Or.inl (hsub hT)
    · exact Or.inr hL'

lemma IsRatMedTripleList.append_resolve {T T₁ T₂ : Finset (σ →₀ ℚ)}
    {L₁ L₂ : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))}
    (hL₁ : IsRatMedTripleList T₁ L₁) (hL₂ : IsRatMedTripleList T₂ L₂)
    (hres₁ : ∀ x ∈ T₁, x ∈ T ∨ (∃ t ∈ L₁, t.1 = x) ∨ (∃ t ∈ L₂, t.1 = x))
    (hres₂ : ∀ x ∈ T₂, x ∈ T ∨ (∃ t ∈ L₁, t.1 = x) ∨ (∃ t ∈ L₂, t.1 = x)) :
    IsRatMedTripleList T (L₁ ++ L₂) := by
  have hresolve : ∀ x : σ →₀ ℚ,
      (x ∈ T ∨ (∃ t ∈ L₁, t.1 = x) ∨ (∃ t ∈ L₂, t.1 = x)) →
      x ∈ T ∨ ∃ t' ∈ L₁ ++ L₂, t'.1 = x := by
    rintro x (hx | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨t, List.mem_append_left _ ht, rfl⟩
    · exact Or.inr ⟨t, List.mem_append_right _ ht, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht₁ | ht₂
    · exact hL₁.prop ht₁
    · exact hL₂.prop ht₂
  · intro t ht
    rcases List.mem_append.mp ht with ht₁ | ht₂
    · rcases hL₁.left_resolved ht₁ with hT | ⟨t', ht', hteq⟩
      · exact hresolve _ (hres₁ _ hT)
      · exact Or.inr ⟨t', List.mem_append_left _ ht', hteq⟩
    · rcases hL₂.left_resolved ht₂ with hT | ⟨t', ht', hteq⟩
      · exact hresolve _ (hres₂ _ hT)
      · exact Or.inr ⟨t', List.mem_append_right _ ht', hteq⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht₁ | ht₂
    · rcases hL₁.right_resolved ht₁ with hT | ⟨t', ht', hteq⟩
      · exact hresolve _ (hres₁ _ hT)
      · exact Or.inr ⟨t', List.mem_append_left _ ht', hteq⟩
    · rcases hL₂.right_resolved ht₂ with hT | ⟨t', ht', hteq⟩
      · exact hresolve _ (hres₂ _ hT)
      · exact Or.inr ⟨t', List.mem_append_right _ ht', hteq⟩

end NatVecAndPredicates

/-! ### 2. Coordinate parity predicates and affine denominator divisibility -/

section ParityAndDenom

variable {σ : Type*}

/-- Every coordinate of `u : σ →₀ ℚ` has an odd reduced denominator. -/
@[expose]
def HasOddDenom (u : σ →₀ ℚ) : Prop :=
  ∀ i, Odd (u i).den

theorem hasOddDenom_def (u : σ →₀ ℚ) : HasOddDenom u ↔ ∀ i, Odd (u i).den := Iff.rfl

theorem hasOddDenom_iff {u : σ →₀ ℚ} : HasOddDenom u ↔ ∀ i, Odd (u i).den := Iff.rfl

/-- Every coordinate of `u : σ →₀ ℚ` has an even reduced numerator. -/
@[expose]
def HasEvenNum (u : σ →₀ ℚ) : Prop :=
  ∀ i, Even (u i).num

theorem hasEvenNum_def (u : σ →₀ ℚ) : HasEvenNum u ↔ ∀ i, Even (u i).num := Iff.rfl

theorem hasEvenNum_iff {u : σ →₀ ℚ} : HasEvenNum u ↔ ∀ i, Even (u i).num := Iff.rfl

theorem hasEvenNum_iff_forall_mem_support {u : σ →₀ ℚ} :
    HasEvenNum u ↔ ∀ i ∈ u.support, Even (u i).num :=
  ⟨fun h i _ => h i, fun h i => by
    by_cases hi : i ∈ u.support
    · exact h i hi
    · simp [Finsupp.notMem_support_iff.mp hi]⟩

instance instDecidablePredHasEvenNum : DecidablePred (HasEvenNum (σ := σ)) := fun u =>
  decidable_of_iff (∀ i ∈ u.support, 2 ∣ (u i).num) <| by
    rw [hasEvenNum_iff_forall_mem_support]
    simp [even_iff_two_dvd]

theorem natVecToRat_hasOddDenom (α : σ →₀ ℕ) : HasOddDenom (natVecToRat α) := by
  intro i; simp

theorem natVecToRat_two_smul_hasEvenNum (γ : σ →₀ ℕ) : HasEvenNum (natVecToRat (2 • γ)) := by
  intro i
  have h : natVecToRat (2 • γ) i = ((2 * γ i : ℕ) : ℚ) := by simp
  rw [h, Rat.num_natCast]
  push_cast
  exact even_two_mul (γ i : ℤ)

theorem rat_den_dvd_of_mul_int {x : ℚ} {r : ℕ} (_hr : 0 < r) {z : ℤ}
    (h : (r : ℚ) * x = z) : x.den ∣ r := by
  have hq : x.num * (r : ℤ) = z * (x.den : ℤ) := by
    have hx := Rat.num_div_den x
    have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hrat : (x.num : ℚ) * (r : ℚ) = (z : ℚ) * (x.den : ℚ) := by
      calc
        (x.num : ℚ) * (r : ℚ) = (r : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) := by
          field_simp [hden0]
        _ = (r : ℚ) * x * (x.den : ℚ) := by rw [hx]
        _ = (z : ℚ) * (x.den : ℚ) := by rw [h]
    exact_mod_cast hrat
  have hnat : x.num.natAbs * r = z.natAbs * x.den := by
    have h1 : (x.num * (r : ℤ)).natAbs = (z * (x.den : ℤ)).natAbs := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul] using h1
  exact x.reduced.symm.dvd_of_dvd_mul_left ⟨z.natAbs, by linarith⟩

theorem rat_odd_den_even_num_of_mul_eq {x : ℚ} {r : ℕ} (hr : Odd r) {z : ℤ}
    (h : (r : ℚ) * x = 2 * z) : x.den ∣ r ∧ Odd x.den ∧ Even x.num := by
  have hrpos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
  have hdvd : x.den ∣ r := rat_den_dvd_of_mul_int hrpos (z := 2 * z) (by push_cast; exact h)
  have hden_odd : Odd x.den := hr.of_dvd_nat hdvd
  have hq : x.num * (r : ℤ) = 2 * (z * (x.den : ℤ)) := by
    have hx := Rat.num_div_den x
    have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hrat : (x.num : ℚ) * (r : ℚ) = 2 * ((z : ℚ) * (x.den : ℚ)) := by
      calc
        (x.num : ℚ) * (r : ℚ) = (r : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) := by
          field_simp [hden0]
        _ = (r : ℚ) * x * (x.den : ℚ) := by rw [hx]
        _ = (2 * (z : ℚ)) * (x.den : ℚ) := by rw [h]
        _ = 2 * ((z : ℚ) * (x.den : ℚ)) := by ring
    exact_mod_cast hrat
  have hnat : x.num.natAbs * r = 2 * (z.natAbs * x.den) := by
    have h1 : (x.num * (r : ℤ)).natAbs = (2 * (z * (x.den : ℤ))).natAbs := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul, mul_assoc] using h1
  have h2dvd_nat : 2 ∣ x.num.natAbs * r := ⟨z.natAbs * x.den, hnat⟩
  have h2num_nat : 2 ∣ x.num.natAbs := (Nat.coprime_two_left.mpr hr).dvd_of_dvd_mul_right h2dvd_nat
  have h2num : (2 : ℤ) ∣ x.num := Int.natCast_dvd.mpr h2num_nat
  exact ⟨hdvd, hden_odd, even_iff_two_dvd.mpr h2num⟩

theorem rat_mul_eq_two_mul_of_den_dvd_even {x : ℚ} {r : ℕ}
    (hdvd : x.den ∣ r) (heven : Even x.num) :
    ∃ z : ℤ, (r : ℚ) * x = 2 * z := by
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
  refine ⟨(k : ℤ) * m, ?_⟩
  have hx := Rat.num_div_den x
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  calc
    (r : ℚ) * x = ((x.den * k : ℕ) : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
      conv_lhs => arg 1; rw [hk]
      conv_lhs => arg 2; rw [← hx]
    _ = (k : ℚ) * (x.num : ℚ) := by push_cast; field_simp [hden0]
    _ = (k : ℚ) * (2 * (m : ℚ)) := by rw [hm]; push_cast; rfl
    _ = 2 * (((k : ℤ) * m : ℤ) : ℚ) := by push_cast; ring

theorem rat_mul_eq_int_of_den_dvd {x : ℚ} {r : ℕ} (hdvd : x.den ∣ r) :
    ∃ z : ℤ, (r : ℚ) * x = z := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * x.num, ?_⟩
  have hx := Rat.num_div_den x
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  calc
    (r : ℚ) * x = ((x.den * k : ℕ) : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
      conv_lhs => arg 1; rw [hk]
      conv_lhs => arg 2; rw [← hx]
    _ = (k : ℚ) * (x.num : ℚ) := by push_cast; field_simp [hden0]
    _ = (((k : ℤ) * x.num : ℤ) : ℚ) := by push_cast; rfl

private lemma odd_lcm_list (L : List ℕ) (hL : ∀ a ∈ L, 0 < a ∧ Odd a) :
    let r := L.foldr Nat.lcm 1
    0 < r ∧ Odd r ∧ ∀ a ∈ L, a ∣ r := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    obtain ⟨ha_pos, ha_odd⟩ := hL a List.mem_cons_self
    obtain ⟨ht_pos, ht_odd, ht_dvd⟩ := ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    refine ⟨Nat.lcm_pos ha_pos ht_pos, ?_, ?_⟩
    · have hdvd : Nat.lcm a (t.foldr Nat.lcm 1) ∣ a * t.foldr Nat.lcm 1 :=
        Nat.lcm_dvd_mul a (t.foldr Nat.lcm 1)
      exact (ha_odd.mul ht_odd).of_dvd_nat hdvd
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbt
      · exact Nat.dvd_lcm_left _ _
      · exact (ht_dvd b hbt).trans (Nat.dvd_lcm_right _ _)

/-- Every finite collection of vectors with odd reduced coordinate denominators admits a positive
odd common denominator `r` divisible by `(u i).den` for every `u ∈ S` and `i : σ`. -/
theorem exists_odd_common_denom (S : Finset (σ →₀ ℚ)) (hS : ∀ u ∈ S, HasOddDenom u) :
    ∃ r : ℕ, 0 < r ∧ Odd r ∧ ∀ u ∈ S, ∀ i, (u i).den ∣ r := by
  classical
  let coords : List ℕ :=
    (S.toList.flatMap fun u => u.support.toList.map fun i => (u i).den)
  have hcoords : ∀ a ∈ coords, 0 < a ∧ Odd a := by
    intro a ha
    simp only [coords, List.mem_flatMap, List.mem_map, Finset.mem_toList] at ha
    rcases ha with ⟨u, huS, i, _, rfl⟩
    exact ⟨(u i).pos, hS u huS i⟩
  obtain ⟨hr_pos, hr_odd, hr_dvd⟩ := odd_lcm_list coords hcoords
  refine ⟨coords.foldr Nat.lcm 1, hr_pos, hr_odd, fun u hu i => ?_⟩
  by_cases hi : i ∈ u.support
  · apply hr_dvd
    simp only [coords, List.mem_flatMap, List.mem_map, Finset.mem_toList]
    exact ⟨u, hu, i, hi, rfl⟩
  · have h0 : u i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [h0]

/-- If `(r : ℚ) • u` has even integer coordinates for an odd positive integer `r`, then `u` has
odd reduced denominators and even reduced numerators. -/
theorem hasOddDenom_hasEvenNum_of_mul_even {r : ℕ} (hr : Odd r) {u : σ →₀ ℚ}
    (hu : ∀ i, ∃ z : ℤ, (r : ℚ) * u i = 2 * z) :
    HasOddDenom u ∧ HasEvenNum u :=
  ⟨fun i => (rat_odd_den_even_num_of_mul_eq hr (hu i).choose_spec).2.1,
   fun i => (rat_odd_den_even_num_of_mul_eq hr (hu i).choose_spec).2.2⟩

/-- Common-denominator divisibility along an affine line: if `β = (1 - q/p) α₁ + (q/p) α₂`
with `0 < p`, `Nat.Coprime p q`, and `0 < r` is a common multiple of all coordinate
denominators of `α₁`, `α₂`, `β`, then every coordinate denominator of
`(1 - s/p) α₁ + (s/p) α₂` divides `r` for all `s : ℤ`. -/
theorem denom_dvd_of_aff_comb {α₁ α₂ β : σ →₀ ℚ} {p q r : ℕ}
    (hp : 0 < p) (hcop : Nat.Coprime p q) (hr : 0 < r)
    (hβ : β = (1 - (q : ℚ) / p) • α₁ + ((q : ℚ) / p) • α₂)
    (hα₁ : ∀ i, (α₁ i).den ∣ r) (hα₂ : ∀ i, (α₂ i).den ∣ r) (hβr : ∀ i, (β i).den ∣ r)
    (s : ℤ) (i : σ) :
    (((1 - (s : ℚ) / p) • α₁ + ((s : ℚ) / p) • α₂) i).den ∣ r := by
  obtain ⟨a₁, ha₁⟩ := rat_mul_eq_int_of_den_dvd (hα₁ i)
  obtain ⟨a₂, ha₂⟩ := rat_mul_eq_int_of_den_dvd (hα₂ i)
  obtain ⟨b, hb⟩ := rat_mul_eq_int_of_den_dvd (hβr i)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hβi : β i = (1 - (q : ℚ) / p) * α₁ i + ((q : ℚ) / p) * α₂ i := by
    have := DFunLike.congr_fun hβ i
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this
  have hq_eq_rat : (q : ℚ) * ((a₂ : ℚ) - a₁) = (p : ℚ) * ((b : ℚ) - a₁) := by
    calc
      (q : ℚ) * ((a₂ : ℚ) - a₁)
          = (p : ℚ) * ((1 - (q : ℚ) / p) * ((r : ℚ) * α₁ i) +
              ((q : ℚ) / p) * ((r : ℚ) * α₂ i) - (r : ℚ) * α₁ i) := by
            rw [ha₁, ha₂]; field_simp [hp0]; ring
      _ = (p : ℚ) * ((r : ℚ) * β i - (r : ℚ) * α₁ i) := by rw [hβi]; ring
      _ = (p : ℚ) * ((b : ℚ) - a₁) := by rw [hb, ha₁]
  have hq_eq : (q : ℤ) * (a₂ - a₁) = (p : ℤ) * (b - a₁) := by
    exact_mod_cast hq_eq_rat
  have hnat : q * (a₂ - a₁).natAbs = p * (b - a₁).natAbs := by
    have h1 : ((q : ℤ) * (a₂ - a₁)).natAbs = ((p : ℤ) * (b - a₁)).natAbs :=
      congrArg Int.natAbs hq_eq
    simpa [Int.natAbs_mul] using h1
  have hp_dvd_abs : p ∣ (a₂ - a₁).natAbs :=
    hcop.dvd_of_dvd_mul_left ⟨(b - a₁).natAbs, hnat⟩
  have hp_dvd_int : (p : ℤ) ∣ a₂ - a₁ := Int.natCast_dvd.mpr hp_dvd_abs
  obtain ⟨k, hk⟩ := hp_dvd_int
  refine rat_den_dvd_of_mul_int hr (z := a₁ + s * k) ?_
  have hk_rat : (a₂ : ℚ) - a₁ = (p : ℚ) * k := by exact_mod_cast hk
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  calc
    (r : ℚ) * ((1 - (s : ℚ) / p) * α₁ i + ((s : ℚ) / p) * α₂ i)
        = (r : ℚ) * α₁ i + ((s : ℚ) / p) * ((r : ℚ) * α₂ i - (r : ℚ) * α₁ i) := by ring
    _ = (a₁ : ℚ) + ((s : ℚ) / p) * ((a₂ : ℚ) - a₁) := by rw [ha₁, ha₂]
    _ = (a₁ : ℚ) + ((s : ℚ) / p) * ((p : ℚ) * k) := by rw [hk_rat]
    _ = ((a₁ + s * k : ℤ) : ℚ) := by push_cast; field_simp [hp0]

end ParityAndDenom

/-! ### 3. Line-segment rational mediated sets (`lMedSet` and `oddLMedSet`) -/

section LineSegment

variable {σ : Type*}

/-- Affine interpolation point `(1 - s / p) • α₁ + (s / p) • α₂` on the line through `α₁` and
`α₂`. -/
@[expose]
noncomputable def affPt (α₁ α₂ : σ →₀ ℚ) (p : ℕ) (s : ℤ) : σ →₀ ℚ :=
  (1 - (s : ℚ) / p) • α₁ + ((s : ℚ) / p) • α₂

theorem affPt_def (α₁ α₂ : σ →₀ ℚ) (p : ℕ) (s : ℤ) :
    affPt α₁ α₂ p s = (1 - (s : ℚ) / p) • α₁ + ((s : ℚ) / p) • α₂ := rfl

@[simp, grind =]
theorem affPt_apply (α₁ α₂ : σ →₀ ℚ) (p : ℕ) (s : ℤ) (i : σ) :
    affPt α₁ α₂ p s i = (1 - (s : ℚ) / p) * α₁ i + ((s : ℚ) / p) * α₂ i := by
  simp [affPt]

@[simp]
theorem affPt_zero (α₁ α₂ : σ →₀ ℚ) (p : ℕ) : affPt α₁ α₂ p 0 = α₁ := by
  simp [affPt]

theorem affPt_self (α₁ α₂ : σ →₀ ℚ) {p : ℕ} (hp : p ≠ 0) : affPt α₁ α₂ p p = α₂ := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp [affPt, div_self hp0]

theorem affPt_injective {α₁ α₂ : σ →₀ ℚ} (hne : α₁ ≠ α₂) {p : ℕ} (hp : p ≠ 0) :
    Function.Injective (affPt α₁ α₂ p) := by
  intro s₁ s₂ h
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hdiff : (((s₁ : ℚ) - s₂) / p) • (α₂ - α₁) = 0 := by
    calc
      (((s₁ : ℚ) - s₂) / p) • (α₂ - α₁) = affPt α₁ α₂ p s₁ - affPt α₁ α₂ p s₂ := by
        ext i; simp only [affPt, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul]; ring
      _ = 0 := sub_eq_zero.mpr h
  rcases smul_eq_zero.mp hdiff with hcoef | hvec
  · have : (s₁ : ℚ) - s₂ = 0 := (div_eq_zero_iff.mp hcoef).resolve_right hp0
    exact Int.cast_injective (sub_eq_zero.mp this)
  · exact False.elim (hne (sub_eq_zero.mp hvec).symm)

theorem affPt_avg (α₁ α₂ : σ →₀ ℚ) (p : ℕ) {u v w : ℤ} (h : 2 * u = v + w) :
    (2 : ℚ) • affPt α₁ α₂ p u = affPt α₁ α₂ p v + affPt α₁ α₂ p w := by
  have hq : (2 : ℚ) * u = v + w := by exact_mod_cast h
  simp only [affPt]
  ext i
  simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
  calc
    2 * ((1 - (u : ℚ) / p) * α₁ i + ((u : ℚ) / p) * α₂ i)
        = (2 - (2 * (u : ℚ)) / p) * α₁ i + ((2 * (u : ℚ)) / p) * α₂ i := by ring
    _ = (2 - ((v : ℚ) + w) / p) * α₁ i + (((v : ℚ) + w) / p) * α₂ i := by rw [hq]
    _ = ((1 - (v : ℚ) / p) * α₁ i + ((v : ℚ) / p) * α₂ i) +
          ((1 - (w : ℚ) / p) * α₁ i + ((w : ℚ) / p) * α₂ i) := by ring

theorem affPt_nonneg {α₁ α₂ : σ →₀ ℚ} (h₁ : ∀ i, 0 ≤ α₁ i) (h₂ : ∀ i, 0 ≤ α₂ i)
    {p : ℕ} (hp : 0 < p) {s : ℤ} (hs0 : 0 ≤ s) (hsp : s ≤ p) (i : σ) :
    0 ≤ affPt α₁ α₂ p s i := by
  have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hs0' : (0 : ℚ) ≤ s := by exact_mod_cast hs0
  have hsp' : (s : ℚ) ≤ p := by exact_mod_cast hsp
  have h1 : 0 ≤ 1 - (s : ℚ) / p := sub_nonneg.mpr ((div_le_one hp0).mpr hsp')
  have h2 : 0 ≤ (s : ℚ) / p := div_nonneg hs0' hp0.le
  simp only [affPt, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg h1 (h₁ i)) (mul_nonneg h2 (h₂ i))

theorem affPt_map_reflect (α₁ α₂ : σ →₀ ℚ) {p : ℕ} (hp : p ≠ 0) (s : ℤ) :
    affPt α₁ α₂ p s = affPt α₂ α₁ p (p - s) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [affPt]
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  field_simp [hp0]
  ring

/-- Line-segment mediated triple list between `α₁` and `α₂` for `β = affPt α₁ α₂ p q`. -/
@[expose]
noncomputable def lMedTriples (α₁ α₂ : σ →₀ ℚ) (p q : ℕ) :
    List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)) :=
  (medSeq p q).map fun t => (affPt α₁ α₂ p t.1, affPt α₁ α₂ p t.2.1, affPt α₁ α₂ p t.2.2)

/-- Line-segment rational mediated set between `α₁` and `α₂` for `β = affPt α₁ α₂ p q`. -/
@[expose]
noncomputable def lMedSet [DecidableEq σ] (α₁ α₂ : σ →₀ ℚ) (p q : ℕ) : Finset (σ →₀ ℚ) :=
  insert α₁ (insert α₂ ((lMedTriples α₁ α₂ p q).map Prod.fst).toFinset)

theorem lMedTriples_spec [DecidableEq σ] {α₁ α₂ : σ →₀ ℚ} (hne : α₁ ≠ α₂) {p q : ℕ}
    (hq : 0 < q) (hqp : q < p) :
    IsRatMedTripleList {α₁, α₂} (lMedTriples α₁ α₂ p q) ∧
      (∃ t ∈ lMedTriples α₁ α₂ p q, t.1 = affPt α₁ α₂ p q) ∧
      ((lMedTriples α₁ α₂ p q).length : ℝ) + 2 < (1 / 2 : ℝ) * (Real.logb 2 p + 3 / 2) ^ 2 ∧
      (∀ t ∈ lMedTriples α₁ α₂ p q, ∃ s₁ s₂ s₃ : ℤ,
        0 ≤ s₁ ∧ s₁ ≤ p ∧ 0 ≤ s₂ ∧ s₂ ≤ p ∧ 0 ≤ s₃ ∧ s₃ ≤ p ∧
        t = (affPt α₁ α₂ p s₁, affPt α₁ α₂ p s₂, affPt α₁ α₂ p s₃)) := by
  have hp0 : p ≠ 0 := by omega
  have hmed := medSeq_isMedTripleList hq hqp
  obtain ⟨t₀, ht₀, ht₀eq⟩ := mem_map_fst_medSeq hq hqp
  have hlen := medSeq_length_add_two_lt hq hqp
  have hinj := affPt_injective hne hp0
  have hres : ∀ x : ℤ, (x = 0 ∨ x = (p : ℤ) ∨ ∃ t' ∈ medSeq p q, t'.1 = x) →
      affPt α₁ α₂ p x ∈ ({α₁, α₂} : Finset (σ →₀ ℚ)) ∨
        ∃ t' ∈ lMedTriples α₁ α₂ p q, t'.1 = affPt α₁ α₂ p x := by
    rintro x (rfl | rfl | ⟨t', ht', rfl⟩)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp [affPt_self α₁ α₂ hp0])
    · exact Or.inr ⟨_, List.mem_map_of_mem ht', rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨_, List.mem_map_of_mem ht₀, by dsimp only; rw [ht₀eq]⟩,
    by simpa [lMedTriples] using hlen, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    have hbd := hmed.bounds hs
    exact ⟨fun heq => by have := hinj heq; omega, affPt_avg α₁ α₂ p hbd.2.2.2.2⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    exact hres _ (hmed.left_resolved hs)
  · intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    exact hres _ (hmed.right_resolved hs)
  · intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    have hbd := hmed.bounds hs
    exact ⟨s.1, s.2.1, s.2.2, by omega, by omega, hbd.1, by omega, by omega, hbd.2.2.2.1, rfl⟩

theorem lMedSet_spec [DecidableEq σ] {α₁ α₂ : σ →₀ ℚ} (hne : α₁ ≠ α₂) {p q : ℕ}
    (hq : 0 < q) (hqp : q < p) :
    IsRatMediatedSet {α₁, α₂} (lMedSet α₁ α₂ p q) ∧
      affPt α₁ α₂ p q ∈ lMedSet α₁ α₂ p q ∧
      ((lMedSet α₁ α₂ p q).card : ℝ) < (1 / 2 : ℝ) * (Real.logb 2 p + 3 / 2) ^ 2 := by
  obtain ⟨hL, ⟨t, ht, hteq⟩, hlen, _⟩ := lMedTriples_spec hne hq hqp
  have hM := isRatMediatedSet_union_toFinset_of_isRatMedTripleList hL
  have hEq : ({α₁, α₂} : Finset (σ →₀ ℚ)) ∪ ((lMedTriples α₁ α₂ p q).map Prod.fst).toFinset =
      lMedSet α₁ α₂ p q := by
    ext x; simp [lMedSet]
  rw [hEq] at hM
  refine ⟨hM, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, hteq⟩)))
  · have hcard := card_union_toFinset_le ({α₁, α₂} : Finset (σ →₀ ℚ)) (lMedTriples α₁ α₂ p q)
    rw [hEq] at hcard
    have h2 : ({α₁, α₂} : Finset (σ →₀ ℚ)).card ≤ 2 := Finset.card_le_two
    have hcast : ((lMedSet α₁ α₂ p q).card : ℝ) ≤ (lMedTriples α₁ α₂ p q).length + 2 := by
      exact_mod_cast hcard.trans (by omega)
    exact lt_of_le_of_lt hcast hlen

theorem lMedTriples_denom_dvd {α₁ α₂ : σ →₀ ℚ} {p q r : ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q) (hr : 0 < r)
    (hα₁ : ∀ i, (α₁ i).den ∣ r) (hα₂ : ∀ i, (α₂ i).den ∣ r)
    (hβ : ∀ i, (affPt α₁ α₂ p q i).den ∣ r)
    {t : (σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)} (ht : t ∈ lMedTriples α₁ α₂ p q) (i : σ) :
    (t.1 i).den ∣ r ∧ (t.2.1 i).den ∣ r ∧ (t.2.2 i).den ∣ r := by
  rcases List.mem_map.mp ht with ⟨s, _, rfl⟩
  have hp : 0 < p := by omega
  exact ⟨denom_dvd_of_aff_comb hp hcop hr rfl hα₁ hα₂ hβ s.1 i,
    denom_dvd_of_aff_comb hp hcop hr rfl hα₁ hα₂ hβ s.2.1 i,
    denom_dvd_of_aff_comb hp hcop hr rfl hα₁ hα₂ hβ s.2.2 i⟩

/-- Scale all three entries of a rational vector triple by `c : ℚ`. -/
@[expose]
noncomputable def scaleRatTriple (c : ℚ)
    (t : (σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)) :
    (σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ) :=
  (c • t.1, c • t.2.1, c • t.2.2)

private lemma isRatMedTripleList_map_smul {c : ℚ} (hc : c ≠ 0) {T : Finset (σ →₀ ℚ)}
    {L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))} (hL : IsRatMedTripleList T L)
    [DecidableEq σ] :
    IsRatMedTripleList (T.image (c • ·)) (L.map (scaleRatTriple c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    have hprop := hL.prop ht₀
    refine ⟨fun heq => hprop.1 (smul_right_injective _ hc heq), ?_⟩
    simp only [scaleRatTriple]
    rw [smul_comm (2 : ℚ) c t₀.1, hprop.2, smul_add]
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases hL.left_resolved ht₀ with hT | ⟨t', ht', hteq⟩
    · exact Or.inl (Finset.mem_image_of_mem _ hT)
    · exact Or.inr ⟨scaleRatTriple c t', List.mem_map_of_mem ht', by simp [scaleRatTriple, hteq]⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
    rcases hL.right_resolved ht₀ with hT | ⟨t', ht', hteq⟩
    · exact Or.inl (Finset.mem_image_of_mem _ hT)
    · exact Or.inr ⟨scaleRatTriple c t', List.mem_map_of_mem ht', by simp [scaleRatTriple, hteq]⟩

private lemma hasOddDenom_half_of_hasEvenNum {u : σ →₀ ℚ}
    (hodd : HasOddDenom u) (heven : HasEvenNum u) :
    HasOddDenom ((1 / 2 : ℚ) • u) := by
  intro i
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (heven i)
  have hx : ((1 / 2 : ℚ) • u) i = (k : ℚ) / (u i).den := by
    have hden0 : ((u i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u i).den_nz
    calc
      ((1 / 2 : ℚ) • u) i = (1 / 2 : ℚ) * ((u i).num / (u i).den) := by
        simp [Rat.num_div_den]
      _ = (1 / 2 : ℚ) * ((2 * (k : ℚ)) / (u i).den) := by rw [hk]; push_cast; rfl
      _ = (k : ℚ) / (u i).den := by field_simp
  have hden_dvd : (((1 / 2 : ℚ) • u) i).den ∣ (u i).den := by
    apply rat_den_dvd_of_mul_int (u i).pos (z := k)
    rw [hx]
    have hden0 : ((u i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u i).den_nz
    field_simp [hden0]
  exact (hodd i).of_dvd_nat hden_dvd

private lemma lMedTriples_even_double_spec [DecidableEq σ] {α₁ α₂ : σ →₀ ℚ} (hne : α₁ ≠ α₂)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hodd₁ : HasOddDenom α₁) (hodd₂ : HasOddDenom α₂) (hoddβ : HasOddDenom (affPt α₁ α₂ p q))
    (heven₁ : HasEvenNum α₁) (heven₂ : HasEvenNum α₂)
    (hevenβ : HasEvenNum (affPt α₁ α₂ p q)) :
    let L := (lMedTriples ((1 / 2 : ℚ) • α₁) ((1 / 2 : ℚ) • α₂) p q).map (scaleRatTriple 2)
    IsRatMedTripleList {α₁, α₂} L ∧
      (∃ t ∈ L, t.1 = affPt α₁ α₂ p q) ∧
      (∀ t ∈ L, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧ HasOddDenom t.2.2 ∧
        HasEvenNum t.1 ∧ HasEvenNum t.2.1 ∧ HasEvenNum t.2.2) ∧
      ((∀ i, 0 ≤ α₁ i) → (∀ i, 0 ≤ α₂ i) →
        ∀ t ∈ L, ∀ i, 0 ≤ t.1 i ∧ 0 ≤ t.2.1 i ∧ 0 ≤ t.2.2 i) := by
  have hhalf_ne : (1 / 2 : ℚ) • α₁ ≠ (1 / 2 : ℚ) • α₂ :=
    fun h => hne (smul_right_injective _ (by norm_num) h)
  obtain ⟨hL, ⟨t₀, ht₀, hteq⟩, _, hbounds⟩ := lMedTriples_spec hhalf_ne hq hqp
  have hsc := isRatMedTripleList_map_smul (c := (2 : ℚ)) (by norm_num) hL
  have himg : Finset.image ((2 : ℚ) • ·) {(1 / 2 : ℚ) • α₁, (1 / 2 : ℚ) • α₂} = {α₁, α₂} := by
    ext x; simp [smul_smul]
  rw [himg] at hsc
  have haff_half : affPt ((1 / 2 : ℚ) • α₁) ((1 / 2 : ℚ) • α₂) p q =
      (1 / 2 : ℚ) • affPt α₁ α₂ p q := by
    ext i; simp [affPt]; ring
  have hodd_h1 : HasOddDenom ((1 / 2 : ℚ) • α₁) := hasOddDenom_half_of_hasEvenNum hodd₁ heven₁
  have hodd_h2 : HasOddDenom ((1 / 2 : ℚ) • α₂) := hasOddDenom_half_of_hasEvenNum hodd₂ heven₂
  have hodd_hβ : HasOddDenom (affPt ((1 / 2 : ℚ) • α₁) ((1 / 2 : ℚ) • α₂) p q) := by
    rw [haff_half]
    exact hasOddDenom_half_of_hasEvenNum hoddβ hevenβ
  obtain ⟨r, hrpos, hrodd, hdvd⟩ := exists_odd_common_denom
    {(1 / 2 : ℚ) • α₁, (1 / 2 : ℚ) • α₂, affPt ((1 / 2 : ℚ) • α₁) ((1 / 2 : ℚ) • α₂) p q}
    (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption)
  have hr1 : ∀ i, (((1 / 2 : ℚ) • α₁) i).den ∣ r := fun i => hdvd _ (by simp) i
  have hr2 : ∀ i, (((1 / 2 : ℚ) • α₂) i).den ∣ r := fun i => hdvd _ (by simp) i
  have hrβ : ∀ i, (affPt ((1 / 2 : ℚ) • α₁) ((1 / 2 : ℚ) • α₂) p q i).den ∣ r :=
    fun i => hdvd _ (by simp) i
  refine ⟨hsc, ⟨scaleRatTriple 2 t₀, List.mem_map_of_mem ht₀, ?_⟩, ?_, ?_⟩
  · simp only [scaleRatTriple, hteq, haff_half, smul_smul]
    norm_num
  · intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    have hd := lMedTriples_denom_dvd hq hqp hcop hrpos hr1 hr2 hrβ hs
    have hparity : ∀ v : σ →₀ ℚ, (∀ i, (v i).den ∣ r) →
        HasOddDenom ((2 : ℚ) • v) ∧ HasEvenNum ((2 : ℚ) • v) := by
      intro v hv
      apply hasOddDenom_hasEvenNum_of_mul_even hrodd
      intro i
      obtain ⟨z, hz⟩ := rat_mul_eq_int_of_den_dvd (hv i)
      refine ⟨z, ?_⟩
      calc
        (r : ℚ) * ((2 : ℚ) • v) i = 2 * ((r : ℚ) * v i) := by
          simp only [Finsupp.smul_apply, smul_eq_mul]; ring
        _ = 2 * z := by rw [hz]
    obtain ⟨ho1, he1⟩ := hparity s.1 (fun i => (hd i).1)
    obtain ⟨ho2, he2⟩ := hparity s.2.1 (fun i => (hd i).2.1)
    obtain ⟨ho3, he3⟩ := hparity s.2.2 (fun i => (hd i).2.2)
    exact ⟨ho1, ho2, ho3, he1, he2, he3⟩
  · intro h1 h2 t ht i
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    obtain ⟨s₁, s₂, s₃, hs₁0, hs₁p, hs₂0, hs₂p, hs₃0, hs₃p, rfl⟩ := hbounds s hs
    have hp : 0 < p := by omega
    have hh1 : ∀ j, 0 ≤ ((1 / 2 : ℚ) • α₁) j := fun j => by
      simp only [Finsupp.smul_apply, smul_eq_mul]; positivity [h1 j]
    have hh2 : ∀ j, 0 ≤ ((1 / 2 : ℚ) • α₂) j := fun j => by
      simp only [Finsupp.smul_apply, smul_eq_mul]; positivity [h2 j]
    have ha := affPt_nonneg hh1 hh2 hp hs₁0 hs₁p i
    have hb := affPt_nonneg hh1 hh2 hp hs₂0 hs₂p i
    have hc := affPt_nonneg hh1 hh2 hp hs₃0 hs₃p i
    simp only [scaleRatTriple, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨by positivity, by positivity, by positivity⟩

/-- Parity-preserving line-segment mediated triple list between `α₁` and `α₂` for
`β = affPt α₁ α₂ p q` (`0 < q < p`, `Nat.Coprime p q`). -/
@[expose]
noncomputable def oddLMedTriples (α₁ α₂ : σ →₀ ℚ) (p q : ℕ) :
    List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)) :=
  let β := affPt α₁ α₂ p q
  if HasEvenNum β then
    (lMedTriples ((1 / 2 : ℚ) • α₁) ((1 / 2 : ℚ) • α₂) p q).map (scaleRatTriple 2)
  else if 2 * q = p then
    [(β, α₁, α₂)]
  else if 2 * q < p then
    let g := Nat.gcd p (2 * q)
    (β, α₁, affPt α₁ α₂ p (2 * q)) ::
      (lMedTriples ((1 / 2 : ℚ) • α₁) ((1 / 2 : ℚ) • α₂) (p / g) ((2 * q) / g)).map
        (scaleRatTriple 2)
  else
    let g := Nat.gcd p (2 * (p - q))
    (β, α₂, affPt α₂ α₁ p (2 * (p - q))) ::
      (lMedTriples ((1 / 2 : ℚ) • α₂) ((1 / 2 : ℚ) • α₁) (p / g) ((2 * (p - q)) / g)).map
        (scaleRatTriple 2)

/-- Parity-preserving line-segment rational mediated set between `α₁` and `α₂` for
`β = affPt α₁ α₂ p q`. -/
@[expose]
noncomputable def oddLMedSet [DecidableEq σ] (α₁ α₂ : σ →₀ ℚ) (p q : ℕ) : Finset (σ →₀ ℚ) :=
  insert α₁ (insert α₂ ((oddLMedTriples α₁ α₂ p q).map Prod.fst).toFinset)

private lemma oddLMedTriples_substep [DecidableEq σ] {α₁ α₂ : σ →₀ ℚ} (hne : α₁ ≠ α₂)
    {p q : ℕ} (hq : 0 < q) (hlt : 2 * q < p)
    (hodd₁ : HasOddDenom α₁) (hodd₂ : HasOddDenom α₂) (hoddβ : HasOddDenom (affPt α₁ α₂ p q))
    (heven₁ : HasEvenNum α₁) (heven₂ : HasEvenNum α₂) :
    let β := affPt α₁ α₂ p q
    let g := Nat.gcd p (2 * q)
    let L := (β, α₁, affPt α₁ α₂ p (2 * q)) ::
      (lMedTriples ((1 / 2 : ℚ) • α₁) ((1 / 2 : ℚ) • α₂) (p / g) ((2 * q) / g)).map
        (scaleRatTriple 2)
    IsRatMedTripleList {α₁, α₂} L ∧
      (∃ t ∈ L, t.1 = β) ∧
      (∀ t ∈ L, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧ HasOddDenom t.2.2 ∧
        HasEvenNum t.2.1 ∧ HasEvenNum t.2.2 ∧ (t.1 ≠ β → HasEvenNum t.1)) ∧
      ((∀ i, 0 ≤ α₁ i) → (∀ i, 0 ≤ α₂ i) →
        ∀ t ∈ L, ∀ i, 0 ≤ t.1 i ∧ 0 ≤ t.2.1 i ∧ 0 ≤ t.2.2 i) := by
  let β := affPt α₁ α₂ p q
  let β' := affPt α₁ α₂ p (2 * q)
  let g := Nat.gcd p (2 * q)
  let p' := p / g
  let q' := (2 * q) / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p (by omega)
  have hg_p : g ∣ p := Nat.gcd_dvd_left p (2 * q)
  have hg_2q : g ∣ 2 * q := Nat.gcd_dvd_right p (2 * q)
  have hcop' : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_2q) hg_pos
  have hqp' : q' < p' := Nat.div_lt_div_of_lt_of_dvd hg_p hlt
  have hβ'_eq : affPt α₁ α₂ p' q' = β' := by
    have hp'0 : (p' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hpg : (p : ℚ) = (g : ℚ) * p' := by exact_mod_cast (Nat.mul_div_cancel' hg_p).symm
    have h2qg : ((2 * q : ℕ) : ℚ) = (g : ℚ) * q' := by
      exact_mod_cast (Nat.mul_div_cancel' hg_2q).symm
    have hratio : (q' : ℚ) / p' = ((2 * q : ℕ) : ℚ) / p := by
      rw [hpg, h2qg]; field_simp [hp'0, hg0]
    ext i
    simp only [β', affPt, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hq_cast : ((q' : ℤ) : ℚ) / p' = (2 * (q : ℚ)) / p := by
      simpa using hratio
    rw [hq_cast]
    push_cast
    ring
  have hβ'_char : β' = (2 : ℚ) • β - α₁ := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext i
    simp only [β', β, affPt, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    push_cast
    field_simp [hp0]
    ring
  have hβ'_par : HasOddDenom β' ∧ HasEvenNum β' := by
    obtain ⟨r, _, hrodd, hdvd⟩ := exists_odd_common_denom {α₁, β} (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption)
    apply hasOddDenom_hasEvenNum_of_mul_even hrodd
    intro i
    obtain ⟨z₁, hz₁⟩ := rat_mul_eq_two_mul_of_den_dvd_even (hdvd α₁ (by simp) i) (heven₁ i)
    obtain ⟨zβ, hzβ⟩ := rat_mul_eq_int_of_den_dvd (hdvd β (by simp) i)
    refine ⟨zβ - z₁, ?_⟩
    rw [hβ'_char]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    calc
      (r : ℚ) * (2 * β i - α₁ i) = 2 * ((r : ℚ) * β i) - (r : ℚ) * α₁ i := by ring
      _ = 2 * (zβ : ℚ) - 2 * (z₁ : ℚ) := by rw [hzβ, hz₁]
      _ = 2 * (((zβ - z₁ : ℤ) : ℚ)) := by push_cast; ring
  have hsub := lMedTriples_even_double_spec hne hq'_pos hqp' hcop' hodd₁ hodd₂
    (by simpa [hβ'_eq] using hβ'_par.1) heven₁ heven₂ (by simpa [hβ'_eq] using hβ'_par.2)
  rcases hsub with ⟨hL₀, ⟨t₀, ht₀, ht₀eq⟩, hpar₀, hnonneg₀⟩
  rw [hβ'_eq] at ht₀eq
  have hne_β' : α₁ ≠ β' := fun h => by
    have h0 : affPt α₁ α₂ p 0 = affPt α₁ α₂ p (2 * (q : ℤ)) := by
      simpa [β'] using h
    have hinj := affPt_injective hne (by omega : p ≠ 0) h0
    omega
  have havg_β : (2 : ℚ) • β = α₁ + β' := by
    rw [hβ'_char]; ext i; simp only [Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨_, List.mem_cons_self, rfl⟩, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨hne_β', havg_β⟩
    · exact hL₀.prop ht'
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact Or.inl (by simp)
    · rcases hL₀.left_resolved ht' with hT | ⟨t', ht', hteq⟩
      · exact Or.inl hT
      · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', hteq⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact Or.inr ⟨t₀, List.mem_cons_of_mem _ ht₀, ht₀eq⟩
    · rcases hL₀.right_resolved ht' with hT | ⟨t', ht', hteq⟩
      · exact Or.inl hT
      · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', hteq⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨hoddβ, hodd₁, hβ'_par.1, heven₁, hβ'_par.2, fun h => False.elim (h rfl)⟩
    · obtain ⟨o1, o2, o3, e1, e2, e3⟩ := hpar₀ t ht'
      exact ⟨o1, o2, o3, e2, e3, fun _ => e1⟩
  · intro h1 h2 t ht i
    rcases List.mem_cons.mp ht with rfl | ht'
    · have hp : 0 < p := by omega
      exact ⟨affPt_nonneg h1 h2 hp (by omega) (by omega) i, h1 i,
        affPt_nonneg h1 h2 hp (by omega) (by omega) i⟩
    · exact hnonneg₀ h1 h2 t ht' i

theorem oddLMedTriples_spec [DecidableEq σ] {α₁ α₂ : σ →₀ ℚ} (hne : α₁ ≠ α₂)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hodd₁ : HasOddDenom α₁) (hodd₂ : HasOddDenom α₂) (hoddβ : HasOddDenom (affPt α₁ α₂ p q))
    (heven₁ : HasEvenNum α₁) (heven₂ : HasEvenNum α₂) :
    IsRatMedTripleList {α₁, α₂} (oddLMedTriples α₁ α₂ p q) ∧
      (∃ t ∈ oddLMedTriples α₁ α₂ p q, t.1 = affPt α₁ α₂ p q) ∧
      (∀ t ∈ oddLMedTriples α₁ α₂ p q, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧
        HasOddDenom t.2.2 ∧ HasEvenNum t.2.1 ∧ HasEvenNum t.2.2 ∧
        (t.1 ≠ affPt α₁ α₂ p q → HasEvenNum t.1)) ∧
      ((∀ i, 0 ≤ α₁ i) → (∀ i, 0 ≤ α₂ i) →
        ∀ t ∈ oddLMedTriples α₁ α₂ p q, ∀ i, 0 ≤ t.1 i ∧ 0 ≤ t.2.1 i ∧ 0 ≤ t.2.2 i) := by
  rw [oddLMedTriples]
  split_ifs with hevenβ hhalf hlt
  · obtain ⟨hL, hmem, hpar, hnn⟩ :=
      lMedTriples_even_double_spec hne hq hqp hcop hodd₁ hodd₂ hoddβ heven₁ heven₂ hevenβ
    exact ⟨hL, hmem, fun t ht => let ⟨o1, o2, o3, e1, e2, e3⟩ := hpar t ht
      ⟨o1, o2, o3, e2, e3, fun _ => e1⟩, hnn⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨_, List.mem_cons_self, rfl⟩, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht; subst ht
      refine ⟨hne, affPt_avg α₁ α₂ p (u := q) (v := 0) (w := p) (by omega) |>.trans ?_⟩
      rw [affPt_zero, affPt_self α₁ α₂ (by omega)]
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact Or.inl (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact Or.inl (by simp)
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht
      exact ⟨hoddβ, hodd₁, hodd₂, heven₁, heven₂, fun h => False.elim (h rfl)⟩
    · intro h1 h2 t ht i
      simp only [List.mem_singleton] at ht; subst ht
      exact ⟨affPt_nonneg h1 h2 (by omega) (by omega) (by omega) i, h1 i, h2 i⟩
  · exact oddLMedTriples_substep hne hq hlt hodd₁ hodd₂ hoddβ heven₁ heven₂
  · have hrefl : affPt α₂ α₁ p ((p - q : ℕ) : ℤ) = affPt α₁ α₂ p q := by
      rw [Nat.cast_sub hqp.le]
      exact (affPt_map_reflect α₁ α₂ (by omega) q).symm
    have hswap := oddLMedTriples_substep hne.symm (p := p) (q := p - q) (by omega) (by omega)
      hodd₂ hodd₁ (by simpa [hrefl] using hoddβ) heven₂ heven₁
    rw [hrefl] at hswap
    rcases hswap with ⟨hL, hmem, hpar, hnn⟩
    have hset : ({α₂, α₁} : Finset (σ →₀ ℚ)) = {α₁, α₂} := by ext x; simp [or_comm]
    rw [hset] at hL
    have hcast2 : ((2 * (p - q) : ℕ) : ℤ) = 2 * ((p : ℤ) - q) := by omega
    rw [← hcast2]
    exact ⟨hL, hmem, hpar, fun h1 h2 => hnn h2 h1⟩

theorem oddLMedSet_spec [DecidableEq σ] {α₁ α₂ : σ →₀ ℚ} (hne : α₁ ≠ α₂)
    {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hodd₁ : HasOddDenom α₁) (hodd₂ : HasOddDenom α₂) (hoddβ : HasOddDenom (affPt α₁ α₂ p q))
    (heven₁ : HasEvenNum α₁) (heven₂ : HasEvenNum α₂) :
    IsRatMediatedSet {α₁, α₂} (oddLMedSet α₁ α₂ p q) ∧
      affPt α₁ α₂ p q ∈ oddLMedSet α₁ α₂ p q ∧
      (∀ u ∈ oddLMedSet α₁ α₂ p q, HasOddDenom u) ∧
      (∀ u ∈ oddLMedSet α₁ α₂ p q, u ≠ affPt α₁ α₂ p q → HasEvenNum u) ∧
      ((∀ i, 0 ≤ α₁ i) → (∀ i, 0 ≤ α₂ i) → ∀ u ∈ oddLMedSet α₁ α₂ p q, ∀ i, 0 ≤ u i) := by
  obtain ⟨hL, ⟨t₀, ht₀, ht₀eq⟩, hpar, hnn⟩ :=
    oddLMedTriples_spec hne hq hqp hcop hodd₁ hodd₂ hoddβ heven₁ heven₂
  have hM := isRatMediatedSet_union_toFinset_of_isRatMedTripleList hL
  have hEq : ({α₁, α₂} : Finset (σ →₀ ℚ)) ∪ ((oddLMedTriples α₁ α₂ p q).map Prod.fst).toFinset =
      oddLMedSet α₁ α₂ p q := by
    ext x; simp [oddLMedSet]
  rw [hEq] at hM
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t₀, ht₀, ht₀eq⟩)))
  · intro u hu
    simp only [oddLMedSet, Finset.mem_insert, List.mem_toFinset, List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨t, ht, rfl⟩
    · exact hodd₁
    · exact hodd₂
    · exact (hpar t ht).1
  · intro u hu hneβ
    simp only [oddLMedSet, Finset.mem_insert, List.mem_toFinset, List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨t, ht, rfl⟩
    · exact heven₁
    · exact heven₂
    · exact (hpar t ht).2.2.2.2.2 hneβ
  · intro h1 h2 u hu i
    simp only [oddLMedSet, Finset.mem_insert, List.mem_toFinset, List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨t, ht, rfl⟩
    · exact h1 i
    · exact h2 i
    · exact (hnn h1 h2 t ht i).1

end LineSegment

end Optimization.SONC
