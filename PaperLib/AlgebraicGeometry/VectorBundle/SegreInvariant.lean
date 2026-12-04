module

public import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle

/-!
# Lange–Segre Invariants, Invariant Subbundle Families, Saturation, and Breakpoints

Lange–Segre invariants across abstract rank-degree subobject collections and constant-rank locally
free `𝒪_X`-modules (`FiniteLocallyFreeSheaf.FixedRank X r`) on schemes and curves over a field `k`:
maximal rank-`k` degrees, `WithTop ℤ` extended invariants, invariant subbundle restrictions, and
rank-preserving saturations (`\label{def:vb-lange-segre-invariants}`); discrete `ℤ` attainment,
restriction antitonicity, modular congruence, line-bundle twist invariance, and the curve Mumford
stability trichotomy (`\label{thm:vb-segre-attainment-twist-stability}`); saturation invariance,
positive elementary modification bounds, Harder–Narasimhan breakpoint evaluations, antitone split
tuples, and exact evaluation on `ℙ¹_k` (`\label{thm:vb-segre-saturation-mod-and-split}`).

## Main declarations

- `AlgebraicGeometry.rankSlice`, `AlgebraicGeometry.rankDegreeSet`,
  `AlgebraicGeometry.maxRankDegree`, `AlgebraicGeometry.langeSegreInvariant`,
  `AlgebraicGeometry.extendedLangeSegreInvariant`, `AlgebraicGeometry.IsRankPreservingSaturation`,
  `AlgebraicGeometry.saturatedSet`, `AlgebraicGeometry.splitSubbundleSet`
- `FiniteLocallyFreeSheaf.FixedRank.subbundleDegreeSet`, `maxSubbundleDegree`,
  `restrictedSegreInvariant`, `fullSubbundleDegreeSet`, `maxFullSubbundleDegree`, `segreInvariant`,
  `segreInvariant_twist_of_isCurveOver`, `isMumfordSemistable_iff_segreInvariant_nonneg`,
  `isMumfordStable_iff_segreInvariant_pos`, `not_isMumfordSemistable_iff_exists_segreInvariant_neg`,
  `isMumfordSemistable_and_not_isMumfordStable_iff_segreInvariant`,
  `projectiveLine.maxFullSubbundleDegree_biprodLine_twisting`,
  `projectiveLine.segreInvariant_biprodLine_twisting`
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Order Scheme.Modules Module

namespace AlgebraicGeometry
noncomputable section

section CarrierDefs
variable {α : Type*} (rk : α → ℕ) (deg : α → ℤ)

/-- Rank-`k` slice `I_k = {x ∈ I | rk x = k}` of a subobject collection `I : Set α`. -/
def rankSlice (I : Set α) (k : ℕ) : Set α := {x ∈ I | rk x = k}
/-- Definitional unfolding of `rankSlice`. -/
lemma rankSlice_def (I : Set α) (k : ℕ) : rankSlice rk I k = {x ∈ I | rk x = k} := rfl
/-- Membership characterization for `rankSlice rk I k`. -/
@[simp, grind =] lemma mem_rankSlice_iff {I : Set α} {k : ℕ} {x : α} :
    x ∈ rankSlice rk I k ↔ x ∈ I ∧ rk x = k := Iff.rfl
/-- Every rank-`k` slice of the empty set is empty. -/
@[simp, grind =] lemma rankSlice_empty (k : ℕ) : rankSlice rk (∅ : Set α) k = ∅ := by ext; simp
/-- Monotonicity of `rankSlice` with respect to subset inclusion. -/
lemma rankSlice_mono {I₁ I₂ : Set α} (hsub : I₁ ⊆ I₂) (k : ℕ) :
    rankSlice rk I₁ k ⊆ rankSlice rk I₂ k := fun _ hx ↦ ⟨hsub hx.1, hx.2⟩

/-- Rank-`k` integer degree set `D_k(I) = deg '' I_k ⊆ ℤ`. -/
def rankDegreeSet (I : Set α) (k : ℕ) : Set ℤ := deg '' rankSlice rk I k
/-- Definitional unfolding of `rankDegreeSet`. -/
lemma rankDegreeSet_def (I : Set α) (k : ℕ) :
    rankDegreeSet rk deg I k = deg '' rankSlice rk I k := rfl
/-- Membership characterization for `rankDegreeSet rk deg I k`. -/
@[grind =] lemma mem_rankDegreeSet_iff {I : Set α} {k : ℕ} {d : ℤ} :
    d ∈ rankDegreeSet rk deg I k ↔ ∃ x ∈ I, rk x = k ∧ deg x = d := by
  simp only [rankDegreeSet_def, Set.mem_image, mem_rankSlice_iff, and_assoc]
/-- Every rank-`k` degree set of the empty collection is empty. -/
@[simp, grind =] lemma rankDegreeSet_empty (k : ℕ) :
    rankDegreeSet rk deg (∅ : Set α) k = ∅ := by simp [rankDegreeSet_def]
/-- Monotonicity of `rankDegreeSet` with respect to subset inclusion. -/
lemma rankDegreeSet_mono {I₁ I₂ : Set α} (hsub : I₁ ⊆ I₂) (k : ℕ) :
    rankDegreeSet rk deg I₁ k ⊆ rankDegreeSet rk deg I₂ k :=
  Set.image_mono (rankSlice_mono rk hsub k)
/-- Nonemptiness of `rankDegreeSet rk deg I k` equals nonemptiness of `rankSlice rk I k`. -/
@[simp, grind =] lemma rankDegreeSet_nonempty_iff {I : Set α} {k : ℕ} :
    (rankDegreeSet rk deg I k).Nonempty ↔ (rankSlice rk I k).Nonempty := Set.image_nonempty

/-- Maximal rank-`k` degree `δ_k(I) = sSup D_k(I) ∈ ℤ`. -/
def maxRankDegree (I : Set α) (k : ℕ) : ℤ := sSup (rankDegreeSet rk deg I k)
/-- Definitional unfolding of `maxRankDegree`. -/
lemma maxRankDegree_def (I : Set α) (k : ℕ) :
    maxRankDegree rk deg I k = sSup (rankDegreeSet rk deg I k) := rfl
/-- Maximal rank-`k` degree of the empty collection equals `0`. -/
@[simp, grind =] lemma maxRankDegree_empty (k : ℕ) :
    maxRankDegree rk deg (∅ : Set α) k = 0 := by simp [maxRankDegree_def]

/-- Lange–Segre invariant `s_k(r, d; I) = k * d - r * δ_k(I) ∈ ℤ`. -/
def langeSegreInvariant (r : ℕ) (d : ℤ) (I : Set α) (k : ℕ) : ℤ :=
  (k : ℤ) * d - (r : ℤ) * maxRankDegree rk deg I k
/-- Definitional unfolding of `langeSegreInvariant`. -/
lemma langeSegreInvariant_def (r : ℕ) (d : ℤ) (I : Set α) (k : ℕ) :
    langeSegreInvariant rk deg r d I k = (k : ℤ) * d - (r : ℤ) * maxRankDegree rk deg I k := rfl
/-- Lange–Segre invariant of the empty collection equals `(k : ℤ) * d`. -/
@[simp, grind =] lemma langeSegreInvariant_empty (r : ℕ) (d : ℤ) (k : ℕ) :
    langeSegreInvariant rk deg r d (∅ : Set α) k = (k : ℤ) * d := by simp [langeSegreInvariant_def]
/-- Lange–Segre invariant at ambient rank `r = 0` equals `(k : ℤ) * d`. -/
@[simp, grind =] lemma langeSegreInvariant_zero_rank (d : ℤ) (I : Set α) (k : ℕ) :
    langeSegreInvariant rk deg 0 d I k = (k : ℤ) * d := by simp [langeSegreInvariant_def]

/-- Extended Lange–Segre invariant `ŝ_k(r, d; I) ∈ WithTop ℤ`: `↑s_k` if `I_k ≠ ∅`, else `⊤`. -/
def extendedLangeSegreInvariant (r : ℕ) (d : ℤ) (I : Set α) (k : ℕ) : WithTop ℤ :=
  have := Classical.propDecidable (rankSlice rk I k).Nonempty
  if (rankSlice rk I k).Nonempty then ↑(langeSegreInvariant rk deg r d I k) else ⊤
/-- Definitional unfolding of `extendedLangeSegreInvariant` under any `Decidable` instance. -/
lemma extendedLangeSegreInvariant_def (r : ℕ) (d : ℤ) (I : Set α) (k : ℕ)
    [Decidable (rankSlice rk I k).Nonempty] :
    extendedLangeSegreInvariant rk deg r d I k =
      if (rankSlice rk I k).Nonempty then ↑(langeSegreInvariant rk deg r d I k) else ⊤ := by
  have hsub : ‹Decidable (rankSlice rk I k).Nonempty› =
      Classical.propDecidable (rankSlice rk I k).Nonempty := Subsingleton.elim _ _
  rw [hsub]; rfl
/-- Extended Lange–Segre invariant of the empty collection equals `⊤`. -/
@[simp, grind =] lemma extendedLangeSegreInvariant_empty (r : ℕ) (d : ℤ) (k : ℕ) :
    extendedLangeSegreInvariant rk deg r d (∅ : Set α) k = ⊤ := by
  classical simp [extendedLangeSegreInvariant_def]
/-- When `rankSlice rk I k` is nonempty, `extendedLangeSegreInvariant` coerces
`langeSegreInvariant`. -/
lemma extendedLangeSegreInvariant_of_nonempty {r : ℕ} {d : ℤ} {I : Set α} {k : ℕ}
    (hne : (rankSlice rk I k).Nonempty) :
    extendedLangeSegreInvariant rk deg r d I k = ↑(langeSegreInvariant rk deg r d I k) := by
  classical rw [extendedLangeSegreInvariant_def, ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
/-- When `rankSlice rk I k` is empty, `extendedLangeSegreInvariant` equals `⊤`. -/
lemma extendedLangeSegreInvariant_of_not_nonempty {r : ℕ} {d : ℤ} {I : Set α} {k : ℕ}
    (h : ¬ (rankSlice rk I k).Nonempty) :
    extendedLangeSegreInvariant rk deg r d I k = ⊤ := by
  classical rw [extendedLangeSegreInvariant_def, ite_eq_right_iff.mpr fun hne ↦ (h hne).elim]
/-- The extended Lange–Segre invariant equals `⊤` iff `rankSlice rk I k = ∅`. -/
@[simp, grind =] lemma extendedLangeSegreInvariant_eq_top_iff {r : ℕ} {d : ℤ} {I : Set α} {k : ℕ} :
    extendedLangeSegreInvariant rk deg r d I k = ⊤ ↔ rankSlice rk I k = ∅ := by
  classical
  rw [extendedLangeSegreInvariant_def, ← Set.not_nonempty_iff_eq_empty]
  split_ifs with h <;> simp [h]

/-- Rank-preserving saturation on `S`: `sat x ∈ S`, `rk (sat x) = rk x`, `deg x ≤ deg (sat x)`. -/
def IsRankPreservingSaturation (S : Set α) (sat : α → α) : Prop :=
  ∀ x ∈ S, sat x ∈ S ∧ rk (sat x) = rk x ∧ deg x ≤ deg (sat x)
/-- Definitional unfolding of `IsRankPreservingSaturation`. -/
lemma isRankPreservingSaturation_def (S : Set α) (sat : α → α) :
    IsRankPreservingSaturation rk deg S sat =
      (∀ x ∈ S, sat x ∈ S ∧ rk (sat x) = rk x ∧ deg x ≤ deg (sat x)) := rfl
/-- Logical equivalence unfolding `IsRankPreservingSaturation rk deg S sat`. -/
@[grind =] lemma isRankPreservingSaturation_iff {S : Set α} {sat : α → α} :
    IsRankPreservingSaturation rk deg S sat ↔
      ∀ x ∈ S, sat x ∈ S ∧ rk (sat x) = rk x ∧ deg x ≤ deg (sat x) := Iff.rfl
/-- The identity map is a rank-preserving saturation on any collection `S`. -/
lemma isRankPreservingSaturation_id (S : Set α) :
    IsRankPreservingSaturation rk deg S id := fun _ hx ↦ ⟨hx, rfl, le_rfl⟩
/-- Composition of rank-preserving saturations on `S` is a rank-preserving saturation on `S`. -/
lemma IsRankPreservingSaturation.comp {S : Set α} {sat₁ sat₂ : α → α}
    (h₂ : IsRankPreservingSaturation rk deg S sat₂)
    (h₁ : IsRankPreservingSaturation rk deg S sat₁) :
    IsRankPreservingSaturation rk deg S (sat₂ ∘ sat₁) := fun x hx ↦ by
  obtain ⟨h₁S, h₁rk, h₁deg⟩ := h₁ x hx; obtain ⟨h₂S, h₂rk, h₂deg⟩ := h₂ (sat₁ x) h₁S
  exact ⟨h₂S, h₂rk.trans h₁rk, h₁deg.trans h₂deg⟩

/-- Saturated subcollection `S^sat = {x ∈ S | deg (sat x) = deg x}`. -/
def saturatedSet (S : Set α) (sat : α → α) : Set α := {x ∈ S | deg (sat x) = deg x}
/-- Definitional unfolding of `saturatedSet`. -/
lemma saturatedSet_def (S : Set α) (sat : α → α) :
    saturatedSet deg S sat = {x ∈ S | deg (sat x) = deg x} := rfl
/-- Membership characterization for `saturatedSet deg S sat`. -/
@[simp, grind =] lemma mem_saturatedSet_iff {S : Set α} {sat : α → α} {x : α} :
    x ∈ saturatedSet deg S sat ↔ x ∈ S ∧ deg (sat x) = deg x := Iff.rfl
/-- The saturated subcollection of `∅` is `∅`. -/
@[simp, grind =] lemma saturatedSet_empty (sat : α → α) :
    saturatedSet deg (∅ : Set α) sat = ∅ := by ext; simp
/-- Every element of `saturatedSet deg S sat` belongs to `S`. -/
lemma saturatedSet_subset (S : Set α) (sat : α → α) : saturatedSet deg S sat ⊆ S := fun _ hx ↦ hx.1
/-- The saturated subcollection with respect to `id` is `S` itself. -/
@[simp, grind =] lemma saturatedSet_id (S : Set α) : saturatedSet deg S id = S := by ext; simp
end CarrierDefs

section CarrierTheorems
variable {α : Type*} {rk : α → ℕ} {deg : α → ℤ}

/-- When `rankDegreeSet rk deg I k` is bounded above, `deg x ≤ maxRankDegree rk deg I k` for
every `x ∈ rankSlice rk I k`. -/
lemma le_maxRankDegree {I : Set α} {k : ℕ} (hbdd : BddAbove (rankDegreeSet rk deg I k)) {x : α}
    (hx : x ∈ rankSlice rk I k) : deg x ≤ maxRankDegree rk deg I k := le_csSup hbdd ⟨x, hx, rfl⟩
/-- When `rankSlice rk I k` is nonempty and every `x ∈ rankSlice rk I k` has `deg x ≤ M`,
`maxRankDegree rk deg I k ≤ M`. -/
lemma maxRankDegree_le_of_forall_le {I : Set α} {k : ℕ} (hne : (rankSlice rk I k).Nonempty) {M : ℤ}
    (hM : ∀ x ∈ rankSlice rk I k, deg x ≤ M) : maxRankDegree rk deg I k ≤ M := by
  refine csSup_le ((rankDegreeSet_nonempty_iff rk deg).mpr hne) ?_; rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- **Discrete integer attainment of `δ_k(I)`**: some `x ∈ I_k` achieves `deg x = δ_k(I)`. -/
theorem exists_mem_rankSlice_deg_eq_maxRankDegree {I : Set α} {k : ℕ}
    (hne : (rankSlice rk I k).Nonempty) (hbdd : BddAbove (rankDegreeSet rk deg I k)) :
    ∃ x ∈ rankSlice rk I k, deg x = maxRankDegree rk deg I k := by
  obtain ⟨x, hx, hdeg⟩ := Int.csSup_mem ((rankDegreeSet_nonempty_iff rk deg).mpr hne) hbdd
  exact ⟨x, hx, hdeg⟩
/-- **Discrete integer attainment of `s_k`**: some `x ∈ I_k` achieves `k * d - r * deg x = s_k`. -/
theorem exists_mem_rankSlice_eq_langeSegreInvariant (r : ℕ) (d : ℤ) {I : Set α} {k : ℕ}
    (hne : (rankSlice rk I k).Nonempty) (hbdd : BddAbove (rankDegreeSet rk deg I k)) :
    ∃ x ∈ rankSlice rk I k, (k : ℤ) * d - (r : ℤ) * deg x = langeSegreInvariant rk deg r d I k := by
  obtain ⟨x, hx, hdeg⟩ := exists_mem_rankSlice_deg_eq_maxRankDegree hne hbdd
  exact ⟨x, hx, by rw [langeSegreInvariant_def, hdeg]⟩
/-- Lower-bound property `s_k(r, d; I) ≤ k * d - r * deg y` for every `y ∈ I_k`. -/
theorem langeSegreInvariant_le_of_mem_rankSlice (r : ℕ) (d : ℤ) {I : Set α} {k : ℕ}
    (hbdd : BddAbove (rankDegreeSet rk deg I k)) {y : α} (hy : y ∈ rankSlice rk I k) :
    langeSegreInvariant rk deg r d I k ≤ (k : ℤ) * d - (r : ℤ) * deg y := by
  rw [langeSegreInvariant_def]
  have := le_maxRankDegree hbdd hy; have : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r; nlinarith
/-- **Equality characterization**: when `0 < r`, `k * d - r * deg y = s_k ↔ deg y = δ_k`. -/
theorem eq_langeSegreInvariant_iff_deg_eq_maxRankDegree {r : ℕ} (hr : 0 < r) (d : ℤ) (I : Set α)
    (k : ℕ) (y : α) : (k : ℤ) * d - (r : ℤ) * deg y = langeSegreInvariant rk deg r d I k ↔
      deg y = maxRankDegree rk deg I k := by
  rw [langeSegreInvariant_def]; have : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr hr
  constructor <;> intro h <;> nlinarith

/-- **Monotonicity of `δ_k`** along `I₁ ⊆ I₂` when `(I₁)_k` is nonempty and `D_k(I₂)` is bounded. -/
theorem maxRankDegree_mono {I₁ I₂ : Set α} {k : ℕ} (hsub : I₁ ⊆ I₂)
    (hne₁ : (rankSlice rk I₁ k).Nonempty) (hbdd₂ : BddAbove (rankDegreeSet rk deg I₂ k)) :
    maxRankDegree rk deg I₁ k ≤ maxRankDegree rk deg I₂ k :=
  maxRankDegree_le_of_forall_le hne₁ fun _ hx ↦ le_maxRankDegree hbdd₂ (rankSlice_mono rk hsub k hx)
/-- **Restriction antitonicity of `s_k`** along `I₁ ⊆ I₂` when `(I₁)_k` is nonempty. -/
theorem langeSegreInvariant_anti (r : ℕ) (d : ℤ) {I₁ I₂ : Set α} {k : ℕ} (hsub : I₁ ⊆ I₂)
    (hne₁ : (rankSlice rk I₁ k).Nonempty) (hbdd₂ : BddAbove (rankDegreeSet rk deg I₂ k)) :
    langeSegreInvariant rk deg r d I₂ k ≤ langeSegreInvariant rk deg r d I₁ k := by
  rw [langeSegreInvariant_def, langeSegreInvariant_def]
  have := maxRankDegree_mono hsub hne₁ hbdd₂; have : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
  nlinarith
/-- **Restriction antitonicity of `ŝ_k`** in `WithTop ℤ` along `I₁ ⊆ I₂` when `D_k(I₂)` is
bounded above. -/
theorem extendedLangeSegreInvariant_anti (r : ℕ) (d : ℤ) {I₁ I₂ : Set α} {k : ℕ} (hsub : I₁ ⊆ I₂)
    (hbdd₂ : BddAbove (rankDegreeSet rk deg I₂ k)) :
    extendedLangeSegreInvariant rk deg r d I₂ k ≤ extendedLangeSegreInvariant rk deg r d I₁ k := by
  by_cases hne₁ : (rankSlice rk I₁ k).Nonempty
  · rw [extendedLangeSegreInvariant_of_nonempty rk deg hne₁,
      extendedLangeSegreInvariant_of_nonempty rk deg (hne₁.mono (rankSlice_mono rk hsub k))]
    exact WithTop.coe_le_coe.mpr (langeSegreInvariant_anti r d hsub hne₁ hbdd₂)
  · rw [extendedLangeSegreInvariant_of_not_nonempty rk deg hne₁]; exact le_top

/-- **Modular congruence**: `s_k(r, d; I) ≡ k * d [ZMOD r]` unconditionally for all `r, d, I, k`. -/
theorem langeSegreInvariant_modEq (rk : α → ℕ) (deg : α → ℤ) (r : ℕ) (d : ℤ) (I : Set α) (k : ℕ) :
    langeSegreInvariant rk deg r d I k ≡ (k : ℤ) * d [ZMOD (r : ℤ)] := by
  rw [Int.modEq_iff_dvd, langeSegreInvariant_def]; exact ⟨maxRankDegree rk deg I k, by ring⟩

/-- Under `deg_m x = deg x + rk x * m`, the rank-`k` degree set translates by `+ k * m`. -/
theorem rankDegreeSet_twist (rk : α → ℕ) (deg : α → ℤ) (m : ℤ) (I : Set α) (k : ℕ) :
    rankDegreeSet rk (fun x ↦ deg x + (rk x : ℤ) * m) I k =
      (fun t : ℤ ↦ t + (k : ℤ) * m) '' rankDegreeSet rk deg I k := by
  ext y; simp only [mem_rankDegreeSet_iff, Set.mem_image]
  exact ⟨fun ⟨x, hxI, hxrk, hy⟩ ↦ ⟨deg x, ⟨x, hxI, hxrk, rfl⟩, by rw [← hy, hxrk]⟩,
    fun ⟨_, ⟨x, hxI, hxrk, rfl⟩, hy⟩ ↦ ⟨x, hxI, hxrk, by rw [← hy, hxrk]⟩⟩
/-- Upper boundedness of `rankDegreeSet` is invariant under shifting degrees by `rk x * m`. -/
@[simp] lemma bddAbove_rankDegreeSet_twist_iff (rk : α → ℕ) (deg : α → ℤ) (m : ℤ)
    (I : Set α) (k : ℕ) : BddAbove (rankDegreeSet rk (fun x ↦ deg x + (rk x : ℤ) * m) I k) ↔
      BddAbove (rankDegreeSet rk deg I k) := by
  rw [rankDegreeSet_twist]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B - (k : ℤ) * m, fun t ht ↦ ?_⟩, fun ⟨B, hB⟩ ↦ ⟨B + (k : ℤ) * m, ?_⟩⟩
  · have h := hB ⟨t, ht, rfl⟩; dsimp only at h; omega
  · rintro _ ⟨t, ht, rfl⟩; dsimp only; have := hB ht; omega

/-- **Twist shift of `δ_k`**: under `deg_m x = deg x + rk x * m`, `δ_{k, m}(I) = δ_k(I) + k * m`. -/
theorem maxRankDegree_twist (m : ℤ) {I : Set α} {k : ℕ} (hne : (rankSlice rk I k).Nonempty)
    (hbdd : BddAbove (rankDegreeSet rk deg I k)) :
    maxRankDegree rk (fun x ↦ deg x + (rk x : ℤ) * m) I k =
      maxRankDegree rk deg I k + (k : ℤ) * m := by
  have hbdd_m := (bddAbove_rankDegreeSet_twist_iff rk deg m I k).mpr hbdd
  refine le_antisymm (maxRankDegree_le_of_forall_le hne fun x hx ↦ ?_) ?_
  · have := le_maxRankDegree hbdd hx; rw [hx.2]; omega
  · obtain ⟨x, hx, hdeg⟩ := exists_mem_rankSlice_deg_eq_maxRankDegree hne hbdd
    have hle := le_maxRankDegree hbdd_m hx; rw [hx.2, hdeg] at hle; exact hle
/-- **Numerical twist invariance of `s_k`**: `s_k(r, d + r * m; I) = s_k(r, d; I)`. -/
theorem langeSegreInvariant_twist (r : ℕ) (d m : ℤ) {I : Set α} {k : ℕ}
    (hne : (rankSlice rk I k).Nonempty) (hbdd : BddAbove (rankDegreeSet rk deg I k)) :
    langeSegreInvariant rk (fun x ↦ deg x + (rk x : ℤ) * m) r (d + (r : ℤ) * m) I k =
      langeSegreInvariant rk deg r d I k := by
  rw [langeSegreInvariant_def, langeSegreInvariant_def, maxRankDegree_twist m hne hbdd]; ring
/-- **Numerical twist invariance of `ŝ_k`**: `ŝ_k(r, d + r * m; I) = ŝ_k(r, d; I)`. -/
theorem extendedLangeSegreInvariant_twist (r : ℕ) (d m : ℤ) {I : Set α} {k : ℕ}
    (hbdd : BddAbove (rankDegreeSet rk deg I k)) :
    extendedLangeSegreInvariant rk (fun x ↦ deg x + (rk x : ℤ) * m) r (d + (r : ℤ) * m) I k =
      extendedLangeSegreInvariant rk deg r d I k := by
  by_cases hne : (rankSlice rk I k).Nonempty
  · rw [extendedLangeSegreInvariant_of_nonempty _ _ hne,
      extendedLangeSegreInvariant_of_nonempty _ _ hne, langeSegreInvariant_twist r d m hne hbdd]
  · rw [extendedLangeSegreInvariant_of_not_nonempty _ _ hne,
      extendedLangeSegreInvariant_of_not_nonempty _ _ hne]

/-- Any `x ∈ S_k` attaining `deg x = δ_k(S)` lies in the saturated subcollection `S^sat`. -/
theorem mem_saturatedSet_of_deg_eq_maxRankDegree {S : Set α} {sat : α → α}
    (hsat : IsRankPreservingSaturation rk deg S sat) {k : ℕ}
    (hbdd : BddAbove (rankDegreeSet rk deg S k)) {x : α} (hx : x ∈ rankSlice rk S k)
    (hmax : deg x = maxRankDegree rk deg S k) : x ∈ saturatedSet deg S sat := by
  obtain ⟨hsatS, hsatRk, hle⟩ := hsat x hx.1
  have := le_maxRankDegree hbdd ⟨hsatS, hsatRk.trans hx.2⟩; exact ⟨hx.1, by omega⟩
/-- **Saturation invariance of `δ_k`**: `δ_k(S^sat) = δ_k(S)` when `S_k` is nonempty and bounded. -/
theorem maxRankDegree_saturatedSet {S : Set α} {sat : α → α}
    (hsat : IsRankPreservingSaturation rk deg S sat) {k : ℕ} (hne : (rankSlice rk S k).Nonempty)
    (hbdd : BddAbove (rankDegreeSet rk deg S k)) :
    maxRankDegree rk deg (saturatedSet deg S sat) k = maxRankDegree rk deg S k := by
  obtain ⟨x, hx, hmax⟩ := exists_mem_rankSlice_deg_eq_maxRankDegree hne hbdd
  have hx_sat : x ∈ rankSlice rk (saturatedSet deg S sat) k :=
    ⟨mem_saturatedSet_of_deg_eq_maxRankDegree hsat hbdd hx hmax, hx.2⟩
  exact le_antisymm (maxRankDegree_mono (saturatedSet_subset deg S sat) ⟨x, hx_sat⟩ hbdd)
    (hmax ▸ le_maxRankDegree (hbdd.mono (rankDegreeSet_mono rk deg
      (saturatedSet_subset deg S sat) k)) hx_sat)
/-- **Saturation invariance of `s_k`**: `s_k(r, d; S^sat) = s_k(r, d; S)`. -/
theorem langeSegreInvariant_saturatedSet (r : ℕ) (d : ℤ) {S : Set α} {sat : α → α}
    (hsat : IsRankPreservingSaturation rk deg S sat) {k : ℕ} (hne : (rankSlice rk S k).Nonempty)
    (hbdd : BddAbove (rankDegreeSet rk deg S k)) :
    langeSegreInvariant rk deg r d (saturatedSet deg S sat) k =
      langeSegreInvariant rk deg r d S k := by
  rw [langeSegreInvariant_def, langeSegreInvariant_def, maxRankDegree_saturatedSet hsat hne hbdd]

/-- **Positive modification bound on `δ_k`**: `δ_k(S_B) ≤ δ_k(S_A) + m`. -/
theorem maxRankDegree_le_add_of_posModification {β : Type*} {rkA : α → ℕ} {degA : α → ℤ}
    {rkB : β → ℕ} {degB : β → ℤ} {SA : Set α} {SB : Set β} {k m : ℕ}
    (hneB : (rankSlice rkB SB k).Nonempty) (hbddA : BddAbove (rankDegreeSet rkA degA SA k))
    (hmod : ∀ y ∈ rankSlice rkB SB k, ∃ x ∈ rankSlice rkA SA k, degB y ≤ degA x + (m : ℤ)) :
    maxRankDegree rkB degB SB k ≤ maxRankDegree rkA degA SA k + (m : ℤ) := by
  refine maxRankDegree_le_of_forall_le hneB fun y hy ↦ ?_
  obtain ⟨x, hx, hle⟩ := hmod y hy; have := le_maxRankDegree hbddA hx; omega

/-- **Positive `m`-step elementary modification bound on `s_k`**: `s_k - m * (r - k) ≤ s_k'`. -/
theorem langeSegreInvariant_sub_mul_le_of_posModification {β : Type*} {rkA : α → ℕ} {degA : α → ℤ}
    {rkB : β → ℕ} {degB : β → ℤ} (r : ℕ) {dA dB : ℤ} {SA : Set α} {SB : Set β} {k m : ℕ}
    (hd : dB = dA + (m : ℤ)) (hneB : (rankSlice rkB SB k).Nonempty)
    (hbddA : BddAbove (rankDegreeSet rkA degA SA k))
    (hmod : ∀ y ∈ rankSlice rkB SB k, ∃ x ∈ rankSlice rkA SA k, degB y ≤ degA x + (m : ℤ)) :
    langeSegreInvariant rkA degA r dA SA k - (m : ℤ) * ((r : ℤ) - (k : ℤ)) ≤
      langeSegreInvariant rkB degB r dB SB k := by
  have := maxRankDegree_le_add_of_posModification hneB hbddA hmod
  have : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
  rw [langeSegreInvariant_def, langeSegreInvariant_def, hd]; nlinarith
/-- Single-step (`m = 1`) positive modification lower bound on `s_k` when `d_B = d_A + 1`. -/
theorem langeSegreInvariant_add_sub_le_of_posModification {β : Type*} {rkA : α → ℕ} {degA : α → ℤ}
    {rkB : β → ℕ} {degB : β → ℤ} (r : ℕ) {dA dB : ℤ} {SA : Set α} {SB : Set β} {k : ℕ}
    (hd : dB = dA + 1) (hneB : (rankSlice rkB SB k).Nonempty)
    (hbddA : BddAbove (rankDegreeSet rkA degA SA k))
    (hmod : ∀ y ∈ rankSlice rkB SB k, ∃ x ∈ rankSlice rkA SA k, degB y ≤ degA x + 1) :
    langeSegreInvariant rkA degA r dA SA k + (k : ℤ) - (r : ℤ) ≤
      langeSegreInvariant rkB degB r dB SB k := by
  have h := langeSegreInvariant_sub_mul_le_of_posModification r (m := 1) (by simpa using hd) hneB
    hbddA (by simpa using hmod)
  push_cast at h; linarith
/-- Pointwise `m = 1` positive modification lower bound `s_k + k - r ≤ k * d_B - r * deg_B y`. -/
theorem langeSegreInvariant_add_sub_le_of_le_add_one {β : Type*} {rkA : α → ℕ} {degA : α → ℤ}
    {degB : β → ℤ} (r : ℕ) {dA dB : ℤ} {SA : Set α} {k : ℕ} (hd : dB = dA + 1)
    (hbddA : BddAbove (rankDegreeSet rkA degA SA k)) {x : α} (hx : x ∈ rankSlice rkA SA k)
    {y : β} (hle : degB y ≤ degA x + 1) : langeSegreInvariant rkA degA r dA SA k + (k : ℤ) -
      (r : ℤ) ≤ (k : ℤ) * dB - (r : ℤ) * degB y := by
  rw [langeSegreInvariant_def, hd]
  have := le_maxRankDegree hbddA hx; have : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r; nlinarith
/-- **Sharp equality characterization for single-step positive modifications** (`0 < r`). -/
theorem eq_langeSegreInvariant_add_sub_iff {β : Type*} {rkA : α → ℕ} {degA : α → ℤ}
    {degB : β → ℤ} {r : ℕ} (hr : 0 < r) {dA dB : ℤ} {SA : Set α} {k : ℕ} (hd : dB = dA + 1)
    (hbddA : BddAbove (rankDegreeSet rkA degA SA k)) {x : α} (hx : x ∈ rankSlice rkA SA k)
    {y : β} (hle : degB y ≤ degA x + 1) :
    (k : ℤ) * dB - (r : ℤ) * degB y =
      langeSegreInvariant rkA degA r dA SA k + (k : ℤ) - (r : ℤ) ↔
      degA x = maxRankDegree rkA degA SA k ∧ degB y = degA x + 1 := by
  rw [langeSegreInvariant_def, hd]
  have hmax := le_maxRankDegree hbddA hx; have hr' : (0 : ℤ) < (r : ℤ) := Nat.cast_pos.mpr hr
  refine ⟨fun heq ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₂, h₁]; ring⟩
  have hsum : (r : ℤ) * (maxRankDegree rkA degA SA k - degA x + (degA x + 1 - degB y)) = 0 := by
    linarith
  have := (mul_eq_zero.mp hsum).resolve_left hr'.ne'; omega

/-- **Breakpoint evaluation of `δ_ρ`**: `δ_ρ(S) = D` when `xh ∈ S_ρ` attains upper bound `D`. -/
theorem maxRankDegree_eq_of_breakpoint {S : Set α} {ρ : ℕ} {D : ℤ} {xh : α}
    (hxh : xh ∈ rankSlice rk S ρ) (hdeg : deg xh = D) (hub : ∀ y ∈ rankSlice rk S ρ, deg y ≤ D) :
    maxRankDegree rk deg S ρ = D :=
  le_antisymm (maxRankDegree_le_of_forall_le ⟨xh, hxh⟩ hub)
    (hdeg ▸ le_maxRankDegree ⟨D, by rintro _ ⟨y, hy, rfl⟩; exact hub y hy⟩ hxh)
/-- **Breakpoint Segre formula**: `s_ρ(r, d; S) = ρ * d - r * D` at an attained upper bound `D`. -/
theorem langeSegreInvariant_eq_of_breakpoint (r : ℕ) (d : ℤ) {S : Set α} {ρ : ℕ} {D : ℤ} {xh : α}
    (hxh : xh ∈ rankSlice rk S ρ) (hdeg : deg xh = D) (hub : ∀ y ∈ rankSlice rk S ρ, deg y ≤ D) :
    langeSegreInvariant rk deg r d S ρ = (ρ : ℤ) * d - (r : ℤ) * D := by
  rw [langeSegreInvariant_def, maxRankDegree_eq_of_breakpoint hxh hdeg hub]

/-- **Harder–Narasimhan partial-sum breakpoint Segre formula** for `ρ_next = ∑_{i < h+1} q_i` and
`D_next = ∑_{i < h+1} d_quot i`. -/
theorem langeSegreInvariant_eq_of_partialSum_breakpoint {s : ℕ} {q : Fin s → ℕ}
    (hq : ∀ i : Fin s, 0 < q i) (d_quot : Fin s → ℤ) {r : ℕ} (hr : r = ∑ i : Fin s, q i)
    (d : ℤ) {S : Set α} (h : Fin s) (hlt : (h : ℕ) + 1 < s) {xh : α}
    (hxh : xh ∈ rankSlice rk S (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1), q i))
    (hdeg : deg xh = ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1), d_quot i)
    (hub : ∀ y ∈ rankSlice rk S (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1), q i),
      deg y ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1), d_quot i) :
    let ρ_next := ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1), q i
    let D_next := ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1), d_quot i
    1 ≤ ρ_next ∧ ρ_next < r ∧ maxRankDegree rk deg S ρ_next = D_next ∧
      langeSegreInvariant rk deg r d S ρ_next = (ρ_next : ℤ) * d - (r : ℤ) * D_next := by
  intro ρ_next D_next
  have hh_mem : h ∈ Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1) := by simp
  have hpos : 1 ≤ ρ_next := by
    have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (q i)) hh_mem; have := hq h; omega
  let h' : Fin s := ⟨(h : ℕ) + 1, hlt⟩
  have hh' : h' ∉ Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h']; omega
  have hlt_r : ρ_next < r := by
    have hins : ρ_next + q h' =
        ∑ i ∈ insert h' (Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1)), q i := by
      rw [Finset.sum_insert hh', add_comm]
    have hsub := Finset.sum_le_sum_of_subset (f := q)
      (Finset.subset_univ (insert h' (Finset.univ.filter (fun i : Fin s ↦ (i : ℕ) < h + 1))))
    have := hq h'; omega
  exact ⟨hpos, hlt_r, maxRankDegree_eq_of_breakpoint hxh hdeg hub,
    langeSegreInvariant_eq_of_breakpoint r d hxh hdeg hub⟩

private lemma card_filter_lt_fin {r k : ℕ} (hk : k ≤ r) :
    (Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j : Fin r := ⟨k, Nat.lt_of_succ_le hk⟩
    have heq : Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k + 1) =
        insert j (Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j]; omega
    rw [heq, Finset.card_insert_of_notMem (by simp [j]), ih (Nat.lt_of_succ_le hk).le]

/-- **Antitone subset-sum bound**: `∑ i ∈ I, b i ≤ ∑_{i < k} b_i` when `|I| = k ≤ r`. -/
theorem sum_finset_le_sum_filter_lt_of_antitone {r : ℕ} {b : Fin r → ℤ} (hb : Antitone b)
    {k : ℕ} (hk : k ≤ r) {I : Finset (Fin r)} (hcard : I.card = k) :
    ∑ i ∈ I, b i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), b i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Finset.card_eq_zero.mp hcard]; simp
  · let J : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k)
    have hJ_card : J.card = k := card_filter_lt_fin hk; let m : Fin r := ⟨k - 1, by omega⟩
    have hsdiff : (I \ J).card = (J \ I).card := by
      have := Finset.card_sdiff_add_card_inter I J
      have h2 := Finset.card_sdiff_add_card_inter J I; rw [Finset.inter_comm J I] at h2; omega
    have hIJ : ∑ y ∈ I \ J, b y ≤ ∑ _ ∈ I \ J, b m := Finset.sum_le_sum fun y hy ↦ hb (by
      simp only [Finset.mem_sdiff, J, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Fin.le_iff_val_le_val]; dsimp [m]; omega)
    have hJI : ∑ _ ∈ J \ I, b m ≤ ∑ x ∈ J \ I, b x := Finset.sum_le_sum fun x hx ↦ hb (by
      simp only [Finset.mem_sdiff, J, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Fin.le_iff_val_le_val]; dsimp [m]; omega)
    have hsdiff_le := (hIJ.trans_eq (by simp [hsdiff])).trans hJI
    have hI : (∑ y ∈ I \ J, b y) + (∑ z ∈ I ∩ J, b z) = ∑ i ∈ I, b i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I J), Finset.sdiff_union_inter]
    have hJ : (∑ x ∈ J \ I, b x) + (∑ z ∈ I ∩ J, b z) = ∑ i ∈ J, b i := by
      rw [Finset.inter_comm I J, ← Finset.sum_union (Finset.disjoint_sdiff_inter J I),
        Finset.sdiff_union_inter]
    linarith

/-- Split-subbundle index set `{(I, t) ∈ Finset (Fin r) × ℕ | 1 ≤ |I| < r}`. -/
def splitSubbundleSet (r : ℕ) : Set (Finset (Fin r) × ℕ) :=
  {p : Finset (Fin r) × ℕ | 1 ≤ p.1.card ∧ p.1.card < r}
/-- Definitional unfolding of `splitSubbundleSet`. -/
lemma splitSubbundleSet_def (r : ℕ) :
    splitSubbundleSet r = {p : Finset (Fin r) × ℕ | 1 ≤ p.1.card ∧ p.1.card < r} := rfl
/-- Membership characterization for `splitSubbundleSet r`. -/
@[simp, grind =] lemma mem_splitSubbundleSet_iff {r : ℕ} {p : Finset (Fin r) × ℕ} :
    p ∈ splitSubbundleSet r ↔ 1 ≤ p.1.card ∧ p.1.card < r := Iff.rfl

/-- **Maximal rank-`k` degree of an antitone split-bundle tuple**: `δ_k = ∑_{i < k} b_i`. -/
theorem maxRankDegree_splitSubbundleSet {r : ℕ} {b : Fin r → ℤ} (hb : Antitone b)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < r) :
    maxRankDegree (fun p : Finset (Fin r) × ℕ ↦ p.1.card)
      (fun p : Finset (Fin r) × ℕ ↦ (∑ i ∈ p.1, b i) - (p.2 : ℤ)) (splitSubbundleSet r) k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), b i := by
  have hk_le : k ≤ r := by omega
  let J := Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k)
  have hcard : J.card = k := card_filter_lt_fin hk_le
  have hmem : (J, 0) ∈ rankSlice (fun p : Finset (Fin r) × ℕ ↦ p.1.card) (splitSubbundleSet r) k :=
    ⟨⟨hcard.symm ▸ hk₁, hcard.symm ▸ hk₂⟩, hcard⟩
  refine maxRankDegree_eq_of_breakpoint hmem (by simp [J]) fun p hp ↦ ?_
  have := sum_finset_le_sum_filter_lt_of_antitone hb hk_le hp.2; omega
/-- **Lange–Segre invariant of an antitone split-bundle tuple**: `k * ∑ b_i - r * ∑_{i < k} b_i`. -/
theorem langeSegreInvariant_splitSubbundleSet {r : ℕ} {b : Fin r → ℤ}
    (hb : Antitone b) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < r) :
    langeSegreInvariant (fun p : Finset (Fin r) × ℕ ↦ p.1.card)
      (fun p : Finset (Fin r) × ℕ ↦ (∑ i ∈ p.1, b i) - (p.2 : ℤ))
      r (∑ i : Fin r, b i) (splitSubbundleSet r) k = (k : ℤ) * (∑ i : Fin r, b i) -
        (r : ℤ) * (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), b i) := by
  rw [langeSegreInvariant_def, maxRankDegree_splitSubbundleSet hb hk₁ hk₂]
/-- When `b` is constant (`b_i = c`), `s_k = 0` for every `1 ≤ k < r`. -/
theorem langeSegreInvariant_splitSubbundleSet_const {r : ℕ} (c : ℤ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < r) :
    langeSegreInvariant (fun p : Finset (Fin r) × ℕ ↦ p.1.card)
      (fun p : Finset (Fin r) × ℕ ↦ (p.1.card : ℤ) * c - (p.2 : ℤ))
      r ((r : ℤ) * c) (splitSubbundleSet r) k = 0 := by
  have hconst := langeSegreInvariant_splitSubbundleSet (r := r) (b := fun _ ↦ c)
    antitone_const hk₁ hk₂
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_filter_lt_fin hk₂.le,
    nsmul_eq_mul] at hconst
  linarith
/-- When `2 ≤ r`, `b` is antitone, and `b_{r-1} < b_0`, `s_1 < 0`. -/
theorem langeSegreInvariant_one_splitSubbundleSet_lt_zero {r : ℕ} (hr : 2 ≤ r) {b : Fin r → ℤ}
    (hb : Antitone b) (hlt : b ⟨r - 1, by omega⟩ < b ⟨0, by omega⟩) :
    langeSegreInvariant (fun p : Finset (Fin r) × ℕ ↦ p.1.card)
      (fun p : Finset (Fin r) × ℕ ↦ (∑ i ∈ p.1, b i) - (p.2 : ℤ))
      r (∑ i : Fin r, b i) (splitSubbundleSet r) 1 < 0 := by
  rw [langeSegreInvariant_splitSubbundleSet hb le_rfl (by omega)]
  let z0 : Fin r := ⟨0, by omega⟩
  have hp1 : Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < 1) = {z0} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, z0]; omega
  rw [hp1, Finset.sum_singleton]
  have hsum_lt : ∑ i : Fin r, b i < ∑ _ ∈ (Finset.univ : Finset (Fin r)), b z0 :=
    Finset.sum_lt_sum (fun i _ ↦ hb (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
      ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, hlt⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  dsimp [z0] at hsum_lt ⊢; linarith

/-- Non-vacuity and non-tautology witnesses on `Finset (Fin 2) × ℕ` for saturation. -/
theorem exists_isRankPreservingSaturation_witnesses :
    let rk : Finset (Fin 2) × ℕ → ℕ := fun p ↦ p.1.card
    let deg : Finset (Fin 2) × ℕ → ℤ := fun p ↦ -(p.2 : ℤ)
    let S := splitSubbundleSet 2
    let sat : Finset (Fin 2) × ℕ → Finset (Fin 2) × ℕ := fun p ↦ (p.1, 0)
    Nontrivial (Finset (Fin 2) × ℕ) ∧ IsRankPreservingSaturation rk deg S sat ∧
      (∃ p ∈ S, p ∈ saturatedSet deg S sat) ∧ (∃ p ∈ S, p ∉ saturatedSet deg S sat) ∧
      ¬ IsRankPreservingSaturation rk deg S (fun p ↦ (p.1, p.2 + 1)) := by
  have hm₀ : ({(0 : Fin 2)}, 0) ∈ splitSubbundleSet 2 := by simp [mem_splitSubbundleSet_iff]
  have hm₁ : ({(0 : Fin 2)}, 1) ∈ splitSubbundleSet 2 := by simp [mem_splitSubbundleSet_iff]
  refine ⟨⟨(∅, 0), (∅, 1), by simp⟩, fun p hp ↦ ⟨hp, rfl, by simp⟩,
    ⟨({0}, 0), hm₀, ⟨hm₀, rfl⟩⟩, ⟨({0}, 1), hm₁, by simp⟩, fun h ↦ ?_⟩
  have hle := (h ({0}, 0) hm₀).2.2; dsimp only at hle; omega
end CarrierTheorems
end
end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
universe u
noncomputable section

private lemma segre_toInvertible_comp_ne_zero {X : Scheme.{u}}
    {F : FiniteLocallyFreeSheaf.FixedRank X 1} {L : InvertibleSheaf X}
    {p : F.obj.obj ⟶ L.obj} (hp : p ≠ 0) :
    (eqToHom (FiniteLocallyFreeSheaf.FixedRank.toInvertible_obj_obj X F) ≫ p :
      ((FiniteLocallyFreeSheaf.FixedRank.toInvertible X).obj F).obj ⟶ L.obj) ≠ 0 := fun hz ↦
  hp (by simpa using eqToHom (FiniteLocallyFreeSheaf.FixedRank.toInvertible_obj_obj X F).symm ≫= hz)

namespace FiniteLocallyFreeSheaf.FixedRank

section SubbundleDefs
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Set `D_{k, s}(E, P) ⊆ ℤ` of degrees `deg_k(F)` of rank-`s` `P`-invariant subbundles of `E`. -/
def subbundleDegreeSet {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) (s : ℕ) : Set ℤ :=
  {d : ℤ | ∃ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj),
    Mono i ∧ P s F i ∧ vectorBundleDegree k F = d}
/-- Definitional unfolding of `subbundleDegreeSet`. -/
lemma subbundleDegreeSet_def {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) (s : ℕ) :
    subbundleDegreeSet k E P s = {d : ℤ | ∃ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj),
      Mono i ∧ P s F i ∧ vectorBundleDegree k F = d} := rfl
/-- Membership characterization for `subbundleDegreeSet k E P s`. -/
@[grind =] lemma mem_subbundleDegreeSet_iff {r : ℕ} {E : FixedRank X r}
    {P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop} {s : ℕ} {d : ℤ} :
    d ∈ subbundleDegreeSet k E P s ↔ ∃ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj),
      Mono i ∧ P s F i ∧ vectorBundleDegree k F = d := Iff.rfl

/-- Maximal rank-`s` `P`-invariant subbundle degree `δ_s(E, P) = sSup D_{k, s}(E, P) ∈ ℤ`. -/
def maxSubbundleDegree {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) (s : ℕ) : ℤ :=
  sSup (subbundleDegreeSet k E P s)
/-- Definitional unfolding of `maxSubbundleDegree`. -/
lemma maxSubbundleDegree_def {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) (s : ℕ) :
    maxSubbundleDegree k E P s = sSup (subbundleDegreeSet k E P s) := rfl

/-- Restricted `s`-th Segre invariant `s_s(E, P) = s * deg_k(E) - r * δ_s(E, P) ∈ ℤ`. -/
def restrictedSegreInvariant {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) (s : ℕ) : ℤ :=
  (s : ℤ) * vectorBundleDegree k E - (r : ℤ) * maxSubbundleDegree k E P s
/-- Definitional unfolding of `restrictedSegreInvariant`. -/
lemma restrictedSegreInvariant_def {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) (s : ℕ) :
    restrictedSegreInvariant k E P s =
      (s : ℤ) * vectorBundleDegree k E - (r : ℤ) * maxSubbundleDegree k E P s := rfl

/-- Full rank-`s` subbundle degree set `D_{k, s}(E) = D_{k, s}(E, True) ⊆ ℤ`. -/
def fullSubbundleDegreeSet {r : ℕ} (E : FixedRank X r) (s : ℕ) : Set ℤ :=
  subbundleDegreeSet k E (fun _ _ _ ↦ True) s
/-- Definitional unfolding of `fullSubbundleDegreeSet`. -/
lemma fullSubbundleDegreeSet_def {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    fullSubbundleDegreeSet k E s = subbundleDegreeSet k E (fun _ _ _ ↦ True) s := rfl
/-- Specialization of `subbundleDegreeSet` at the trivial predicate equals
`fullSubbundleDegreeSet`. -/
@[simp, grind =] lemma subbundleDegreeSet_true {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    subbundleDegreeSet k E (fun _ _ _ ↦ True) s = fullSubbundleDegreeSet k E s := rfl
/-- Membership characterization for `fullSubbundleDegreeSet k E s`. -/
@[grind =] lemma mem_fullSubbundleDegreeSet_iff {r : ℕ} {E : FixedRank X r} {s : ℕ}
    {d : ℤ} : d ∈ fullSubbundleDegreeSet k E s ↔
      ∃ (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj), Mono i ∧ vectorBundleDegree k F = d := by
  simp only [fullSubbundleDegreeSet_def, mem_subbundleDegreeSet_iff, true_and]
/-- Every `P`-invariant subbundle degree set is contained in `fullSubbundleDegreeSet k E s`. -/
lemma subbundleDegreeSet_subset_fullSubbundleDegreeSet {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) (s : ℕ) :
    subbundleDegreeSet k E P s ⊆ fullSubbundleDegreeSet k E s :=
  fun _ ⟨F, i, hi, _, hd⟩ ↦ ⟨F, i, hi, True.intro, hd⟩

/-- Maximal rank-`s` subbundle degree `δ_s(E) = δ_s(E, True) = sSup D_{k, s}(E) ∈ ℤ`. -/
def maxFullSubbundleDegree {r : ℕ} (E : FixedRank X r) (s : ℕ) : ℤ :=
  maxSubbundleDegree k E (fun _ _ _ ↦ True) s
/-- Definitional unfolding of `maxFullSubbundleDegree`. -/
lemma maxFullSubbundleDegree_def {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    maxFullSubbundleDegree k E s = maxSubbundleDegree k E (fun _ _ _ ↦ True) s := rfl
/-- Specialization of `maxSubbundleDegree` at the trivial predicate equals
`maxFullSubbundleDegree`. -/
@[simp, grind =] lemma maxSubbundleDegree_true {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    maxSubbundleDegree k E (fun _ _ _ ↦ True) s = maxFullSubbundleDegree k E s := rfl
/-- Supremum formula `maxFullSubbundleDegree k E s = sSup (fullSubbundleDegreeSet k E s)`. -/
lemma maxFullSubbundleDegree_eq_sSup {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    maxFullSubbundleDegree k E s = sSup (fullSubbundleDegreeSet k E s) := rfl

/-- Full `s`-th Lange–Segre invariant `s_s(E) = s_s(E, True) = s * deg_k(E) - r * δ_s(E) ∈ ℤ`. -/
def segreInvariant {r : ℕ} (E : FixedRank X r) (s : ℕ) : ℤ :=
  restrictedSegreInvariant k E (fun _ _ _ ↦ True) s
/-- Definitional unfolding of `segreInvariant`. -/
lemma segreInvariant_def {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    segreInvariant k E s = restrictedSegreInvariant k E (fun _ _ _ ↦ True) s := rfl
/-- Specialization of `restrictedSegreInvariant` at the trivial predicate equals
`segreInvariant`. -/
@[simp, grind =] lemma restrictedSegreInvariant_true {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    restrictedSegreInvariant k E (fun _ _ _ ↦ True) s = segreInvariant k E s := rfl
/-- Expanded formula `segreInvariant k E s = s * deg_k(E) - r * maxFullSubbundleDegree k E s`. -/
lemma segreInvariant_eq {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    segreInvariant k E s =
      (s : ℤ) * vectorBundleDegree k E - (r : ℤ) * maxFullSubbundleDegree k E s := rfl

/-- Modular congruence `s_s(E, P) ≡ s * deg_k(E) [ZMOD r]`. -/
theorem restrictedSegreInvariant_modEq {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) (s : ℕ) :
    restrictedSegreInvariant k E P s ≡ (s : ℤ) * vectorBundleDegree k E [ZMOD (r : ℤ)] := by
  rw [Int.modEq_iff_dvd, restrictedSegreInvariant_def]; exact ⟨maxSubbundleDegree k E P s, by ring⟩

/-- Modular congruence `s_s(E) ≡ s * deg_k(E) [ZMOD r]`. -/
theorem segreInvariant_modEq {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    segreInvariant k E s ≡ (s : ℤ) * vectorBundleDegree k E [ZMOD (r : ℤ)] :=
  restrictedSegreInvariant_modEq k E (fun _ _ _ ↦ True) s
/-- Isomorphic bundles have identical rank-`s` subbundle degree sets. -/
lemma fullSubbundleDegreeSet_congr {r : ℕ} {E₁ E₂ : FixedRank X r} (e : E₁.obj.obj ≅ E₂.obj.obj)
    (s : ℕ) : fullSubbundleDegreeSet k E₁ s = fullSubbundleDegreeSet k E₂ s := by
  ext d; simp only [mem_fullSubbundleDegreeSet_iff]
  exact ⟨fun ⟨F, i, _, hd⟩ ↦ ⟨F, i ≫ e.hom, mono_comp _ _, hd⟩,
    fun ⟨F, i, _, hd⟩ ↦ ⟨F, i ≫ e.inv, mono_comp _ _, hd⟩⟩
/-- Isomorphic constant-rank bundles have equal Lange–Segre invariants. -/
lemma segreInvariant_congr {r : ℕ} {E₁ E₂ : FixedRank X r} (e : E₁.obj.obj ≅ E₂.obj.obj) (s : ℕ) :
    segreInvariant k E₁ s = segreInvariant k E₂ s := by
  rw [segreInvariant_eq, segreInvariant_eq, vectorBundleDegree_congr k e,
    maxFullSubbundleDegree_eq_sSup, maxFullSubbundleDegree_eq_sSup,
    fullSubbundleDegreeSet_congr k e s]

/-- **Upper boundedness of `fullSubbundleDegreeSet`** whenever `H⁰(X, E)` is finite-dimensional. -/
theorem bddAbove_fullSubbundleDegreeSet_of_finiteDimensional_zero {r : ℕ} (E : FixedRank X r)
    [FiniteDimensional k (Cohomology E.obj.obj 0)] (s : ℕ) :
    BddAbove (fullSubbundleDegreeSet k E s) := by
  refine ⟨(finrank k (Cohomology E.obj.obj 0) : ℤ) -
      (s : ℤ) * ((finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) : ℤ) -
        (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ)), fun d hd ↦ ?_⟩
  obtain ⟨F, i, _, rfl⟩ := (mem_fullSubbundleDegreeSet_iff k).mp hd
  have := Scheme.Modules.finiteDimensional_cohomology_zero_of_mono k X i
  have hinj : Function.Injective (cohomologyMapBaseLinear k X i 0) := by
    simpa only [Scheme.Modules.coe_cohomologyMapBaseLinear] using
      Scheme.Modules.cohomologyMap_injective i
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [vectorBundleDegree_eq_finrank_sub]; omega
/-- Whenever `D_{k, s}(E, P)` is nonempty and `D_{k, s}(E)` is bounded above,
`segreInvariant k E s ≤ restrictedSegreInvariant k E P s`. -/
lemma restrictedSegreInvariant_ge_segreInvariant {r : ℕ} (E : FixedRank X r)
    (P : ∀ (t : ℕ) (F : FixedRank X t), (F.obj.obj ⟶ E.obj.obj) → Prop) {s : ℕ}
    (hne : (subbundleDegreeSet k E P s).Nonempty)
    (hbdd : BddAbove (fullSubbundleDegreeSet k E s)) :
    segreInvariant k E s ≤ restrictedSegreInvariant k E P s := by
  have hle := csSup_le_csSup hbdd hne (subbundleDegreeSet_subset_fullSubbundleDegreeSet k E P s)
  have hr : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
  rw [segreInvariant_eq, restrictedSegreInvariant_def, maxFullSubbundleDegree_eq_sSup,
    maxSubbundleDegree_def]; nlinarith

/-- On any scheme `X` over `Spec k`, `fullSubbundleDegreeSet k (biprodLine L₁ L₂) 1` is nonempty. -/
theorem fullSubbundleDegreeSet_biprodLine_nonempty (L₁ L₂ : InvertibleSheaf X) :
    (fullSubbundleDegreeSet k (biprodLine L₁ L₂) 1).Nonempty := by
  let i₁ : ((InvertibleSheaf.toFixedRankOne X).obj L₁).obj.obj ⟶ (biprodLine L₁ L₂).obj.obj :=
    eqToHom ((congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X L₁)).trans
      (ObjectProperty.ιOfLE_obj_obj _ _)) ≫ Limits.biprod.inl ≫ (biprodLineObjIso L₁ L₂).inv
  exact ⟨L₁.eulerDegree k, (mem_fullSubbundleDegreeSet_iff k).mpr
    ⟨_, i₁, mono_comp _ _, vectorBundleDegree_toFixedRankOne_obj k L₁⟩⟩
end SubbundleDefs

section SchemeTwist
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [RelativeDimensionLE 1 (X ↘ Spec (.of k))]

/-- Twisting `E` by `L` translates `fullSubbundleDegreeSet k E s` by `+ s * deg_k(L)`. -/
theorem fullSubbundleDegreeSet_twist
    (hfin : ∀ {t : ℕ} (F : FixedRank X t),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1))
    {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X) (s : ℕ) :
    fullSubbundleDegreeSet k (E.twist L) s =
      (fun d : ℤ ↦ d + (s : ℤ) * L.eulerDegree k) '' fullSubbundleDegreeSet k E s := by
  let T1 : FixedRank X 1 := (InvertibleSheaf.toFixedRankOne X).obj (InvertibleSheaf.trivial X)
  have hT1 : T1.obj.obj = (InvertibleSheaf.trivial X).obj :=
    (congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X (InvertibleSheaf.trivial X))).trans
      (ObjectProperty.ιOfLE_obj_obj _ _)
  have : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) := hT1 ▸ (hfin T1).1
  have : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) := hT1 ▸ (hfin T1).2
  ext y; simp only [mem_fullSubbundleDegreeSet_iff, Set.mem_image]; constructor
  · rintro ⟨F, i, _, rfl⟩
    have := mono_whiskerRight_invertibleSheaf i (InvertibleSheaf.dual L)
    let j : (F.twist (InvertibleSheaf.dual L)).obj.obj ⟶ E.obj.obj :=
      eqToHom (twist_obj_obj F _) ≫ (i ▷ (InvertibleSheaf.dual L).obj) ≫
        eqToHom (twist_obj_obj (E.twist L) _).symm ≫ (twistDualCancelModIso E L).hom
    have := (hfin F).1; have := (hfin F).2
    have hdual : (InvertibleSheaf.dual L).eulerDegree k = -L.eulerDegree k := by
      rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.inv_mk,
        LineBundleClass.eulerDegree_inv_of_isIntegral, LineBundleClass.eulerDegree_mk]
    refine ⟨_, ⟨F.twist (InvertibleSheaf.dual L), j, mono_comp _ _, rfl⟩, ?_⟩
    rw [vectorBundleDegree_twist k F (InvertibleSheaf.dual L), hdual]; ring
  · rintro ⟨_, ⟨F, i, _, rfl⟩, rfl⟩; have := mono_whiskerRight_invertibleSheaf i L
    let j : (F.twist L).obj.obj ⟶ (E.twist L).obj.obj :=
      eqToHom (twist_obj_obj F L) ≫ (i ▷ L.obj) ≫ eqToHom (twist_obj_obj E L).symm
    have := (hfin F).1; have := (hfin F).2
    exact ⟨F.twist L, j, mono_comp _ _, vectorBundleDegree_twist k F L⟩

/-- Twisting `E` by `L` shifts `maxFullSubbundleDegree k E s` by `+ s * deg_k(L)`. -/
theorem maxFullSubbundleDegree_twist
    (hfin : ∀ {t : ℕ} (F : FixedRank X t),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1))
    {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X) {s : ℕ}
    (hne : (fullSubbundleDegreeSet k E s).Nonempty) :
    maxFullSubbundleDegree k (E.twist L) s =
      maxFullSubbundleDegree k E s + (s : ℤ) * L.eulerDegree k := by
  have := (hfin E).1; have := (hfin (E.twist L)).1
  have hbdd := bddAbove_fullSubbundleDegreeSet_of_finiteDimensional_zero k E s
  have hbdd_tw := bddAbove_fullSubbundleDegreeSet_of_finiteDimensional_zero k (E.twist L) s
  have htw_set := fullSubbundleDegreeSet_twist k hfin E L s
  have hne_tw : (fullSubbundleDegreeSet k (E.twist L) s).Nonempty := htw_set ▸ hne.image _
  rw [maxFullSubbundleDegree_eq_sSup, maxFullSubbundleDegree_eq_sSup]
  refine le_antisymm (csSup_le hne_tw fun y hy ↦ ?_) ?_
  · rw [htw_set] at hy; obtain ⟨d, hd, rfl⟩ := hy; dsimp only; have := le_csSup hbdd hd; omega
  · refine le_csSup hbdd_tw ?_; rw [htw_set]; exact ⟨_, Int.csSup_mem hne hbdd, rfl⟩

/-- **Line-bundle twist invariance of `segreInvariant`** under finite-dimensionality of `H⁰, H¹`. -/
theorem segreInvariant_twist
    (hfin : ∀ {t : ℕ} (F : FixedRank X t),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1))
    {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X) {s : ℕ}
    (hne : (fullSubbundleDegreeSet k E s).Nonempty) :
    segreInvariant k (E.twist L) s = segreInvariant k E s := by
  let T1 : FixedRank X 1 := (InvertibleSheaf.toFixedRankOne X).obj (InvertibleSheaf.trivial X)
  have hT1 : T1.obj.obj = (InvertibleSheaf.trivial X).obj :=
    (congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X (InvertibleSheaf.trivial X))).trans
      (ObjectProperty.ιOfLE_obj_obj _ _)
  have : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) := hT1 ▸ (hfin T1).1
  have : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) := hT1 ▸ (hfin T1).2
  have := (hfin E).1; have := (hfin E).2
  rw [segreInvariant_eq, segreInvariant_eq, vectorBundleDegree_twist k E L,
    maxFullSubbundleDegree_twist k hfin E L hne]; ring
end SchemeTwist

section CurveSegre
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- **Upper boundedness of `fullSubbundleDegreeSet` on a curve** with DVR codimension-one stalks. -/
theorem bddAbove_fullSubbundleDegreeSet_of_isCurveOver {r : ℕ} (E : FixedRank X r) (s : ℕ) :
    BddAbove (fullSubbundleDegreeSet k E s) := by
  have := finiteDimensional_cohomology_of_isCurveOver k E.obj.obj 0
  exact bddAbove_fullSubbundleDegreeSet_of_finiteDimensional_zero k E s

/-- **Curve line-bundle twist invariance of `segreInvariant`** and shift of `δ_s` by `s * deg L`. -/
theorem segreInvariant_twist_of_isCurveOver {r : ℕ} (E : FixedRank X r) (L : InvertibleSheaf X)
    {s : ℕ} (hne : (fullSubbundleDegreeSet k E s).Nonempty) :
    (fullSubbundleDegreeSet k (E.twist L) s).Nonempty ∧
      BddAbove (fullSubbundleDegreeSet k (E.twist L) s) ∧
      maxFullSubbundleDegree k (E.twist L) s =
        maxFullSubbundleDegree k E s + (s : ℤ) * L.eulerDegree k ∧
      segreInvariant k (E.twist L) s = segreInvariant k E s := by
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  have hfin : ∀ {t : ℕ} (F : FixedRank X t),
      FiniteDimensional k (Cohomology F.obj.obj 0) ∧ FiniteDimensional k (Cohomology F.obj.obj 1) :=
    fun F ↦ ⟨finiteDimensional_cohomology_of_isCurveOver k F.obj.obj 0,
      finiteDimensional_cohomology_of_isCurveOver k F.obj.obj 1⟩
  exact ⟨fullSubbundleDegreeSet_twist k hfin E L s ▸ hne.image _,
    bddAbove_fullSubbundleDegreeSet_of_isCurveOver k (E.twist L) s,
    maxFullSubbundleDegree_twist k hfin E L hne, segreInvariant_twist k hfin E L hne⟩

/-- **Mumford semistability criterion via Segre invariants on a curve** with DVR stalks. -/
theorem isMumfordSemistable_iff_segreInvariant_nonneg {r : ℕ} (hr : 2 ≤ r) {E : FixedRank X r}
    (hE : ∀ s : ℕ, 1 ≤ s → s < r →
      (fullSubbundleDegreeSet k E s).Nonempty ∧ BddAbove (fullSubbundleDegreeSet k E s)) :
    IsMumfordSemistable k E ↔ ∀ s : ℕ, 1 ≤ s → s < r → 0 ≤ segreInvariant k E s := by
  rw [isMumfordSemistable_iff]
  refine ⟨fun ⟨_, hss⟩ s hs₁ hsr ↦ ?_, fun hseg ↦ ⟨by omega, fun s hs F i _ ↦ ?_⟩⟩
  · obtain ⟨hne, hbdd⟩ := hE s hs₁ hsr
    obtain ⟨F, i, hi, hd⟩ := (mem_fullSubbundleDegreeSet_iff k).mp (Int.csSup_mem hne hbdd)
    have hdet := hss s (by omega) F i; rw [mumfordSlopeDet_def] at hdet
    rw [segreInvariant_eq, maxFullSubbundleDegree_eq_sSup, ← hd]; linarith
  · rcases lt_or_eq_of_le (mono_rank_le i) with hsr | rfl
    · obtain ⟨_, hbdd⟩ := hE s hs hsr
      have hdeg_le : vectorBundleDegree k F ≤ maxFullSubbundleDegree k E s :=
        le_csSup hbdd ((mem_fullSubbundleDegreeSet_iff k).mpr ⟨F, i, ‹Mono i›, rfl⟩)
      have h0 := hseg s hs hsr; rw [segreInvariant_eq] at h0; rw [mumfordSlopeDet_def]; nlinarith
    · have := vectorBundleDegree_le_of_mono_of_isCurveOver k i; rw [mumfordSlopeDet_def]; nlinarith
/-- **Mumford stability criterion via Segre invariants on a curve** with DVR stalks. -/
theorem isMumfordStable_iff_segreInvariant_pos {r : ℕ} (hr : 2 ≤ r) {E : FixedRank X r}
    (hE : ∀ s : ℕ, 1 ≤ s → s < r →
      (fullSubbundleDegreeSet k E s).Nonempty ∧ BddAbove (fullSubbundleDegreeSet k E s)) :
    IsMumfordStable k E ↔ ∀ s : ℕ, 1 ≤ s → s < r → 0 < segreInvariant k E s := by
  rw [isMumfordStable_iff, isMumfordSemistable_iff_segreInvariant_nonneg k hr hE]
  refine ⟨fun ⟨_, hst⟩ s hs₁ hsr ↦ ?_, fun hpos ↦ ⟨fun s hs₁ hsr ↦ (hpos s hs₁ hsr).le,
    fun s hs hsr F i _ ↦ ?_⟩⟩
  · obtain ⟨hne, hbdd⟩ := hE s hs₁ hsr
    obtain ⟨F, i, hi, hd⟩ := (mem_fullSubbundleDegreeSet_iff k).mp (Int.csSup_mem hne hbdd)
    have hdet := hst s (by omega) hsr F i; rw [mumfordSlopeDet_def] at hdet
    rw [segreInvariant_eq, maxFullSubbundleDegree_eq_sSup, ← hd]; linarith
  · obtain ⟨_, hbdd⟩ := hE s hs hsr
    have hdeg_le : vectorBundleDegree k F ≤ maxFullSubbundleDegree k E s :=
      le_csSup hbdd ((mem_fullSubbundleDegreeSet_iff k).mpr ⟨F, i, ‹Mono i›, rfl⟩)
    have h0 := hpos s hs hsr; rw [segreInvariant_eq] at h0; rw [mumfordSlopeDet_def]; nlinarith
/-- **Mumford instability criterion via Segre invariants on a curve** with DVR stalks. -/
theorem not_isMumfordSemistable_iff_exists_segreInvariant_neg {r : ℕ} (hr : 2 ≤ r)
    {E : FixedRank X r} (hE : ∀ s : ℕ, 1 ≤ s → s < r →
      (fullSubbundleDegreeSet k E s).Nonempty ∧ BddAbove (fullSubbundleDegreeSet k E s)) :
    ¬ IsMumfordSemistable k E ↔ ∃ s : ℕ, 1 ≤ s ∧ s < r ∧ segreInvariant k E s < 0 := by
  rw [isMumfordSemistable_iff_segreInvariant_nonneg k hr hE]; push Not; rfl
/-- **Strict Mumford semistability criterion via Segre invariants on a curve** with DVR stalks. -/
theorem isMumfordSemistable_and_not_isMumfordStable_iff_segreInvariant {r : ℕ} (hr : 2 ≤ r)
    {E : FixedRank X r} (hE : ∀ s : ℕ, 1 ≤ s → s < r →
      (fullSubbundleDegreeSet k E s).Nonempty ∧ BddAbove (fullSubbundleDegreeSet k E s)) :
    (IsMumfordSemistable k E ∧ ¬ IsMumfordStable k E) ↔
      (∀ s : ℕ, 1 ≤ s → s < r → 0 ≤ segreInvariant k E s) ∧
        ∃ s : ℕ, 1 ≤ s ∧ s < r ∧ segreInvariant k E s = 0 := by
  rw [isMumfordSemistable_iff_segreInvariant_nonneg k hr hE,
    isMumfordStable_iff_segreInvariant_pos k hr hE]; push Not
  exact ⟨fun ⟨hnn, s, hs₁, hsr, hle⟩ ↦ ⟨hnn, s, hs₁, hsr, le_antisymm hle (hnn s hs₁ hsr)⟩,
    fun ⟨hnn, s, hs₁, hsr, heq⟩ ↦ ⟨hnn, s, hs₁, hsr, heq.le⟩⟩

/-- On a curve `X` over `k` with DVR codimension-one stalks,
`δ_1(L₁ ⊞ L₂) = max (deg_k L₁) (deg_k L₂)`. -/
theorem maxFullSubbundleDegree_biprodLine (L₁ L₂ : InvertibleSheaf X) :
    maxFullSubbundleDegree k (biprodLine L₁ L₂) 1 = max (L₁.eulerDegree k) (L₂.eulerDegree k) := by
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 1
  have hne := fullSubbundleDegreeSet_biprodLine_nonempty k L₁ L₂
  have hbdd := bddAbove_fullSubbundleDegreeSet_of_isCurveOver k (biprodLine L₁ L₂) 1
  let i₁ : ((InvertibleSheaf.toFixedRankOne X).obj L₁).obj.obj ⟶ (biprodLine L₁ L₂).obj.obj :=
    eqToHom ((congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X L₁)).trans
      (ObjectProperty.ιOfLE_obj_obj _ _)) ≫ Limits.biprod.inl ≫ (biprodLineObjIso L₁ L₂).inv
  let i₂ : ((InvertibleSheaf.toFixedRankOne X).obj L₂).obj.obj ⟶ (biprodLine L₁ L₂).obj.obj :=
    eqToHom ((congrArg (·.obj) (InvertibleSheaf.toFixedRankOne_obj_obj X L₂)).trans
      (ObjectProperty.ιOfLE_obj_obj _ _)) ≫ Limits.biprod.inr ≫ (biprodLineObjIso L₁ L₂).inv
  have hm₁ := (mem_fullSubbundleDegreeSet_iff k).mpr ⟨_, i₁, mono_comp _ _,
    vectorBundleDegree_toFixedRankOne_obj k L₁⟩
  have hm₂ := (mem_fullSubbundleDegreeSet_iff k).mpr ⟨_, i₂, mono_comp _ _,
    vectorBundleDegree_toFixedRankOne_obj k L₂⟩
  rw [maxFullSubbundleDegree_eq_sSup]
  refine le_antisymm (csSup_le hne fun d hd ↦ ?_) (max_le (le_csSup hbdd hm₁) (le_csSup hbdd hm₂))
  obtain ⟨F, i, _, rfl⟩ := (mem_fullSubbundleDegreeSet_iff k).mp hd
  have hi : i ≠ 0 := hom_ne_zero_of_mono Nat.zero_lt_one i
  let i' : F.obj.obj ⟶ (L₁.obj ⊞ L₂.obj) := i ≫ (biprodLineObjIso L₁ L₂).hom
  have hi' : i' ≠ 0 := fun hz ↦ hi ((cancel_mono (biprodLineObjIso L₁ L₂).hom).mp
    (by simpa [i'] using hz))
  by_cases hp₁ : i' ≫ Limits.biprod.fst = 0
  · have hp₂ : i' ≫ Limits.biprod.snd ≠ 0 := fun hp₂ ↦ hi' (Limits.biprod.hom_ext _ _
      (hp₁.trans Limits.zero_comp.symm) (hp₂.trans Limits.zero_comp.symm))
    have hdeg :=
      InvertibleSheaf.eulerDegree_le_of_hom_ne_zero k (segre_toInvertible_comp_ne_zero hp₂)
    rw [vectorBundleDegree_eq_eulerDegree_toInvertible]; exact le_max_of_le_right hdeg
  · have hdeg :=
      InvertibleSheaf.eulerDegree_le_of_hom_ne_zero k (segre_toInvertible_comp_ne_zero hp₁)
    rw [vectorBundleDegree_eq_eulerDegree_toInvertible]; exact le_max_of_le_left hdeg

/-- **Exact first Segre invariant of `L₁ ⊞ L₂` on a curve**: `s_1 = -|deg_k(L₁) - deg_k(L₂)|`. -/
theorem segreInvariant_biprodLine (L₁ L₂ : InvertibleSheaf X) :
    segreInvariant k (biprodLine L₁ L₂) 1 = -|L₁.eulerDegree k - L₂.eulerDegree k| := by
  have := relativeDimensionLE_one_of_isCurveOver k (X := X)
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 0
  have := finiteDimensional_cohomology_trivial_of_isCurveOver k (X := X) 1
  rw [segreInvariant_eq, vectorBundleDegree_biprodLine k L₁ L₂,
    maxFullSubbundleDegree_biprodLine k L₁ L₂]
  rcases le_total (L₁.eulerDegree k) (L₂.eulerDegree k) with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos (by omega)]; omega
  · rw [max_eq_left hle, abs_of_nonneg (by omega)]; omega
end CurveSegre
end FiniteLocallyFreeSheaf.FixedRank

namespace projectiveLine
open FiniteLocallyFreeSheaf.FixedRank

/-- On `projectiveLine k`, the rank-`1` subbundle degree set of `𝒪(a) ⊕ 𝒪(b)` is nonempty. -/
theorem fullSubbundleDegreeSet_biprodLine_twisting_nonempty (k : Type u) [Field k] (a b : ℤ) :
    (fullSubbundleDegreeSet k
      (biprodLine (twistingInvertibleSheaf k a) (twistingInvertibleSheaf k b)) 1).Nonempty :=
  fullSubbundleDegreeSet_biprodLine_nonempty k _ _
/-- On `projectiveLine k`, the rank-`1` subbundle degree set of `𝒪(a) ⊕ 𝒪(b)` is bounded above. -/
theorem bddAbove_fullSubbundleDegreeSet_biprodLine_twisting (k : Type u) [Field k] (a b : ℤ) :
    BddAbove (fullSubbundleDegreeSet k
      (biprodLine (twistingInvertibleSheaf k a) (twistingInvertibleSheaf k b)) 1) :=
  bddAbove_fullSubbundleDegreeSet_of_isCurveOver k _ 1

/-- **Exact maximal rank-`1` subbundle degree on `ℙ¹_k`**: `δ_1(𝒪(a) ⊕ 𝒪(b)) = max a b`. -/
@[simp, grind =] theorem maxFullSubbundleDegree_biprodLine_twisting (k : Type u) [Field k]
    (a b : ℤ) : maxFullSubbundleDegree k
      (biprodLine (twistingInvertibleSheaf k a) (twistingInvertibleSheaf k b)) 1 = max a b := by
  rw [maxFullSubbundleDegree_biprodLine, eulerDegree_twistingInvertibleSheaf,
    eulerDegree_twistingInvertibleSheaf]
/-- **Exact first Segre invariant on `ℙ¹_k`**: `s_1(𝒪(a) ⊕ 𝒪(b)) = -|a - b|`. -/
@[simp, grind =] theorem segreInvariant_biprodLine_twisting (k : Type u) [Field k] (a b : ℤ) :
    segreInvariant k
      (biprodLine (twistingInvertibleSheaf k a) (twistingInvertibleSheaf k b)) 1 = -|a - b| := by
  rw [segreInvariant_biprodLine, eulerDegree_twistingInvertibleSheaf,
    eulerDegree_twistingInvertibleSheaf]

/-- Authentic `[Nontrivial]` Segre-invariant witnesses on `projectiveLine ℚ`. -/
theorem exists_segreInvariant_witnesses :
    Nontrivial (projectiveLine ℚ) ∧
      segreInvariant ℚ (biprodLine (twistingInvertibleSheaf ℚ 0)
        (twistingInvertibleSheaf ℚ 0)) 1 = 0 ∧
      segreInvariant ℚ (biprodLine (twistingInvertibleSheaf ℚ 1)
        (twistingInvertibleSheaf ℚ (-1))) 1 = -2 :=
  ⟨exists_mumfordStability_witnesses.1, by simp, by simp⟩
end projectiveLine
end
end TauCeti.AlgebraicGeometry
