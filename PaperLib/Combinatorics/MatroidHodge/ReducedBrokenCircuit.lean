module

public import PaperLib.Combinatorics.Matroid.Truncation
public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial

import Mathlib.Data.Finset.Powerset
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Reduced Broken-Circuit Complex, Brylawski's Theorem, and Truncation Invariance

Develops Brylawski's reduced no-broken-circuit (NBC) complex `Matroid.IsReducedNBC` and proves
Brylawski's reduced characteristic coefficient theorem, purity of the reduced NBC complex, the
circuit-girth binomial characterization of reduced characteristic coefficients, and invariance of
flats, flat-lattice Möbius values, Whitney numbers, and reduced characteristic coefficients under
matroid truncation `Matroid.truncation`.

## Main declarations
- `Matroid.IsReducedNBC`, `Matroid.isReducedNBC_def`, `Matroid.isReducedNBC_iff`,
  `Matroid.IsReducedNBC.isNBC`, `Matroid.IsReducedNBC.not_mem`, `Matroid.IsReducedNBC.indep`,
  `Matroid.IsReducedNBC.subset_ground`, `Matroid.IsReducedNBC.subset`,
  `Matroid.isReducedNBC_empty`: reduced broken-circuit complex and core API.
- `Matroid.not_mem_of_isBrokenCircuit_of_isLeast`, `Matroid.isNBC_insert_isLeast_iff`,
  `Matroid.isNBC_insert_isLeast_iff_isReducedNBC`,
  `Matroid.reducedCharCoeff_eq_ncard_isReducedNBC`: Brylawski's splitting lemmas and reduced NBC
  count theorem for `Matroid.reducedCharCoeff`.
- `Matroid.exists_insert_isNBC_of_rk_lt`, `Matroid.exists_insert_isReducedNBC_of_ncard_lt`,
  `Matroid.IsReducedNBC.ncard_le_rank_sub_one`, `Matroid.maximal_isReducedNBC_iff_ncard_eq`,
  `Matroid.reducedCharCoeff_eq_choose_of_forall_isCircuit_le`: greedy extension, purity of the
  reduced NBC complex, and girth binomial formula for reduced characteristic coefficients.
- `Matroid.truncation_loopless`, `Matroid.truncation_restrict_eq_of_rk_le`,
  `Matroid.truncation_whitneySecond_eq`, `Matroid.truncation_flatMobius_bot_eq`,
  `Matroid.truncation_whitneyFirst_eq`, `Matroid.truncation_unsignedWhitneyFirst_eq`,
  `Matroid.truncation_reducedCharCoeff_eq`: truncation invariance of looplessness, low-rank
  restrictions, flat-lattice Möbius function, Whitney numbers, and reduced characteristic
  coefficients.
- `Matroid.unifOn_fin3_two_isReducedNBC_witness`: non-vacuity and non-tautology witness for
  `Matroid.IsReducedNBC` on `unifOn Set.univ 2 : Matroid (Fin 3)`.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Reduced Broken-Circuit Complex and Brylawski's Theorem -/

section ReducedBrokenCircuit

variable {α : Type*} [LinearOrder α] {M : Matroid α} {e₀ : α} {S T : Set α}

/-- A subset `S` lies in the reduced no-broken-circuit (NBC) complex of `M` relative to `e₀` if
`S` is NBC in `M` and `e₀ ∉ S`. -/
def IsReducedNBC (M : Matroid α) (e₀ : α) (S : Set α) : Prop :=
  M.IsNBC S ∧ e₀ ∉ S

/-- Unfolded definition of `Matroid.IsReducedNBC`. -/
lemma isReducedNBC_def (M : Matroid α) (e₀ : α) (S : Set α) :
    M.IsReducedNBC e₀ S ↔ M.IsNBC S ∧ e₀ ∉ S := Iff.rfl

/-- Characterization of `Matroid.IsReducedNBC` via ground containment in `M.E \ {e₀}` and absence
of broken circuits. -/
@[simp, grind =] lemma isReducedNBC_iff :
    M.IsReducedNBC e₀ S ↔ S ⊆ M.E \ {e₀} ∧ ∀ ⦃B : Set α⦄, M.IsBrokenCircuit B → ¬ B ⊆ S := by
  rw [isReducedNBC_def, isNBC_def]
  exact ⟨fun ⟨⟨hSE, hno⟩, he₀⟩ ↦ ⟨subset_sdiff_singleton hSE he₀, hno⟩,
    fun ⟨hSE, hno⟩ ↦ ⟨⟨hSE.trans sdiff_subset, hno⟩, fun h ↦ (hSE h).2 rfl⟩⟩

/-- Every reduced NBC subset is an NBC subset. -/
lemma IsReducedNBC.isNBC (hS : M.IsReducedNBC e₀ S) : M.IsNBC S := hS.1

/-- The distinguished element `e₀` does not belong to a reduced NBC subset. -/
lemma IsReducedNBC.not_mem (hS : M.IsReducedNBC e₀ S) : e₀ ∉ S := hS.2

/-- Every reduced NBC subset of a finitary matroid `M` is independent in `M`. -/
theorem IsReducedNBC.indep [Finitary M] (hS : M.IsReducedNBC e₀ S) : M.Indep S := hS.1.indep

/-- Every reduced NBC subset is contained in `M.E \ {e₀}`. -/
lemma IsReducedNBC.subset_ground (hS : M.IsReducedNBC e₀ S) : S ⊆ M.E \ {e₀} :=
  subset_sdiff_singleton hS.1.subset_ground hS.2

/-- Downward hereditary closure of `Matroid.IsReducedNBC`. -/
lemma IsReducedNBC.subset (hT : M.IsReducedNBC e₀ T) (hST : S ⊆ T) : M.IsReducedNBC e₀ S :=
  ⟨hT.1.subset hST, fun h ↦ hT.2 (hST h)⟩

/-- In a loopless matroid `M`, the empty set belongs to the reduced NBC complex. -/
lemma isReducedNBC_empty [M.Loopless] : M.IsReducedNBC e₀ ∅ :=
  ⟨isNBC_empty_iff_loopless.mpr ‹M.Loopless›, notMem_empty e₀⟩

/-- No broken circuit of `M` contains the minimum element `e₀` of `M.E`. -/
theorem not_mem_of_isBrokenCircuit_of_isLeast (he₀ : IsLeast M.E e₀) {B : Set α}
    (hB : M.IsBrokenCircuit B) : e₀ ∉ B := by
  obtain ⟨C, m, hC, hm, rfl⟩ := hB
  rintro ⟨heC, hene⟩
  exact hene (le_antisymm (he₀.2 (hC.subset_ground hm.1)) (hm.2 heC))

/-- For `e₀ = min M.E` and `S ⊆ M.E \ {e₀}`, inserting `e₀` preserves the NBC property. -/
theorem isNBC_insert_isLeast_iff (he₀ : IsLeast M.E e₀) (hS : S ⊆ M.E \ {e₀}) :
    M.IsNBC (insert e₀ S) ↔ M.IsNBC S := by
  refine ⟨fun h ↦ h.subset (subset_insert e₀ S), fun h ↦ ?_⟩
  refine ⟨insert_subset he₀.1 (hS.trans sdiff_subset), fun B hB hBins ↦ ?_⟩
  have heB : e₀ ∉ B := not_mem_of_isBrokenCircuit_of_isLeast he₀ hB
  exact h.2 hB fun x hxB ↦ (hBins hxB).resolve_left fun hxeq ↦ heB (hxeq ▸ hxB)

/-- For `e₀ = min M.E` and `e₀ ∉ S`, `insert e₀ S` is NBC iff `S` is reduced NBC. -/
theorem isNBC_insert_isLeast_iff_isReducedNBC (he₀ : IsLeast M.E e₀) (heS : e₀ ∉ S) :
    M.IsNBC (insert e₀ S) ↔ M.IsReducedNBC e₀ S := by
  refine ⟨fun h ↦ ⟨h.subset (subset_insert e₀ S), heS⟩, fun h ↦ ?_⟩
  exact (isNBC_insert_isLeast_iff he₀ h.subset_ground).mpr h.isNBC

private lemma rank_pos_of_isLeast [RankFinite M] [M.Loopless] (he₀ : IsLeast M.E e₀) :
    1 ≤ M.rank := by
  have hind : M.Indep {e₀} := indep_singleton.mpr (M.isNonloop_of_loopless he₀.1)
  have hle : M.rk {e₀} ≤ M.rank := M.rk_le_rank {e₀}
  rw [hind.rk_eq_ncard, ncard_singleton] at hle
  exact hle

/-- **Brylawski's Reduced NBC Theorem**: for a finite loopless linearly ordered matroid `M` with
minimum ground element `e₀`, the `k`-th unsigned reduced characteristic coefficient `μ^k(M)` counts
the `k`-element sets in the reduced NBC complex relative to `e₀` (`k < M.rank`). -/
theorem reducedCharCoeff_eq_ncard_isReducedNBC (M : Matroid α) [M.Finite] [M.Loopless]
    (he₀ : IsLeast M.E e₀) {k : ℕ} (hk : k < M.rank) :
    M.reducedCharCoeff k = ({S : Set α | M.IsReducedNBC e₀ S ∧ S.ncard = k}.ncard : ℤ) := by
  have hr1 : 1 ≤ M.rank := rank_pos_of_isLeast he₀
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr1
  induction k with
  | zero =>
    rw [reducedCharCoeff_zero M hr1]
    have hset : {S : Set α | M.IsReducedNBC e₀ S ∧ S.ncard = 0} = {∅} := by
      ext S
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨hS, h0⟩ ↦ (ncard_eq_zero (M.set_finite S hS.isNBC.subset_ground)).mp h0,
        fun h ↦ h ▸ ⟨isReducedNBC_empty, ncard_empty α⟩⟩
    rw [hset, ncard_singleton, Nat.cast_one]
  | succ m ih =>
    have hm : m < M.rank := by omega
    have hrec := unsignedWhitneyFirst_eq_add_reducedCharCoeff M hd (k := m + 1)
      (Nat.succ_pos m) (by omega)
    rw [Nat.add_sub_cancel, unsignedWhitneyFirst_eq_ncard_isNBC M (by omega), ih hm] at hrec
    let A : Set (Set α) := {S : Set α | M.IsReducedNBC e₀ S ∧ S.ncard = m + 1}
    let B : Set (Set α) := {S : Set α | M.IsReducedNBC e₀ S ∧ S.ncard = m}
    have hfinA : A.Finite := M.ground_finite.powerset.subset fun _ h ↦ h.1.isNBC.subset_ground
    have hfinB : B.Finite := M.ground_finite.powerset.subset fun _ h ↦ h.1.isNBC.subset_ground
    have hpart : {I : Set α | M.IsNBC I ∧ I.ncard = m + 1} = A ∪ insert e₀ '' B := by
      ext I
      simp only [mem_ofPred_eq, mem_union, mem_image, A, B]
      by_cases heI : e₀ ∈ I
      · have hins : insert e₀ (I \ {e₀}) = I := by
          rw [insert_sdiff_singleton, insert_eq_of_mem heI]
        refine ⟨fun ⟨hI, hcard⟩ ↦ Or.inr ⟨I \ {e₀}, ⟨⟨hI.subset sdiff_subset, fun h ↦ h.2 rfl⟩,
          ?_⟩, hins⟩, ?_⟩
        · have h1 := ncard_sdiff_singleton_add_one heI (M.set_finite I hI.subset_ground)
          omega
        · rintro (⟨hR, _⟩ | ⟨S, ⟨hS, hSc⟩, rfl⟩)
          · exact (hR.not_mem heI).elim
          · exact ⟨(isNBC_insert_isLeast_iff_isReducedNBC he₀ hS.not_mem).mpr hS, by
              rw [ncard_insert_of_notMem hS.not_mem (M.set_finite S hS.isNBC.subset_ground), hSc]⟩
      · refine ⟨fun ⟨hI, hcard⟩ ↦ Or.inl ⟨⟨hI, heI⟩, hcard⟩, ?_⟩
        rintro (⟨hR, hcard⟩ | ⟨S, _, rfl⟩)
        · exact ⟨hR.isNBC, hcard⟩
        · exact (heI (mem_insert e₀ S)).elim
    have hdisj : Disjoint A (insert e₀ '' B) :=
      disjoint_iff_forall_ne.mpr fun X hX _ ⟨S, _, hS⟩ hEq ↦
        hX.1.not_mem (hEq ▸ hS ▸ mem_insert e₀ S)
    have hinj : InjOn (insert e₀) B := fun S₁ hS₁ S₂ hS₂ hEq ↦ by
      simpa [insert_sdiff_self_of_notMem hS₁.1.not_mem,
        insert_sdiff_self_of_notMem hS₂.1.not_mem] using congrArg (· \ {e₀}) hEq
    have hcard_eq : {I : Set α | M.IsNBC I ∧ I.ncard = m + 1}.ncard = A.ncard + B.ncard := by
      rw [hpart, ncard_union_eq hdisj hfinA (hfinB.image _), hinj.bijOn_image.ncard_eq]
    rw [hcard_eq, Nat.cast_add] at hrec
    linarith

/-- Greedy NBC extension: if `S` is NBC in a finite linearly ordered matroid `M` and
`M.rk S < M.rank`, then inserting the least element outside `M.closure S` preserves `IsNBC`. -/
theorem exists_insert_isNBC_of_rk_lt (M : Matroid α) [M.Finite]
    (hS : M.IsNBC S) (hrk : M.rk S < M.rank) :
    ∃ x ∈ M.E \ S, M.IsNBC (insert x S) := by
  classical
  have hne : (M.E \ M.closure S).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hcl : M.closure S = M.E := Subset.antisymm (M.closure_subset_ground S) hemp
    have hr : M.rk S = M.rank := by rw [← rk_closure_eq, hcl, rk_ground]
    omega
  have hfin : (M.E \ M.closure S).Finite := M.ground_finite.sdiff
  let x : α := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)
  have hx_least : IsLeast (M.E \ M.closure S) x := by
    simpa [hfin.coe_toFinset] using Finset.isLeast_min' hfin.toFinset
      (hfin.toFinset_nonempty.mpr hne)
  have hxE : x ∈ M.E := hx_least.1.1
  have hxcl : x ∉ M.closure S := hx_least.1.2
  have hxS : x ∉ S := fun h ↦ hxcl (M.subset_closure S hS.subset_ground h)
  refine ⟨x, ⟨hxE, hxS⟩, insert_subset hxE hS.subset_ground, ?_⟩
  rintro _ ⟨C, y, hC, hy, rfl⟩ hsub
  by_cases hxB : x ∈ C \ {y}
  · have hyx : y < x := lt_of_le_of_ne (hy.2 hxB.1) (Ne.symm hxB.2)
    have hycl : y ∈ M.closure S := by
      by_contra hy_ncl
      exact hyx.not_ge (hx_least.2 ⟨hC.subset_ground hy.1, hy_ncl⟩)
    have hCx_sub : C \ {x} ⊆ M.closure S := fun z ⟨hzC, hzx⟩ ↦ by
      rcases eq_or_ne z y with rfl | hzy
      · exact hycl
      · have hzS : z ∈ S := (hsub ⟨hzC, hzy⟩).resolve_left hzx
        exact M.subset_closure S hS.subset_ground hzS
    have hx_in : x ∈ M.closure (C \ {x}) := hC.mem_closure_sdiff_singleton_of_mem hxB.1
    exact hxcl (M.closure_closure S ▸ M.closure_subset_closure hCx_sub hx_in)
  · exact hS.2 ⟨C, y, hC, hy, rfl⟩ fun z hzB ↦
      (hsub hzB).resolve_left fun hzx ↦ hxB (hzx ▸ hzB)

/-- Every reduced NBC set in a finite linearly ordered matroid has cardinality at most
`M.rank - 1`. -/
theorem IsReducedNBC.ncard_le_rank_sub_one [M.Finite] (he₀ : IsLeast M.E e₀)
    (hS : M.IsReducedNBC e₀ S) : S.ncard ≤ M.rank - 1 := by
  have hins : M.IsNBC (insert e₀ S) :=
    (isNBC_insert_isLeast_iff_isReducedNBC he₀ hS.not_mem).mpr hS
  have hle : (insert e₀ S).ncard ≤ M.rank := hins.indep.rk_eq_ncard ▸ M.rk_le_rank (insert e₀ S)
  rw [ncard_insert_of_notMem hS.not_mem (M.set_finite S hS.isNBC.subset_ground)] at hle
  omega

/-- Reduced NBC extension: any reduced NBC set of size `< M.rank - 1` extends by an element of
`M.E \ insert e₀ S` inside `IsReducedNBC e₀`. -/
theorem exists_insert_isReducedNBC_of_ncard_lt (M : Matroid α) [M.Finite]
    (he₀ : IsLeast M.E e₀) (hS : M.IsReducedNBC e₀ S) (hcard : S.ncard < M.rank - 1) :
    ∃ x ∈ M.E \ insert e₀ S, M.IsReducedNBC e₀ (insert x S) := by
  have hins : M.IsNBC (insert e₀ S) :=
    (isNBC_insert_isLeast_iff_isReducedNBC he₀ hS.not_mem).mpr hS
  have hrk : M.rk (insert e₀ S) < M.rank := by
    rw [hins.indep.rk_eq_ncard,
      ncard_insert_of_notMem hS.not_mem (M.set_finite S hS.isNBC.subset_ground)]
    omega
  obtain ⟨x, ⟨hxE, hx_not_ins⟩, hxNBC⟩ := exists_insert_isNBC_of_rk_lt M hins hrk
  have hxe₀ : x ≠ e₀ := fun h ↦ hx_not_ins (h ▸ mem_insert e₀ S)
  have hsub : insert x S ⊆ insert x (insert e₀ S) :=
    insert_subset_insert (subset_insert e₀ S)
  exact ⟨x, ⟨hxE, hx_not_ins⟩, hxNBC.subset hsub,
    fun h ↦ (mem_insert_iff.mp h).elim hxe₀.symm hS.not_mem⟩

/-- **Brylawski's Facet Purity Theorem**: the reduced NBC complex of a finite linearly
ordered matroid `M` with minimum ground element `e₀` is pure of dimension `M.rank - 1`. -/
theorem maximal_isReducedNBC_iff_ncard_eq (M : Matroid α) [M.Finite]
    (he₀ : IsLeast M.E e₀) (S : Set α) :
    Maximal (M.IsReducedNBC e₀) S ↔ M.IsReducedNBC e₀ S ∧ S.ncard = M.rank - 1 := by
  constructor
  · intro hmax
    have hS : M.IsReducedNBC e₀ S := hmax.prop
    refine ⟨hS, le_antisymm (hS.ncard_le_rank_sub_one he₀) ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨x, ⟨_, hx_not_ins⟩, hxRed⟩ :=
      exists_insert_isReducedNBC_of_ncard_lt M he₀ hS hlt
    have hxS : x ∉ S := fun h ↦ hx_not_ins (mem_insert_of_mem e₀ h)
    exact hxS (hmax.le_of_ge hxRed (subset_insert x S) (mem_insert x S))
  · rintro ⟨hS, hcard⟩
    refine ⟨hS, fun T hT hST ↦ ?_⟩
    have hTle : T.ncard ≤ M.rank - 1 := hT.ncard_le_rank_sub_one he₀
    have hEq : S = T := eq_of_subset_of_ncard_le hST (by omega)
      (M.set_finite T hT.isNBC.subset_ground)
    exact hEq ▸ Subset.rfl

end ReducedBrokenCircuit

/-! ### 2. Circuit-Girth Binomial Formula for Reduced Characteristic Coefficients -/

section GirthFormula

variable {α : Type*} {M : Matroid α}

/-- If every circuit of a finite loopless matroid `M` has cardinality at least `m`, then for every
`j < M.rank` with `j + 1 < m`, `M.reducedCharCoeff j = ((M.E.ncard - 1).choose j : ℤ)`. -/
theorem reducedCharCoeff_eq_choose_of_forall_isCircuit_le (M : Matroid α) [M.Finite] [M.Loopless]
    {m j : ℕ} (hm : ∀ C : Set α, M.IsCircuit C → m ≤ C.ncard)
    (hj : j < M.rank) (hjm : j + 1 < m) :
    M.reducedCharCoeff j = ((M.E.ncard - 1).choose j : ℤ) := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  have hne : M.E.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hr0 : M.rank = 0 := by rw [← rk_ground, hemp, rk_empty]
    omega
  let e₀ : α := M.ground_finite.toFinset.min' (M.ground_finite.toFinset_nonempty.mpr hne)
  have he₀ : IsLeast M.E e₀ := by
    simpa [M.ground_finite.coe_toFinset] using
      Finset.isLeast_min' M.ground_finite.toFinset (M.ground_finite.toFinset_nonempty.mpr hne)
  rw [reducedCharCoeff_eq_ncard_isReducedNBC M he₀ hj]
  have hfin : (M.E \ {e₀}).Finite := M.ground_finite.sdiff
  have hcard_diff : hfin.toFinset.card = M.E.ncard - 1 := by
    have h1 := ncard_sdiff_singleton_add_one he₀.1 M.ground_finite
    rw [← ncard_eq_toFinset_card _ hfin]
    omega
  have hset : {S : Set α | M.IsReducedNBC e₀ S ∧ S.ncard = j} =
      (fun s : Finset α ↦ (s : Set α)) '' ((hfin.toFinset.powersetCard j : Finset (Finset α)) :
        Set (Finset α)) := by
    ext S
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hS, hSc⟩
      have hSfin : S.Finite := M.set_finite S hS.isNBC.subset_ground
      refine ⟨hSfin.toFinset, ⟨fun x hx ↦ hfin.mem_toFinset.mpr
          (hS.subset_ground (hSfin.mem_toFinset.mp hx)),
        by rw [← ncard_eq_toFinset_card S hSfin, hSc]⟩, hSfin.coe_toFinset⟩
    · rintro ⟨s, ⟨hs, hsc⟩, rfl⟩
      refine ⟨isReducedNBC_iff.mpr ⟨fun x hx ↦ hfin.mem_toFinset.mp (hs hx), ?_⟩,
        by rw [ncard_coe_finset, hsc]⟩
      rintro _ ⟨C, c, hC, hc, rfl⟩ hsub
      have hC_ge : m ≤ C.ncard := hm C hC
      have hB_card : (C \ {c}).ncard + 1 = C.ncard :=
        ncard_sdiff_singleton_add_one hc.1 hC.finite
      have hle : (C \ {c}).ncard ≤ (s : Set α).ncard := ncard_le_ncard hsub (Finset.finite_toSet s)
      rw [ncard_coe_finset, hsc] at hle
      omega
  rw [hset, ncard_image_of_injective _ (fun _ _ h ↦ Finset.coe_inj.mp h), ncard_coe_finset,
    Finset.card_powersetCard, hcard_diff]

end GirthFormula

/-! ### 3. Truncation Invariance of Flats, Möbius Function, Whitney Numbers, and `μ^k` -/

section TruncationInvariance

variable {α : Type*} {M : Matroid α}

private lemma isFlat_of_truncation_isFlat (M : Matroid α) [RankFinite M] {s : ℕ}
    {F : Set α} (hF : (M.truncation s).IsFlat F) : M.IsFlat F := by
  rcases (truncation_isFlat_iff M s).mp hF with rfl | ⟨hf, _⟩
  · exact M.ground_isFlat
  · exact hf

/-- Truncating a loopless matroid to any rank `s ≥ 1` yields a loopless matroid. -/
theorem truncation_loopless (M : Matroid α) [M.Loopless] {s : ℕ} (hs : 1 ≤ s) :
    (M.truncation s).Loopless :=
  loopless_iff_forall_isNonloop.mpr fun e he ↦
    indep_singleton.mp <| truncation_indep_iff.mpr
      ⟨indep_singleton.mpr (M.isNonloop_of_loopless he),
        by rw [encard_singleton]; exact Nat.cast_le.mpr hs⟩

/-- On any subset `X` of rank at most `s`, restricting `M.truncation s` to `X` agrees with
`M ↾ X`. -/
theorem truncation_restrict_eq_of_rk_le (M : Matroid α) [RankFinite M] {s : ℕ} {X : Set α}
    (hX : M.rk X ≤ s) : (M.truncation s) ↾ X = M ↾ X := by
  rw [truncation_restrict]
  refine (M ↾ X).truncation_eq_self ?_
  rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl]
  exact hX

private lemma truncation_flat_bijOn_rk (M : Matroid α) [RankFinite M] {s k : ℕ} (hk : k < s) :
    BijOn (fun F : (M.truncation s).Flat ↦ (⟨(F : Set α), isFlat_of_truncation_isFlat M F.isFlat⟩ :
        M.Flat))
      {F : (M.truncation s).Flat | (M.truncation s).rk (F : Set α) = k}
      {G : M.Flat | M.rk (G : Set α) = k} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    have hrk : (M.truncation s).rk (F : Set α) = k := hF
    rw [truncation_rk_eq] at hrk
    change M.rk (F : Set α) = k
    omega
  · intro F₁ _ F₂ _ hEq
    exact SetLike.coe_injective (congrArg (fun X : M.Flat ↦ (X : Set α)) hEq)
  · intro G hG
    have hGrk : M.rk (G : Set α) = k := hG
    have hTflat : (M.truncation s).IsFlat (G : Set α) :=
      (truncation_isFlat_iff M s).mpr (Or.inr ⟨G.isFlat, hGrk ▸ hk⟩)
    refine ⟨⟨G, hTflat⟩, ?_, SetLike.coe_injective rfl⟩
    change (M.truncation s).rk (G : Set α) = k
    rw [truncation_rk_eq, hGrk, min_eq_left hk.le]

/-- For every `k < s`, the `k`-th Whitney number of the second kind is invariant under
rank-`s` truncation. -/
theorem truncation_whitneySecond_eq (M : Matroid α) [RankFinite M] {s k : ℕ} (hk : k < s) :
    (M.truncation s).whitneySecond k = M.whitneySecond k :=
  (truncation_flat_bijOn_rk M hk).ncard_eq

private lemma truncation_bot_flat_coe (M : Matroid α) [RankFinite M] {s : ℕ} (hs : 1 ≤ s) :
    (((⊥ : (M.truncation s).Flat) : Set α)) = ((⊥ : M.Flat) : Set α) := by
  have h0 : M.rk ((⊥ : M.Flat) : Set α) = 0 := by rw [Flat.coe_bot, loops, rk_closure_eq, rk_empty]
  have hTbot : (M.truncation s).IsFlat ((⊥ : M.Flat) : Set α) :=
    (truncation_isFlat_iff M s).mpr (Or.inr ⟨(⊥ : M.Flat).isFlat, by omega⟩)
  have hle1 : (((⊥ : (M.truncation s).Flat) : Set α)) ⊆ ((⊥ : M.Flat) : Set α) :=
    (bot_le : (⊥ : (M.truncation s).Flat) ≤ ⟨(⊥ : M.Flat), hTbot⟩)
  have hMflat : M.IsFlat (((⊥ : (M.truncation s).Flat) : Set α)) :=
    isFlat_of_truncation_isFlat M (⊥ : (M.truncation s).Flat).isFlat
  have hle2 : ((⊥ : M.Flat) : Set α) ⊆ (((⊥ : (M.truncation s).Flat) : Set α)) :=
    (bot_le : (⊥ : M.Flat) ≤ ⟨(⊥ : (M.truncation s).Flat), hMflat⟩)
  exact Subset.antisymm hle1 hle2

private lemma flatMobius_eq_mu_local (N : Matroid α) [N.Finite] [DecidableEq N.Flat]
    (G F : N.Flat) : N.flatMobius G F = IncidenceAlgebra.mu ℤ G F := by
  have hd : Classical.decEq N.Flat = ‹DecidableEq N.Flat› := Subsingleton.elim _ _
  rw [flatMobius_def]
  change @IncidenceAlgebra.mu ℤ N.Flat _ _ _ _ (Classical.decEq N.Flat) G F = _
  rw [hd]

private lemma mu_subtype_Iic {β : Type*} [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    {u : β} [DecidablePred (· ∈ Set.Iic u)] (x y : Set.Iic u) :
    IncidenceAlgebra.mu ℤ x y = IncidenceAlgebra.mu ℤ x.1 y.1 := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy,
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hxy (Subtype.ext h))]
      exact congrArg Neg.neg <| Finset.sum_bij (fun z _ ↦ z.1)
        (fun _ hz ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hz).1, (Finset.mem_Ico.mp hz).2⟩)
        (fun _ _ _ _ ↦ Subtype.ext)
        (fun w hw ↦ let ⟨hxw, hwy⟩ := Finset.mem_Ico.mp hw
          ⟨⟨w, hwy.le.trans y.2⟩, Finset.mem_Ico.mpr ⟨hxw, hwy⟩, rfl⟩)
        fun z hz ↦ let ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
          ih _ (hn ▸ Finset.card_lt_card (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le)
            le_rfl hzy)) z rfl

/-- For any flat `F` of a finite matroid `M` with `M.rk F < s`, the flat-lattice Möbius value
`μ(⊥, F)` is unchanged under rank-`s` truncation. -/
theorem truncation_flatMobius_bot_eq (M : Matroid α) [M.Finite] {s : ℕ}
    (F : M.Flat) (hF : M.rk (F : Set α) < s) :
    (M.truncation s).flatMobius ⊥
        ⟨(F : Set α), (truncation_isFlat_iff M s).mpr (Or.inr ⟨F.isFlat, hF⟩)⟩ =
      M.flatMobius ⊥ F := by
  classical
  let FT : (M.truncation s).Flat :=
    ⟨(F : Set α), (truncation_isFlat_iff M s).mpr (Or.inr ⟨F.isFlat, hF⟩)⟩
  let e : Set.Iic F ≃o Set.Iic FT :=
    { toFun := fun G ↦
        ⟨⟨(G.1 : Set α), (truncation_isFlat_iff M s).mpr
            (Or.inr ⟨G.1.isFlat, (M.rk_mono G.2).trans_lt hF⟩)⟩, G.2⟩
      invFun := fun H ↦ ⟨⟨(H.1 : Set α), isFlat_of_truncation_isFlat M H.1.isFlat⟩, H.2⟩
      left_inv := fun _ ↦ Subtype.ext (SetLike.coe_injective rfl)
      right_inv := fun _ ↦ Subtype.ext (SetLike.coe_injective rfl)
      map_rel_iff' := Iff.rfl }
  have hbot_eq : e ⟨⊥, (bot_le : (⊥ : M.Flat) ≤ F)⟩ =
      ⟨⊥, (bot_le : (⊥ : (M.truncation s).Flat) ≤ FT)⟩ := by
    refine Subtype.ext (SetLike.coe_injective ?_)
    exact (truncation_bot_flat_coe M (by omega)).symm
  have htop_eq : e ⟨F, (le_rfl : F ≤ F)⟩ = ⟨FT, (le_rfl : FT ≤ FT)⟩ :=
    Subtype.ext (SetLike.coe_injective rfl)
  rw [flatMobius_eq_mu_local (M.truncation s) ⊥ FT, flatMobius_eq_mu_local M ⊥ F,
    ← mu_subtype_Iic (⟨⊥, (bot_le : (⊥ : M.Flat) ≤ F)⟩ : Set.Iic F) ⟨F, (le_rfl : F ≤ F)⟩,
    ← OrderIso.mu_map e ⟨⊥, (bot_le : (⊥ : M.Flat) ≤ F)⟩ ⟨F, (le_rfl : F ≤ F)⟩,
    hbot_eq, htop_eq,
    mu_subtype_Iic (⟨⊥, (bot_le : (⊥ : (M.truncation s).Flat) ≤ FT)⟩ : Set.Iic FT)
      ⟨FT, (le_rfl : FT ≤ FT)⟩]

/-- For every `k < s`, the `k`-th signed Whitney number of the first kind is invariant under
rank-`s` truncation. -/
theorem truncation_whitneyFirst_eq (M : Matroid α) [M.Finite] {s k : ℕ} (hk : k < s) :
    (M.truncation s).whitneyFirst k = M.whitneyFirst k := by
  rw [whitneyFirst_def, whitneyFirst_def]
  refine finsum_mem_eq_of_bijOn
    (fun F : (M.truncation s).Flat ↦ (⟨(F : Set α), isFlat_of_truncation_isFlat M F.isFlat⟩ :
      M.Flat))
    (truncation_flat_bijOn_rk M hk) fun F hF ↦ ?_
  have hrk : (M.truncation s).rk (F : Set α) = k := hF
  rw [truncation_rk_eq] at hrk
  have hlt : M.rk (F : Set α) < s := by omega
  have hEq := truncation_flatMobius_bot_eq M
    (⟨(F : Set α), isFlat_of_truncation_isFlat M F.isFlat⟩ : M.Flat) hlt
  have hF_eq : (⟨(F : Set α), (truncation_isFlat_iff M s).mpr
      (Or.inr ⟨isFlat_of_truncation_isFlat M F.isFlat, hlt⟩)⟩ : (M.truncation s).Flat) = F :=
    SetLike.coe_injective rfl
  exact (congrArg ((M.truncation s).flatMobius ⊥) hF_eq.symm).trans hEq

/-- For every `k < s`, the `k`-th unsigned Whitney number of the first kind is invariant under
rank-`s` truncation. -/
theorem truncation_unsignedWhitneyFirst_eq (M : Matroid α) [M.Finite] {s k : ℕ} (hk : k < s) :
    (M.truncation s).unsignedWhitneyFirst k = M.unsignedWhitneyFirst k := by
  rw [unsignedWhitneyFirst_def, unsignedWhitneyFirst_def, truncation_whitneyFirst_eq M hk]

/-- For every `k < s`, the `k`-th unsigned reduced characteristic coefficient `μ^k` of a finite
loopless matroid `M` is invariant under rank-`s` truncation. -/
theorem truncation_reducedCharCoeff_eq (M : Matroid α) [M.Finite] [M.Loopless] {s k : ℕ}
    (hk : k < s) : (M.truncation s).reducedCharCoeff k = M.reducedCharCoeff k := by
  rcases le_or_gt M.rank s with hrs | hsr
  · rw [truncation_eq_self M hrs]
  · have hs1 : 1 ≤ s := by omega
    have _ : (M.truncation s).Loopless := truncation_loopless M hs1
    have hrT : (M.truncation s).rank = s := by
      rw [truncation_rank_eq, min_eq_right hsr.le]
    obtain ⟨dT, hdT⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ (M.truncation s).rank by omega)
    obtain ⟨dM, hdM⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ M.rank by omega)
    induction k with
    | zero =>
      rw [reducedCharCoeff_zero (M.truncation s) (by omega), reducedCharCoeff_zero M (by omega)]
    | succ m ih =>
      have hrecT := unsignedWhitneyFirst_eq_add_reducedCharCoeff (M.truncation s) hdT
        (k := m + 1) (Nat.succ_pos m) (by omega)
      have hrecM := unsignedWhitneyFirst_eq_add_reducedCharCoeff M hdM
        (k := m + 1) (Nat.succ_pos m) (by omega)
      rw [Nat.add_sub_cancel] at hrecT hrecM
      have hw := truncation_unsignedWhitneyFirst_eq M hk
      have ihm := ih (by omega)
      linarith

end TruncationInvariance

/-! ### 4. Non-Vacuity and Non-Tautology Witness for `IsReducedNBC` -/

section Witness

/-- Concrete non-vacuity and non-tautology witness for `Matroid.IsReducedNBC` on the uniform
matroid `U_{2, 3}` (`unifOn Set.univ 2 : Matroid (Fin 3)`): `{1}` is a maximal reduced NBC set
relative to `0 = min Set.univ`, `{1, 2}` is not reduced NBC (since `{1, 2}` is a broken circuit),
and `reducedCharCoeff 1 = 2`. -/
theorem unifOn_fin3_two_isReducedNBC_witness :
    let M : Matroid (Fin 3) := unifOn (Set.univ : Set (Fin 3)) 2
    Nontrivial (Fin 3) ∧
      M.IsReducedNBC 0 ({1} : Set (Fin 3)) ∧
      Maximal (M.IsReducedNBC 0) ({1} : Set (Fin 3)) ∧
      ¬ M.IsReducedNBC 0 ({1, 2} : Set (Fin 3)) ∧
      M.reducedCharCoeff 1 = 2 := by
  intro M
  have hMfin : M.Finite := ⟨Set.finite_univ⟩
  have hMloop : M.Loopless := loopless_iff_forall_isNonloop.mpr fun x _ ↦
    indep_singleton.mp (unifOn_indep_iff.mpr ⟨subset_univ _, by simp⟩)
  have he₀ : IsLeast M.E (0 : Fin 3) := ⟨mem_univ 0, fun x _ ↦ Fin.zero_le x⟩
  have hMrank : M.rank = 2 := by
    rw [← rk_ground, unifOn_ground, unifOn_rk_eq finite_univ, inter_self, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hC : M.IsCircuit (Set.univ : Set (Fin 3)) := by
    rw [unifOn_isCircuit_iff]
    refine ⟨Subset.rfl, ?_⟩
    rw [encard_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hBC : M.IsBrokenCircuit ({1, 2} : Set (Fin 3)) := by
    refine ⟨Set.univ, 0, hC, he₀, ?_⟩
    ext x
    fin_cases x <;> simp
  have h1 : M.IsReducedNBC 0 ({1} : Set (Fin 3)) := by
    refine isReducedNBC_iff.mpr ⟨?_, ?_⟩
    · intro x hx
      rw [mem_singleton_iff.mp hx]
      exact ⟨mem_univ 1, by decide⟩
    · rintro _ ⟨C, c, hCi, hc, rfl⟩ hsub
      have hcard : C.encard = 3 := (unifOn_isCircuit_iff.mp hCi).2
      have hCn : C.ncard = 3 := by
        rw [← (Set.toFinite C).cast_ncard_eq] at hcard
        exact_mod_cast hcard
      have hBn : (C \ {c}).ncard + 1 = C.ncard :=
        ncard_sdiff_singleton_add_one hc.1 (Set.toFinite C)
      have hle : (C \ {c}).ncard ≤ ({1} : Set (Fin 3)).ncard :=
        ncard_le_ncard hsub (finite_singleton 1)
      rw [ncard_singleton] at hle
      omega
  have hmax : Maximal (M.IsReducedNBC 0) ({1} : Set (Fin 3)) :=
    (maximal_isReducedNBC_iff_ncard_eq M he₀ {1}).mpr ⟨h1, by rw [ncard_singleton, hMrank]⟩
  have hnot : ¬ M.IsReducedNBC 0 ({1, 2} : Set (Fin 3)) := fun h ↦ h.1.2 hBC Subset.rfl
  have hmu1 : M.reducedCharCoeff 1 = 2 := by
    have hcirc : ∀ C : Set (Fin 3), M.IsCircuit C → 3 ≤ C.ncard := fun C hCi ↦ by
      have hcard : C.encard = 3 := (unifOn_isCircuit_iff.mp hCi).2
      rw [← (Set.toFinite C).cast_ncard_eq] at hcard
      have : C.ncard = 3 := by exact_mod_cast hcard
      omega
    have hEq := reducedCharCoeff_eq_choose_of_forall_isCircuit_le M hcirc (j := 1) (by omega)
      (by decide)
    have hEn : M.E.ncard = 3 := by
      change (Set.univ : Set (Fin 3)).ncard = 3
      rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hEn] at hEq
    exact hEq
  exact ⟨inferInstance, h1, hmax, hnot, hmu1⟩

end Witness

end Matroid
