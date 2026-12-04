module

public import PaperLib.RingTheory.MvPolynomial.SpechtIdeal.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Monomial Support of Specht Polynomials and the Room Criterion

Over a nontrivial commutative ring `R`, `n : ℕ`, and a partition `μ : n.Partition`, this module
characterizes the monomial support of every Specht polynomial
`PaperLib.MvPolynomial.spechtPoly R μ T` and establishes the room criterion for containment of
`PaperLib.MvPolynomial.spechtIdeal R μ` in an `Equiv.Perm (Fin n)`-orbit monomial ideal or any
`rename`-invariant ideal containing a monomial.

## Main declarations

- `PaperLib.MvPolynomial.SpechtRoomCondition`, `PaperLib.MvPolynomial.spechtRoomCondition_def`,
  `PaperLib.MvPolynomial.spechtRoomCondition_iff`,
  `PaperLib.MvPolynomial.instDecidableSpechtRoomCondition`,
  `PaperLib.MvPolynomial.spechtRoomCondition_comp_equiv`,
  `PaperLib.MvPolynomial.spechtRoomCondition_mapDomain_perm`: the room condition comparing
  upper-level exceedance counts of an exponent vector against row-tail cell counts of
  `YoungDiagram.ofPartition μ`.
- `PaperLib.MvPolynomial.mem_support_spechtPoly_iff`,
  `PaperLib.MvPolynomial.coeff_spechtPoly_eq_sign_of_mem_support`,
  `PaperLib.MvPolynomial.coeff_spechtPoly_of_mem_support`,
  `PaperLib.MvPolynomial.card_filter_le_of_mem_support_spechtPoly`: exact columnwise-bijection
  support characterization, `±1` coefficients, and exact exceedance counts for `spechtPoly R μ T`.
- `PaperLib.MvPolynomial.rowExponent`, `PaperLib.MvPolynomial.coeff_spechtPoly_rowExponent`,
  `PaperLib.MvPolynomial.rowExponent_mem_support_spechtPoly`: the canonical row-index exponent
  vector in the support of `spechtPoly R μ T` with coefficient `1`.
- `PaperLib.MvPolynomial.exists_perm_comp_le_iff_card_filter_le`: equivalence between
  coordinatewise domination after permutation and exceedance-count domination via `Tuple.sortDesc`.
- `PaperLib.MvPolynomial.spechtIdeal_le_orbitSpan_iff`,
  `PaperLib.MvPolynomial.spechtIdeal_le_of_monomial_mem_of_perm_invariant`: the monomial room
  criterion for `spechtIdeal R μ` and its consequence for `rename`-invariant ideals.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open Finset TauCeti

section RoomCondition

private lemma card_filter_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (P : Fin n → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i ↦ P (e i)).card = (Finset.univ.filter P).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl)

/-- An exponent vector `α : Fin n → ℕ` satisfies the room condition for `μ : n.Partition` when,
for every `k : ℕ`, at most as many entries of `α` are at least `k` as there are cells of
`YoungDiagram.ofPartition μ` in rows of index at least `k`. -/
def SpechtRoomCondition {n : ℕ} (μ : n.Partition) (α : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, (Finset.univ.filter fun i ↦ k ≤ α i).card ≤
    ((YoungDiagram.ofPartition μ).cells.filter fun c ↦ k ≤ c.1).card

/-- Definitional expansion of `PaperLib.MvPolynomial.SpechtRoomCondition`. -/
lemma spechtRoomCondition_def {n : ℕ} (μ : n.Partition) (α : Fin n → ℕ) :
    SpechtRoomCondition μ α =
      (∀ k : ℕ, (Finset.univ.filter fun i ↦ k ≤ α i).card ≤
        ((YoungDiagram.ofPartition μ).cells.filter fun c ↦ k ≤ c.1).card) := by rfl

/-- Characterization of `PaperLib.MvPolynomial.SpechtRoomCondition`. -/
lemma spechtRoomCondition_iff {n : ℕ} (μ : n.Partition) (α : Fin n → ℕ) :
    SpechtRoomCondition μ α ↔
      ∀ k : ℕ, (Finset.univ.filter fun i ↦ k ≤ α i).card ≤
        ((YoungDiagram.ofPartition μ).cells.filter fun c ↦ k ≤ c.1).card := by exact Iff.rfl

/-- Bounded characterization of `SpechtRoomCondition` over
`k ≤ (YoungDiagram.ofPartition μ).colLen 0`. -/
theorem spechtRoomCondition_iff_forall_le {n : ℕ} (μ : n.Partition) (α : Fin n → ℕ) :
    SpechtRoomCondition μ α ↔
      ∀ k ≤ (YoungDiagram.ofPartition μ).colLen 0,
        (Finset.univ.filter fun i ↦ k ≤ α i).card ≤
          ((YoungDiagram.ofPartition μ).cells.filter fun c ↦ k ≤ c.1).card := by
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases le_or_gt k ((YoungDiagram.ofPartition μ).colLen 0) with hk | hk
  · exact h k hk
  · have hM := h ((YoungDiagram.ofPartition μ).colLen 0) le_rfl
    have hzero : ((YoungDiagram.ofPartition μ).cells.filter
        fun c ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ c.1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc
      exact not_le_of_gt (YoungDiagram.lt_colLen_zero_of_mem ((YoungDiagram.mem_cells _).mp hc))
    rw [hzero, Nat.le_zero] at hM
    have hsub : (Finset.univ.filter fun i ↦ k ≤ α i) ⊆
        (Finset.univ.filter fun i ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ α i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hk.le.trans hi
    have hcard : (Finset.univ.filter fun i ↦ k ≤ α i).card ≤ 0 :=
      (Finset.card_le_card hsub).trans hM.le
    rw [Nat.le_zero.mp hcard]
    exact Nat.zero_le _

/-- Decidability of `PaperLib.MvPolynomial.SpechtRoomCondition`. -/
instance instDecidableSpechtRoomCondition {n : ℕ} (μ : n.Partition) (α : Fin n → ℕ) :
    Decidable (SpechtRoomCondition μ α) :=
  decidable_of_iff' _ (spechtRoomCondition_iff_forall_le μ α)

/-- `SpechtRoomCondition` is invariant under coordinate permutations `e : Fin n ≃ Fin n`. -/
@[simp, grind =] theorem spechtRoomCondition_comp_equiv {n : ℕ} (μ : n.Partition)
    (α : Fin n → ℕ) (e : Fin n ≃ Fin n) :
    SpechtRoomCondition μ (α ∘ e) ↔ SpechtRoomCondition μ α := by
  simp only [spechtRoomCondition_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Function.comp_def, card_filter_comp_equiv e fun i ↦ k ≤ α i]

/-- `SpechtRoomCondition` is invariant under `Finsupp.mapDomain` by a permutation. -/
@[simp] theorem spechtRoomCondition_mapDomain_perm {n : ℕ} (μ : n.Partition) (α : Fin n →₀ ℕ)
    (σ : Equiv.Perm (Fin n)) :
    SpechtRoomCondition μ (Finsupp.mapDomain (σ : Fin n → Fin n) α) ↔ SpechtRoomCondition μ α := by
  have hfun : (⇑(Finsupp.mapDomain (σ : Fin n → Fin n) α) : Fin n → ℕ) = α ∘ σ.symm := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  rw [hfun, spechtRoomCondition_comp_equiv]

/-- Monotonicity of `SpechtRoomCondition`: a coordinatewise smaller exponent vector also
satisfies the room condition. -/
theorem spechtRoomCondition_of_le {n : ℕ} {μ : n.Partition} {α β : Fin n → ℕ}
    (hαβ : ∀ i, α i ≤ β i) (hβ : SpechtRoomCondition μ β) : SpechtRoomCondition μ α := by
  intro k
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (hβ k)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (hαβ i)

/-- The zero exponent vector satisfies `SpechtRoomCondition μ 0` for every partition `μ`. -/
@[simp] theorem spechtRoomCondition_zero {n : ℕ} (μ : n.Partition) :
    SpechtRoomCondition μ 0 := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [YoungDiagram.card_ofPartition]
  · have hemp : (Finset.univ.filter fun i : Fin n ↦ k ≤ (0 : Fin n → ℕ) i) = ∅ := by
      ext i
      simp [Nat.not_le_of_gt hk]
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

end RoomCondition

section MonomialSupport

private noncomputable def colPermExp {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ))
    (j : Fin ((YoungDiagram.ofPartition μ).rowLen 0))
    (τ : Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j))) : Fin n →₀ ℕ :=
  ∑ r : Fin ((YoungDiagram.ofPartition μ).colLen j),
    Finsupp.single (tableauEntry μ T j r) (τ r : ℕ)

private lemma colPermExp_tableauEntry {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ))
    (j : Fin ((YoungDiagram.ofPartition μ).rowLen 0))
    (τ : Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j)))
    (r : Fin ((YoungDiagram.ofPartition μ).colLen j)) :
    colPermExp μ T j τ (tableauEntry μ T j r) = (τ r : ℕ) := by
  classical
  rw [colPermExp]
  change (Finsupp.lapply (tableauEntry μ T j r) : (Fin n →₀ ℕ) →ₗ[ℕ] ℕ)
      (∑ r' : Fin ((YoungDiagram.ofPartition μ).colLen j),
        Finsupp.single (tableauEntry μ T j r') (τ r' : ℕ)) = (τ r : ℕ)
  rw [map_sum]
  rw [Finset.sum_eq_single r (fun r' _ hr' ↦ ?_) (fun hnot ↦ False.elim (hnot (Finset.mem_univ r)))]
  · exact Finsupp.single_eq_same
  · exact Finsupp.single_eq_of_ne (fun heq ↦ hr' (tableauEntry_injective_col μ T j heq).symm)

private lemma colPermExp_eq_zero_of_notMem {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ))
    (j : Fin ((YoungDiagram.ofPartition μ).rowLen 0))
    (τ : Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j)))
    {i : Fin n} (hi : i ∉ colFinset μ T j) :
    colPermExp μ T j τ i = 0 := by
  classical
  rw [colPermExp]
  change (Finsupp.lapply i : (Fin n →₀ ℕ) →ₗ[ℕ] ℕ)
      (∑ r : Fin ((YoungDiagram.ofPartition μ).colLen j),
        Finsupp.single (tableauEntry μ T j r) (τ r : ℕ)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ Finsupp.single_eq_of_ne fun heq ↦ hi ?_
  exact mem_colFinset_iff.mpr ⟨r, heq.symm⟩

private lemma spechtColPoly_eq_sum {R : Type*} [CommRing R] {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ))
    (j : Fin ((YoungDiagram.ofPartition μ).rowLen 0)) :
    spechtColPoly R μ T j =
      ∑ τ : Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j)),
        Equiv.Perm.sign τ • monomial (colPermExp μ T j τ) (1 : R) := by
  classical
  rw [spechtColPoly_eq_det, Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j))))
    _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.vandermonde_apply]
  congr 1
  have hprod : (∏ r : Fin ((YoungDiagram.ofPartition μ).colLen j),
        (X (tableauEntry μ T j (σ r)) : MvPolynomial (Fin n) R) ^ (r : ℕ)) =
      ∏ r : Fin ((YoungDiagram.ofPartition μ).colLen j),
        (X (tableauEntry μ T j r) : MvPolynomial (Fin n) R) ^ ((σ.symm r : Fin _) : ℕ) :=
    Fintype.prod_equiv σ _ _ fun r ↦ by simp
  rw [hprod]
  simp_rw [X_pow_eq_monomial]
  exact (monomial_sum_one Finset.univ fun r ↦
    Finsupp.single (tableauEntry μ T j r) ((σ.symm r : Fin _) : ℕ)).symm

private noncomputable def fullPermExp {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ))
    (τ : ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
      Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j))) : Fin n →₀ ℕ :=
  ∑ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0), colPermExp μ T j (τ j)

private lemma fullPermExp_tableauEntry {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ))
    (τ : ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
      Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j)))
    (j : Fin ((YoungDiagram.ofPartition μ).rowLen 0))
    (r : Fin ((YoungDiagram.ofPartition μ).colLen j)) :
    fullPermExp μ T τ (tableauEntry μ T j r) = (τ j r : ℕ) := by
  classical
  rw [fullPermExp]
  change (Finsupp.lapply (tableauEntry μ T j r) : (Fin n →₀ ℕ) →ₗ[ℕ] ℕ)
      (∑ j' : Fin ((YoungDiagram.ofPartition μ).rowLen 0), colPermExp μ T j' (τ j')) = (τ j r : ℕ)
  rw [map_sum]
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ ?_) (fun hnot ↦ False.elim (hnot (Finset.mem_univ j)))]
  · exact colPermExp_tableauEntry μ T j (τ j) r
  · refine colPermExp_eq_zero_of_notMem μ T j' (τ j') fun hmem ↦ ?_
    exact Finset.disjoint_left.mp (disjoint_colFinset μ T hj'.symm)
      (mem_colFinset_iff.mpr ⟨r, rfl⟩) hmem

private lemma fullPermExp_injective {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) :
    Function.Injective (fullPermExp μ T) := by
  intro τ₁ τ₂ h
  funext j
  ext r
  have hval := congrArg (fun β : Fin n →₀ ℕ ↦ β (tableauEntry μ T j r)) h
  rw [fullPermExp_tableauEntry, fullPermExp_tableauEntry] at hval
  exact hval

private lemma spechtPoly_eq_sum {R : Type*} [CommRing R] {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtPoly R μ T =
      ∑ τ : (∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
          Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j))),
        monomial (fullPermExp μ T τ) ((∏ j, Equiv.Perm.sign (τ j) : ℤˣ) • (1 : R)) := by
  classical
  rw [spechtPoly_def]
  simp_rw [spechtColPoly_eq_sum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp_rw [smul_monomial]
  rw [← monomial_sum_prod, ← fullPermExp]
  congr 1
  simp_rw [Units.smul_def, zsmul_one, Units.coe_prod, Int.cast_prod]

private lemma exists_fullPermExp_eq_iff_bijOn {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) (β : Fin n →₀ ℕ) :
    (∃ τ, fullPermExp μ T τ = β) ↔
      ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
        Set.BijOn (fun r ↦ β (tableauEntry μ T j r))
          Set.univ (Finset.range ((YoungDiagram.ofPartition μ).colLen j)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, rfl⟩ j
    have hfun : (fun r ↦ fullPermExp μ T τ (tableauEntry μ T j r)) = fun r ↦ (τ j r : ℕ) := by
      ext r
      exact fullPermExp_tableauEntry μ T τ j r
    rw [hfun]
    refine ⟨fun r _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (τ j r).2), ?_, ?_⟩
    · intro r₁ _ r₂ _ h
      exact (τ j).injective (Fin.ext h)
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨(τ j)⁻¹ ⟨k, hk⟩, Set.mem_univ _, by simp⟩
  · intro hbij
    have hperm : ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
        ∃ π : Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j)),
          ∀ r, (π r : ℕ) = β (tableauEntry μ T j r) := fun j ↦ by
      let f : Fin ((YoungDiagram.ofPartition μ).colLen j) →
          Fin ((YoungDiagram.ofPartition μ).colLen j) :=
        fun r ↦ ⟨β (tableauEntry μ T j r),
          Finset.mem_range.mp ((hbij j).mapsTo (Set.mem_univ r))⟩
      have hinj : Function.Injective f := fun r₁ r₂ hr ↦
        (hbij j).injOn (Set.mem_univ r₁) (Set.mem_univ r₂) (congrArg Fin.val hr)
      have hbijf : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
      exact ⟨Equiv.ofBijective f hbijf, fun _ ↦ rfl⟩
    choose τ hτ using hperm
    refine ⟨τ, Finsupp.ext fun i ↦ ?_⟩
    obtain ⟨⟨j, r⟩, hjr, -⟩ := existsUnique_tableauEntry_eq μ T i
    rw [← hjr, fullPermExp_tableauEntry, hτ]

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Any exponent vector `β` satisfying the columnwise bijection condition has coefficient `±1`
in `spechtPoly R μ T` over an arbitrary commutative ring `R`. -/
theorem coeff_spechtPoly_eq_sign_of_bijOn (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) {β : Fin n →₀ ℕ}
    (hβ : ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
      Set.BijOn (fun r ↦ β (tableauEntry μ T j r))
        Set.univ (Finset.range ((YoungDiagram.ofPartition μ).colLen j))) :
    ∃ ε : ℤˣ, (spechtPoly R μ T).coeff β = ε • (1 : R) := by
  classical
  obtain ⟨τ, rfl⟩ := (exists_fullPermExp_eq_iff_bijOn μ T β).mpr hβ
  refine ⟨∏ j, Equiv.Perm.sign (τ j), ?_⟩
  rw [spechtPoly_eq_sum, coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro τ' _ hne
    exact ite_eq_right fun heq ↦ hne (fullPermExp_injective μ T heq)
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ τ))

/-- Any exponent vector `β` failing the columnwise bijection condition has coefficient `0` in
`spechtPoly R μ T`. -/
theorem coeff_spechtPoly_eq_zero_of_not_bijOn (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) {β : Fin n →₀ ℕ}
    (hβ : ¬ ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
      Set.BijOn (fun r ↦ β (tableauEntry μ T j r))
        Set.univ (Finset.range ((YoungDiagram.ofPartition μ).colLen j))) :
    (spechtPoly R μ T).coeff β = 0 := by
  classical
  rw [spechtPoly_eq_sum, coeff_sum]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  rw [coeff_monomial]
  exact ite_eq_right fun heq ↦ hβ ((exists_fullPermExp_eq_iff_bijOn μ T β).mp ⟨τ, heq⟩)

/-- **Monomial support of a Specht polynomial.** Over `[CommRing R] [Nontrivial R]`, `β` lies in
`(spechtPoly R μ T).support` if and only if on every column `j` of `T`,
`r ↦ β (tableauEntry μ T j r)` maps `Set.univ` bijectively onto
`Finset.range ((YoungDiagram.ofPartition μ).colLen j)`. -/
theorem mem_support_spechtPoly_iff [Nontrivial R] (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) (β : Fin n →₀ ℕ) :
    β ∈ (spechtPoly R μ T).support ↔
      ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
        Set.BijOn (fun r ↦ β (tableauEntry μ T j r))
          Set.univ (Finset.range ((YoungDiagram.ofPartition μ).colLen j)) := by
  rw [mem_support_iff]
  refine ⟨fun hne ↦ by_contra fun hnot ↦
      hne (coeff_spechtPoly_eq_zero_of_not_bijOn (R := R) μ T hnot),
    fun hbij ↦ ?_⟩
  obtain ⟨ε, hε⟩ := coeff_spechtPoly_eq_sign_of_bijOn (R := R) μ T hbij
  rw [hε]
  intro h0
  have h1 : (1 : R) = 0 := by
    calc (1 : R) = ε⁻¹ • (ε • (1 : R)) := by rw [smul_smul, inv_mul_cancel, one_smul]
      _ = ε⁻¹ • (0 : R) := by rw [h0]
      _ = 0 := smul_zero _
  exact one_ne_zero h1

/-- Every monomial in `(spechtPoly R μ T).support` has coefficient `ε • (1 : R)` for some
`ε : ℤˣ`. -/
theorem coeff_spechtPoly_eq_sign_of_mem_support [Nontrivial R] (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) {β : Fin n →₀ ℕ}
    (hβ : β ∈ (spechtPoly R μ T).support) :
    ∃ ε : ℤˣ, (spechtPoly R μ T).coeff β = ε • (1 : R) :=
  coeff_spechtPoly_eq_sign_of_bijOn μ T ((mem_support_spechtPoly_iff μ T β).mp hβ)

/-- Every monomial in `(spechtPoly R μ T).support` has coefficient `1` or `-1`. -/
theorem coeff_spechtPoly_of_mem_support [Nontrivial R] (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) {β : Fin n →₀ ℕ}
    (hβ : β ∈ (spechtPoly R μ T).support) :
    (spechtPoly R μ T).coeff β = 1 ∨ (spechtPoly R μ T).coeff β = -1 := by
  obtain ⟨ε, hε⟩ := coeff_spechtPoly_eq_sign_of_mem_support μ T hβ
  rcases Int.units_eq_one_or ε with rfl | rfl
  · left; simpa using hε
  · right; simpa using hε

private lemma card_filter_le_of_bijOn (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) {β : Fin n →₀ ℕ}
    (hβ : ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
      Set.BijOn (fun r ↦ β (tableauEntry μ T j r))
        Set.univ (Finset.range ((YoungDiagram.ofPartition μ).colLen j)))
    (k : ℕ) :
    (Finset.univ.filter fun i ↦ k ≤ β i).card =
      ((YoungDiagram.ofPartition μ).cells.filter fun c ↦ k ≤ c.1).card := by
  classical
  obtain ⟨τ, rfl⟩ := (exists_fullPermExp_eq_iff_bijOn μ T β).mpr hβ
  let D := YoungDiagram.ofPartition μ
  let eIdx : (Σ j : Fin (D.rowLen 0), Fin (D.colLen j)) ≃ Fin n :=
    Equiv.ofBijective (fun p ↦ tableauEntry μ T p.1 p.2)
      ⟨fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h ↦ by
        by_contra hne
        have hne_pair : (r₁.1, j₁.1) ≠ (r₂.1, j₂.1) := by
          intro hp
          apply hne
          have hj : j₁ = j₂ := Fin.ext (congrArg Prod.snd hp)
          subst hj
          have hr : r₁ = r₂ := Fin.ext (congrArg Prod.fst hp)
          subst hr
          rfl
        exact tableauEntry_ne_of_ne μ T hne_pair h,
      fun i ↦ let ⟨p, hp, _⟩ := existsUnique_tableauEntry_eq μ T i; ⟨p, hp⟩⟩
  let eCell : (Σ j : Fin (D.rowLen 0), Fin (D.colLen j)) ≃ ↥D.cells :=
    { toFun := fun p ↦ ⟨(p.2.1, p.1.1),
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr p.2.2)⟩
      invFun := fun c ↦
        ⟨⟨c.1.2, YoungDiagram.mem_iff_lt_rowLen.mp (D.up_left_mem
          (Nat.zero_le c.1.1) le_rfl ((YoungDiagram.mem_cells _).mp c.2))⟩,
         ⟨c.1.1, YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp c.2)⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let ePerm : (Σ j : Fin (D.rowLen 0), Fin (D.colLen j)) ≃
      (Σ j : Fin (D.rowLen 0), Fin (D.colLen j)) :=
    Equiv.sigmaCongrRight fun j ↦ τ j
  let eTotal : Fin n ≃ ↥D.cells := (eIdx.symm.trans ePerm).trans eCell
  have hval : ∀ i : Fin n, (eTotal i).1.1 = fullPermExp μ T τ i := fun i ↦ by
    let p := eIdx.symm i
    have hp : tableauEntry μ T p.1 p.2 = i := eIdx.apply_symm_apply i
    have hfst : (eTotal i).1.1 = (τ p.1 p.2 : ℕ) := by
      simp [eTotal, eCell, ePerm, p]
    rw [hfst, ← hp, fullPermExp_tableauEntry]
  have heq : Fintype.card {i : Fin n // k ≤ fullPermExp μ T τ i} =
      Fintype.card {c : ↥D.cells // k ≤ c.1.1} :=
    Fintype.card_congr (eTotal.subtypeEquiv fun i ↦ by rw [hval i])
  rw [← Fintype.card_subtype, heq, Fintype.card_subtype]
  refine Finset.card_bij (fun c _ ↦ c.1)
    (fun c hc ↦ Finset.mem_filter.mpr ⟨c.2, (Finset.mem_filter.mp hc).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  intro c hc
  rw [Finset.mem_filter] at hc
  exact ⟨⟨c, hc.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩, rfl⟩

/-- Every exponent vector `β` in `(spechtPoly R μ T).support` has exact exceedance counts equal to
the row-tail cell counts of `YoungDiagram.ofPartition μ`. -/
theorem card_filter_le_of_mem_support_spechtPoly [Nontrivial R] (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) {β : Fin n →₀ ℕ}
    (hβ : β ∈ (spechtPoly R μ T).support) (k : ℕ) :
    (Finset.univ.filter fun i ↦ k ≤ β i).card =
      ((YoungDiagram.ofPartition μ).cells.filter fun c ↦ k ≤ c.1).card :=
  card_filter_le_of_bijOn μ T ((mem_support_spechtPoly_iff μ T β).mp hβ) k

/-- The row-index exponent vector `i ↦ row(T⁻¹(i))` in `Fin n →₀ ℕ` of a Young tableau `T`. -/
noncomputable def rowExponent {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ
    (fun i ↦ YoungTableau.rowIndex T ((finCongr (YoungDiagram.card_ofPartition μ)).symm i))
    fun _ _ ↦ Finset.mem_univ _

/-- Definitional expansion of `PaperLib.MvPolynomial.rowExponent`. -/
lemma rowExponent_def {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) :
    rowExponent μ T = Finsupp.onFinset Finset.univ
      (fun i ↦ YoungTableau.rowIndex T ((finCongr (YoungDiagram.card_ofPartition μ)).symm i))
      fun _ _ ↦ Finset.mem_univ _ := by rfl

/-- Evaluation of `PaperLib.MvPolynomial.rowExponent` at `i : Fin n`. -/
@[grind =] lemma rowExponent_apply {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) (i : Fin n) :
    rowExponent μ T i =
      YoungTableau.rowIndex T ((finCongr (YoungDiagram.card_ofPartition μ)).symm i) := by
  simp [rowExponent_def]

/-- Evaluating `rowExponent μ T` at `tableauEntry μ T j r` recovers the row index `r`. -/
@[simp, grind =] theorem rowExponent_tableauEntry {n : ℕ} (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ))
    (j : Fin ((YoungDiagram.ofPartition μ).rowLen 0))
    (r : Fin ((YoungDiagram.ofPartition μ).colLen j)) :
    rowExponent μ T (tableauEntry μ T j r) = r := by
  simp [rowExponent_apply, tableauEntry_def]

/-- Over any commutative ring `R`, the canonical row-index exponent vector `rowExponent μ T`
occurs in `spechtPoly R μ T` with coefficient `1`. -/
@[simp] theorem coeff_spechtPoly_rowExponent (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) :
    (spechtPoly R μ T).coeff (rowExponent μ T) = 1 := by
  classical
  let idPerm : ∀ j : Fin ((YoungDiagram.ofPartition μ).rowLen 0),
      Equiv.Perm (Fin ((YoungDiagram.ofPartition μ).colLen j)) := fun _ ↦ 1
  have hexp : fullPermExp μ T idPerm = rowExponent μ T := Finsupp.ext fun i ↦ by
    obtain ⟨⟨j, r⟩, hjr, -⟩ := existsUnique_tableauEntry_eq μ T i
    rw [← hjr, fullPermExp_tableauEntry, rowExponent_tableauEntry]
    rfl
  rw [← hexp, spechtPoly_eq_sum, coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single idPerm]
  · simp [idPerm]
  · intro τ' _ hne
    exact ite_eq_right fun heq ↦ hne (fullPermExp_injective μ T heq)
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ idPerm))

/-- Over `[CommRing R] [Nontrivial R]`, `rowExponent μ T` always lies in
`(spechtPoly R μ T).support`. -/
theorem rowExponent_mem_support_spechtPoly [Nontrivial R] (μ : n.Partition)
    (T : YoungTableau (YoungDiagram.ofPartition μ)) :
    rowExponent μ T ∈ (spechtPoly R μ T).support := by
  rw [mem_support_iff, coeff_spechtPoly_rowExponent]
  exact one_ne_zero

end MonomialSupport

section RoomCriterion

/-- Existence of a permutation `σ` satisfying `α (σ i) ≤ β i` for all `i` is equivalent to the
dominance of exceedance counts `#{i | k ≤ α i} ≤ #{i | k ≤ β i}` for all `k : ℕ`. -/
theorem exists_perm_comp_le_iff_card_filter_le {n : ℕ} (α β : Fin n → ℕ) :
    (∃ σ : Equiv.Perm (Fin n), ∀ i, α (σ i) ≤ β i) ↔
      ∀ k : ℕ, (Finset.univ.filter fun i ↦ k ≤ α i).card ≤
        (Finset.univ.filter fun i ↦ k ≤ β i).card := by
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ⟩ k
    refine Finset.card_le_card_of_injOn (fun i ↦ σ⁻¹ i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ σ⁻¹.injective h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (by simpa using hσ (σ⁻¹ i))
  · intro h
    let p := Tuple.sortDesc α
    let q := Tuple.sortDesc β
    have hpq : ∀ j : Fin n, α (p j) ≤ β (q j) := fun j ↦ by
      have hj : (j : ℕ) < (Finset.univ.filter fun i ↦ α (p j) ≤ (α ∘ p) i).card :=
        (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc α)).mpr le_rfl
      rw [Function.comp_def, card_filter_comp_equiv p fun i ↦ α (p j) ≤ α i] at hj
      have hj' : (j : ℕ) < (Finset.univ.filter fun i ↦ α (p j) ≤ β i).card :=
        lt_of_lt_of_le hj (h (α (p j)))
      rw [← card_filter_comp_equiv q fun i ↦ α (p j) ≤ β i] at hj'
      exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc β)).mp hj'
    refine ⟨p * q⁻¹, fun i ↦ ?_⟩
    simpa [Equiv.Perm.mul_apply] using hpq (q⁻¹ i)

private lemma orbitSpan_eq_span_monomial {R : Type*} [CommRing R] {n : ℕ} (α : Fin n →₀ ℕ) :
    Ideal.span (Set.range fun σ : Equiv.Perm (Fin n) ↦ rename σ (monomial α (1 : R))) =
      Ideal.span ((fun γ : Fin n →₀ ℕ ↦ monomial γ (1 : R)) ''
        Set.range fun σ : Equiv.Perm (Fin n) ↦ Finsupp.mapDomain (σ : Fin n → Fin n) α) := by
  congr 1
  ext f
  simp only [Set.mem_range, Set.mem_image, rename_monomial]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨Finsupp.mapDomain σ α, ⟨σ, rfl⟩, hσ⟩,
    fun ⟨_, ⟨σ, rfl⟩, hf⟩ ↦ ⟨σ, hf⟩⟩

/-- **Room criterion for orbit monomial ideals.** Over `[CommRing R] [Nontrivial R]`,
`spechtIdeal R μ` is contained in the `Equiv.Perm (Fin n)`-orbit ideal generated by `monomial α 1`
if and only if `SpechtRoomCondition μ α`. -/
theorem spechtIdeal_le_orbitSpan_iff {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (μ : n.Partition) (α : Fin n →₀ ℕ) :
    spechtIdeal R μ ≤
        Ideal.span (Set.range fun σ : Equiv.Perm (Fin n) ↦ rename σ (monomial α (1 : R))) ↔
      SpechtRoomCondition μ α := by
  let S : Set (Fin n →₀ ℕ) :=
    Set.range fun σ : Equiv.Perm (Fin n) ↦ Finsupp.mapDomain (σ : Fin n → Fin n) α
  let J : Ideal (MvPolynomial (Fin n) R) := Ideal.span ((fun γ ↦ monomial γ (1 : R)) '' S)
  have horb : Ideal.span (Set.range fun σ : Equiv.Perm (Fin n) ↦ rename σ (monomial α (1 : R))) =
      J := orbitSpan_eq_span_monomial α
  rw [horb]
  refine ⟨fun hle ↦ ?_, fun hroom ↦ ?_⟩
  · obtain ⟨T⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition μ)
    have hpoly : spechtPoly R μ T ∈ J := hle (spechtPoly_mem_spechtIdeal R μ T)
    rw [mem_ideal_span_monomial_image] at hpoly
    obtain ⟨γ, ⟨σ, rfl⟩, hle_exp⟩ :=
      hpoly (rowExponent μ T) (rowExponent_mem_support_spechtPoly μ T)
    have hperm : ∃ τ : Equiv.Perm (Fin n), ∀ i, α (τ i) ≤ rowExponent μ T i := by
      refine ⟨σ⁻¹, fun i ↦ ?_⟩
      simpa [Finsupp.mapDomain_equiv_apply] using hle_exp i
    have hcount := (exists_perm_comp_le_iff_card_filter_le α (rowExponent μ T)).mp hperm
    intro k
    rw [← card_filter_le_of_mem_support_spechtPoly (R := R) μ T
      (rowExponent_mem_support_spechtPoly μ T) k]
    exact hcount k
  · rw [spechtIdeal_le_iff]
    intro T
    rw [mem_ideal_span_monomial_image]
    intro β hβ
    have hcount : ∀ k : ℕ, (Finset.univ.filter fun i ↦ k ≤ α i).card ≤
        (Finset.univ.filter fun i ↦ k ≤ β i).card := fun k ↦ by
      rw [card_filter_le_of_mem_support_spechtPoly (R := R) μ T hβ k]
      exact hroom k
    obtain ⟨σ, hσ⟩ := (exists_perm_comp_le_iff_card_filter_le α β).mpr hcount
    refine ⟨Finsupp.mapDomain (σ⁻¹ : Equiv.Perm (Fin n)) α, ⟨σ⁻¹, rfl⟩, fun i ↦ ?_⟩
    simpa [Finsupp.mapDomain_equiv_apply] using hσ i

/-- **Room criterion for arbitrary `rename`-invariant ideals.** Over any commutative ring `R`, if
`I` is invariant under `rename σ` for all `σ : Equiv.Perm (Fin n)`, contains `monomial α 1`, and
`SpechtRoomCondition μ α`, then `spechtIdeal R μ ≤ I`. -/
theorem spechtIdeal_le_of_monomial_mem_of_perm_invariant {R : Type*} [CommRing R] {n : ℕ}
    (μ : n.Partition) {I : Ideal (MvPolynomial (Fin n) R)} {α : Fin n →₀ ℕ}
    (hI : ∀ (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R), f ∈ I → rename σ f ∈ I)
    (hα : monomial α (1 : R) ∈ I) (hroom : SpechtRoomCondition μ α) :
    spechtIdeal R μ ≤ I := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have htop : I = ⊤ := Subsingleton.elim _ _
    rw [htop]
    exact le_top
  · refine (spechtIdeal_le_orbitSpan_iff (R := R) μ α).mpr hroom |>.trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨σ, rfl⟩
    exact hI σ (monomial α 1) hα

end RoomCriterion

end PaperLib.MvPolynomial
