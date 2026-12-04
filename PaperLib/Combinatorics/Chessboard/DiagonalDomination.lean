module

public import PaperLib.Combinatorics.Chessboard.QueenLines
public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Diagonal Queens Domination and Three-Term Arithmetic Progressions

Diagonal domination on square chessboards `squareBoard n` via main-diagonal queens `(i, i)`
($1 \le i \le n$), and its exact equivalence for $n \ge 2$ with the complement of a maximum
$3$-AP-free subset of $\{1, \ldots, \lceil n / 2 \rceil\}$.

## Main declarations

- **Diagonal cells and domination**:
  `Combinatorics.Chessboard.diagCell`, `Combinatorics.Chessboard.diagCells`,
  `Combinatorics.Chessboard.IsDiagDominating`, `Combinatorics.Chessboard.isDiagDominating_def`,
  `Combinatorics.Chessboard.isDiagDominating_iff`,
  `Combinatorics.Chessboard.diagDominationNumber`,
  `Combinatorics.Chessboard.diagDominationNumber_le_of_isDiagDominating`,
  `Combinatorics.Chessboard.exists_isDiagDominating_card_eq_diagDominationNumber`,
  `Combinatorics.Chessboard.dominationNumber_queenGraph_le_diagDominationNumber`.
- **Parity and $3$-AP-free reduction**:
  `Combinatorics.Chessboard.mod_two_eq_of_isDiagDominating`,
  `Combinatorics.Chessboard.not_even_and_odd_of_isDiagDominating`,
  `Combinatorics.Chessboard.all_even_or_all_odd_of_isDiagDominating`,
  `Combinatorics.Chessboard.threeAPFree_of_isDiagDominating`,
  `Combinatorics.Chessboard.threeAPFree_oddCompress_of_isDiagDominating`,
  `Combinatorics.Chessboard.threeAPFree_evenCompress_of_isDiagDominating`,
  `Combinatorics.Chessboard.sub_rothNumberNat_le_card_of_isDiagDominating`,
  `Combinatorics.Chessboard.nonempty_Icc_sdiff_oddLift`,
  `Combinatorics.Chessboard.card_Icc_sdiff_oddLift`,
  `Combinatorics.Chessboard.isDiagDominating_Icc_sdiff_oddLift`,
  `Combinatorics.Chessboard.diagDominationNumber_eq_sub_rothNumberNat`.
- **Concrete evaluations and sharpness**:
  `Combinatorics.Chessboard.diagDominationNumber_zero`,
  `Combinatorics.Chessboard.diagDominationNumber_one`,
  `Combinatorics.Chessboard.diagDominationNumber_two`,
  `Combinatorics.Chessboard.diagDominationNumber_three`,
  `Combinatorics.Chessboard.diagDominationNumber_four`,
  `Combinatorics.Chessboard.diagDominationNumber_one_ne_sub_rothNumberNat`.
-/

public section

namespace Combinatorics.Chessboard

open SimpleGraph

/-! ### 1. Diagonal Cells, Diagonal Domination, and Domination Number -/

section DiagonalDomination

/-- The main-diagonal cell `(i, i)` on `squareBoard n` for `1 ≤ i ≤ n`. -/
@[expose] def diagCell (n i : ℕ) (hi : 1 ≤ i ∧ i ≤ n) : squareBoard n :=
  ⟨((i : ℤ), (i : ℤ)), by rw [mem_squareBoard_iff]; omega⟩

lemma diagCell_def (n i : ℕ) (hi : 1 ≤ i ∧ i ≤ n) :
    diagCell n i hi = ⟨((i : ℤ), (i : ℤ)), by rw [mem_squareBoard_iff]; omega⟩ := rfl

@[simp, grind =]
lemma val_diagCell (n i : ℕ) (hi : 1 ≤ i ∧ i ≤ n) :
    (diagCell n i hi : ℤ × ℤ) = ((i : ℤ), (i : ℤ)) := rfl

lemma diagCell_inj {n i j : ℕ} {hi : 1 ≤ i ∧ i ≤ n} {hj : 1 ≤ j ∧ j ≤ n}
    (h : diagCell n i hi = diagCell n j hj) : i = j := by
  have h1 := congrArg (fun v : squareBoard n ↦ v.1.1) h
  simp only [val_diagCell] at h1
  exact Int.ofNat.inj h1

/-- The finset of main-diagonal cells `(i, i)` on `squareBoard n` indexed by
`i ∈ D ∩ Finset.Icc 1 n`. -/
@[expose] def diagCells (n : ℕ) (D : Finset ℕ) : Finset (squareBoard n) :=
  (D ∩ Finset.Icc 1 n).attach.image fun i ↦
    diagCell n i.1 (Finset.mem_Icc.mp (Finset.mem_inter.mp i.2).2)

lemma diagCells_def (n : ℕ) (D : Finset ℕ) :
    diagCells n D =
      (D ∩ Finset.Icc 1 n).attach.image fun i ↦
        diagCell n i.1 (Finset.mem_Icc.mp (Finset.mem_inter.mp i.2).2) := rfl

@[simp, grind =]
lemma mem_diagCells_iff {n : ℕ} {D : Finset ℕ} {v : squareBoard n} :
    v ∈ diagCells n D ↔ v.1.1 = v.1.2 ∧ v.1.1.toNat ∈ D := by
  rw [diagCells_def]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_inter,
    Finset.mem_Icc]
  have hv := mem_squareBoard_iff.mp v.2
  refine ⟨?_, ?_⟩
  · rintro ⟨i, ⟨hiD, _, _⟩, hvi⟩
    have h1 : (i : ℤ) = v.1.1 := congrArg (fun z : squareBoard n ↦ z.1.1) hvi
    have h2 : (i : ℤ) = v.1.2 := congrArg (fun z : squareBoard n ↦ z.1.2) hvi
    refine ⟨h1.symm.trans h2, ?_⟩
    rwa [← h1, Int.toNat_natCast]
  · rintro ⟨heq, hmem⟩
    refine ⟨v.1.1.toNat, ⟨hmem, by omega, by omega⟩, ?_⟩
    exact Subtype.ext (Prod.ext (by simp; omega) (by simp; omega))

lemma mem_diagCells_iff_exists {n : ℕ} {D : Finset ℕ} {v : squareBoard n} :
    v ∈ diagCells n D ↔ ∃ (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n), i ∈ D ∧ v = diagCell n i hi := by
  rw [mem_diagCells_iff]
  have hv := mem_squareBoard_iff.mp v.2
  refine ⟨fun ⟨heq, hmem⟩ ↦ ⟨v.1.1.toNat, ⟨by omega, by omega⟩, hmem, ?_⟩, ?_⟩
  · exact Subtype.ext (Prod.ext (by simp; omega) (by simp; omega))
  · rintro ⟨i, hi, hiD, rfl⟩
    simp [hiD]

lemma diagCell_mem_diagCells_iff {n i : ℕ} (hi : 1 ≤ i ∧ i ≤ n) (D : Finset ℕ) :
    diagCell n i hi ∈ diagCells n D ↔ i ∈ D := by
  simp

@[simp]
lemma diagCells_empty (n : ℕ) : diagCells n ∅ = ∅ := by
  ext v; simp

lemma card_diagCells (n : ℕ) (D : Finset ℕ) :
    (diagCells n D).card = (D ∩ Finset.Icc 1 n).card := by
  rw [diagCells_def, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (diagCell_inj h),
    Finset.card_attach]

lemma card_diagCells_of_subset {n : ℕ} {D : Finset ℕ} (hD : ∀ i ∈ D, 1 ≤ i ∧ i ≤ n) :
    (diagCells n D).card = D.card := by
  rw [card_diagCells, Finset.inter_eq_left.mpr fun i hi ↦ Finset.mem_Icc.mpr (hD i hi)]

lemma diagCells_mono {n : ℕ} {D₁ D₂ : Finset ℕ} (h : D₁ ⊆ D₂) :
    diagCells n D₁ ⊆ diagCells n D₂ := by
  intro v hv
  rw [mem_diagCells_iff] at hv ⊢
  exact ⟨hv.1, h hv.2⟩

/-- A finset `D ⊆ {1, ..., n}` is **diagonally dominating** on `squareBoard n` if every
index in `D` lies in `{1, ..., n}` and the main-diagonal cells `diagCells n D` form a
dominating set of `queenGraph (squareBoard n)`. -/
@[expose] def IsDiagDominating (n : ℕ) (D : Finset ℕ) : Prop :=
  (∀ i ∈ D, 1 ≤ i ∧ i ≤ n) ∧
    (queenGraph (squareBoard n)).IsDominatingSet (diagCells n D : Set (squareBoard n))

lemma isDiagDominating_def (n : ℕ) (D : Finset ℕ) :
    IsDiagDominating n D ↔
      (∀ i ∈ D, 1 ≤ i ∧ i ≤ n) ∧
        (queenGraph (squareBoard n)).IsDominatingSet (diagCells n D : Set (squareBoard n)) :=
  Iff.rfl

/-- Decidability of `Combinatorics.Chessboard.IsDiagDominating`. -/
instance instDecidableIsDiagDominating (n : ℕ) (D : Finset ℕ) :
    Decidable (IsDiagDominating n D) :=
  decidable_of_iff' _ (isDiagDominating_def n D)

lemma IsDiagDominating.subset_Icc {n : ℕ} {D : Finset ℕ} (hD : IsDiagDominating n D) :
    D ⊆ Finset.Icc 1 n :=
  fun i hi ↦ Finset.mem_Icc.mpr (hD.1 i hi)

lemma IsDiagDominating.isDominatingSet {n : ℕ} {D : Finset ℕ} (hD : IsDiagDominating n D) :
    (queenGraph (squareBoard n)).IsDominatingSet (diagCells n D : Set (squareBoard n)) :=
  hD.2

/-- Exact coordinatewise characterization of `Combinatorics.Chessboard.IsDiagDominating`: a subset
`D ⊆ {1, ..., n}` is diagonally dominating iff every uncovered diagonal square `(x, x)` sees some
queen in `D` (i.e., `D` is nonempty) and every uncovered off-diagonal square `(x, y)` with
`x, y ∉ D` lies on the antidiagonal of some queen `(i, i)` with `i ∈ D` (`x + y = 2 * i`). -/
theorem isDiagDominating_iff (n : ℕ) (D : Finset ℕ) :
    IsDiagDominating n D ↔
      (∀ i ∈ D, 1 ≤ i ∧ i ≤ n) ∧
        ∀ x ∈ Finset.Icc 1 n, ∀ y ∈ Finset.Icc 1 n, x ∉ D → y ∉ D →
          (x = y ∧ D.Nonempty) ∨ (x ≠ y ∧ ∃ i ∈ D, x + y = 2 * i) := by
  rw [isDiagDominating_def, isDominatingSet_iff]
  refine and_congr_right fun hbound ↦ ⟨fun hdom x hx y hy hxD hyD ↦ ?_, fun hcond u hu ↦ ?_⟩
  · have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    let u : squareBoard n := ⟨((x : ℤ), (y : ℤ)), by rw [mem_squareBoard_iff]; omega⟩
    have hu : u ∉ (diagCells n D : Set (squareBoard n)) := by
      simp only [Finset.mem_coe, mem_diagCells_iff, not_and]
      intro _
      exact hxD
    obtain ⟨v, hv, hadj⟩ := hdom u hu
    rw [Finset.mem_coe, mem_diagCells_iff] at hv
    have hv_mem := mem_squareBoard_iff.mp v.2
    let i : ℕ := v.1.1.toNat
    have hiD : i ∈ D := hv.2
    have hvi1 : v.1.1 = (i : ℤ) := by dsimp [i]; omega
    have hvi2 : v.1.2 = (i : ℤ) := hv.1.symm.trans hvi1
    rw [queenGraph_adj, queenAdj_iff_sub_or_add] at hadj
    rcases hadj with ⟨_, hlines⟩
    have hxi : x ≠ i := fun h ↦ hxD (h ▸ hiD)
    have hyi : y ≠ i := fun h ↦ hyD (h ▸ hiD)
    rcases hlines with hcol | hrow | hdiag | hanti
    · exact False.elim (hxi (Int.ofNat.inj (hcol.trans hvi1)))
    · exact False.elim (hyi (Int.ofNat.inj (hrow.trans hvi2)))
    · refine Or.inl ⟨Nat.cast_injective (R := ℤ) ?_, ⟨i, hiD⟩⟩
      rw [hvi1, hvi2] at hdiag
      dsimp [u] at hdiag
      omega
    · by_cases hxy : x = y
      · exact Or.inl ⟨hxy, ⟨i, hiD⟩⟩
      · refine Or.inr ⟨hxy, i, hiD, ?_⟩
        rw [hvi1, hvi2] at hanti
        dsimp [u] at hanti
        omega
  · have hu_mem := mem_squareBoard_iff.mp u.2
    let x : ℕ := u.1.1.toNat
    let y : ℕ := u.1.2.toNat
    have hx_eq : (x : ℤ) = u.1.1 := by dsimp [x]; omega
    have hy_eq : (y : ℤ) = u.1.2 := by dsimp [y]; omega
    by_cases hxD : x ∈ D
    · refine ⟨diagCell n x (hbound x hxD), ?_, ?_⟩
      · rw [Finset.mem_coe, diagCell_mem_diagCells_iff]; exact hxD
      · rw [queenGraph_adj, queenAdj_iff_sub_or_add]
        refine ⟨fun heq ↦ hu ?_, Or.inl (by simp [hx_eq])⟩
        rw [Finset.mem_coe, mem_diagCells_iff]
        have heq1 := congrArg Prod.fst heq
        have heq2 := congrArg Prod.snd heq
        simp only [val_diagCell] at heq1 heq2
        exact ⟨heq1.trans heq2.symm, hxD⟩
    · by_cases hyD : y ∈ D
      · refine ⟨diagCell n y (hbound y hyD), ?_, ?_⟩
        · rw [Finset.mem_coe, diagCell_mem_diagCells_iff]; exact hyD
        · rw [queenGraph_adj, queenAdj_iff_sub_or_add]
          refine ⟨fun heq ↦ hu ?_, Or.inr (Or.inl (by simp [hy_eq]))⟩
          rw [Finset.mem_coe, mem_diagCells_iff]
          have heq1 := congrArg Prod.fst heq
          have heq2 := congrArg Prod.snd heq
          simp only [val_diagCell] at heq1 heq2
          exact ⟨heq1.trans heq2.symm, by
            have : x = y := Int.ofNat.inj (hx_eq.trans heq1)
            rwa [show u.1.1.toNat = y from this]⟩
      · have hxIcc : x ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hyIcc : y ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rcases hcond x hxIcc y hyIcc hxD hyD with ⟨hxy, ⟨i, hiD⟩⟩ | ⟨hxy, i, hiD, hsum⟩
        · refine ⟨diagCell n i (hbound i hiD), ?_, ?_⟩
          · rw [Finset.mem_coe, diagCell_mem_diagCells_iff]; exact hiD
          · rw [queenGraph_adj, queenAdj_iff_sub_or_add]
            refine ⟨fun heq ↦ hxD ?_, Or.inr (Or.inr (Or.inl ?_))⟩
            · have heq1 := congrArg Prod.fst heq
              simp only [val_diagCell] at heq1
              have : x = i := Int.ofNat.inj (hx_eq.trans heq1)
              rwa [this]
            · simp only [val_diagCell]; omega
        · refine ⟨diagCell n i (hbound i hiD), ?_, ?_⟩
          · rw [Finset.mem_coe, diagCell_mem_diagCells_iff]; exact hiD
          · rw [queenGraph_adj, queenAdj_iff_sub_or_add]
            refine ⟨fun heq ↦ hxy ?_, Or.inr (Or.inr (Or.inr ?_))⟩
            · have heq1 := congrArg Prod.fst heq
              have heq2 := congrArg Prod.snd heq
              simp only [val_diagCell] at heq1 heq2
              omega
            · simp only [val_diagCell]; omega

@[simp]
lemma isDiagDominating_zero_iff {D : Finset ℕ} : IsDiagDominating 0 D ↔ D = ∅ := by
  rw [isDiagDominating_iff]
  refine ⟨fun ⟨hbound, _⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
    have := hbound i hi; omega, fun h ↦ ?_⟩
  subst h
  simp

@[simp]
lemma isDiagDominating_empty_iff {n : ℕ} : IsDiagDominating n ∅ ↔ n = 0 := by
  rw [isDiagDominating_iff]
  refine ⟨fun ⟨_, hcond⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hn
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rcases hcond 1 h1 1 h1 (Finset.notMem_empty 1) (Finset.notMem_empty 1) with
    ⟨_, hne⟩ | ⟨hne, _⟩
  · exact absurd hne Finset.not_nonempty_empty
  · exact hne rfl

@[simp]
lemma isDiagDominating_Icc (n : ℕ) : IsDiagDominating n (Finset.Icc 1 n) := by
  rw [isDiagDominating_iff]
  refine ⟨fun i hi ↦ Finset.mem_Icc.mp hi, fun x hx _ _ hxnot _ ↦ (hxnot hx).elim⟩

@[simp]
lemma isDiagDominating_one_iff {D : Finset ℕ} : IsDiagDominating 1 D ↔ D = {1} := by
  rw [isDiagDominating_iff]
  refine ⟨fun ⟨hbound, hcond⟩ ↦ Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun i hi ↦ ?_⟩, ?_⟩
  · by_contra h1
    rcases hcond 1 (by simp) 1 (by simp) h1 h1 with ⟨_, ⟨i, hiD⟩⟩ | ⟨hne, _⟩
    · have := hbound i hiD
      exact h1 (by convert hiD; omega)
    · exact hne rfl
  · have := hbound i hi; omega
  · rintro rfl
    refine ⟨fun i hi ↦ by simp only [Finset.mem_singleton] at hi; omega, fun x hx y hy hxD _ ↦ ?_⟩
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hx hy hxD
    omega

lemma IsDiagDominating.nonempty_of_pos {n : ℕ} {D : Finset ℕ} (hn : 1 ≤ n)
    (hD : IsDiagDominating n D) : D.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  have := isDiagDominating_empty_iff.mp hD
  omega

lemma IsDiagDominating.mono {n : ℕ} {D₁ D₂ : Finset ℕ} (h₁ : IsDiagDominating n D₁)
    (hsub : D₁ ⊆ D₂) (hbound : ∀ i ∈ D₂, 1 ≤ i ∧ i ≤ n) : IsDiagDominating n D₂ :=
  ⟨hbound, h₁.isDominatingSet.mono fun _ hv ↦ diagCells_mono hsub hv⟩

/-- The **diagonal queens domination number** of the $n \times n$ square chessboard: the minimum
cardinality of a subset `D ⊆ {1, ..., n}` whose main-diagonal cells `(i, i)` dominate
`queenGraph (squareBoard n)`. -/
@[expose] noncomputable def diagDominationNumber (n : ℕ) : ℕ :=
  sInf {k | ∃ D : Finset ℕ, IsDiagDominating n D ∧ D.card = k}

lemma diagDominationNumber_def (n : ℕ) :
    diagDominationNumber n = sInf {k | ∃ D : Finset ℕ, IsDiagDominating n D ∧ D.card = k} := rfl

lemma diagDominationNumber_le_of_isDiagDominating {n : ℕ} {D : Finset ℕ}
    (hD : IsDiagDominating n D) : diagDominationNumber n ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- Every $n \ge 0$ admits a diagonally dominating set achieving `diagDominationNumber n`. -/
theorem exists_isDiagDominating_card_eq_diagDominationNumber (n : ℕ) :
    ∃ D : Finset ℕ, IsDiagDominating n D ∧ D.card = diagDominationNumber n :=
  Nat.sInf_mem (s := {k | ∃ D : Finset ℕ, IsDiagDominating n D ∧ D.card = k})
    ⟨(Finset.Icc 1 n).card, Finset.Icc 1 n, isDiagDominating_Icc n, rfl⟩

lemma diagDominationNumber_le (n : ℕ) : diagDominationNumber n ≤ n :=
  (diagDominationNumber_le_of_isDiagDominating (isDiagDominating_Icc n)).trans_eq (by
    rw [Nat.card_Icc]; omega)

lemma one_le_diagDominationNumber {n : ℕ} (hn : 1 ≤ n) : 1 ≤ diagDominationNumber n := by
  obtain ⟨D, hD, hcard⟩ := exists_isDiagDominating_card_eq_diagDominationNumber n
  rw [← hcard]
  exact Finset.card_pos.mpr (hD.nonempty_of_pos hn)

/-- The unrestricted queen domination number of `squareBoard n` is at most the diagonal queens
domination number. -/
theorem dominationNumber_queenGraph_le_diagDominationNumber (n : ℕ) :
    (queenGraph (squareBoard n)).dominationNumber ≤ diagDominationNumber n := by
  obtain ⟨D, hD, hcard⟩ := exists_isDiagDominating_card_eq_diagDominationNumber n
  rw [← hcard, ← card_diagCells_of_subset hD.1]
  exact (queenGraph (squareBoard n)).dominationNumber_le_of_isDominatingSet hD.isDominatingSet

/-- On the empty chessboard (`n = 0`), `diagDominationNumber 0 = 0`. -/
@[simp]
lemma diagDominationNumber_zero : diagDominationNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero (diagDominationNumber_le 0)

/-- On the `1 × 1` chessboard, `diagDominationNumber 1 = 1`. -/
@[simp]
lemma diagDominationNumber_one : diagDominationNumber 1 = 1 :=
  le_antisymm (diagDominationNumber_le 1) (one_le_diagDominationNumber le_rfl)

end DiagonalDomination

/-! ### 2. Parity Obstruction and Exact 3-AP-Free Reduction for `2 ≤ n` -/

section ThreeAPReduction

/-- Any two indices uncovered by a diagonally dominating set `D ⊆ {1, ..., n}` have the same
parity: `(x, y)` with `x + y` odd and `x, y ∉ D` cannot be attacked by any `(i, i)` with
`i ∈ D`. -/
theorem mod_two_eq_of_isDiagDominating {n : ℕ} {D : Finset ℕ} (hD : IsDiagDominating n D)
    {x y : ℕ} (hx : x ∈ Finset.Icc 1 n \ D) (hy : y ∈ Finset.Icc 1 n \ D) :
    x % 2 = y % 2 := by
  rw [Finset.mem_sdiff] at hx hy
  rcases (isDiagDominating_iff n D).mp hD with ⟨_, hcond⟩
  rcases hcond x hx.1 y hy.1 hx.2 hy.2 with ⟨rfl, _⟩ | ⟨_, i, _, hsum⟩
  · rfl
  · omega

/-- The complement `Finset.Icc 1 n \ D` of a diagonally dominating set cannot contain both an
even and an odd integer. -/
theorem not_even_and_odd_of_isDiagDominating {n : ℕ} {D : Finset ℕ}
    (hD : IsDiagDominating n D) :
    ¬ ((∃ x ∈ Finset.Icc 1 n \ D, Even x) ∧ (∃ y ∈ Finset.Icc 1 n \ D, Odd y)) := by
  rintro ⟨⟨x, hx, heven⟩, ⟨y, hy, hodd⟩⟩
  have hmod := mod_two_eq_of_isDiagDominating hD hx hy
  rw [Nat.even_iff] at heven
  rw [Nat.odd_iff] at hodd
  omega

/-- Every element of `Finset.Icc 1 n \ D` has the same parity whenever `D` is diagonally
dominating. -/
theorem all_even_or_all_odd_of_isDiagDominating {n : ℕ} {D : Finset ℕ}
    (hD : IsDiagDominating n D) :
    (∀ x ∈ Finset.Icc 1 n \ D, Even x) ∨ (∀ x ∈ Finset.Icc 1 n \ D, Odd x) := by
  by_cases hodd : ∃ y ∈ Finset.Icc 1 n \ D, Odd y
  · right
    intro x hx
    obtain ⟨y, hy, hyodd⟩ := hodd
    have hmod := mod_two_eq_of_isDiagDominating hD hx hy
    rw [Nat.odd_iff] at hyodd ⊢
    omega
  · left
    intro x hx
    rw [Nat.even_iff]
    by_contra hne
    exact hodd ⟨x, hx, Nat.odd_iff.mpr (by omega)⟩

/-- The uncovered index set `Finset.Icc 1 n \ D` of a diagonally dominating set is `ThreeAPFree`. -/
theorem threeAPFree_of_isDiagDominating {n : ℕ} {D : Finset ℕ} (hD : IsDiagDominating n D) :
    ThreeAPFree (((Finset.Icc 1 n \ D : Finset ℕ) : Set ℕ)) := by
  intro a ha b hb c hc habc
  rw [Finset.mem_coe, Finset.mem_sdiff] at ha hb hc
  rcases (isDiagDominating_iff n D).mp hD with ⟨_, hcond⟩
  rcases hcond a ha.1 c hc.1 ha.2 hc.2 with ⟨hac, _⟩ | ⟨_, i, hiD, hsum⟩
  · omega
  · have hbi : b = i := by omega
    exact False.elim (hb.2 (hbi ▸ hiD))

/-- When `Finset.Icc 1 n \ D` consists entirely of odd integers, its compression `x ↦ (x + 1) / 2`
lies in `Finset.Icc 1 ((n + 1) / 2)`, preserves cardinality, and is `ThreeAPFree`. -/
theorem threeAPFree_oddCompress_of_isDiagDominating {n : ℕ} {D : Finset ℕ}
    (hD : IsDiagDominating n D) (hodd : ∀ x ∈ Finset.Icc 1 n \ D, Odd x) :
    ((Finset.Icc 1 n \ D).image fun x ↦ (x + 1) / 2) ⊆ Finset.Icc 1 ((n + 1) / 2) ∧
      ((Finset.Icc 1 n \ D).image fun x ↦ (x + 1) / 2).card = (Finset.Icc 1 n \ D).card ∧
        ThreeAPFree ((((Finset.Icc 1 n \ D).image fun x ↦ (x + 1) / 2 : Finset ℕ) : Set ℕ)) := by
  set S := Finset.Icc 1 n \ D
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxIcc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    have hxodd := Nat.odd_iff.mp (hodd x hx)
    have hyodd := Nat.odd_iff.mp (hodd y hy)
    omega
  · intro u hu v hv w hw huvw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv hw
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨c, hc, rfl⟩ := hw
    have haodd := Nat.odd_iff.mp (hodd a ha)
    have hbodd := Nat.odd_iff.mp (hodd b hb)
    have hcodd := Nat.odd_iff.mp (hodd c hc)
    have hab : a = b :=
      threeAPFree_of_isDiagDominating hD (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
        (Finset.mem_coe.mpr hc) (by omega)
    rw [hab]

/-- When `Finset.Icc 1 n \ D` consists entirely of even integers, its compression `x ↦ x / 2`
lies in `Finset.Icc 1 ((n + 1) / 2)`, preserves cardinality, and is `ThreeAPFree`. -/
theorem threeAPFree_evenCompress_of_isDiagDominating {n : ℕ} {D : Finset ℕ}
    (hD : IsDiagDominating n D) (heven : ∀ x ∈ Finset.Icc 1 n \ D, Even x) :
    ((Finset.Icc 1 n \ D).image fun x ↦ x / 2) ⊆ Finset.Icc 1 ((n + 1) / 2) ∧
      ((Finset.Icc 1 n \ D).image fun x ↦ x / 2).card = (Finset.Icc 1 n \ D).card ∧
        ThreeAPFree ((((Finset.Icc 1 n \ D).image fun x ↦ x / 2 : Finset ℕ) : Set ℕ)) := by
  set S := Finset.Icc 1 n \ D
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxIcc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
    have hxeven := Nat.even_iff.mp (heven x hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    have hxeven := Nat.even_iff.mp (heven x hx)
    have hyeven := Nat.even_iff.mp (heven y hy)
    omega
  · intro u hu v hv w hw huvw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv hw
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨c, hc, rfl⟩ := hw
    have haeven := Nat.even_iff.mp (heven a ha)
    have hbeven := Nat.even_iff.mp (heven b hb)
    have hceven := Nat.even_iff.mp (heven c hc)
    have hab : a = b :=
      threeAPFree_of_isDiagDominating hD (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
        (Finset.mem_coe.mpr hc) (by omega)
    rw [hab]

private lemma card_le_rothNumberNat_of_subset_Icc {m : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 m) (hTap : ThreeAPFree (T : Set ℕ)) :
    T.card ≤ rothNumberNat m := by
  let T' := T.image fun c ↦ c - 1
  have hTcard : T'.card = T.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
    have ha1 := (Finset.mem_Icc.mp (hT ha)).1
    have hb1 := (Finset.mem_Icc.mp (hT hb)).1
    omega
  have hTlt : ∀ y ∈ T', y < m := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    have hcIcc := Finset.mem_Icc.mp (hT hc)
    omega
  have hT'ap : ThreeAPFree (T' : Set ℕ) := by
    intro x hx y hy z hz hxyz
    simp only [T', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hz
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨c, hc, rfl⟩ := hz
    have ha1 := (Finset.mem_Icc.mp (hT ha)).1
    have hb1 := (Finset.mem_Icc.mp (hT hb)).1
    have hc1 := (Finset.mem_Icc.mp (hT hc)).1
    have hab : a = b := hTap ha hb hc (by omega)
    rw [hab]
  exact hT'ap.le_rothNumberNat T' hTlt hTcard

/-- Lower bound for diagonal domination: every diagonally dominating set `D` on `squareBoard n`
has cardinality at least `n - rothNumberNat ((n + 1) / 2)`. -/
theorem sub_rothNumberNat_le_card_of_isDiagDominating {n : ℕ} {D : Finset ℕ}
    (hD : IsDiagDominating n D) :
    n - rothNumberNat ((n + 1) / 2) ≤ D.card := by
  have hScard : (Finset.Icc 1 n \ D).card ≤ rothNumberNat ((n + 1) / 2) := by
    rcases all_even_or_all_odd_of_isDiagDominating hD with heven | hodd
    · obtain ⟨hsub, hcard, hap⟩ := threeAPFree_evenCompress_of_isDiagDominating hD heven
      rw [← hcard]
      exact card_le_rothNumberNat_of_subset_Icc hsub hap
    · obtain ⟨hsub, hcard, hap⟩ := threeAPFree_oddCompress_of_isDiagDominating hD hodd
      rw [← hcard]
      exact card_le_rothNumberNat_of_subset_Icc hsub hap
  have hsum : (Finset.Icc 1 n \ D).card + D.card = n := by
    rw [Finset.card_sdiff_add_card_eq_card hD.subset_Icc, Nat.card_Icc]
    omega
  omega

private lemma oddLift_subset_Icc {n : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 ((n + 1) / 2)) :
    (T.image fun c ↦ 2 * c - 1) ⊆ Finset.Icc 1 n := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  have hcIcc := Finset.mem_Icc.mp (hT hc)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma card_oddLift (T : Finset ℕ) : (T.image fun c ↦ 2 * c - 1).card = T.card :=
  Finset.card_image_of_injective T fun _ _ h ↦ by omega

/-- For `n ≥ 2` and any `T ⊆ Finset.Icc 1 ((n + 1) / 2)`, the complement
`Finset.Icc 1 n \ T.image (fun c ↦ 2 * c - 1)` is nonempty because `#T ≤ (n + 1) / 2 < n`. -/
theorem nonempty_Icc_sdiff_oddLift {n : ℕ} (hn : 2 ≤ n) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 ((n + 1) / 2)) :
    (Finset.Icc 1 n \ T.image fun c ↦ 2 * c - 1).Nonempty := by
  rw [← Finset.card_pos]
  have hsub := oddLift_subset_Icc hT
  have hcardS : (T.image fun c ↦ 2 * c - 1).card ≤ (n + 1) / 2 := by
    rw [card_oddLift]
    exact (Finset.card_le_card hT).trans_eq (by rw [Nat.card_Icc]; omega)
  rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc]
  omega

/-- Exact cardinality of `Finset.Icc 1 n \ T.image (fun c ↦ 2 * c - 1)` for
`T ⊆ Finset.Icc 1 ((n + 1) / 2)`. -/
theorem card_Icc_sdiff_oddLift {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 ((n + 1) / 2)) :
    (Finset.Icc 1 n \ T.image fun c ↦ 2 * c - 1).card = n - T.card := by
  rw [Finset.card_sdiff_of_subset (oddLift_subset_Icc hT), card_oddLift, Nat.card_Icc]
  omega

/-- Conversely, for `2 ≤ n` and any `ThreeAPFree` subset `T ⊆ Finset.Icc 1 ((n + 1) / 2)`,
lifting `T` to odd indices `S = T.image (fun c ↦ 2 * c - 1)` produces a diagonally dominating set
`D = Finset.Icc 1 n \ S` on `squareBoard n`. -/
theorem isDiagDominating_Icc_sdiff_oddLift {n : ℕ} (hn : 2 ≤ n) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 ((n + 1) / 2)) (hTap : ThreeAPFree (T : Set ℕ)) :
    IsDiagDominating n (Finset.Icc 1 n \ T.image fun c ↦ 2 * c - 1) := by
  set S := T.image fun c ↦ 2 * c - 1
  set D := Finset.Icc 1 n \ S
  rw [isDiagDominating_iff]
  refine ⟨fun i hi ↦ Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1, fun x hx y hy hxD hyD ↦ ?_⟩
  have hxS : x ∈ S := by
    by_contra hxnot
    exact hxD (Finset.mem_sdiff.mpr ⟨hx, hxnot⟩)
  have hyS : y ∈ S := by
    by_contra hynot
    exact hyD (Finset.mem_sdiff.mpr ⟨hy, hynot⟩)
  by_cases hxy : x = y
  · exact Or.inl ⟨hxy, nonempty_Icc_sdiff_oddLift hn hT⟩
  · refine Or.inr ⟨hxy, ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyS
    have haIcc := Finset.mem_Icc.mp (hT ha)
    have hbIcc := Finset.mem_Icc.mp (hT hb)
    let i : ℕ := a + b - 1
    have hxIcc := Finset.mem_Icc.mp hx
    have hyIcc := Finset.mem_Icc.mp hy
    have hiIcc : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinotS : i ∉ S := by
      intro hiS
      obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp hiS
      have hcIcc := Finset.mem_Icc.mp (hT hc)
      have hac : a = c := hTap ha hc hb (by dsimp [i] at hceq; omega)
      subst hac
      have hab : a = b := by dsimp [i] at hceq; omega
      exact hxy (by rw [hab])
    exact ⟨i, Finset.mem_sdiff.mpr ⟨hiIcc, hinotS⟩, by dsimp [i]; omega⟩

/-- **Diagonal Queens Domination Theorem**: for every `n ≥ 2`, the diagonal queens domination
number of the `n × n` chessboard equals `n - rothNumberNat ((n + 1) / 2)`. -/
theorem diagDominationNumber_eq_sub_rothNumberNat {n : ℕ} (hn : 2 ≤ n) :
    diagDominationNumber n = n - rothNumberNat ((n + 1) / 2) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht_sub, ht_card, ht_ap⟩ := rothNumberNat_spec ((n + 1) / 2)
    let T := t.image (· + 1)
    have hTsub : T ⊆ Finset.Icc 1 ((n + 1) / 2) := by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
      have hu_lt := Finset.mem_range.mp (ht_sub hu)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hTcard : T.card = rothNumberNat ((n + 1) / 2) := by
      rw [← ht_card]
      exact Finset.card_image_of_injective t fun _ _ h ↦ by omega
    have hTap : ThreeAPFree (T : Set ℕ) := by
      intro x hx y hy z hz hxyz
      simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hz
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨c, hc, rfl⟩ := hz
      have hab : a = b := ht_ap ha hb hc (by omega)
      rw [hab]
    have hdom := isDiagDominating_Icc_sdiff_oddLift hn hTsub hTap
    have hle := diagDominationNumber_le_of_isDiagDominating hdom
    rwa [card_Icc_sdiff_oddLift hTsub, hTcard] at hle
  · obtain ⟨D, hD, hcard⟩ := exists_isDiagDominating_card_eq_diagDominationNumber n
    rw [← hcard]
    exact sub_rothNumberNat_le_card_of_isDiagDominating hD

end ThreeAPReduction

/-! ### 3. Concrete Evaluations and Sharpness of `2 ≤ n` -/

section ConcreteChecks

private lemma rothNumberNat_one_eq : rothNumberNat 1 = 1 := by
  rw [rothNumberNat_def, Finset.range_one, addRothNumber_singleton]

private lemma rothNumberNat_two_eq : rothNumberNat 2 = 2 := by
  rw [rothNumberNat_def]
  refine ThreeAPFree.addRothNumber_eq ?_ |>.trans (by simp)
  intro a ha b hb c hc habc
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb hc
  omega

/-- On the `2 × 2` chessboard, `diagDominationNumber 2 = 1`. -/
theorem diagDominationNumber_two : diagDominationNumber 2 = 1 := by
  rw [diagDominationNumber_eq_sub_rothNumberNat (by omega), show (2 + 1) / 2 = 1 by rfl,
    rothNumberNat_one_eq]

/-- On the `3 × 3` chessboard, `diagDominationNumber 3 = 1`. -/
theorem diagDominationNumber_three : diagDominationNumber 3 = 1 := by
  rw [diagDominationNumber_eq_sub_rothNumberNat (by omega), show (3 + 1) / 2 = 2 by rfl,
    rothNumberNat_two_eq]

/-- On the `4 × 4` chessboard, `diagDominationNumber 4 = 2`. -/
theorem diagDominationNumber_four : diagDominationNumber 4 = 2 := by
  rw [diagDominationNumber_eq_sub_rothNumberNat (by omega), show (4 + 1) / 2 = 2 by rfl,
    rothNumberNat_two_eq]

/-- Sharpness of `2 ≤ n`: at `n = 1`, `diagDominationNumber 1 = 1` whereas
`1 - rothNumberNat ((1 + 1) / 2) = 0`. -/
theorem diagDominationNumber_one_ne_sub_rothNumberNat :
    diagDominationNumber 1 ≠ 1 - rothNumberNat ((1 + 1) / 2) := by
  rw [diagDominationNumber_one, show (1 + 1) / 2 = 1 by rfl, rothNumberNat_one_eq]
  decide

end ConcreteChecks

end Combinatorics.Chessboard
