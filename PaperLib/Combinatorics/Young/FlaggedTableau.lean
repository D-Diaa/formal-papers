module

public import PaperLib.Combinatorics.Young.ExcitedDiagram
public import TauCeti.Combinatorics.Young.SemistandardTableau
public import TauCeti.Combinatorics.Young.SkewTableau

/-!
# Flagged Semistandard Young Tableaux and Excited Diagrams

Flagged semistandard Young tableaux (`YoungDiagram.FlaggedSSYT`) and doubly-flagged skew
semistandard Young tableaux (`YoungDiagram.SkewFlaggedSSYT`) restrict the entries in row `i` of a
semistandard tableau to lie below a row bound `b i` (and above a lower row bound `a i` in the
skew setting). When `b = YoungDiagram.inducedFlagging lam mu` is the flagging induced by a pair
of Young diagrams `(lam, mu)`, sending each semistandard tableau `T` of shape `mu` to its
excited cell image `YoungDiagram.excitedImage T` yields a canonical bijection between
`FlaggedSSYT mu (inducedFlagging lam mu)` and `PaperLib.YoungDiagram.excitedDiagrams mu lam`.

This module develops the theory in `0`-based `YoungDiagram` coordinates:

1. **Diagonal-difference monotonicity (`YoungDiagram.ssyt_sub_fst_le`)**: for any semistandard
   Young tableau `T` of shape `mu` and cells `(i, j), (u, v) ∈ mu` with `i ≤ u` and `j ≤ v`,
   `(T i j : ℤ) - i ≤ (T u v : ℤ) - u`.
2. **Flagged and doubly-flagged skew tableaux**: `YoungDiagram.FlaggedSSYT` and
   `YoungDiagram.SkewFlaggedSSYT` with extensionality, entry bounds, alphabet enlargement
   (`FlaggedSSYT.castLE`), straight-shape equivalence (`SkewFlaggedSSYT.botEquiv`), and
   constructive `Fintype` instances.
3. **Induced flagging**: `YoungDiagram.inducedFlagging` (defined for arbitrary `lam, mu` without
   requiring `mu ≤ lam`), its universal equivalence `YoungDiagram.lt_inducedFlagging_iff`
   (`s < inducedFlagging lam mu r ↔ (mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s`), row-bound
   variant `YoungDiagram.succ_le_inducedFlagging_iff`, monotonicity
   `YoungDiagram.inducedFlagging_mono`, tail stabilization
   `YoungDiagram.inducedFlagging_eq_succ_of_rowLen_eq_zero`, positivity under containment
   `YoungDiagram.pos_inducedFlagging_of_le`, and diagonal-equality characterization
   `YoungDiagram.inducedFlagging_eq_succ_of_sub_eq`.
4. **Excited images and the flagged-tableau bijection**: `YoungDiagram.excitedCell`,
   `YoungDiagram.excitedImage`, neighbor characterizations (`YoungDiagram.excitedCell_inj`,
   `YoungDiagram.excitedCell_eq_east`, `YoungDiagram.excitedCell_eq_south`,
   `YoungDiagram.excitedCell_eq_southEast`), single-entry perturbation
   (`YoungDiagram.excitedImage_eq_of_eq_on_ne`), excitation membership and containment
   (`YoungDiagram.isExcitation_excitedImage`, `YoungDiagram.prod_excitedImage`,
   `YoungDiagram.excitedImage_mem_excitedDiagrams_iff`), and the canonical equivalences and
   weighted sum identity (`YoungDiagram.ssytEquivExcitation`,
   `YoungDiagram.flaggedSSYTEquivExcitedDiagrams`,
   `YoungDiagram.sum_prod_excitedDiagrams_eq_sum_flaggedSSYT`).
5. **Concrete benchmark witnesses**: `YoungDiagram.flaggedSSYT_fourFourThree_threeOne_card`
   (`7` flagged tableaux matching the `7` excited diagrams of `(4, 4, 3) / (3, 1)`),
   `YoungDiagram.inducedFlagging_bot_singleton_zero`,
   `YoungDiagram.pos_inducedFlagging_fourFourThree_threeOne_zero`, and
   `YoungDiagram.skewFlaggedSSYT_fourFourThree_threeOne_nonempty`.

## Main declarations

- `YoungDiagram.ssyt_sub_fst_le`: diagonal-difference monotonicity for semistandard tableaux.
- `YoungDiagram.FlaggedSSYT`, `YoungDiagram.FlaggedSSYT.ext`, `YoungDiagram.FlaggedSSYT.entry_lt`,
  `YoungDiagram.FlaggedSSYT.le_entry`, `YoungDiagram.FlaggedSSYT.castLE`,
  `YoungDiagram.FlaggedSSYT.coe_castLE`, `YoungDiagram.FlaggedSSYT.instFinite`,
  `YoungDiagram.FlaggedSSYT.instFintype`: flagged semistandard Young tableaux.
- `YoungDiagram.SkewFlaggedSSYT`, `YoungDiagram.SkewFlaggedSSYT.ext`,
  `YoungDiagram.SkewFlaggedSSYT.le_entry`, `YoungDiagram.SkewFlaggedSSYT.entry_lt`,
  `YoungDiagram.SkewFlaggedSSYT.isEmpty_of_not_le`, `YoungDiagram.SkewFlaggedSSYT.botEquiv`,
  `YoungDiagram.SkewFlaggedSSYT.botEquiv_apply`,
  `YoungDiagram.SkewFlaggedSSYT.botEquiv_symm_apply`, `YoungDiagram.SkewFlaggedSSYT.instFinite`,
  `YoungDiagram.SkewFlaggedSSYT.instFintype`: doubly-flagged skew semistandard Young tableaux.
- `YoungDiagram.inducedFlagging`, `YoungDiagram.inducedFlagging_def`,
  `YoungDiagram.lt_inducedFlagging_iff`, `YoungDiagram.succ_le_inducedFlagging_iff`,
  `YoungDiagram.inducedFlagging_mono`,
  `YoungDiagram.inducedFlagging_eq_succ_of_rowLen_eq_zero`,
  `YoungDiagram.pos_inducedFlagging_of_le`, `YoungDiagram.inducedFlagging_eq_succ_of_sub_eq`:
  induced flagging and its universal and structural properties.
- `YoungDiagram.excitedCell`, `YoungDiagram.excitedCell_def`, `YoungDiagram.excitedCell_fst`,
  `YoungDiagram.excitedCell_snd`, `YoungDiagram.excitedImage`, `YoungDiagram.excitedImage_def`,
  `YoungDiagram.mem_excitedImage`, `YoungDiagram.excitedCell_inj`,
  `YoungDiagram.excitedCell_eq_east`, `YoungDiagram.excitedCell_eq_south`,
  `YoungDiagram.excitedCell_eq_southEast`, `YoungDiagram.excitedImage_eq_of_eq_on_ne`,
  `YoungDiagram.isExcitation_excitedImage`, `YoungDiagram.prod_excitedImage`,
  `YoungDiagram.excitedImage_mem_excitedDiagrams_iff`, `YoungDiagram.excitedImage_injective`,
  `YoungDiagram.exists_excitedImage_eq`, `YoungDiagram.ssytEquivExcitation`,
  `YoungDiagram.coe_ssytEquivExcitation`, `YoungDiagram.flaggedSSYTEquivExcitedDiagrams`,
  `YoungDiagram.coe_flaggedSSYTEquivExcitedDiagrams`,
  `YoungDiagram.sum_prod_excitedDiagrams_eq_sum_flaggedSSYT`:
  excited image map and bijections with excitations and excited diagrams.
- `YoungDiagram.flaggedSSYT_fourFourThree_threeOne_card`,
  `YoungDiagram.inducedFlagging_bot_singleton_zero`,
  `YoungDiagram.pos_inducedFlagging_fourFourThree_threeOne_zero`,
  `YoungDiagram.skewFlaggedSSYT_fourFourThree_threeOne_nonempty`:
  concrete enumeration, boundary, and skew witnesses.
-/

@[expose] public section

namespace YoungDiagram

open PaperLib.YoungDiagram

/-! ### Diagonal-difference monotonicity for semistandard tableaux -/

/-- Diagonal-difference monotonicity for semistandard Young tableaux: if `(u, v) ∈ μ` lies
weakly below and to the right of `(i, j)` (`i ≤ u` and `j ≤ v`), then
`(T i j : ℤ) - i ≤ (T u v : ℤ) - u`. -/
theorem ssyt_sub_fst_le {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {i j u v : ℕ} (hi : i ≤ u) (hj : j ≤ v) (huv : (u, v) ∈ μ) :
    (T i j : ℤ) - i ≤ (T u v : ℤ) - u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hcol : ∀ t ≤ d, (T i j : ℤ) - i ≤ (T (i + t) j : ℤ) - (i + t : ℕ) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hmem : (i + t + 1, j) ∈ μ := μ.up_left_mem (by omega) hj huv
      have hlt : T (i + t) j < T (i + t).succ j := T.col_strict (Nat.lt_succ_self _) hmem
      have ih' := ih (by omega)
      rw [Nat.add_succ]
      omega
  have hrow := T.row_weak_of_le hj huv
  have hc := hcol d le_rfl
  omega

/-! ### Flagged and doubly-flagged skew semistandard Young tableaux -/

/-- A `b`-flagged semistandard Young tableau of shape `μ` (in `0`-based coordinates): a
semistandard Young tableau `val` of shape `μ` whose entries in row `i` satisfy `val i j < b i`. -/
structure FlaggedSSYT (μ : YoungDiagram) (b : ℕ → ℕ) where
  /-- The underlying semistandard Young tableau of shape `μ`. -/
  val : SemistandardYoungTableau μ
  /-- Row-wise upper flag bound: every cell `(i, j) ∈ μ` satisfies `val i j < b i`. -/
  entry_lt' : ∀ i j : ℕ, (i, j) ∈ μ → val i j < b i

namespace FlaggedSSYT

/-- Two `b`-flagged semistandard tableaux of shape `μ` with the same entries on `μ` are
equal. -/
@[ext]
theorem ext {μ : YoungDiagram} {b : ℕ → ℕ} {T U : FlaggedSSYT μ b}
    (h : ∀ i j : ℕ, (i, j) ∈ μ → T.val i j = U.val i j) : T = U := by
  cases T
  cases U
  congr
  refine SemistandardYoungTableau.ext fun i j ↦ ?_
  by_cases hij : (i, j) ∈ μ
  · exact h i j hij
  · rw [SemistandardYoungTableau.zeros _ hij, SemistandardYoungTableau.zeros _ hij]

/-- Every cell entry of a `b`-flagged semistandard tableau lies strictly below its row flag
`b i`. -/
theorem entry_lt {μ : YoungDiagram} {b : ℕ → ℕ} (T : FlaggedSSYT μ b) {i j : ℕ}
    (h : (i, j) ∈ μ) : T.val i j < b i :=
  T.entry_lt' i j h

/-- Every cell `(i, j) ∈ μ` of a `b`-flagged semistandard tableau has entry at least `i`. -/
theorem le_entry {μ : YoungDiagram} {b : ℕ → ℕ} (T : FlaggedSSYT μ b) {i j : ℕ}
    (h : (i, j) ∈ μ) : i ≤ T.val i j :=
  SemistandardYoungTableau.le_entry T.val h

/-- Enlarge the row flags of a `b₁`-flagged semistandard tableau along a pointwise bound
`∀ i, b₁ i ≤ b₂ i`. -/
def castLE {μ : YoungDiagram} {b₁ b₂ : ℕ → ℕ} (h : ∀ i, b₁ i ≤ b₂ i)
    (T : FlaggedSSYT μ b₁) : FlaggedSSYT μ b₂ :=
  ⟨T.val, fun i _ hij ↦ (T.entry_lt hij).trans_le (h i)⟩

/-- Enlarging row flags leaves the underlying semistandard tableau unchanged. -/
@[simp]
theorem coe_castLE {μ : YoungDiagram} {b₁ b₂ : ℕ → ℕ} (h : ∀ i, b₁ i ≤ b₂ i)
    (T : FlaggedSSYT μ b₁) : (T.castLE h).val = T.val :=
  rfl

/-- There are finitely many `b`-flagged semistandard tableaux of shape `μ`. -/
instance instFinite (μ : YoungDiagram) (b : ℕ → ℕ) : Finite (FlaggedSSYT μ b) := by
  refine Finite.of_injective
    (β := μ.cells → Fin ((Finset.range (μ.colLen 0)).sup b))
    (fun T c ↦ ⟨T.val c.1.1 c.1.2, (T.entry_lt ((mem_cells _).mp c.2)).trans_le
      (Finset.le_sup (Finset.mem_range.mpr
        (lt_colLen_zero_of_mem ((mem_cells _).mp c.2))))⟩) ?_
  intro T U hTU
  exact ext fun i j hij ↦ congrArg Fin.val (congrFun hTU ⟨(i, j), (mem_cells _).mpr hij⟩)

/-- Canonical `Fintype` instance on `FlaggedSSYT μ b`. -/
noncomputable instance instFintype (μ : YoungDiagram) (b : ℕ → ℕ) :
    Fintype (FlaggedSSYT μ b) :=
  .ofFinite _

end FlaggedSSYT

/-- A doubly-flagged skew semistandard Young tableau of skew shape `outer / inner` with lower
row bounds `a` and strict upper row bounds `b` (in `0`-based coordinates). -/
structure SkewFlaggedSSYT (inner outer : YoungDiagram) (a b : ℕ → ℕ) where
  /-- The underlying skew semistandard Young tableau of shape `outer / inner`. -/
  val : TauCeti.SkewSemistandardYoungTableau inner outer
  /-- Row-wise lower and strict upper flag bounds on skew cells
  `(i, j) ∈ outer.cells \ inner.cells`. -/
  bounds' : ∀ i j : ℕ, (i, j) ∈ outer.cells \ inner.cells → a i ≤ val i j ∧ val i j < b i

namespace SkewFlaggedSSYT

/-- Two doubly-flagged skew tableaux of the same shape with equal entries on the skew cells are
equal. -/
@[ext]
theorem ext {inner outer : YoungDiagram} {a b : ℕ → ℕ}
    {T U : SkewFlaggedSSYT inner outer a b}
    (h : ∀ i j : ℕ, (i, j) ∈ outer.cells \ inner.cells → T.val i j = U.val i j) : T = U := by
  cases T
  cases U
  congr
  refine TauCeti.SkewSemistandardYoungTableau.ext fun i j ↦ ?_
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells
  · exact h i j hc
  · rw [TauCeti.SkewSemistandardYoungTableau.zeros_of_notMem_sdiff _ hc,
      TauCeti.SkewSemistandardYoungTableau.zeros_of_notMem_sdiff _ hc]

/-- Every skew cell entry of a doubly-flagged skew tableau is at least its lower row bound
`a i`. -/
theorem le_entry {inner outer : YoungDiagram} {a b : ℕ → ℕ}
    (T : SkewFlaggedSSYT inner outer a b) {i j : ℕ}
    (h : (i, j) ∈ outer.cells \ inner.cells) : a i ≤ T.val i j :=
  (T.bounds' i j h).1

/-- Every skew cell entry of a doubly-flagged skew tableau lies strictly below its upper row
bound `b i`. -/
theorem entry_lt {inner outer : YoungDiagram} {a b : ℕ → ℕ}
    (T : SkewFlaggedSSYT inner outer a b) {i j : ℕ}
    (h : (i, j) ∈ outer.cells \ inner.cells) : T.val i j < b i :=
  (T.bounds' i j h).2

/-- There are no doubly-flagged skew tableaux of shape `outer / inner` unless
`inner ≤ outer`. -/
theorem isEmpty_of_not_le {inner outer : YoungDiagram} {a b : ℕ → ℕ}
    (h : ¬ inner ≤ outer) : IsEmpty (SkewFlaggedSSYT inner outer a b) :=
  ⟨fun T ↦ h T.val.le⟩

/-- Straight doubly-flagged skew tableaux with zero lower bound are equivalent to flagged
semistandard tableaux. -/
def botEquiv (μ : YoungDiagram) (b : ℕ → ℕ) :
    SkewFlaggedSSYT ⊥ μ (fun _ ↦ 0) b ≃ FlaggedSSYT μ b where
  toFun T := ⟨TauCeti.SkewSemistandardYoungTableau.botEquiv μ T.val, fun i j hc ↦ by
    rw [TauCeti.SkewSemistandardYoungTableau.botEquiv_apply]
    exact T.entry_lt (by simpa using hc)⟩
  invFun T := ⟨(TauCeti.SkewSemistandardYoungTableau.botEquiv μ).symm T.val, fun i j hc ↦
    ⟨Nat.zero_le _, by
      rw [TauCeti.SkewSemistandardYoungTableau.botEquiv_symm_apply]
      exact T.entry_lt (by simpa using hc)⟩⟩
  left_inv T := by
    ext i j _
    simp
  right_inv T := by
    ext i j _
    simp

/-- The straight-shape equivalence `SkewFlaggedSSYT.botEquiv` preserves every entry. -/
@[simp]
theorem botEquiv_apply (μ : YoungDiagram) (b : ℕ → ℕ)
    (T : SkewFlaggedSSYT ⊥ μ (fun _ ↦ 0) b) (i j : ℕ) :
    (botEquiv μ b T).val i j = T.val i j := by
  simp [botEquiv]

/-- The inverse of `SkewFlaggedSSYT.botEquiv` preserves every entry. -/
@[simp]
theorem botEquiv_symm_apply (μ : YoungDiagram) (b : ℕ → ℕ)
    (T : FlaggedSSYT μ b) (i j : ℕ) :
    ((botEquiv μ b).symm T).val i j = T.val i j := by
  simp [botEquiv]

/-- There are finitely many doubly-flagged skew tableaux of shape `outer / inner`. -/
instance instFinite (inner outer : YoungDiagram) (a b : ℕ → ℕ) :
    Finite (SkewFlaggedSSYT inner outer a b) := by
  refine Finite.of_injective
    (β := ↥(outer.cells \ inner.cells) → Fin ((Finset.range (outer.colLen 0)).sup b))
    (fun T c ↦ ⟨T.val c.1.1 c.1.2, (T.entry_lt c.2).trans_le
      (Finset.le_sup (Finset.mem_range.mpr
        (lt_colLen_zero_of_mem ((mem_cells _).mp (Finset.sdiff_subset c.2)))))⟩) ?_
  intro T U hTU
  exact ext fun i j hc ↦ congrArg Fin.val (congrFun hTU ⟨(i, j), hc⟩)

/-- Canonical `Fintype` instance on `SkewFlaggedSSYT inner outer a b`. -/
noncomputable instance instFintype (inner outer : YoungDiagram) (a b : ℕ → ℕ) :
    Fintype (SkewFlaggedSSYT inner outer a b) :=
  .ofFinite _

end SkewFlaggedSSYT

/-! ### Induced flagging -/

/-- The flagging induced by two Young diagrams `lam` and `mu` (not necessarily satisfying
`mu ≤ lam`), counting the rows `s` such that `(mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s`.
In `1`-based indexing this corresponds to `b_{r+1} ∈ ℕ`. -/
def inducedFlagging (lam mu : YoungDiagram) (r : ℕ) : ℕ :=
  ((Finset.range (lam.colLen 0 + r + 1)).filter
    fun s ↦ (mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s).card

/-- Definitional formula for `YoungDiagram.inducedFlagging`. -/
theorem inducedFlagging_def (lam mu : YoungDiagram) (r : ℕ) :
    inducedFlagging lam mu r =
      ((Finset.range (lam.colLen 0 + r + 1)).filter
        fun s ↦ (mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s).card :=
  rfl

private theorem finset_eq_range_card_of_downward {S : Finset ℕ}
    (hdown : ∀ t s, t ≤ s → s ∈ S → t ∈ S) : S = Finset.range S.card := by
  refine Finset.eq_of_subset_of_card_le (fun s hs ↦ Finset.mem_range.mpr ?_)
    (by rw [Finset.card_range])
  have hsub : Finset.range (s + 1) ⊆ S :=
    fun t ht ↦ hdown t s (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hs
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  omega

/-- Universal property of `YoungDiagram.inducedFlagging`: `s < inducedFlagging lam mu r` if and
only if `(mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s`. -/
theorem lt_inducedFlagging_iff (lam mu : YoungDiagram) (r s : ℕ) :
    s < inducedFlagging lam mu r ↔ (mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s := by
  let S : Finset ℕ := (Finset.range (lam.colLen 0 + r + 1)).filter
    fun k ↦ (mu.rowLen r : ℤ) - r ≤ (lam.rowLen k : ℤ) - k
  have hS : S = Finset.range S.card := by
    refine finset_eq_range_card_of_downward fun t k htk hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    have hanti := lam.rowLen_anti t k htk
    exact ⟨by omega, by omega⟩
  change s < S.card ↔ (mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s
  rw [← Finset.mem_range, ← hS, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hge
  have hzero : lam.rowLen s = 0 := rowLen_eq_zero_of_colLen_le (by omega)
  omega

/-- Row-bound characterization of `YoungDiagram.inducedFlagging`:
`s + 1 ≤ inducedFlagging lam mu r` if and only if
`(mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s`. -/
theorem succ_le_inducedFlagging_iff {lam mu : YoungDiagram} {r s : ℕ} :
    s + 1 ≤ inducedFlagging lam mu r ↔ (mu.rowLen r : ℤ) - r ≤ (lam.rowLen s : ℤ) - s :=
  Nat.succ_le_iff.trans (lt_inducedFlagging_iff lam mu r s)

/-- The induced flagging `r ↦ inducedFlagging lam mu r` is weakly increasing. -/
theorem inducedFlagging_mono {lam mu : YoungDiagram} : Monotone (inducedFlagging lam mu) := by
  intro r₁ r₂ hr
  by_contra hlt
  have hlt' : inducedFlagging lam mu r₂ < inducedFlagging lam mu r₁ := Nat.lt_of_not_le hlt
  have h1 := (lt_inducedFlagging_iff lam mu r₁ (inducedFlagging lam mu r₂)).mp hlt'
  have hanti := mu.rowLen_anti r₁ r₂ hr
  have h2 : (mu.rowLen r₂ : ℤ) - r₂ ≤ (lam.rowLen (inducedFlagging lam mu r₂) : ℤ) -
      inducedFlagging lam mu r₂ := by omega
  exact (lt_irrefl _) ((lt_inducedFlagging_iff lam mu r₂ (inducedFlagging lam mu r₂)).mpr h2)

/-- Once `mu.rowLen r = 0` and `lam.rowLen (r + 1) = 0`, the induced flagging stabilizes to
`inducedFlagging lam mu r = r + 1`. -/
theorem inducedFlagging_eq_succ_of_rowLen_eq_zero {lam mu : YoungDiagram} {r : ℕ}
    (hmu : mu.rowLen r = 0) (hlam : lam.rowLen (r + 1) = 0) :
    inducedFlagging lam mu r = r + 1 := by
  have hlt : r < inducedFlagging lam mu r := by
    rw [lt_inducedFlagging_iff, hmu]
    omega
  have hnlt : ¬ r + 1 < inducedFlagging lam mu r := by
    rw [lt_inducedFlagging_iff, hmu, hlam]
    omega
  omega

/-- When `mu ≤ lam`, every entry of `inducedFlagging lam mu` is positive. -/
theorem pos_inducedFlagging_of_le {mu lam : YoungDiagram} (h : mu ≤ lam) (r : ℕ) :
    0 < inducedFlagging lam mu r := by
  have hr : r < inducedFlagging lam mu r := by
    rw [lt_inducedFlagging_iff]
    have hrow : mu.rowLen r ≤ lam.rowLen r := by
      by_contra hlt
      have hmem : (r, lam.rowLen r) ∈ mu := mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hlt)
      exact (mem_iff_lt_rowLen.mp (h hmem)).false
    omega
  omega

/-- If `(mu.rowLen r : ℤ) - r = (lam.rowLen s : ℤ) - s`, then
`inducedFlagging lam mu r = s + 1`. -/
theorem inducedFlagging_eq_succ_of_sub_eq {lam mu : YoungDiagram} {r s : ℕ}
    (h : (mu.rowLen r : ℤ) - r = (lam.rowLen s : ℤ) - s) :
    inducedFlagging lam mu r = s + 1 := by
  have hlt : s < inducedFlagging lam mu r :=
    (lt_inducedFlagging_iff lam mu r s).mpr h.le
  have hnlt : ¬ s + 1 < inducedFlagging lam mu r := by
    rw [lt_inducedFlagging_iff]
    have hanti := lam.rowLen_anti s (s + 1) (Nat.le_succ s)
    omega
  omega

/-! ### Excited image of a semistandard tableau and the flagged-tableau bijection -/

/-- The excited cell `c_{+T}` associated to a cell `c = (i, j)` and a semistandard tableau
`T`: `(T i j, T i j + j - i)`. -/
def excitedCell {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (c : ℕ × ℕ) : ℕ × ℕ :=
  (T c.1 c.2, T c.1 c.2 + c.2 - c.1)

/-- Definitional formula for `YoungDiagram.excitedCell`. -/
theorem excitedCell_def {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (c : ℕ × ℕ) :
    excitedCell T c = (T c.1 c.2, T c.1 c.2 + c.2 - c.1) :=
  rfl

/-- First coordinate of `YoungDiagram.excitedCell`. -/
@[simp]
theorem excitedCell_fst {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (c : ℕ × ℕ) :
    (excitedCell T c).1 = T c.1 c.2 :=
  rfl

/-- Second coordinate of `YoungDiagram.excitedCell`. -/
@[simp]
theorem excitedCell_snd {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (c : ℕ × ℕ) :
    (excitedCell T c).2 = T c.1 c.2 + c.2 - c.1 :=
  rfl

private theorem excitedCell_snd_int {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {i j : ℕ} (hij : (i, j) ∈ μ) :
    ((excitedCell T (i, j)).2 : ℤ) = (T i j : ℤ) + j - i := by
  have hle := SemistandardYoungTableau.le_entry T hij
  dsimp only [excitedCell_snd]
  omega

/-- The excited diagram `D(T) = {c_{+T} | c ∈ μ}` associated to a semistandard tableau `T` of
shape `μ`. -/
def excitedImage {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : Finset (ℕ × ℕ) :=
  μ.cells.image (excitedCell T)

/-- Definitional formula for `YoungDiagram.excitedImage`. -/
theorem excitedImage_def {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    excitedImage T = μ.cells.image (excitedCell T) :=
  rfl

/-- Membership characterization for `YoungDiagram.excitedImage`. -/
@[simp]
theorem mem_excitedImage {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (x : ℕ × ℕ) :
    x ∈ excitedImage T ↔ ∃ c ∈ μ, excitedCell T c = x := by
  simp [excitedImage]

/-- Injectivity of `c ↦ excitedCell T c` on the cells of `μ`. -/
theorem excitedCell_inj {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ) (h : excitedCell T d = excitedCell T c) :
    d = c := by
  rcases c with ⟨i, j⟩
  rcases d with ⟨u, v⟩
  have h1 : T u v = T i j := by simpa using congrArg Prod.fst h
  have h2 : ((excitedCell T (u, v)).2 : ℤ) = ((excitedCell T (i, j)).2 : ℤ) := by
    exact_mod_cast congrArg Prod.snd h
  rw [excitedCell_snd_int T hd, excitedCell_snd_int T hc] at h2
  rcases le_total i u with hiu | hui
  · have hmono := ssyt_sub_fst_le T hiu (by omega : j ≤ v) hd
    ext <;> omega
  · have hmono := ssyt_sub_fst_le T hui (by omega : v ≤ j) hc
    ext <;> omega

/-- Eastern neighbor characterization for `YoungDiagram.excitedCell`: if `excitedCell T d` is
immediately to the right of `excitedCell T c`, then `d` is immediately to the right of `c`
and `T d.1 d.2 = T c.1 c.2`. -/
theorem excitedCell_eq_east {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ)
    (h : excitedCell T d = ((excitedCell T c).1, (excitedCell T c).2 + 1)) :
    d = (c.1, c.2 + 1) ∧ T d.1 d.2 = T c.1 c.2 := by
  rcases c with ⟨i, j⟩
  rcases d with ⟨u, v⟩
  have h1 : T u v = T i j := by simpa using congrArg Prod.fst h
  have h2 : ((excitedCell T (u, v)).2 : ℤ) = ((excitedCell T (i, j)).2 : ℤ) + 1 := by
    exact_mod_cast congrArg Prod.snd h
  rw [excitedCell_snd_int T hd, excitedCell_snd_int T hc] at h2
  rcases le_or_gt i u with hiu | hui
  · have hmono := ssyt_sub_fst_le T hiu (by omega : j ≤ v) hd
    refine ⟨Prod.ext (by omega) (by omega), h1⟩
  · have hmono := ssyt_sub_fst_le T hui.le (by omega : v ≤ j) hc
    omega

/-- Southern neighbor characterization for `YoungDiagram.excitedCell`: if `excitedCell T d` is
immediately below `excitedCell T c`, then `d` is immediately below `c` and
`T d.1 d.2 = T c.1 c.2 + 1`. -/
theorem excitedCell_eq_south {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ)
    (h : excitedCell T d = ((excitedCell T c).1 + 1, (excitedCell T c).2)) :
    d = (c.1 + 1, c.2) ∧ T d.1 d.2 = T c.1 c.2 + 1 := by
  rcases c with ⟨i, j⟩
  rcases d with ⟨u, v⟩
  have h1 : T u v = T i j + 1 := by simpa using congrArg Prod.fst h
  have h2 : ((excitedCell T (u, v)).2 : ℤ) = ((excitedCell T (i, j)).2 : ℤ) := by
    exact_mod_cast congrArg Prod.snd h
  rw [excitedCell_snd_int T hd, excitedCell_snd_int T hc] at h2
  rcases lt_or_ge i u with hiu | hui
  · have hmono := ssyt_sub_fst_le T hiu.le (by omega : j ≤ v) hd
    refine ⟨Prod.ext (by omega) (by omega), h1⟩
  · have hmono := ssyt_sub_fst_le T hui (by omega : v ≤ j) hc
    omega

/-- Southeastern neighbor characterization for `YoungDiagram.excitedCell`: if
`excitedCell T d` is diagonally southeastern from `excitedCell T c`, then `d` is diagonally
southeastern from `c` and `T d.1 d.2 = T c.1 c.2 + 1`. -/
theorem excitedCell_eq_southEast {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {c d : ℕ × ℕ} (hc : c ∈ μ) (hd : d ∈ μ)
    (h : excitedCell T d = ((excitedCell T c).1 + 1, (excitedCell T c).2 + 1)) :
    d = (c.1 + 1, c.2 + 1) ∧ T d.1 d.2 = T c.1 c.2 + 1 := by
  rcases c with ⟨i, j⟩
  rcases d with ⟨u, v⟩
  have h1 : T u v = T i j + 1 := by simpa using congrArg Prod.fst h
  have h2 : ((excitedCell T (u, v)).2 : ℤ) = ((excitedCell T (i, j)).2 : ℤ) + 1 := by
    exact_mod_cast congrArg Prod.snd h
  rw [excitedCell_snd_int T hd, excitedCell_snd_int T hc] at h2
  rcases lt_or_ge i u with hiu | hui
  · have hmono := ssyt_sub_fst_le T hiu.le (by omega : j ≤ v) hd
    refine ⟨Prod.ext (by omega) (by omega), h1⟩
  · have hmono := ssyt_sub_fst_le T hui (by omega : v ≤ j) hc
    omega

/-- Changing a single entry of a semistandard tableau at `(i, j) ∈ μ` replaces the single cell
`excitedCell S (i, j)` in `excitedImage S` by `excitedCell T (i, j)`. -/
theorem excitedImage_eq_of_eq_on_ne {μ : YoungDiagram}
    (T S : SemistandardYoungTableau μ) {i j : ℕ} (hij : (i, j) ∈ μ)
    (h : ∀ c ∈ μ, c ≠ (i, j) → T c.1 c.2 = S c.1 c.2) :
    excitedImage T =
      insert (excitedCell T (i, j)) ((excitedImage S).erase (excitedCell S (i, j))) := by
  have hcell : ∀ c ∈ μ, c ≠ (i, j) → excitedCell T c = excitedCell S c := by
    intro c hc hne
    simp [excitedCell, h c hc hne]
  ext x
  rw [mem_excitedImage, Finset.mem_insert, Finset.mem_erase, mem_excitedImage]
  constructor
  · rintro ⟨c, hc, rfl⟩
    by_cases hci : c = (i, j)
    · subst hci
      exact .inl rfl
    · refine .inr ⟨fun heq ↦ hci (excitedCell_inj S hij hc ((hcell c hc hci).symm.trans heq)),
        c, hc, (hcell c hc hci).symm⟩
  · rintro (rfl | ⟨hne, c, hc, rfl⟩)
    · exact ⟨(i, j), hij, rfl⟩
    · have hci : c ≠ (i, j) := fun heq ↦ hne (by subst heq; rfl)
      exact ⟨c, hc, hcell c hc hci⟩

private noncomputable def decrementEntry {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j : ℕ) (hij : (i, j) ∈ μ)
    (hmin : ∀ d ∈ μ, d.1 + d.2 < i + j → T d.1 d.2 = d.1)
    (hlt : i < T i j) : SemistandardYoungTableau μ where
  entry u v := if (u, v) = (i, j) then T i j - 1 else T u v
  row_weak' {u v₁ v₂} hv huv₂ := by
    classical
    split_ifs with h1 h2 h2
    · exact le_rfl
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact (Nat.sub_le _ _).trans (T.row_weak hv huv₂)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      obtain ⟨j', hj'eq⟩ : ∃ j', v₂ = j' + 1 := ⟨v₂ - 1, by omega⟩
      subst hj'eq
      have hj' : (u, j') ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ j') hij
      have hrow := T.row_weak_of_le (by omega : v₁ ≤ j') hj'
      have heq := hmin (u, j') hj' (by omega)
      dsimp only at heq
      omega
    · exact T.row_weak hv huv₂
  col_strict' {u₁ u₂ v} hu hu₂v := by
    classical
    split_ifs with h1 h2 h2
    · exfalso
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨h21, _⟩
      omega
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      have hcol := T.col_strict hu hu₂v
      omega
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      obtain ⟨i', hi'eq⟩ : ∃ i', u₂ = i' + 1 := ⟨u₂ - 1, by omega⟩
      subst hi'eq
      have hi' : (i', v) ∈ μ := μ.up_left_mem (Nat.le_succ i') le_rfl hij
      have hcol := T.col_weak (by omega : u₁ ≤ i') hi'
      have heq := hmin (i', v) hi' (by omega)
      dsimp only at heq
      omega
    · exact T.col_strict hu hu₂v
  zeros' {u v} huv := by
    classical
    exact (ite_eq_right (fun (heq : (u, v) = (i, j)) ↦ huv (heq ▸ hij))).trans (T.zeros huv)

private theorem canExcite_decrementEntry {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i j : ℕ) (hij : (i, j) ∈ μ)
    (hmin : ∀ d ∈ μ, d.1 + d.2 < i + j → T d.1 d.2 = d.1)
    (hlt : i < T i j) :
    CanExcite (excitedImage (decrementEntry T i j hij hmin hlt))
      (excitedCell (decrementEntry T i j hij hmin hlt) (i, j)) := by
  let Tbar := decrementEntry T i j hij hmin hlt
  have hTbar_ij : Tbar i j = T i j - 1 := ite_eq_left rfl
  have hTbar_ne : ∀ c ∈ μ, c ≠ (i, j) → Tbar c.1 c.2 = T c.1 c.2 := by
    intro c _ hne
    exact ite_eq_right (fun heq ↦ hne (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
  refine ⟨(mem_excitedImage Tbar _).mpr ⟨(i, j), hij, rfl⟩, ?_, ?_, ?_⟩
  · rw [mem_excitedImage]
    rintro ⟨c, hc, hstep⟩
    obtain ⟨rfl, hval⟩ := excitedCell_eq_south Tbar hij hc hstep
    have hne : ((i + 1, j) : ℕ × ℕ) ≠ (i, j) := by simp
    have hcol := T.col_strict (by omega : i < i + 1) hc
    rw [hTbar_ne _ hc hne, hTbar_ij] at hval
    dsimp only at hcol hval
    omega
  · rw [mem_excitedImage]
    rintro ⟨c, hc, hstep⟩
    obtain ⟨rfl, hval⟩ := excitedCell_eq_east Tbar hij hc hstep
    have hne : ((i, j + 1) : ℕ × ℕ) ≠ (i, j) := by simp
    have hrow := T.row_weak (by omega : j < j + 1) hc
    rw [hTbar_ne _ hc hne, hTbar_ij] at hval
    dsimp only at hrow hval
    omega
  · rw [mem_excitedImage]
    rintro ⟨c, hc, hstep⟩
    obtain ⟨rfl, hval⟩ := excitedCell_eq_southEast Tbar hij hc hstep
    have hne : ((i + 1, j + 1) : ℕ × ℕ) ≠ (i, j) := by simp
    have h1 : (i + 1, j) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ j) hc
    have hcol := T.col_strict (by omega : i < i + 1) h1
    have hrow := T.row_weak_of_le (by omega : j ≤ j + 1) hc
    rw [hTbar_ne _ hc hne, hTbar_ij] at hval
    dsimp only at hcol hrow hval
    omega

/-- For every semistandard tableau `T` of shape `μ`, `excitedImage T` is an excitation of
`μ.cells`. -/
theorem isExcitation_excitedImage {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    IsExcitation μ.cells (excitedImage T) := by
  classical
  have hmain : ∀ (N : ℕ) (S : SemistandardYoungTableau μ),
      (∑ c ∈ μ.cells, (S c.1 c.2 - c.1)) = N → IsExcitation μ.cells (excitedImage S) := by
    intro N
    induction N with
    | zero =>
      intro S hsum
      have heq : excitedImage S = μ.cells := by
        ext ⟨a, b⟩
        rw [mem_excitedImage, mem_cells]
        constructor
        · rintro ⟨⟨u, v⟩, huv, heq⟩
          have hzero : S u v - u = 0 :=
            Finset.sum_eq_zero_iff.mp hsum (u, v) ((mem_cells _).mpr huv)
          have hle := SemistandardYoungTableau.le_entry S huv
          have hcell : excitedCell S (u, v) = (u, v) := by
            ext <;> dsimp only [excitedCell_fst, excitedCell_snd] <;> omega
          rw [hcell] at heq
          rwa [← heq]
        · intro hab
          have hzero : S a b - a = 0 :=
            Finset.sum_eq_zero_iff.mp hsum (a, b) ((mem_cells _).mpr hab)
          have hle := SemistandardYoungTableau.le_entry S hab
          exact ⟨(a, b), hab, by ext <;> dsimp only [excitedCell_fst, excitedCell_snd] <;> omega⟩
      rw [heq]
      exact isExcitation_refl μ.cells
    | succ N ih =>
      intro S hsum
      let A : Finset (ℕ × ℕ) := μ.cells.filter fun c ↦ c.1 < S c.1 c.2
      have hA : A.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
        have hzero : ∑ c ∈ μ.cells, (S c.1 c.2 - c.1) = 0 := by
          refine Finset.sum_eq_zero fun c hc ↦ ?_
          have hnlt := hne hc
          omega
        omega
      obtain ⟨⟨i, j⟩, hijA, hminA⟩ := Finset.exists_min_image A (fun c ↦ c.1 + c.2) hA
      rw [Finset.mem_filter, mem_cells] at hijA
      obtain ⟨hij, hlt⟩ := hijA
      have hmin : ∀ d ∈ μ, d.1 + d.2 < i + j → S d.1 d.2 = d.1 := by
        intro d hd hlt_sum
        have hdA : d ∉ A := fun hmem ↦ by have := hminA d hmem; omega
        rw [Finset.mem_filter, mem_cells, not_and] at hdA
        have hnlt := hdA hd
        have hle := SemistandardYoungTableau.le_entry S hd
        omega
      let Sbar := decrementEntry S i j hij hmin hlt
      have hsum_bar : ∑ c ∈ μ.cells, (Sbar c.1 c.2 - c.1) = N := by
        have h1 := Finset.add_sum_erase μ.cells (fun c ↦ S c.1 c.2 - c.1)
          ((mem_cells _).mpr hij)
        have h2 := Finset.add_sum_erase μ.cells (fun c ↦ Sbar c.1 c.2 - c.1)
          ((mem_cells _).mpr hij)
        have herase : ∑ c ∈ μ.cells.erase (i, j), (Sbar c.1 c.2 - c.1) =
            ∑ c ∈ μ.cells.erase (i, j), (S c.1 c.2 - c.1) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hne : c ≠ (i, j) := Finset.ne_of_mem_erase hc
          have hbar : Sbar c.1 c.2 = S c.1 c.2 :=
            ite_eq_right (fun heq ↦ hne (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
          rw [hbar]
        have hij_bar : Sbar (i, j).1 (i, j).2 = S (i, j).1 (i, j).2 - 1 := ite_eq_left rfl
        have hlt' : (i, j).1 < S (i, j).1 (i, j).2 := hlt
        omega
      have hex_bar := ih Sbar hsum_bar
      have hcan := canExcite_decrementEntry S i j hij hmin hlt
      have himg : excitedImage S =
          excitedMove (excitedCell Sbar (i, j)) (excitedImage Sbar) := by
        have hne_eq : ∀ c ∈ μ, c ≠ (i, j) → S c.1 c.2 = Sbar c.1 c.2 := by
          intro c _ hne
          exact (ite_eq_right (fun heq ↦ hne
            (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))).symm
        rw [excitedImage_eq_of_eq_on_ne S Sbar hij hne_eq, excitedMove_def]
        have hcell_eq : excitedCell S (i, j) =
            ((excitedCell Sbar (i, j)).1 + 1, (excitedCell Sbar (i, j)).2 + 1) := by
          have hij_bar : Sbar i j = S i j - 1 := ite_eq_left rfl
          have hlt' : i < S i j := hlt
          refine Prod.ext (by change S i j = Sbar i j + 1; omega) ?_
          change S i j + j - i = (Sbar i j + j - i) + 1
          omega
        rw [hcell_eq]
      exact hex_bar.trans (IsExcitedStep.isExcitation ⟨_, hcan, himg⟩)
  exact hmain _ T rfl

/-- Weight-product identity over `excitedImage T`: a product over `x ∈ excitedImage T` equals the
corresponding product over cells `c ∈ μ.cells`. -/
theorem prod_excitedImage {μ : YoungDiagram} {M : Type*} [CommMonoid M]
    (T : SemistandardYoungTableau μ) (f : ℕ → ℕ → M) :
    ∏ x ∈ excitedImage T, f x.1 x.2 =
      ∏ c ∈ μ.cells, f (T c.1 c.2) (T c.1 c.2 + c.2 - c.1) := by
  rw [excitedImage_def, Finset.prod_image
    (fun c hc d hd h ↦ excitedCell_inj T (by simpa using hd) (by simpa using hc) h)]
  rfl

/-- Containment characterization: `excitedImage T` lies inside `lam` (and hence belongs to
`excitedDiagrams μ lam`) if and only if `T` is `inducedFlagging lam mu`-flagged. -/
theorem excitedImage_mem_excitedDiagrams_iff {μ : YoungDiagram} (lam : YoungDiagram)
    (T : SemistandardYoungTableau μ) :
    excitedImage T ∈ excitedDiagrams μ lam ↔
      ∀ i j : ℕ, (i, j) ∈ μ → T i j < inducedFlagging lam μ i := by
  rw [mem_excitedDiagrams, and_iff_right (isExcitation_excitedImage T)]
  constructor
  · intro hsub i j hij
    have hjlen : j < μ.rowLen i := mem_iff_lt_rowLen.mp hij
    let jmax := μ.rowLen i - 1
    have hjmax : (i, jmax) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
    have hcell : excitedCell T (i, jmax) ∈ lam :=
      (mem_cells _).mp (hsub ((mem_excitedImage T _).mpr ⟨(i, jmax), hjmax, rfl⟩))
    have hle_entry := SemistandardYoungTableau.le_entry T hjmax
    have hcol_lt : (excitedCell T (i, jmax)).2 < lam.rowLen (T i jmax) :=
      mem_iff_lt_rowLen.mp hcell
    dsimp only [excitedCell_snd] at hcol_lt
    have hk : T i jmax < inducedFlagging lam μ i := by
      rw [lt_inducedFlagging_iff]
      omega
    exact (T.row_weak_of_le (by omega) hjmax).trans_lt hk
  · intro hb x hx
    rw [mem_excitedImage] at hx
    rcases hx with ⟨⟨i, j⟩, hij, rfl⟩
    rw [mem_cells, mem_iff_lt_rowLen]
    dsimp only [excitedCell_fst, excitedCell_snd]
    have hk := (lt_inducedFlagging_iff lam μ i (T i j)).mp (hb i j hij)
    have hjlen : j < μ.rowLen i := mem_iff_lt_rowLen.mp hij
    have hle_entry := SemistandardYoungTableau.le_entry T hij
    omega

private theorem eq_of_excitedImage_eq_aux {μ : YoungDiagram}
    (T S : SemistandardYoungTableau μ)
    (himg : excitedImage T = excitedImage S) {i j : ℕ} (hij : (i, j) ∈ μ)
    (hmin : ∀ u v, (u, v) ∈ μ → u < i → T u v = S u v)
    (hlt : S i j < T i j) : False := by
  have hmem : excitedCell S (i, j) ∈ excitedImage T := by
    rw [himg, mem_excitedImage]
    exact ⟨(i, j), hij, rfl⟩
  rw [mem_excitedImage] at hmem
  rcases hmem with ⟨⟨u, v⟩, huv, heq⟩
  have h1 : T u v = S i j := by simpa using congrArg Prod.fst heq
  have h2 : ((excitedCell T (u, v)).2 : ℤ) = ((excitedCell S (i, j)).2 : ℤ) := by
    exact_mod_cast congrArg Prod.snd heq
  rw [excitedCell_snd_int T huv, excitedCell_snd_int S hij] at h2
  rcases lt_or_ge u i with hui | hiu
  · have hmono := ssyt_sub_fst_le S hui.le (by omega : v ≤ j) hij
    have heq_uv := hmin u v huv hui
    omega
  · have hmono := ssyt_sub_fst_le T hiu (by omega : j ≤ v) huv
    omega

/-- Injectivity of `T ↦ excitedImage T` on `SemistandardYoungTableau μ`. -/
theorem excitedImage_injective {μ : YoungDiagram} :
    Function.Injective (excitedImage (μ := μ)) := by
  classical
  intro T S himg
  by_contra hne
  let B : Finset (ℕ × ℕ) := μ.cells.filter fun c ↦ T c.1 c.2 ≠ S c.1 c.2
  have hB : B.Nonempty := by
    by_contra hneB
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hneB
    apply hne
    ext i j
    by_cases hij : (i, j) ∈ μ
    · by_contra hij_ne
      exact hneB ((mem_cells _).mpr hij) hij_ne
    · rw [T.zeros hij, S.zeros hij]
  obtain ⟨⟨i, j⟩, hijB, hminB⟩ := Finset.exists_min_image B Prod.fst hB
  rw [Finset.mem_filter, mem_cells] at hijB
  obtain ⟨hij, hij_ne⟩ := hijB
  have hmin : ∀ u v, (u, v) ∈ μ → u < i → T u v = S u v := by
    intro u v huv hui
    by_contra huv_ne
    have huvB : (u, v) ∈ B := Finset.mem_filter.mpr ⟨(mem_cells _).mpr huv, huv_ne⟩
    have := hminB (u, v) huvB
    omega
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact eq_of_excitedImage_eq_aux S T himg.symm hij
      (fun u v huv hui ↦ (hmin u v huv hui).symm) hlt
  · exact eq_of_excitedImage_eq_aux T S himg hij hmin hgt

private noncomputable def incrementEntry {μ : YoungDiagram} (S : SemistandardYoungTableau μ)
    (i j : ℕ) (hij : (i, j) ∈ μ)
    (hright : (i, j + 1) ∈ μ → S i j + 1 ≤ S i (j + 1))
    (hdown : (i + 1, j) ∈ μ → S i j + 1 < S (i + 1) j) :
    SemistandardYoungTableau μ where
  entry u v := if (u, v) = (i, j) then S i j + 1 else S u v
  row_weak' {u v₁ v₂} hv huv₂ := by
    classical
    split_ifs with h1 h2 h2
    · exact le_rfl
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      have hj1 : (u, v₁ + 1) ∈ μ := μ.up_left_mem le_rfl (by omega) huv₂
      exact (hright hj1).trans (S.row_weak_of_le (by omega) huv₂)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact (S.row_weak hv huv₂).trans (Nat.le_succ _)
    · exact S.row_weak hv huv₂
  col_strict' {u₁ u₂ v} hu hu₂v := by
    classical
    split_ifs with h1 h2 h2
    · exfalso
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨h21, _⟩
      omega
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      have hi1 : (u₁ + 1, v) ∈ μ := μ.up_left_mem (by omega) le_rfl hu₂v
      exact (hdown hi1).trans_le (S.col_weak (by omega) hu₂v)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact (S.col_strict hu hu₂v).trans (Nat.lt_succ_self _)
    · exact S.col_strict hu hu₂v
  zeros' {u v} huv := by
    classical
    exact (ite_eq_right (fun (heq : (u, v) = (i, j)) ↦ huv (heq ▸ hij))).trans (S.zeros huv)

/-- Surjectivity of `T ↦ excitedImage T` onto excitations of `μ.cells`. -/
theorem exists_excitedImage_eq {μ : YoungDiagram} {E : Finset (ℕ × ℕ)}
    (hE : IsExcitation μ.cells E) :
    ∃ T : SemistandardYoungTableau μ, excitedImage T = E := by
  induction hE with
  | refl =>
    refine ⟨SemistandardYoungTableau.highestWeight μ, ?_⟩
    ext x
    rw [mem_excitedImage, mem_cells]
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      have hcell : excitedCell (SemistandardYoungTableau.highestWeight μ) (i, j) = (i, j) := by
        ext <;> simp [hij]
      rwa [hcell]
    · intro hx
      exact ⟨x, hx, Prod.ext (by simp [hx]) (by simp [hx])⟩
  | @tail F E _ hstep ih =>
    rcases ih with ⟨S, rfl⟩
    rw [isExcitedStep_iff] at hstep
    rcases hstep with ⟨d, hcan, rfl⟩
    obtain ⟨⟨i, j⟩, hij, hd⟩ := (mem_excitedImage S d).mp hcan.mem
    subst hd
    have hright : (i, j + 1) ∈ μ → S i j + 1 ≤ S i (j + 1) := by
      intro hij1
      have hweak := S.row_weak (by omega : j < j + 1) hij1
      by_contra hlt
      have heq : S i (j + 1) = S i j := by omega
      have hmem : ((excitedCell S (i, j)).1, (excitedCell S (i, j)).2 + 1) ∈ excitedImage S := by
        rw [mem_excitedImage]
        refine ⟨(i, j + 1), hij1, ?_⟩
        have hle := SemistandardYoungTableau.le_entry S hij
        ext <;> dsimp only [excitedCell_fst, excitedCell_snd] <;> omega
      exact hcan.notMem_snd hmem
    have hdown : (i + 1, j) ∈ μ → S i j + 1 < S (i + 1) j := by
      intro hi1j
      have hstr := S.col_strict (by omega : i < i + 1) hi1j
      by_contra hlt
      have heq : S (i + 1) j = S i j + 1 := by omega
      have hmem : ((excitedCell S (i, j)).1 + 1, (excitedCell S (i, j)).2) ∈ excitedImage S := by
        rw [mem_excitedImage]
        refine ⟨(i + 1, j), hi1j, ?_⟩
        have hle := SemistandardYoungTableau.le_entry S hij
        ext <;> dsimp only [excitedCell_fst, excitedCell_snd] <;> omega
      exact hcan.notMem_fst hmem
    let T := incrementEntry S i j hij hright hdown
    refine ⟨T, ?_⟩
    have hne_eq : ∀ c ∈ μ, c ≠ (i, j) → T c.1 c.2 = S c.1 c.2 := by
      intro c _ hne
      exact ite_eq_right (fun heq ↦ hne (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
    rw [excitedImage_eq_of_eq_on_ne T S hij hne_eq, excitedMove_def]
    have hcell_eq : excitedCell T (i, j) =
        ((excitedCell S (i, j)).1 + 1, (excitedCell S (i, j)).2 + 1) := by
      have hTij : T i j = S i j + 1 := ite_eq_left rfl
      have hle : i ≤ S i j := SemistandardYoungTableau.le_entry S hij
      refine Prod.ext (by change T i j = S i j + 1; omega) ?_
      change T i j + j - i = S i j + j - i + 1
      omega
    rw [hcell_eq]

/-- Canonical bijection between semistandard tableaux of shape `μ` and excitations of
`μ.cells`. -/
noncomputable def ssytEquivExcitation (μ : YoungDiagram) :
    SemistandardYoungTableau μ ≃ {E : Finset (ℕ × ℕ) // IsExcitation μ.cells E} :=
  Equiv.ofBijective (fun T ↦ ⟨excitedImage T, isExcitation_excitedImage T⟩)
    ⟨fun _ _ h ↦ excitedImage_injective (congrArg Subtype.val h),
     fun ⟨E, hE⟩ ↦ by
       obtain ⟨T, rfl⟩ := exists_excitedImage_eq hE
       exact ⟨T, rfl⟩⟩

/-- Coercing `ssytEquivExcitation μ T` to `Finset (ℕ × ℕ)` yields `excitedImage T`. -/
@[simp]
theorem coe_ssytEquivExcitation (μ : YoungDiagram) (T : SemistandardYoungTableau μ) :
    (ssytEquivExcitation μ T : Finset (ℕ × ℕ)) = excitedImage T :=
  rfl

/-- Canonical bijection between `inducedFlagging lam mu`-flagged semistandard tableaux of shape
`μ` and excited diagrams `excitedDiagrams μ lam`. -/
noncomputable def flaggedSSYTEquivExcitedDiagrams (μ lam : YoungDiagram) :
    FlaggedSSYT μ (inducedFlagging lam μ) ≃ excitedDiagrams μ lam where
  toFun T := ⟨excitedImage T.val,
    (excitedImage_mem_excitedDiagrams_iff lam T.val).mpr T.entry_lt'⟩
  invFun E :=
    let hE := (mem_excitedDiagrams).mp E.2
    let T := (ssytEquivExcitation μ).symm ⟨E.1, hE.1⟩
    have hT : excitedImage T = E.1 := by
      have h := congrArg Subtype.val ((ssytEquivExcitation μ).apply_symm_apply ⟨E.1, hE.1⟩)
      rw [coe_ssytEquivExcitation] at h
      exact h
    ⟨T, (excitedImage_mem_excitedDiagrams_iff lam T).mp (hT ▸ E.2)⟩
  left_inv T := by
    refine FlaggedSSYT.ext fun i j _ ↦ ?_
    dsimp only
    have hval : (ssytEquivExcitation μ).symm ⟨excitedImage T.val,
        ((mem_excitedDiagrams).mp
          ((excitedImage_mem_excitedDiagrams_iff lam T.val).mpr T.entry_lt')).1⟩ = T.val := by
      refine excitedImage_injective ?_
      have hE := (mem_excitedDiagrams).mp
        ((excitedImage_mem_excitedDiagrams_iff lam T.val).mpr T.entry_lt')
      have h := congrArg Subtype.val
        ((ssytEquivExcitation μ).apply_symm_apply ⟨excitedImage T.val, hE.1⟩)
      rw [coe_ssytEquivExcitation] at h
      exact h
    rw [hval]
  right_inv E := Subtype.ext <| by
    have hE := (mem_excitedDiagrams).mp E.2
    have h := congrArg Subtype.val ((ssytEquivExcitation μ).apply_symm_apply ⟨E.1, hE.1⟩)
    rw [coe_ssytEquivExcitation] at h
    exact h

/-- Coercing `flaggedSSYTEquivExcitedDiagrams μ lam T` to `Finset (ℕ × ℕ)` yields
`excitedImage T.val`. -/
@[simp]
theorem coe_flaggedSSYTEquivExcitedDiagrams (μ lam : YoungDiagram)
    (T : FlaggedSSYT μ (inducedFlagging lam μ)) :
    (flaggedSSYTEquivExcitedDiagrams μ lam T : Finset (ℕ × ℕ)) = excitedImage T.val :=
  rfl

/-- Weighted sum identity over excited diagrams of `lam / mu`: summing a cell-product weight
over `E ∈ excitedDiagrams μ lam` equals summing over `T : FlaggedSSYT μ (inducedFlagging lam mu)`
the corresponding product over cells `(i, j) ∈ μ.cells`. -/
theorem sum_prod_excitedDiagrams_eq_sum_flaggedSSYT (μ lam : YoungDiagram)
    {R : Type*} [CommSemiring R] (w : ℕ → ℕ → R) :
    ∑ E ∈ excitedDiagrams μ lam, ∏ x ∈ E, w x.1 x.2 =
      ∑ T : FlaggedSSYT μ (inducedFlagging lam μ),
        ∏ c ∈ μ.cells, w (T.val c.1 c.2) (T.val c.1 c.2 + c.2 - c.1) := by
  rw [← Finset.sum_coe_sort (excitedDiagrams μ lam) (fun E ↦ ∏ x ∈ E, w x.1 x.2)]
  refine (Fintype.sum_equiv (flaggedSSYTEquivExcitedDiagrams μ lam)
    (fun T ↦ ∏ c ∈ μ.cells, w (T.val c.1 c.2) (T.val c.1 c.2 + c.2 - c.1))
    (fun E ↦ ∏ x ∈ E.1, w x.1 x.2) fun T ↦ ?_).symm
  rw [coe_flaggedSSYTEquivExcitedDiagrams, prod_excitedImage]

/-! ### Concrete benchmark witnesses -/

private theorem threeOne_le_fourFourThree :
    ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) ≤
      ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  intro ⟨i, j⟩ hij
  rw [mem_iff_lt_rowLen] at hij ⊢
  rcases i with _ | _ | i
  · rw [rowLen_ofRowLensFin ![3, 1] _ ⟨0, by decide⟩] at hij
    rw [rowLen_ofRowLensFin ![4, 4, 3] _ ⟨0, by decide⟩]
    simp at hij ⊢; omega
  · rw [rowLen_ofRowLensFin ![3, 1] _ ⟨1, by decide⟩] at hij
    rw [rowLen_ofRowLensFin ![4, 4, 3] _ ⟨1, by decide⟩]
    simp at hij ⊢; omega
  · rw [rowLen_ofRowLensFin_eq_zero_of_le ![3, 1] _ (by omega)] at hij
    omega

/-- Exact enumeration witness: there are `7` flagged semistandard tableaux of shape `(3, 1)` for
the flagging induced by `(4, 4, 3) / (3, 1)`, matching
`YoungDiagram.excitedDiagrams_fourFourThree_threeOne_card`. -/
theorem flaggedSSYT_fourFourThree_threeOne_card :
    Fintype.card
      (FlaggedSSYT
        (ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
        (inducedFlagging
          (ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)))
          (ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))))) = 7 := by
  let μ := ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  let lam := ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
  change Fintype.card (FlaggedSSYT μ (inducedFlagging lam μ)) = 7
  rw [Fintype.card_congr (flaggedSSYTEquivExcitedDiagrams μ lam), Fintype.card_coe]
  exact excitedDiagrams_fourFourThree_threeOne_card

/-- Non-containment boundary witness: when `lam = ⊥` and `mu = (1)` (`mu ≰ lam`), the induced
flagging at row `0` vanishes (`inducedFlagging ⊥ mu 0 = 0`). -/
theorem inducedFlagging_bot_singleton_zero :
    inducedFlagging ⊥
      (ofRowLensFin ![1] (Fin.antitone_iff_succ_le.mpr (by decide))) 0 = 0 := by
  rw [inducedFlagging_def, colLen_bot]
  have hrow0 : (ofRowLensFin ![1] (Fin.antitone_iff_succ_le.mpr (by decide))).rowLen 0 = 1 := by
    simpa using rowLen_ofRowLensFin ![1] (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨0, by decide⟩
  simp [hrow0]

/-- Positivity witness under containment: for `(3, 1) ≤ (4, 4, 3)`, the induced flagging at row
`0` is strictly positive. -/
theorem pos_inducedFlagging_fourFourThree_threeOne_zero :
    0 < inducedFlagging
      (ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)))
      (ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))) 0 :=
  pos_inducedFlagging_of_le threeOne_le_fourFourThree 0

/-- Non-vacuity witness for doubly-flagged skew tableaux on `(4, 4, 3) / (3, 1)`. -/
theorem skewFlaggedSSYT_fourFourThree_threeOne_nonempty :
    Nonempty
      (SkewFlaggedSSYT
        (ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
        (ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)))
        (fun i ↦ i) (fun i ↦ i + 1)) := by
  let inner := ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  let outer := ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
  classical
  let T : TauCeti.SkewSemistandardYoungTableau inner outer := {
    entry := fun i j ↦ if (i, j) ∈ outer.cells \ inner.cells then i else 0
    le := threeOne_le_fourFourThree
    row_weak' := fun {i j₁ j₂} hj h1 h2 ↦ by
      have h1' : (i, j₁) ∈ outer.cells \ inner.cells :=
        Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr (outer.up_left_mem le_rfl hj.le h2),
          fun hm ↦ h1 ((mem_cells _).mp hm)⟩
      have h2' : (i, j₂) ∈ outer.cells \ inner.cells :=
        Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr h2,
          fun hm ↦ h1 ((mem_cells _).mp (inner.up_left_mem le_rfl hj.le ((mem_cells _).mp hm)))⟩
      rw [ite_eq_left h1', ite_eq_left h2']
    col_strict' := fun {i₁ i₂ j} hi h1 h2 ↦ by
      have h1' : (i₁, j) ∈ outer.cells \ inner.cells :=
        Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr (outer.up_left_mem hi.le le_rfl h2),
          fun hm ↦ h1 ((mem_cells _).mp hm)⟩
      have h2' : (i₂, j) ∈ outer.cells \ inner.cells :=
        Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr h2,
          fun hm ↦ h1 ((mem_cells _).mp (inner.up_left_mem hi.le le_rfl ((mem_cells _).mp hm)))⟩
      rw [ite_eq_left h1', ite_eq_left h2']
      exact hi
    zeros_inner' := fun h ↦ ite_eq_right (fun hm ↦ (Finset.mem_sdiff.mp hm).2 ((mem_cells _).mpr h))
    zeros' := fun h ↦ ite_eq_right (fun hm ↦ h ((mem_cells _).mp (Finset.mem_sdiff.mp hm).1)) }
  refine ⟨⟨T, fun i j hij ↦ ?_⟩⟩
  rw [← TauCeti.SkewSemistandardYoungTableau.entry_eq_coe]
  dsimp only [T]
  rw [ite_eq_left hij]
  exact ⟨le_rfl, Nat.lt_succ_self i⟩

end YoungDiagram
