module

public import PaperLib.Combinatorics.Young.CoreSeries
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Core Vectors via Frobenius Symbols and Abaci

This module develops the Frobenius-symbol core vector of a Young diagram and integer partition,
bridges it directly to the James–Kerber $p$-abacus runner charges, establishes the canonical
bijection between $p$-core Young diagrams and zero-sum vectors in $\mathbb{Z}^p$, derives the
quadratic cell-weight formula, and specializes to the classical $p = 3$ correspondence with the
quadratic form $3 x^2 + 3 x y + 3 y^2 + x + 2 y = n$:

1. **Black/white Frobenius beads and core vectors**: `YoungDiagram.blackBeads`,
   `YoungDiagram.whiteBeads`, and `YoungDiagram.pCoreVec` count residue classes in the top and
   bottom Frobenius sets (`YoungDiagram.frobeniusTop`, `YoungDiagram.frobeniusBot`), satisfying the
   zero-sum identity `YoungDiagram.sum_pCoreVec_eq_zero` and transposition anti-reversal
   `YoungDiagram.pCoreVec_transpose`.
2. **Frobenius–abacus charge bridge**: `YoungDiagram.mem_shiftedBetaSet_zero_transpose_iff`,
   `YoungDiagram.mem_shiftedBetaSet_zero_pos_iff`,
   `YoungDiagram.notMem_shiftedBetaSet_zero_nonpos_iff`, and `YoungDiagram.pAbacusCharge_bot`
   establish the exact bridge `YoungDiagram.pCoreVec_eq_pAbacusCharge_sub_bot` equating the core
   vector of any diagram `μ` (not only $p$-cores) with the shifted difference of its
   `YoungDiagram.pAbacusCharge` against the empty diagram $\bot$.
3. **Bijection between $p$-cores and zero-sum vectors**: `YoungDiagram.pCoreVec_injOn_isCore` and
   `YoungDiagram.isCoreEquivZeroSumVec` identify $p$-core Young diagrams bijectively with zero-sum
   vectors in $\mathbb{Z}^p$, sending $\bot$ to $0$ and transposition to negated reversal.
4. **Quadratic weight formula and the $p = 3$ specialization**:
   `YoungDiagram.two_mul_card_eq_of_isCore` expresses $2 |\mu|$ as a quadratic-plus-linear form in
   `μ.pCoreVec p`, specializing at $p = 3$ to `YoungDiagram.card_eq_of_isCore_three` and the
   canonical equivalence `Nat.Partition.threeCoreEquiv` with solutions to
   $3 x^2 + 3 x y + 3 y^2 + x + 2 y = n$ (transforming via $(x, y) \mapsto (-x, x + y)$ under
   conjugation).
5. **Concrete witnesses and sharpness**: verified evaluations on the $3$-core $(5, 3, 1)$ and its
   conjugate $(3, 2, 2, 1, 1)$, together with non-$3$-core sharpness witnesses
   `YoungDiagram.horizontal 3` (which shares `pCoreVec 3 = 0` with $\bot$ while violating the
   weight identity) and `YoungDiagram.horizontal 4`.

## Main declarations

- `YoungDiagram.blackBeads`, `YoungDiagram.whiteBeads`, `YoungDiagram.pCoreVec`,
  `YoungDiagram.blackBeads_transpose`, `YoungDiagram.whiteBeads_transpose`,
  `YoungDiagram.pCoreVec_transpose`, `YoungDiagram.sum_blackBeads_eq_durfee`,
  `YoungDiagram.sum_whiteBeads_eq_durfee`, `YoungDiagram.sum_pCoreVec_eq_zero`: Frobenius residue
  bead counts, core vector, transposition anti-reversal, and zero-sum law.
- `YoungDiagram.mem_shiftedBetaSet_zero_transpose_iff`,
  `YoungDiagram.mem_shiftedBetaSet_zero_pos_iff`,
  `YoungDiagram.notMem_shiftedBetaSet_zero_nonpos_iff`, `YoungDiagram.pAbacusCharge_bot`,
  `YoungDiagram.pCoreVec_eq_pAbacusCharge_sub_bot`, `YoungDiagram.pCoreVec_pCoreQuotientEquiv_fst`:
  Frobenius–abacus duality and exact bridge to `YoungDiagram.pAbacusCharge`.
- `YoungDiagram.pCoreVec_injOn_isCore`, `YoungDiagram.isCoreEquivZeroSumVec`,
  `YoungDiagram.isCoreEquivZeroSumVec_apply`, `YoungDiagram.pCoreVec_isCoreEquivZeroSumVec_symm`,
  `YoungDiagram.pAbacusCharge_isCoreEquivZeroSumVec_symm`, `YoungDiagram.isCoreEquivZeroSumVec_bot`,
  `YoungDiagram.isCoreEquivZeroSumVec_transpose`: bijective correspondence between $p$-cores and
  zero-sum vectors in $\mathbb{Z}^p$.
- `YoungDiagram.two_mul_card_eq_of_isCore`, `YoungDiagram.pCoreVec_three_zero`,
  `YoungDiagram.card_eq_of_isCore_three`: general $p$-core quadratic weight formula and $p = 3$
  specialization.
- `Nat.Partition.pCoreVec`, `Nat.Partition.sum_pCoreVec_eq_zero`,
  `Nat.Partition.pCoreVec_conjugate`, `Nat.Partition.pCoreVec_three_zero`,
  `Nat.Partition.card_eq_of_isCore_three`, `Nat.Partition.threeCoreEquiv`,
  `Nat.Partition.threeCoreEquiv_conjugate`: integer-partition core vectors and the $p = 3$
  quadratic equivalence.
- `YoungDiagram.isCore_fiveThreeOne_three`, `YoungDiagram.pCoreVec_fiveThreeOne_three`,
  `YoungDiagram.pCoreVec_threeTwoTwoOneOne_three`,
  `YoungDiagram.coreVec_horizontal_three_sharpness`,
  `YoungDiagram.coreVec_horizontal_four_sharpness`,
  `Nat.Partition.threeCoreEquiv_fiveThreeOne_witness`: concrete $3$-core evaluations and non-core
  sharpness witnesses.
-/

public section

open scoped BigOperators

namespace YoungDiagram

/-! ### Black/white Frobenius beads and core vectors -/

/-- The number of **black beads** in residue class `r` modulo `p` of a Young diagram `μ`, counting
top Frobenius entries `a ∈ μ.frobeniusTop` with `a % p = r`. -/
def blackBeads (p : ℕ) (μ : YoungDiagram) (r : ℕ) : ℕ :=
  (μ.frobeniusTop.filter (· % p = r)).card

/-- Definitional formula for `YoungDiagram.blackBeads`. -/
theorem blackBeads_def (p : ℕ) (μ : YoungDiagram) (r : ℕ) :
    μ.blackBeads p r = (μ.frobeniusTop.filter (· % p = r)).card := (rfl)

/-- The number of **white beads** in residue class `r` modulo `p` of a Young diagram `μ`, counting
bottom Frobenius entries `b ∈ μ.frobeniusBot` with `b % p = p - 1 - r`. -/
def whiteBeads (p : ℕ) (μ : YoungDiagram) (r : ℕ) : ℕ :=
  (μ.frobeniusBot.filter (· % p = p - 1 - r)).card

/-- Definitional formula for `YoungDiagram.whiteBeads`. -/
theorem whiteBeads_def (p : ℕ) (μ : YoungDiagram) (r : ℕ) :
    μ.whiteBeads p r = (μ.frobeniusBot.filter (· % p = p - 1 - r)).card := (rfl)

/-- The **$p$-core vector** `μ.pCoreVec p : Fin p → ℤ` of a Young diagram `μ`, whose $r$-th entry
is `blackBeads p μ r - whiteBeads p μ r`. -/
def pCoreVec (p : ℕ) (μ : YoungDiagram) (r : Fin p) : ℤ :=
  (μ.blackBeads p r.1 : ℤ) - (μ.whiteBeads p r.1 : ℤ)

/-- Definitional formula for `YoungDiagram.pCoreVec`. -/
theorem pCoreVec_def (p : ℕ) (μ : YoungDiagram) (r : Fin p) :
    μ.pCoreVec p r = (μ.blackBeads p r.1 : ℤ) - (μ.whiteBeads p r.1 : ℤ) := (rfl)

/-- The empty Young diagram $\bot$ has zero black beads in every residue class. -/
@[simp, grind =]
theorem blackBeads_bot (p r : ℕ) : (⊥ : YoungDiagram).blackBeads p r = 0 := by
  rw [blackBeads_def, frobeniusTop_bot, Finset.filter_empty, Finset.card_empty]

/-- The empty Young diagram $\bot$ has zero white beads in every residue class. -/
@[simp, grind =]
theorem whiteBeads_bot (p r : ℕ) : (⊥ : YoungDiagram).whiteBeads p r = 0 := by
  rw [whiteBeads_def, frobeniusBot_bot, Finset.filter_empty, Finset.card_empty]

/-- The $p$-core vector of the empty Young diagram $\bot$ is identically zero. -/
@[simp, grind =]
theorem pCoreVec_bot (p : ℕ) (r : Fin p) : (⊥ : YoungDiagram).pCoreVec p r = 0 := by
  rw [pCoreVec_def, blackBeads_bot, whiteBeads_bot]; rfl

/-- For `r < p`, black beads of `μ.transpose` in residue class `r` equal white beads of `μ` in
residue class `p - 1 - r`. -/
@[simp, grind =]
theorem blackBeads_transpose {p : ℕ} (μ : YoungDiagram) {r : ℕ} (hr : r < p) :
    μ.transpose.blackBeads p r = μ.whiteBeads p (p - 1 - r) := by
  rw [blackBeads_def, whiteBeads_def, frobeniusTop_transpose, show p - 1 - (p - 1 - r) = r by omega]

/-- White beads of `μ.transpose` in residue class `r` equal black beads of `μ` in residue class
`p - 1 - r`. -/
@[simp, grind =]
theorem whiteBeads_transpose (p : ℕ) (μ : YoungDiagram) (r : ℕ) :
    μ.transpose.whiteBeads p r = μ.blackBeads p (p - 1 - r) := by
  rw [whiteBeads_def, blackBeads_def, frobeniusBot_transpose]

/-- Transposition negates and reverses the $p$-core vector:
`μ.transpose.pCoreVec p r = -(μ.pCoreVec p r.rev)`. -/
@[simp, grind =]
theorem pCoreVec_transpose (p : ℕ) (μ : YoungDiagram) (r : Fin p) :
    μ.transpose.pCoreVec p r = -(μ.pCoreVec p r.rev) := by
  rw [pCoreVec_def, pCoreVec_def, blackBeads_transpose μ r.2, whiteBeads_transpose]
  have hr : p - 1 - r.1 = r.rev.1 := by simp only [Fin.val_rev]; omega
  rw [hr]; ring

/-- For `0 < p`, the black bead counts of `μ` across `Fin p` sum to `μ.durfee`. -/
theorem sum_blackBeads_eq_durfee {p : ℕ} (hp : 0 < p) (μ : YoungDiagram) :
    ∑ r : Fin p, μ.blackBeads p r.1 = μ.durfee := by
  have hcard := Finset.card_eq_sum_card_fiberwise (s := μ.frobeniusTop)
    (t := (Finset.univ : Finset (Fin p))) (f := fun a ↦ (⟨a % p, Nat.mod_lt a hp⟩ : Fin p))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [card_frobeniusTop] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [blackBeads_def]
  refine Finset.card_bij (fun a _ ↦ a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ h) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Fin.ext_iff] at ha ⊢; exact ha
  · simp only [Finset.mem_filter, Fin.ext_iff] at ha ⊢; exact ⟨a, ha, rfl⟩

/-- For `0 < p`, the white bead counts of `μ` across `Fin p` sum to `μ.durfee`. -/
theorem sum_whiteBeads_eq_durfee {p : ℕ} (hp : 0 < p) (μ : YoungDiagram) :
    ∑ r : Fin p, μ.whiteBeads p r.1 = μ.durfee := by
  have hcard := Finset.card_eq_sum_card_fiberwise (s := μ.frobeniusBot)
    (t := (Finset.univ : Finset (Fin p)))
    (f := fun b ↦ (⟨b % p, Nat.mod_lt b hp⟩ : Fin p).rev)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [card_frobeniusBot] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [whiteBeads_def]
  refine Finset.card_bij (fun b _ ↦ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ h) (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Fin.ext_iff, Fin.val_rev] at hb ⊢
    have hbp : b % p < p := Nat.mod_lt b hp
    have hrp : r.1 < p := r.2
    exact ⟨hb.1, by omega⟩
  · simp only [Finset.mem_filter, Fin.ext_iff, Fin.val_rev] at hb ⊢
    have hbp : b % p < p := Nat.mod_lt b hp
    have hrp : r.1 < p := r.2
    exact ⟨b, ⟨hb.1, by omega⟩, rfl⟩

/-- The entries of `μ.pCoreVec p` always sum to zero in `ℤ`. -/
theorem sum_pCoreVec_eq_zero (p : ℕ) (μ : YoungDiagram) :
    ∑ r : Fin p, μ.pCoreVec p r = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · simp_rw [pCoreVec_def]
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      sum_blackBeads_eq_durfee hp μ, sum_whiteBeads_eq_durfee hp μ, sub_self]

/-! ### Frobenius–abacus charge bridge -/

/-- **Maya diagram complement duality**: `q ∈ μ.transpose.shiftedBetaSet 0` if and only if
`1 - q ∉ μ.shiftedBetaSet 0`. -/
theorem mem_shiftedBetaSet_zero_transpose_iff {μ : YoungDiagram} {q : ℤ} :
    q ∈ μ.transpose.shiftedBetaSet 0 ↔ 1 - q ∉ μ.shiftedBetaSet 0 := by
  classical
  constructor
  · intro h1 h2
    rw [mem_shiftedBetaSet_iff] at h1 h2
    obtain ⟨j, hj⟩ := h1
    obtain ⟨i, hi⟩ := h2
    rw [add_zero, intBetaNumber_apply, rowLen_transpose] at hj
    rw [add_zero, intBetaNumber_apply] at hi
    have hne := μ.rowLen_add_colLen_ne_add_add_one i j
    omega
  · intro hnot
    have hex : ∃ k : ℕ, μ.intBetaNumber k ≤ 1 - q := ⟨μ.colLen 0 + (q - 1).toNat, by
      rw [intBetaNumber_eq_neg_of_colLen_le μ (Nat.le_add_right _ _)]; omega⟩
    let k₀ := Nat.find hex
    have hk₀ : μ.intBetaNumber k₀ ≤ 1 - q := Nat.find_spec hex
    have hlt : μ.intBetaNumber k₀ < 1 - q := by
      rcases eq_or_lt_of_le hk₀ with heq | hlt
      · exact False.elim (hnot (mem_shiftedBetaSet_iff.mpr ⟨k₀, by rw [add_zero, heq]⟩))
      · exact hlt
    rw [intBetaNumber_apply] at hlt
    let j₀ := ((k₀ : ℤ) - q).toNat
    have hj₀ : (j₀ : ℤ) = (k₀ : ℤ) - q := Int.toNat_of_nonneg (by omega)
    have hcol_le : μ.colLen j₀ ≤ k₀ :=
      not_lt.mp (mt mem_iff_lt_colLen.mpr (by rw [mem_iff_lt_rowLen]; omega))
    have hk₀_le : k₀ ≤ μ.colLen j₀ := by
      rcases eq_or_ne k₀ 0 with hk0 | hkpos
      · omega
      · have hprev := Nat.find_min hex (by omega : k₀ - 1 < k₀)
        rw [intBetaNumber_apply] at hprev
        have hmem : (k₀ - 1, j₀) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
        have hlt_col := mem_iff_lt_colLen.mp hmem
        omega
    have hcol_eq : μ.colLen j₀ = k₀ := le_antisymm hcol_le hk₀_le
    rw [mem_shiftedBetaSet_iff]
    refine ⟨j₀, ?_⟩
    rw [add_zero, intBetaNumber_apply, rowLen_transpose, hcol_eq]
    omega

/-- Positive elements of `μ.shiftedBetaSet 0` correspond bijectively via `a ↦ a + 1` to the top
Frobenius set `μ.frobeniusTop`. -/
theorem mem_shiftedBetaSet_zero_pos_iff {μ : YoungDiagram} {q : ℤ} :
    q ∈ μ.shiftedBetaSet 0 ∧ 0 < q ↔ ∃ a ∈ μ.frobeniusTop, (a : ℤ) + 1 = q := by
  constructor
  · rintro ⟨hqmem, hq⟩
    rw [mem_shiftedBetaSet_iff] at hqmem
    obtain ⟨i, hi⟩ := hqmem
    rw [add_zero, intBetaNumber_apply] at hi
    have hir : i < μ.rowLen i := by omega
    have hid : i < μ.durfee := lt_durfee_iff.mpr (mem_iff_lt_rowLen.mpr hir)
    refine ⟨μ.frobeniusArm i, mem_frobeniusTop_iff.mpr ⟨i, hid, rfl⟩, ?_⟩
    rw [frobeniusArm_eq_rowLen_sub]; omega
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hid, rfl⟩ := mem_frobeniusTop_iff.mp ha
    have hir : i < μ.rowLen i := mem_iff_lt_rowLen.mp (lt_durfee_iff.mp hid)
    refine ⟨mem_shiftedBetaSet_iff.mpr ⟨i, ?_⟩, by omega⟩
    rw [add_zero, intBetaNumber_apply, frobeniusArm_eq_rowLen_sub]; omega

/-- Nonpositive integers missing from `μ.shiftedBetaSet 0` correspond bijectively via `b ↦ -b` to
the bottom Frobenius set `μ.frobeniusBot`. -/
theorem notMem_shiftedBetaSet_zero_nonpos_iff {μ : YoungDiagram} {q : ℤ} :
    q ∉ μ.shiftedBetaSet 0 ∧ q ≤ 0 ↔ ∃ b ∈ μ.frobeniusBot, -(b : ℤ) = q := by
  have hdual : q ∉ μ.shiftedBetaSet 0 ∧ q ≤ 0 ↔
      1 - q ∈ μ.transpose.shiftedBetaSet 0 ∧ 0 < 1 - q := by
    rw [mem_shiftedBetaSet_zero_transpose_iff, sub_sub_cancel]
    exact and_congr_right fun _ ↦ by omega
  rw [hdual, mem_shiftedBetaSet_zero_pos_iff]
  simp only [frobeniusTop_transpose]
  constructor <;> rintro ⟨b, hb, h⟩ <;> exact ⟨b, hb, by omega⟩

private theorem mem_shiftedBetaSet_of_le {c : ℤ} {μ : YoungDiagram} {q : ℤ}
    (hq : q ≤ c - (μ.colLen 0 : ℤ)) : q ∈ μ.shiftedBetaSet c := by
  rw [mem_shiftedBetaSet_iff]
  refine ⟨(c - q).toNat, ?_⟩
  rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega), Int.toNat_of_nonneg (by omega)]; ring

private theorem le_of_mem_shiftedBetaSet {c : ℤ} {μ : YoungDiagram} {q : ℤ}
    (hq : q ∈ μ.shiftedBetaSet c) : q ≤ (μ.rowLen 0 : ℤ) + c := by
  rw [mem_shiftedBetaSet_iff] at hq
  obtain ⟨i, hi⟩ := hq
  have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
  simp only [intBetaNumber_apply] at hi hle; omega

private theorem mayaCutoffFinset_shiftedBetaSet (c : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + c ≤ B) :
    Abacus.mayaCutoffFinset (μ.shiftedBetaSet c) M B =
      (Finset.range (c - M + 1).toNat).image (fun i : ℕ ↦ μ.intBetaNumber i + c) := by
  ext q
  simp only [Abacus.mem_mayaCutoffFinset, mem_shiftedBetaSet_iff, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hqM, _⟩, ⟨i, rfl⟩⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hge
    rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hqM; omega
  · rintro ⟨i, hi, rfl⟩
    have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
    simp only [intBetaNumber_apply] at hle ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩

private theorem card_mayaCutoffFinset_shiftedBetaSet (c : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ c - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + c ≤ B) :
    ((Abacus.mayaCutoffFinset (μ.shiftedBetaSet c) M B).card : ℤ) = c - M + 1 := by
  rw [mayaCutoffFinset_shiftedBetaSet c μ hM hB,
    Finset.card_image_of_injective _ fun _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith),
    Finset.card_range]
  omega

private theorem mul_add_fin_sigma_inj {p : ℕ} {x y : Σ _ : Fin p, ℤ}
    (h : (p : ℤ) * x.2 + (x.1.1 : ℤ) = (p : ℤ) * y.2 + (y.1.1 : ℤ)) : x = y := by
  rcases x with ⟨r₁, q₁⟩; rcases y with ⟨r₂, q₂⟩; dsimp only at h
  have hr₁ : r₁.1 < p := r₁.2; have hr₂ : r₂.1 < p := r₂.2
  have hmod := congrArg (· % (p : ℤ)) h
  rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  obtain rfl : r₁ = r₂ := Fin.ext (by omega)
  exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) (by linarith)))

private theorem mem_interleaveRunners_mul_add {p : ℕ} (S : Fin p → Set ℤ) (r : Fin p) (q : ℤ) :
    (p : ℤ) * q + (r.1 : ℤ) ∈ Abacus.interleaveRunners p S ↔ q ∈ S r := by
  refine ⟨fun h ↦ ?_, fun hq ↦ Abacus.mem_interleaveRunners_iff.mpr ⟨r, q, hq, rfl⟩⟩
  obtain ⟨r', q', hq', heq⟩ := Abacus.mem_interleaveRunners_iff.mp h
  cases mul_add_fin_sigma_inj (x := ⟨r', q'⟩) (y := ⟨r, q⟩) heq.symm; exact hq'

private theorem mayaCutoffFinset_interleaveRunners {p : ℕ} (S : Fin p → Set ℤ) (M B : ℤ) :
    Abacus.mayaCutoffFinset (Abacus.interleaveRunners p S) ((p : ℤ) * M)
        ((p : ℤ) * B + (p : ℤ) - 1) =
      (Finset.univ.sigma fun r : Fin p ↦ Abacus.mayaCutoffFinset (S r) M B).image
        (fun rq ↦ (p : ℤ) * rq.2 + (rq.1.1 : ℤ)) := by
  ext x
  simp only [Abacus.mem_mayaCutoffFinset, Abacus.mem_interleaveRunners_iff,
    Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨hxM, hxB⟩, ⟨r, q, hq, hx⟩⟩ ↦ ?_, fun ⟨⟨r, q⟩, ⟨⟨hqM, hqB⟩, hq⟩, hx⟩ ↦ ?_⟩ <;>
    subst hx <;> have hr_lt : (r.1 : ℤ) < (p : ℤ) := by exact_mod_cast r.2
  · have hqM : M ≤ q := by
      by_contra hlt
      have := mul_le_mul_of_nonneg_left (by omega : q ≤ M - 1) (by omega : (0 : ℤ) ≤ p); linarith
    have hqB : q ≤ B := by
      by_contra hgt
      have := mul_le_mul_of_nonneg_left (by omega : B + 1 ≤ q) (by omega : (0 : ℤ) ≤ p); linarith
    exact ⟨⟨r, q⟩, ⟨⟨hqM, hqB⟩, hq⟩, rfl⟩
  · have := mul_le_mul_of_nonneg_left hqM (by omega : (0 : ℤ) ≤ p)
    have := mul_le_mul_of_nonneg_left hqB (by omega : (0 : ℤ) ≤ p)
    exact ⟨⟨by linarith, by linarith⟩, ⟨r, q, hq, rfl⟩⟩

private theorem card_mayaCutoffFinset_interleaveRunners {p : ℕ} (S : Fin p → Set ℤ) (M B : ℤ) :
    (Abacus.mayaCutoffFinset (Abacus.interleaveRunners p S) ((p : ℤ) * M)
        ((p : ℤ) * B + (p : ℤ) - 1)).card =
      ∑ r : Fin p, (Abacus.mayaCutoffFinset (S r) M B).card := by
  have hinj : Function.Injective (fun rq : Σ _ : Fin p, ℤ ↦ (p : ℤ) * rq.2 + (rq.1.1 : ℤ)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ mul_add_fin_sigma_inj h
  rw [mayaCutoffFinset_interleaveRunners, Finset.card_image_of_injective _ hinj, Finset.card_sigma]

private theorem sum_mayaCutoffFinset_interleaveRunners {p : ℕ} (S : Fin p → Set ℤ) (M B : ℤ) :
    ∑ x ∈ Abacus.mayaCutoffFinset (Abacus.interleaveRunners p S) ((p : ℤ) * M)
        ((p : ℤ) * B + (p : ℤ) - 1), x =
      ∑ r : Fin p, ∑ q ∈ Abacus.mayaCutoffFinset (S r) M B, ((p : ℤ) * q + (r.1 : ℤ)) := by
  rw [mayaCutoffFinset_interleaveRunners, Finset.sum_image fun _ _ _ _ h ↦ mul_add_fin_sigma_inj h,
    Finset.sum_sigma]

/-- For `1 ≤ p`, the `p`-abacus runner charges of the empty Young diagram $\bot$ equal `0` at
residue `0` and `-1` at every nonzero residue `1 ≤ s < p`. -/
theorem pAbacusCharge_bot (p : ℕ) (hp : 1 ≤ p) (s : Fin p) :
    (⊥ : YoungDiagram).pAbacusCharge p hp s = if s.1 = 0 then 0 else -1 := by
  have hbot : (⊥ : YoungDiagram).abacusRunner p s.1 =
      (⊥ : YoungDiagram).shiftedBetaSet (if s.1 = 0 then 0 else -1) := by
    ext q
    rw [mem_abacusRunner_iff, shiftedBetaSet_bot]
    simp only [intBetaNumber_apply, rowLen_bot, Nat.cast_zero, zero_sub, Set.mem_ofPred_eq]
    split_ifs with hs
    · rw [hs, Nat.cast_zero, add_zero]
      refine ⟨fun ⟨i, hi⟩ ↦ by nlinarith, fun hq ↦ ⟨(-((p : ℤ) * q)).toNat, ?_⟩⟩
      rw [Int.toNat_of_nonneg (by nlinarith)]; ring
    · have hs_pos : (0 : ℤ) < (s.1 : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hs)
      have hs_lt : (s.1 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr s.2
      refine ⟨fun ⟨i, hi⟩ ↦ by nlinarith, fun hq ↦ ⟨(-((p : ℤ) * q + (s.1 : ℤ))).toNat, ?_⟩⟩
      rw [Int.toNat_of_nonneg (by nlinarith)]; ring
  have hcharge := abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp (isCore_bot p) s
  exact (shiftedBetaSet_inj.mp (hcharge.symm.trans hbot)).1

private theorem add_one_mod_eq_iff {p a r : ℕ} (hp : 1 ≤ p) (hr : r < p) :
    (a + 1) % p = (r + 1) % p ↔ a % p = r := by
  rw [Nat.add_mod, Nat.add_mod r 1 p, Nat.mod_eq_of_lt hr]
  have ha : a % p < p := Nat.mod_lt a hp
  by_cases hp1 : p = 1
  · subst hp1; have hr0 : r = 0 := by omega
    subst hr0; simp
  · have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    by_cases ha1 : a % p + 1 < p <;> by_cases hr1 : r + 1 < p
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hr1]; omega
    · have : r + 1 = p := by omega
      rw [Nat.mod_eq_of_lt ha1, this, Nat.mod_self]; omega
    · have : a % p + 1 = p := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hr1]; omega
    · have ha' : a % p + 1 = p := by omega
      have hr' : r + 1 = p := by omega
      rw [ha', hr', Nat.mod_self]; omega

private theorem add_succ_mod_eq_zero_iff {p b r : ℕ} (hp : 1 ≤ p) (hr : r < p) :
    (b + (r + 1) % p) % p = 0 ↔ b % p = p - 1 - r := by
  rw [Nat.add_mod, Nat.mod_mod]
  have hb : b % p < p := Nat.mod_lt b hp
  by_cases hr1 : r + 1 < p
  · rw [Nat.mod_eq_of_lt hr1]
    have hlt : b % p + (r + 1) < 2 * p := by omega
    constructor
    · intro h
      have hdiv : p ∣ b % p + (r + 1) := Nat.dvd_of_mod_eq_zero h
      rcases hdiv with ⟨k, hk⟩
      have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk
      have hk2 : k < 2 := by nlinarith
      have hk1 : k = 1 := by omega
      subst hk1; omega
    · intro h; rw [h, show p - 1 - r + (r + 1) = p by omega, Nat.mod_self]
  · have hrp : r + 1 = p := by omega
    rw [hrp, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hb]; omega

/-- **Frobenius–abacus charge bridge**: for every `1 ≤ p`, every Young diagram `μ` (not only
$p$-cores), and every `r : Fin p`, `μ.pCoreVec p r` equals the shifted difference of
`YoungDiagram.pAbacusCharge` between `μ` and $\bot$ at residue `(r + 1) % p`. -/
theorem pCoreVec_eq_pAbacusCharge_sub_bot (p : ℕ) (hp : 1 ≤ p) (μ : YoungDiagram) (r : Fin p) :
    μ.pCoreVec p r =
      μ.pAbacusCharge p hp ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩ -
        (⊥ : YoungDiagram).pAbacusCharge p hp ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩ := by
  classical
  let s : Fin p := ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩
  let c : ℤ := μ.pAbacusCharge p hp s
  let c₀ : ℤ := (⊥ : YoungDiagram).pAbacusCharge p hp s
  let ν : YoungDiagram := (pCoreQuotientEquiv p hp μ).2 s
  have hrun : μ.abacusRunner p s.1 = ν.shiftedBetaSet c :=
    abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv p hp μ s
  let M : ℤ := min (c - (ν.colLen 0 : ℤ)) c₀
  let B : ℤ := max ((ν.rowLen 0 : ℤ) + c) c₀
  let S := Abacus.mayaCutoffFinset (ν.shiftedBetaSet c) M B
  let T := Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet c₀) M B
  have hc_card : (S.card : ℤ) = c - M + 1 :=
    card_mayaCutoffFinset_shiftedBetaSet c ν (min_le_left _ _) (le_max_left _ _)
  have hc₀_card : (T.card : ℤ) = c₀ - M + 1 :=
    card_mayaCutoffFinset_shiftedBetaSet c₀ ⊥
      (by rw [colLen_bot, Nat.cast_zero, sub_zero]; exact min_le_right _ _)
      (by rw [rowLen_bot, Nat.cast_zero, zero_add]; exact le_max_right _ _)
  have hcard_diff : (S.card : ℤ) - (T.card : ℤ) = ((S \ T).card : ℤ) - ((T \ S).card : ℤ) := by
    have hS : S.card = (S \ T).card + (S ∩ T).card := (Finset.card_sdiff_add_card_inter S T).symm
    have hT : T.card = (T \ S).card + (S ∩ T).card := by
      rw [Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter T S).symm
    omega
  have hc₀_val : c₀ = if s.1 = 0 then 0 else -1 := pAbacusCharge_bot p hp s
  have hlt_iff : ∀ q : ℤ, c₀ < q ↔ 0 < (p : ℤ) * q + (s.1 : ℤ) := fun q ↦ by
    rw [hc₀_val]; have hs_lt : (s.1 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr s.2
    split_ifs with hs
    · rw [hs, Nat.cast_zero, add_zero]
      exact ⟨fun hq ↦ mul_pos (by omega) hq, fun hq ↦ by nlinarith⟩
    · have hs_pos : (0 : ℤ) < (s.1 : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hs)
      exact ⟨fun hq ↦ by nlinarith, fun hq ↦ by nlinarith⟩
  have hS_sdiff : (S \ T).card = μ.blackBeads p r.1 := by
    rw [blackBeads_def]
    refine Finset.card_bij (fun q _ ↦ ((p : ℤ) * q + (s.1 : ℤ) - 1).toNat)
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun a ha ↦ ?_)
    · simp only [S, T, Finset.mem_sdiff, Abacus.mem_mayaCutoffFinset, shiftedBetaSet_bot,
        Set.mem_ofPred_eq, not_and, not_le] at hq
      have hpos : 0 < (p : ℤ) * q + (s.1 : ℤ) := (hlt_iff q).mp (hq.2 hq.1.1)
      have hmem : (p : ℤ) * q + (s.1 : ℤ) ∈ μ.shiftedBetaSet 0 := by
        obtain ⟨i, hi⟩ := mem_abacusRunner_iff.mp (hrun ▸ hq.1.2)
        exact mem_shiftedBetaSet_iff.mpr ⟨i, by rw [add_zero, hi]⟩
      obtain ⟨a, ha_top, ha_eq⟩ := mem_shiftedBetaSet_zero_pos_iff.mp ⟨hmem, hpos⟩
      have ha_nat : ((p : ℤ) * q + (s.1 : ℤ) - 1).toNat = a := by omega
      rw [ha_nat, Finset.mem_filter]
      refine ⟨ha_top, ?_⟩
      have hmod : ((a : ℤ) + 1) % (p : ℤ) = (s.1 : ℤ) := by
        rw [ha_eq, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast s.2)]
      have hmod_nat : (a + 1) % p = (r.1 + 1) % p :=
        Int.ofNat.inj (by simpa [s] using hmod : (((a + 1) % p : ℕ) : ℤ) = ((s.1 : ℕ) : ℤ))
      exact (add_one_mod_eq_iff hp r.2).mp hmod_nat
    · simp only [S, T, Finset.mem_sdiff, Abacus.mem_mayaCutoffFinset, shiftedBetaSet_bot,
        Set.mem_ofPred_eq, not_and, not_le] at hq₁ hq₂
      have hp1 : 0 < (p : ℤ) * q₁ + (s.1 : ℤ) := (hlt_iff q₁).mp (hq₁.2 hq₁.1.1)
      have hp2 : 0 < (p : ℤ) * q₂ + (s.1 : ℤ) := (hlt_iff q₂).mp (hq₂.2 hq₂.1.1)
      have h1 : (((((p : ℤ) * q₁ + (s.1 : ℤ) - 1).toNat : ℕ) : ℤ)) =
          (p : ℤ) * q₁ + (s.1 : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
      have h2 : (((((p : ℤ) * q₂ + (s.1 : ℤ) - 1).toNat : ℕ) : ℤ)) =
          (p : ℤ) * q₂ + (s.1 : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
      have : (p : ℤ) * q₁ = (p : ℤ) * q₂ := by linarith [congrArg (Nat.cast (R := ℤ)) heq]
      exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) this
    · simp only [Finset.mem_filter] at ha
      rcases ha with ⟨ha_top, ha_mod⟩
      have ha_s : (a + 1) % p = s.1 := (add_one_mod_eq_iff hp r.2).mpr ha_mod
      let q : ℤ := ((a : ℤ) + 1) / (p : ℤ)
      have hq_eq : (p : ℤ) * q + (s.1 : ℤ) = (a : ℤ) + 1 := by
        dsimp only [q]
        have hm : ((a : ℤ) + 1) % (p : ℤ) = (s.1 : ℤ) := by exact_mod_cast ha_s
        rw [← hm, Int.mul_ediv_add_emod]
      have hpos : 0 < (p : ℤ) * q + (s.1 : ℤ) := by omega
      have hmem_ab : q ∈ μ.abacusRunner p s.1 := by
        obtain ⟨hmem_β, _⟩ := mem_shiftedBetaSet_zero_pos_iff.mpr ⟨a, ha_top, hq_eq.symm⟩
        rw [mem_shiftedBetaSet_iff] at hmem_β
        obtain ⟨i, hi⟩ := hmem_β
        exact mem_abacusRunner_iff.mpr ⟨i, by simpa using hi⟩
      have hmem_ν : q ∈ ν.shiftedBetaSet c := hrun ▸ hmem_ab
      have hq_le : q ≤ B := le_trans (le_of_mem_shiftedBetaSet hmem_ν) (le_max_left _ _)
      have hq_gt : c₀ < q := (hlt_iff q).mpr hpos
      refine ⟨q, ?_, ?_⟩
      · simp only [S, T, Finset.mem_sdiff, Abacus.mem_mayaCutoffFinset, shiftedBetaSet_bot,
          Set.mem_ofPred_eq, not_and, not_le]
        exact ⟨⟨⟨by omega, hq_le⟩, hmem_ν⟩, fun _ ↦ hq_gt⟩
      · rw [hq_eq]; simp
  have hT_sdiff : (T \ S).card = μ.whiteBeads p r.1 := by
    rw [whiteBeads_def]
    refine Finset.card_bij (fun q _ ↦ (-((p : ℤ) * q + (s.1 : ℤ))).toNat)
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun b hb ↦ ?_)
    · simp only [S, T, Finset.mem_sdiff, Abacus.mem_mayaCutoffFinset, shiftedBetaSet_bot,
        Set.mem_ofPred_eq, not_and] at hq
      have hq_le : q ≤ c₀ := hq.1.2
      have hnonpos : (p : ℤ) * q + (s.1 : ℤ) ≤ 0 := by
        by_contra hpos
        exact absurd ((hlt_iff q).mpr (by omega)) (not_lt.mpr hq_le)
      have hnot_ab : q ∉ μ.abacusRunner p s.1 := fun hmem ↦ by
        rw [hrun] at hmem
        exact hq.2 hq.1.1 hmem
      have hnot_β : (p : ℤ) * q + (s.1 : ℤ) ∉ μ.shiftedBetaSet 0 := fun hmem ↦ by
        rw [mem_shiftedBetaSet_iff] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact hnot_ab (mem_abacusRunner_iff.mpr ⟨i, by simpa using hi⟩)
      obtain ⟨b, hb_bot, hb_eq⟩ := notMem_shiftedBetaSet_zero_nonpos_iff.mp ⟨hnot_β, hnonpos⟩
      have hb_nat : (-((p : ℤ) * q + (s.1 : ℤ))).toNat = b := by omega
      rw [hb_nat, Finset.mem_filter]
      refine ⟨hb_bot, ?_⟩
      have hmod : ((b : ℤ) + (s.1 : ℤ)) % (p : ℤ) = 0 := by
        have h1 : (b : ℤ) + (s.1 : ℤ) = (p : ℤ) * (-q) := by linarith [hb_eq]
        rw [h1, Int.mul_emod_right]
      have hmod_nat : (b + (r.1 + 1) % p) % p = 0 := by exact_mod_cast hmod
      exact (add_succ_mod_eq_zero_iff hp r.2).mp hmod_nat
    · simp only [S, T, Finset.mem_sdiff, Abacus.mem_mayaCutoffFinset, shiftedBetaSet_bot,
        Set.mem_ofPred_eq, not_and] at hq₁ hq₂
      have h1 : (p : ℤ) * q₁ + (s.1 : ℤ) ≤ 0 := by
        by_contra hpos; exact absurd ((hlt_iff q₁).mpr (by omega)) (not_lt.mpr hq₁.1.2)
      have h2 : (p : ℤ) * q₂ + (s.1 : ℤ) ≤ 0 := by
        by_contra hpos; exact absurd ((hlt_iff q₂).mpr (by omega)) (not_lt.mpr hq₂.1.2)
      have hcast := congrArg (Nat.cast (R := ℤ)) heq
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hcast
      have : (p : ℤ) * q₁ = (p : ℤ) * q₂ := by linarith
      exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) this
    · simp only [Finset.mem_filter] at hb
      rcases hb with ⟨hb_bot, hb_mod⟩
      have hb_s : (b + s.1) % p = 0 := (add_succ_mod_eq_zero_iff hp r.2).mpr hb_mod
      let q : ℤ := -(((b : ℤ) + (s.1 : ℤ)) / (p : ℤ))
      have hq_eq : (p : ℤ) * q + (s.1 : ℤ) = -(b : ℤ) := by
        dsimp only [q]
        have hm : ((b : ℤ) + (s.1 : ℤ)) % (p : ℤ) = 0 := by exact_mod_cast hb_s
        have hd := Int.mul_ediv_add_emod ((b : ℤ) + (s.1 : ℤ)) (p : ℤ)
        rw [hm, add_zero] at hd
        linarith
      have hnonpos : (p : ℤ) * q + (s.1 : ℤ) ≤ 0 := by omega
      have hq_le : q ≤ c₀ := by
        by_contra hlt; exact absurd ((hlt_iff q).mp (by omega)) (not_lt.mpr hnonpos)
      have hnot_β : (p : ℤ) * q + (s.1 : ℤ) ∉ μ.shiftedBetaSet 0 :=
        (notMem_shiftedBetaSet_zero_nonpos_iff.mpr ⟨b, hb_bot, hq_eq.symm⟩).1
      have hnot_ab : q ∉ μ.abacusRunner p s.1 := fun hmem ↦ by
        rw [mem_abacusRunner_iff] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact hnot_β (mem_shiftedBetaSet_iff.mpr ⟨i, by simpa using hi⟩)
      have hnot_ν : q ∉ ν.shiftedBetaSet c := hrun ▸ hnot_ab
      have hM_le : M ≤ q := by
        by_contra hlt
        exact hnot_ν (mem_shiftedBetaSet_of_le (by omega))
      refine ⟨q, ?_, ?_⟩
      · simp only [S, T, Finset.mem_sdiff, Abacus.mem_mayaCutoffFinset, shiftedBetaSet_bot,
          Set.mem_ofPred_eq, not_and]
        exact ⟨⟨⟨hM_le, le_trans hq_le (le_max_right _ _)⟩, hq_le⟩, fun _ ↦ hnot_ν⟩
      · rw [hq_eq]; simp
  rw [pCoreVec_def, ← hS_sdiff, ← hT_sdiff, ← hcard_diff, hc_card, hc₀_card]
  ring

/-- The `p`-core component of `μ` under `YoungDiagram.pCoreQuotientEquiv` has the same `p`-core
vector as `μ`. -/
theorem pCoreVec_pCoreQuotientEquiv_fst (p : ℕ) (hp : 1 ≤ p) (μ : YoungDiagram) :
    (pCoreQuotientEquiv p hp μ).1.1.pCoreVec p = μ.pCoreVec p := by
  ext r
  rw [pCoreVec_eq_pAbacusCharge_sub_bot p hp, pCoreVec_eq_pAbacusCharge_sub_bot p hp μ]
  have hrun := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot p hp μ
    ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩
  have hcore := abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp
    (pCoreQuotientEquiv p hp μ).1.2 ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩
  rw [(shiftedBetaSet_inj.mp (hcore.symm.trans hrun)).1]

/-! ### Bijection between $p$-cores and zero-sum vectors in $\mathbb{Z}^p$ -/

private theorem succ_mod_pred_mod {p : ℕ} (hp : 1 ≤ p) (r : Fin p) :
    ((r.1 + 1) % p + p - 1) % p = r.1 := by
  have hr : r.1 < p := r.2
  by_cases hr1 : r.1 + 1 < p
  · rw [Nat.mod_eq_of_lt hr1, show r.1 + 1 + p - 1 = r.1 + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hr]
  · have hrp : r.1 + 1 = p := by omega
    rw [hrp, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem pred_mod_succ_mod {p : ℕ} (hp : 1 ≤ p) (s : Fin p) :
    ((s.1 + p - 1) % p + 1) % p = s.1 := by
  have hs : s.1 < p := s.2
  by_cases hs0 : s.1 = 0
  · have hmod : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hs0, zero_add, hmod, show p - 1 + 1 = p by omega, Nat.mod_self]
  · have hmod : (s.1 - 1) % p = s.1 - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show s.1 + p - 1 = (s.1 - 1) + p by omega, Nat.add_mod_right, hmod,
      show s.1 - 1 + 1 = s.1 by omega, Nat.mod_eq_of_lt hs]

private def shiftSuccEquiv (p : ℕ) (hp : 1 ≤ p) : Fin p ≃ Fin p where
  toFun r := ⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩
  invFun s := ⟨(s.1 + p - 1) % p, Nat.mod_lt _ hp⟩
  left_inv r := Fin.ext (succ_mod_pred_mod hp r)
  right_inv s := Fin.ext (pred_mod_succ_mod hp s)

/-- On the set of $p$-core Young diagrams (`1 ≤ p`), `YoungDiagram.pCoreVec p` is injective. -/
theorem pCoreVec_injOn_isCore {p : ℕ} (hp : 1 ≤ p) :
    Set.InjOn (pCoreVec p) {μ : YoungDiagram | μ.IsCore p} := by
  intro μ₁ h₁ μ₂ h₂ heq
  have hcharge : ∀ s : Fin p, μ₁.pAbacusCharge p hp s = μ₂.pAbacusCharge p hp s := fun s ↦ by
    let r : Fin p := (shiftSuccEquiv p hp).symm s
    have hrs : (shiftSuccEquiv p hp) r = s := (shiftSuccEquiv p hp).apply_symm_apply s
    have hr_eq := congrFun heq r
    rw [pCoreVec_eq_pAbacusCharge_sub_bot p hp μ₁ r,
      pCoreVec_eq_pAbacusCharge_sub_bot p hp μ₂ r] at hr_eq
    change μ₁.pAbacusCharge p hp (shiftSuccEquiv p hp r) - _ =
      μ₂.pAbacusCharge p hp (shiftSuccEquiv p hp r) - _ at hr_eq
    rw [hrs] at hr_eq
    linarith
  have hβ : μ₁.shiftedBetaSet 0 = μ₂.shiftedBetaSet 0 := by
    rw [← Abacus.interleaveRunners_abacusRunner hp μ₁,
      ← Abacus.interleaveRunners_abacusRunner hp μ₂]
    refine congrArg (Abacus.interleaveRunners p) (funext fun s ↦ ?_)
    rw [abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp h₁ s,
      abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp h₂ s, hcharge s]
  exact (shiftedBetaSet_inj.mp hβ).2

private theorem sum_pAbacusCharge_bot {p : ℕ} (hp : 1 ≤ p) :
    ∑ s : Fin p, (⊥ : YoungDiagram).pAbacusCharge p hp s = -(p : ℤ) + 1 := by
  simp_rw [pAbacusCharge_bot]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hp⟩ : Fin p))]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
  have hterm : ∀ s ∈ (Finset.univ.erase (⟨0, hp⟩ : Fin p)),
      (if s.1 = 0 then (0 : ℤ) else -1) = -1 := fun s hs ↦ by
    have hne : s.1 ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hs)
    rw [ite_eq_right_iff]; exact fun h ↦ absurd h hne
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (⟨0, hp⟩ : Fin p)),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

private theorem exists_core_of_zeroSumVec {p : ℕ} (hp : 1 ≤ p)
    (c : {c : Fin p → ℤ // ∑ r : Fin p, c r = 0}) :
    ∃ μ : YoungDiagram, μ.IsCore p ∧ ∀ s : Fin p,
      μ.abacusRunner p s.1 = (⊥ : YoungDiagram).shiftedBetaSet
        ((⊥ : YoungDiagram).pAbacusCharge p hp s + c.1 ((shiftSuccEquiv p hp).symm s)) := by
  let d : Fin p → ℤ := fun s ↦
    (⊥ : YoungDiagram).pAbacusCharge p hp s + c.1 ((shiftSuccEquiv p hp).symm s)
  let S := Abacus.interleaveRunners p fun s ↦ (⊥ : YoungDiagram).shiftedBetaSet (d s)
  have hMaya : Abacus.IsMayaSet S :=
    Abacus.isMayaSet_interleaveRunners hp fun s ↦ Abacus.isMayaSet_shiftedBetaSet (d s) ⊥
  let q := hMaya.existsUnique_shiftedBetaSet.choose
  have hμ : q.2.shiftedBetaSet q.1 = S := hMaya.existsUnique_shiftedBetaSet.choose_spec.1
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let M : ℤ := min (-1) (min (q.1 - (q.2.colLen 0 : ℤ)) (Finset.univ.inf' hne d))
  let B : ℤ := max 0 (max ((q.2.rowLen 0 : ℤ) + q.1) (Finset.univ.sup' hne d))
  have hpM : (p : ℤ) * M ≤ q.1 - (q.2.colLen 0 : ℤ) := by
    have : M ≤ -1 := min_le_left _ _
    have : (p : ℤ) * M ≤ M := by nlinarith
    exact this.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have hpB : (q.2.rowLen 0 : ℤ) + q.1 ≤ (p : ℤ) * B + (p : ℤ) - 1 := by
    have : 0 ≤ B := le_max_left _ _
    have : B ≤ (p : ℤ) * B + (p : ℤ) - 1 := by nlinarith
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) this
  have hc1 := card_mayaCutoffFinset_shiftedBetaSet q.1 q.2 hpM hpB
  rw [hμ, card_mayaCutoffFinset_interleaveRunners] at hc1
  have hsum_d : ∑ s : Fin p, d s = -(p : ℤ) + 1 := by
    have hshift : ∑ s : Fin p, c.1 ((shiftSuccEquiv p hp).symm s) = 0 := by
      rw [(shiftSuccEquiv p hp).symm.sum_comp c.1, c.2]
    dsimp only [d]
    rw [Finset.sum_add_distrib, sum_pAbacusCharge_bot hp, hshift, add_zero]
  have hc_runners : (∑ s : Fin p,
      ((Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet (d s)) M B).card : ℤ)) =
      ∑ s : Fin p, (d s - M + 1) := by
    refine Finset.sum_congr rfl fun s _ ↦ card_mayaCutoffFinset_shiftedBetaSet (d s) ⊥ ?_ ?_
    · rw [colLen_bot, Nat.cast_zero, sub_zero]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ s)))
    · rw [rowLen_bot, Nat.cast_zero, zero_add]
      exact le_trans (Finset.le_sup' d (Finset.mem_univ s))
        (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [Nat.cast_sum] at hc1
  rw [hc_runners, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    hsum_d] at hc1
  have hq0 : q.1 = 0 := by linarith
  have hμ0 : q.2.shiftedBetaSet 0 = S := by simpa [hq0] using hμ
  have hrun : ∀ s : Fin p, q.2.abacusRunner p s.1 = (⊥ : YoungDiagram).shiftedBetaSet (d s) :=
    fun s ↦ by
      ext x
      rw [mem_abacusRunner_iff, ← Set.mem_range, ← shiftedBetaSet_zero, hμ0,
        mem_interleaveRunners_mul_add]
  have hcore : q.2.IsCore p := (q.2.isCore_iff_abacusRunner_pred_mem hp).mpr fun s hs x hx ↦ by
    rw [hrun ⟨s, hs⟩, shiftedBetaSet_bot] at hx ⊢
    simp only [Set.mem_ofPred_eq] at hx ⊢; omega
  exact ⟨q.2, hcore, hrun⟩

private noncomputable def zeroSumVecToCore {p : ℕ} (hp : 1 ≤ p)
    (c : {c : Fin p → ℤ // ∑ r : Fin p, c r = 0}) : {μ : YoungDiagram // μ.IsCore p} :=
  ⟨(exists_core_of_zeroSumVec hp c).choose, (exists_core_of_zeroSumVec hp c).choose_spec.1⟩

private theorem pCoreVec_zeroSumVecToCore {p : ℕ} (hp : 1 ≤ p)
    (c : {c : Fin p → ℤ // ∑ r : Fin p, c r = 0}) :
    (zeroSumVecToCore hp c).1.pCoreVec p = c.1 := by
  let μ := zeroSumVecToCore hp c
  have hrun := (exists_core_of_zeroSumVec hp c).choose_spec.2
  ext r
  rw [pCoreVec_eq_pAbacusCharge_sub_bot p hp]
  let s : Fin p := shiftSuccEquiv p hp r
  have hcharge := abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp μ.2 s
  have hd_eq : μ.1.pAbacusCharge p hp s =
      (⊥ : YoungDiagram).pAbacusCharge p hp s + c.1 ((shiftSuccEquiv p hp).symm s) :=
    (shiftedBetaSet_inj.mp (hcharge.symm.trans (hrun s))).1
  change μ.1.pAbacusCharge p hp s - (⊥ : YoungDiagram).pAbacusCharge p hp s = c.1 r
  rw [hd_eq]
  dsimp only [s]
  rw [Equiv.symm_apply_apply]
  ring

/-- **Canonical $p$-core / zero-sum vector bijection**: for $1 \le p$, `YoungDiagram.pCoreVec p`
maps $p$-core Young diagrams bijectively onto zero-sum vectors in $\mathbb{Z}^p$. -/
noncomputable def isCoreEquivZeroSumVec (p : ℕ) (hp : 1 ≤ p) :
    {μ : YoungDiagram // μ.IsCore p} ≃ {c : Fin p → ℤ // ∑ r : Fin p, c r = 0} where
  toFun μ := ⟨μ.1.pCoreVec p, sum_pCoreVec_eq_zero p μ.1⟩
  invFun c := zeroSumVecToCore hp c
  left_inv μ := Subtype.ext (pCoreVec_injOn_isCore hp (zeroSumVecToCore hp _).2 μ.2
    (pCoreVec_zeroSumVecToCore hp ⟨μ.1.pCoreVec p, sum_pCoreVec_eq_zero p μ.1⟩))
  right_inv c := Subtype.ext (pCoreVec_zeroSumVecToCore hp c)

/-- Forward evaluation of `YoungDiagram.isCoreEquivZeroSumVec`. -/
@[simp, grind =]
theorem isCoreEquivZeroSumVec_apply (p : ℕ) (hp : 1 ≤ p)
    (μ : {μ : YoungDiagram // μ.IsCore p}) :
    (isCoreEquivZeroSumVec p hp μ).1 = μ.1.pCoreVec p := (rfl)

/-- The $p$-core vector of `(isCoreEquivZeroSumVec p hp).symm c` equals `c.1`. -/
@[simp, grind =]
theorem pCoreVec_isCoreEquivZeroSumVec_symm (p : ℕ) (hp : 1 ≤ p)
    (c : {c : Fin p → ℤ // ∑ r : Fin p, c r = 0}) :
    ((isCoreEquivZeroSumVec p hp).symm c).1.pCoreVec p = c.1 :=
  congrArg Subtype.val ((isCoreEquivZeroSumVec p hp).apply_symm_apply c)

/-- The $p$-abacus runner charges of `(isCoreEquivZeroSumVec p hp).symm c` equal the shifted
bottom charges `(⊥).pAbacusCharge p hp s + c.1 ((s - 1) mod p)`. -/
@[simp, grind =]
theorem pAbacusCharge_isCoreEquivZeroSumVec_symm (p : ℕ) (hp : 1 ≤ p)
    (c : {c : Fin p → ℤ // ∑ r : Fin p, c r = 0}) (s : Fin p) :
    ((isCoreEquivZeroSumVec p hp).symm c).1.pAbacusCharge p hp s =
      (⊥ : YoungDiagram).pAbacusCharge p hp s + c.1 ⟨(s.1 + p - 1) % p, Nat.mod_lt _ hp⟩ := by
  let r : Fin p := ⟨(s.1 + p - 1) % p, Nat.mod_lt _ hp⟩
  have hrs : (⟨(r.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = s := Fin.ext (pred_mod_succ_mod hp s)
  have h := pCoreVec_eq_pAbacusCharge_sub_bot p hp ((isCoreEquivZeroSumVec p hp).symm c).1 r
  rw [pCoreVec_isCoreEquivZeroSumVec_symm, hrs] at h
  linarith

/-- `YoungDiagram.isCoreEquivZeroSumVec` maps the empty diagram $\bot$ to `0`. -/
@[simp, grind =]
theorem isCoreEquivZeroSumVec_bot (p : ℕ) (hp : 1 ≤ p) :
    isCoreEquivZeroSumVec p hp ⟨⊥, isCore_bot p⟩ = ⟨0, by simp⟩ := by
  ext r; simp

/-- `YoungDiagram.isCoreEquivZeroSumVec` sends transposition to negated coordinate reversal. -/
@[simp, grind =]
theorem isCoreEquivZeroSumVec_transpose (p : ℕ) (hp : 1 ≤ p)
    (μ : {μ : YoungDiagram // μ.IsCore p}) :
    isCoreEquivZeroSumVec p hp ⟨μ.1.transpose, isCore_transpose_iff.mpr μ.2⟩ =
      ⟨fun r ↦ -(μ.1.pCoreVec p r.rev), by
        rw [Finset.sum_neg_distrib,
          Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
            (fun r ↦ μ.1.pCoreVec p r.rev) (μ.1.pCoreVec p) (fun _ ↦ rfl),
          sum_pCoreVec_eq_zero, neg_zero]⟩ := by
  ext r; simp

/-! ### Quadratic weight formula and $p = 3$ specialization -/

private theorem two_mul_sum_range_cast (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, (i : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; push_cast; linarith

private theorem two_mul_sum_mayaCutoffFinset_bot (p : ℕ) (c M B : ℤ) (s : Fin p)
    (hM : M ≤ c) (hB : c ≤ B) :
    2 * ∑ q ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet c) M B,
        ((p : ℤ) * q + (s.1 : ℤ)) =
      (p : ℤ) * (c * (c + 1) - M * (M - 1)) + 2 * (c - M + 1) * (s.1 : ℤ) := by
  rw [mayaCutoffFinset_shiftedBetaSet c ⊥ (by rw [colLen_bot]; omega) (by rw [rowLen_bot]; omega)]
  have hinj : Function.Injective (fun i : ℕ ↦ (⊥ : YoungDiagram).intBetaNumber i + c) :=
    fun _ _ h ↦ (⊥ : YoungDiagram).strictAnti_intBetaNumber.injective (by linarith)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hterm : ∀ i : ℕ, (p : ℤ) * ((⊥ : YoungDiagram).intBetaNumber i + c) + (s.1 : ℤ) =
      (p : ℤ) * c + (s.1 : ℤ) - (p : ℤ) * (i : ℤ) := fun i ↦ by
    simp only [intBetaNumber_apply, rowLen_bot, Nat.cast_zero, zero_sub]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hcast : ((c - M + 1).toNat : ℤ) = c - M + 1 := Int.toNat_of_nonneg (by omega)
  have hsum : 2 * ∑ i ∈ Finset.range (c - M + 1).toNat, (i : ℤ) =
      (c - M + 1) * (c - M) := by
    rw [two_mul_sum_range_cast, hcast]; ring
  calc 2 * (↑(c - M + 1).toNat * ((p : ℤ) * c + (s.1 : ℤ)) -
        (p : ℤ) * ∑ i ∈ Finset.range (c - M + 1).toNat, (i : ℤ))
      = 2 * (c - M + 1) * ((p : ℤ) * c + (s.1 : ℤ)) -
          (p : ℤ) * (2 * ∑ i ∈ Finset.range (c - M + 1).toNat, (i : ℤ)) := by
          rw [hcast]; ring
    _ = 2 * (c - M + 1) * ((p : ℤ) * c + (s.1 : ℤ)) - (p : ℤ) * ((c - M + 1) * (c - M)) := by
          rw [hsum]
    _ = (p : ℤ) * (c * (c + 1) - M * (M - 1)) + 2 * (c - M + 1) * (s.1 : ℤ) := by ring

private theorem sum_mayaCutoffFinset_shiftedBetaSet_zero_sub_bot (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ -(μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) ≤ B) :
    (∑ q ∈ Abacus.mayaCutoffFinset (μ.shiftedBetaSet 0) M B, q) -
      (∑ q ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet 0) M B, q) =
      (μ.card : ℤ) := by
  rw [mayaCutoffFinset_shiftedBetaSet 0 μ (by omega) (by omega),
    mayaCutoffFinset_shiftedBetaSet 0 ⊥ (by rw [colLen_bot]; omega) (by rw [rowLen_bot]; omega),
    Finset.sum_image (fun _ _ _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith)),
    Finset.sum_image
      (fun _ _ _ _ h ↦ (⊥ : YoungDiagram).strictAnti_intBetaNumber.injective (by linarith)),
    ← Finset.sum_sub_distrib]
  simp_rw [show ∀ i : ℕ, (μ.intBetaNumber i + 0) - ((⊥ : YoungDiagram).intBetaNumber i + 0) =
    (μ.rowLen i : ℤ) from fun _ ↦ by simp]
  rw [← Nat.cast_sum, ← μ.card_eq_sum_range_rowLen (by omega : μ.colLen 0 ≤ (0 - M + 1).toNat)]

/-- **Quadratic weight formula for $p$-core Young diagrams**: for every $1 \le p$ and every
$p$-core Young diagram `μ`,
$2 |\mu| = p \sum_{r = 0}^{p - 1} c_r(\mu)^2 + \sum_{r = 0}^{p - 1} 2 r c_r(\mu)$. -/
theorem two_mul_card_eq_of_isCore {p : ℕ} (hp : 1 ≤ p) {μ : YoungDiagram} (hcore : μ.IsCore p) :
    2 * (μ.card : ℤ) =
      (p : ℤ) * ∑ r : Fin p, (μ.pCoreVec p r) ^ 2 +
        ∑ r : Fin p, (2 * (r.1 : ℤ)) * μ.pCoreVec p r := by
  let d := μ.pAbacusCharge p hp
  let d₀ := (⊥ : YoungDiagram).pAbacusCharge p hp
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let M : ℤ := min (min (-(μ.colLen 0 : ℤ)) (-1)) (Finset.univ.inf' hne fun s ↦ min (d s) (d₀ s))
  let B : ℤ := max (max (μ.rowLen 0 : ℤ) 0) (Finset.univ.sup' hne fun s ↦ max (d s) (d₀ s))
  have hpM : (p : ℤ) * M ≤ -(μ.colLen 0 : ℤ) := by
    have : M ≤ -1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have : (p : ℤ) * M ≤ M := by nlinarith
    exact this.trans (le_trans (min_le_left _ _) (min_le_left _ _))
  have hpB : (μ.rowLen 0 : ℤ) ≤ (p : ℤ) * B + (p : ℤ) - 1 := by
    have : 0 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
    have : B ≤ (p : ℤ) * B + (p : ℤ) - 1 := by nlinarith
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) this
  have hcard := sum_mayaCutoffFinset_shiftedBetaSet_zero_sub_bot μ hpM hpB
  have hμ_int : μ.shiftedBetaSet 0 =
      Abacus.interleaveRunners p fun s ↦ (⊥ : YoungDiagram).shiftedBetaSet (d s) := by
    rw [← Abacus.interleaveRunners_abacusRunner hp μ]
    exact congrArg (Abacus.interleaveRunners p)
      (funext fun s ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp hcore s)
  have hbot_int : (⊥ : YoungDiagram).shiftedBetaSet 0 =
      Abacus.interleaveRunners p fun s ↦ (⊥ : YoungDiagram).shiftedBetaSet (d₀ s) := by
    rw [← Abacus.interleaveRunners_abacusRunner hp ⊥]
    exact congrArg (Abacus.interleaveRunners p)
      (funext fun s ↦ abacusRunner_eq_shiftedBetaSet_bot_of_isCore p hp (isCore_bot p) s)
  rw [hμ_int, hbot_int, sum_mayaCutoffFinset_interleaveRunners,
    sum_mayaCutoffFinset_interleaveRunners, ← Finset.sum_sub_distrib] at hcard
  have htwo_card : 2 * (μ.card : ℤ) = ∑ s : Fin p,
      ((p : ℤ) * (d s * (d s + 1) - d₀ s * (d₀ s + 1)) + 2 * (d s - d₀ s) * (s.1 : ℤ)) := by
    rw [← hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hMd : M ≤ d s := le_trans (min_le_right _ _)
      (le_trans (Finset.inf'_le _ (Finset.mem_univ s)) (min_le_left _ _))
    have hMd₀ : M ≤ d₀ s := le_trans (min_le_right _ _)
      (le_trans (Finset.inf'_le _ (Finset.mem_univ s)) (min_le_right _ _))
    have hdB : d s ≤ B := le_trans (le_max_left _ _)
      (le_trans (Finset.le_sup' (fun s ↦ max (d s) (d₀ s)) (Finset.mem_univ s)) (le_max_right _ _))
    have hd₀B : d₀ s ≤ B := le_trans (le_max_right _ _)
      (le_trans (Finset.le_sup' (fun s ↦ max (d s) (d₀ s)) (Finset.mem_univ s)) (le_max_right _ _))
    rw [mul_sub, two_mul_sum_mayaCutoffFinset_bot p (d s) M B s hMd hdB,
      two_mul_sum_mayaCutoffFinset_bot p (d₀ s) M B s hMd₀ hd₀B]
    ring
  rw [htwo_card, ← (shiftSuccEquiv p hp).sum_comp]
  have hterm : ∀ r : Fin p,
      (p : ℤ) * (d (shiftSuccEquiv p hp r) * (d (shiftSuccEquiv p hp r) + 1) -
        d₀ (shiftSuccEquiv p hp r) * (d₀ (shiftSuccEquiv p hp r) + 1)) +
      2 * (d (shiftSuccEquiv p hp r) - d₀ (shiftSuccEquiv p hp r)) *
        ((shiftSuccEquiv p hp r).1 : ℤ) =
      (p : ℤ) * (μ.pCoreVec p r) ^ 2 + (2 * (r.1 : ℤ) + (2 - (p : ℤ))) * μ.pCoreVec p r := by
    intro r
    set s := shiftSuccEquiv p hp r
    have hdiff : d s - d₀ s = μ.pCoreVec p r := (pCoreVec_eq_pAbacusCharge_sub_bot p hp μ r).symm
    have hd : d s = d₀ s + μ.pCoreVec p r := by linarith
    have hlin : (2 * d₀ s + 1) * (p : ℤ) + 2 * (s.1 : ℤ) = 2 * (r.1 : ℤ) + (2 - (p : ℤ)) := by
      dsimp only [d₀]
      rw [pAbacusCharge_bot]
      have hr : r.1 < p := r.2
      change (2 * (if (r.1 + 1) % p = 0 then (0 : ℤ) else -1) + 1) * (p : ℤ) +
        2 * (((r.1 + 1) % p : ℕ) : ℤ) = 2 * (r.1 : ℤ) + (2 - (p : ℤ))
      by_cases hr1 : r.1 + 1 < p
      · have hne0 : (r.1 + 1) % p ≠ 0 := by rw [Nat.mod_eq_of_lt hr1]; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), Nat.mod_eq_of_lt hr1]
        push_cast; ring
      · have hrp : r.1 + 1 = p := by omega
        rw [hrp, Nat.mod_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_zero]
        have : (p : ℤ) = (r.1 : ℤ) + 1 := by omega
        linarith
    rw [hd]
    calc (p : ℤ) * ((d₀ s + μ.pCoreVec p r) * (d₀ s + μ.pCoreVec p r + 1) - d₀ s * (d₀ s + 1)) +
          2 * (d₀ s + μ.pCoreVec p r - d₀ s) * (s.1 : ℤ)
        = (p : ℤ) * (μ.pCoreVec p r) ^ 2 +
            ((2 * d₀ s + 1) * (p : ℤ) + 2 * (s.1 : ℤ)) * μ.pCoreVec p r := by ring
      _ = (p : ℤ) * (μ.pCoreVec p r) ^ 2 + (2 * (r.1 : ℤ) + (2 - (p : ℤ))) * μ.pCoreVec p r := by
          rw [hlin]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin_split : (∑ r : Fin p, (2 * (r.1 : ℤ) + (2 - (p : ℤ))) * μ.pCoreVec p r) =
      ∑ r : Fin p, 2 * (r.1 : ℤ) * μ.pCoreVec p r := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pCoreVec_eq_zero, mul_zero,
      add_zero]
  rw [hlin_split]

/-- At `p = 3`, the `0`-th coordinate of `μ.pCoreVec 3` equals
`-(μ.pCoreVec 3 1 + μ.pCoreVec 3 2)`. -/
theorem pCoreVec_three_zero (μ : YoungDiagram) :
    μ.pCoreVec 3 0 = -(μ.pCoreVec 3 1 + μ.pCoreVec 3 2) := by
  have h := sum_pCoreVec_eq_zero 3 μ
  rw [Fin.sum_univ_three] at h
  linarith

/-- **Quadratic weight formula for $3$-core Young diagrams**: every $3$-core Young diagram `μ`
satisfies `|μ| = 3 x^2 + 3 x y + 3 y^2 + x + 2 y` at
`(x, y) = (μ.pCoreVec 3 1, μ.pCoreVec 3 2)`. -/
theorem card_eq_of_isCore_three {μ : YoungDiagram} (hcore : μ.IsCore 3) :
    (μ.card : ℤ) =
      3 * (μ.pCoreVec 3 1) ^ 2 + 3 * (μ.pCoreVec 3 1) * (μ.pCoreVec 3 2) +
        3 * (μ.pCoreVec 3 2) ^ 2 + μ.pCoreVec 3 1 + 2 * μ.pCoreVec 3 2 := by
  have h := two_mul_card_eq_of_isCore (by decide : 1 ≤ 3) hcore
  rw [Fin.sum_univ_three, Fin.sum_univ_three, pCoreVec_three_zero] at h
  norm_num at h
  linarith

end YoungDiagram

/-! ### Integer partition core vectors and the $p = 3$ quadratic correspondence -/

namespace Nat.Partition

/-- The **$p$-core vector** `π.pCoreVec p : Fin p → ℤ` of an integer partition `π : n.Partition`,
defined via its Young diagram `YoungDiagram.ofPartition π`. -/
def pCoreVec {n : ℕ} (p : ℕ) (π : n.Partition) (r : Fin p) : ℤ :=
  (YoungDiagram.ofPartition π).pCoreVec p r

/-- Definitional formula for `Nat.Partition.pCoreVec`. -/
theorem pCoreVec_def {n : ℕ} (p : ℕ) (π : n.Partition) (r : Fin p) :
    π.pCoreVec p r = (YoungDiagram.ofPartition π).pCoreVec p r := (rfl)

/-- The entries of `π.pCoreVec p` always sum to zero in `ℤ`. -/
theorem sum_pCoreVec_eq_zero {n : ℕ} (p : ℕ) (π : n.Partition) :
    ∑ r : Fin p, π.pCoreVec p r = 0 :=
  YoungDiagram.sum_pCoreVec_eq_zero p (YoungDiagram.ofPartition π)

/-- Conjugating an integer partition negates and reverses its $p$-core vector:
`π.conjugate.pCoreVec p r = -(π.pCoreVec p r.rev)`. -/
@[simp, grind =]
theorem pCoreVec_conjugate {n : ℕ} (p : ℕ) (π : n.Partition) (r : Fin p) :
    π.conjugate.pCoreVec p r = -(π.pCoreVec p r.rev) := by
  rw [pCoreVec_def, pCoreVec_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.pCoreVec_transpose]

/-- At `p = 3`, the `0`-th coordinate of `π.pCoreVec 3` equals
`-(π.pCoreVec 3 1 + π.pCoreVec 3 2)`. -/
theorem pCoreVec_three_zero {n : ℕ} (π : n.Partition) :
    π.pCoreVec 3 0 = -(π.pCoreVec 3 1 + π.pCoreVec 3 2) :=
  YoungDiagram.pCoreVec_three_zero (YoungDiagram.ofPartition π)

/-- **Quadratic weight formula for $3$-core integer partitions**: every $3$-core partition `π ⊢ n`
satisfies `3 x^2 + 3 x y + 3 y^2 + x + 2 y = n` at `(x, y) = (π.pCoreVec 3 1, π.pCoreVec 3 2)`. -/
theorem card_eq_of_isCore_three {n : ℕ} {π : n.Partition} (hcore : π.IsCore 3) :
    (n : ℤ) =
      3 * (π.pCoreVec 3 1) ^ 2 + 3 * (π.pCoreVec 3 1) * (π.pCoreVec 3 2) +
        3 * (π.pCoreVec 3 2) ^ 2 + π.pCoreVec 3 1 + 2 * π.pCoreVec 3 2 := by
  have h := YoungDiagram.card_eq_of_isCore_three (isCore_iff.mp hcore)
  rwa [YoungDiagram.card_ofPartition] at h

private theorem threeCore_vec_sum_zero (x y : ℤ) :
    ∑ r : Fin 3, (![-(x + y), x, y] : Fin 3 → ℤ) r = 0 := by
  rw [Fin.sum_univ_three]; dsimp; ring

private noncomputable def threeCoreDiagram (x y : ℤ) : {μ : YoungDiagram // μ.IsCore 3} :=
  (YoungDiagram.isCoreEquivZeroSumVec 3 (by decide)).symm
    ⟨![-(x + y), x, y], threeCore_vec_sum_zero x y⟩

private theorem pCoreVec_threeCoreDiagram (x y : ℤ) :
    (threeCoreDiagram x y).1.pCoreVec 3 = ![-(x + y), x, y] :=
  YoungDiagram.pCoreVec_isCoreEquivZeroSumVec_symm 3 (by decide)
    ⟨![-(x + y), x, y], threeCore_vec_sum_zero x y⟩

private theorem threeCore_inv_card {n : ℕ} {x y : ℤ}
    (hxy : 3 * x ^ 2 + 3 * x * y + 3 * y ^ 2 + x + 2 * y = n) :
    (threeCoreDiagram x y).1.card = n := by
  have hcard := YoungDiagram.card_eq_of_isCore_three (threeCoreDiagram x y).2
  have h1 : (threeCoreDiagram x y).1.pCoreVec 3 1 = x := by
    rw [pCoreVec_threeCoreDiagram]; rfl
  have h2 : (threeCoreDiagram x y).1.pCoreVec 3 2 = y := by
    rw [pCoreVec_threeCoreDiagram]; rfl
  rw [h1, h2, hxy] at hcard
  exact Int.ofNat.inj hcard

/-- **Canonical $3$-core partition bijection**: for every `n : ℕ`, $3$-core partitions of `n`
correspond bijectively to integer solutions `(x, y) ∈ ℤ × ℤ` of
`3 x^2 + 3 x y + 3 y^2 + x + 2 y = n`. -/
noncomputable def threeCoreEquiv (n : ℕ) :
    {π : Nat.Partition n // π.IsCore 3} ≃
      {xy : ℤ × ℤ // 3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 = n} where
  toFun π := ⟨(π.1.pCoreVec 3 1, π.1.pCoreVec 3 2), (card_eq_of_isCore_three π.2).symm⟩
  invFun xy :=
    YoungDiagram.coreCardEquivPartition 3 n
      ⟨threeCoreDiagram xy.1.1 xy.1.2, threeCore_inv_card xy.2⟩
  left_inv π := by
    refine Subtype.ext (YoungDiagram.ofPartition_injective ?_)
    dsimp only
    rw [YoungDiagram.coreCardEquivPartition_apply_val, YoungDiagram.ofPartition_toPartition]
    refine YoungDiagram.pCoreVec_injOn_isCore (by decide)
      (threeCoreDiagram (π.1.pCoreVec 3 1) (π.1.pCoreVec 3 2)).2 (isCore_iff.mp π.2) ?_
    ext r
    rw [pCoreVec_threeCoreDiagram]
    fin_cases r
    · exact (pCoreVec_three_zero π.1).symm
    · rfl
    · rfl
  right_inv xy := by
    refine Subtype.ext ?_
    dsimp only
    change ((YoungDiagram.coreCardEquivPartition 3 n
        ⟨threeCoreDiagram xy.1.1 xy.1.2, threeCore_inv_card xy.2⟩).1.pCoreVec 3 1,
      (YoungDiagram.coreCardEquivPartition 3 n
        ⟨threeCoreDiagram xy.1.1 xy.1.2, threeCore_inv_card xy.2⟩).1.pCoreVec 3 2) = xy.1
    rw [pCoreVec_def, pCoreVec_def, YoungDiagram.coreCardEquivPartition_apply_val,
      YoungDiagram.ofPartition_toPartition, pCoreVec_threeCoreDiagram]
    exact Prod.ext rfl rfl

/-- Forward evaluation of `Nat.Partition.threeCoreEquiv`. -/
@[simp, grind =]
theorem threeCoreEquiv_apply (n : ℕ) (π : {π : Nat.Partition n // π.IsCore 3}) :
    (threeCoreEquiv n π).1 = (π.1.pCoreVec 3 1, π.1.pCoreVec 3 2) := (rfl)

/-- Core vector of `(threeCoreEquiv n).symm xy`. -/
@[simp, grind =]
theorem threeCoreEquiv_symm_pCoreVec (n : ℕ)
    (xy : {xy : ℤ × ℤ //
      3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 = n}) :
    ((threeCoreEquiv n).symm xy).1.pCoreVec 3 = ![-(xy.1.1 + xy.1.2), xy.1.1, xy.1.2] := by
  have heq := congrArg Subtype.val ((threeCoreEquiv n).apply_symm_apply xy)
  rw [threeCoreEquiv_apply] at heq
  have h1 : ((threeCoreEquiv n).symm xy).1.pCoreVec 3 1 = xy.1.1 := congrArg Prod.fst heq
  have h2 : ((threeCoreEquiv n).symm xy).1.pCoreVec 3 2 = xy.1.2 := congrArg Prod.snd heq
  ext r
  fin_cases r
  · change ((threeCoreEquiv n).symm xy).1.pCoreVec 3 0 = -(xy.1.1 + xy.1.2)
    rw [pCoreVec_three_zero, h1, h2]
  · exact h1
  · exact h2

/-- Conjugation of a $3$-core partition transforms the quadratic coordinates `(x, y)` via
`(x, y) ↦ (-x, x + y)`. -/
theorem threeCoreEquiv_conjugate (n : ℕ) (π : {π : Nat.Partition n // π.IsCore 3}) :
    (threeCoreEquiv n ⟨π.1.conjugate, isCore_conjugate_iff.mpr π.2⟩).1 =
      (-(threeCoreEquiv n π).1.1, (threeCoreEquiv n π).1.1 + (threeCoreEquiv n π).1.2) := by
  rw [threeCoreEquiv_apply, threeCoreEquiv_apply, pCoreVec_conjugate, pCoreVec_conjugate]
  have hr1 : (1 : Fin 3).rev = 1 := by decide
  have hr2 : (2 : Fin 3).rev = 0 := by decide
  rw [hr1, hr2, pCoreVec_three_zero]
  ext <;> ring

end Nat.Partition

/-! ### Concrete witnesses and non-core sharpness -/

namespace YoungDiagram

private theorem fiveThreeOne_betaSet :
    (ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))).betaSet = {7, 4, 1} := by
  let μ := ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hcol0 : μ.colLen 0 = 3 := by
    rw [colLen_ofRowLensFin]; decide
  rw [betaSet_def, hcol0, show Finset.range 3 = {0, 1, 2} by decide]
  simp only [Finset.image_insert, Finset.image_singleton]
  have h0 : μ.firstColHook 0 = 7 := by
    rw [firstColHook_eq_rowLen_add (by rw [hcol0]; decide), hcol0,
      rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
  have h1 : μ.firstColHook 1 = 4 := by
    rw [firstColHook_eq_rowLen_add (by rw [hcol0]; decide), hcol0,
      rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
  have h2 : μ.firstColHook 2 = 1 := by
    rw [firstColHook_eq_rowLen_add (by rw [hcol0]; decide), hcol0,
      rowLen_ofRowLensFin _ _ ⟨2, by decide⟩]; decide
  rw [h0, h1, h2]

/-- The Young diagram `(5, 3, 1)` is a $3$-core. -/
theorem isCore_fiveThreeOne_three :
    (ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))).IsCore 3 := by
  rw [isCore_iff_betaSet (by decide), fiveThreeOne_betaSet]
  have h1 : ∀ h ∈ ({7, 4, 1} : Finset ℕ), ¬ (3 ∣ h) := by decide
  have h2 : ∀ h ∈ ({7, 4, 1} : Finset ℕ), 3 < h → h - 3 ∈ ({7, 4, 1} : Finset ℕ) := by decide
  exact ⟨h1, h2⟩

private theorem fiveThreeOne_transpose_eq :
    (ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))).transpose =
      ofRowLensFin ![3, 2, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_transpose, colLen_ofRowLensFin]
  by_cases hi : i < 5
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 5, j.1 = i := ⟨⟨i, hi⟩, rfl⟩
    rw [rowLen_ofRowLensFin _ _ j]
    fin_cases j <;> decide
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro k _
    fin_cases k <;> dsimp <;> omega

/-- Concrete $3$-core evaluation on `(5, 3, 1)`: `pCoreVec 3 = ![-1, 2, -1]`. -/
theorem pCoreVec_fiveThreeOne_three :
    (ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))).pCoreVec 3 =
      ![-1, 2, -1] := by
  let μ := ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hdur : μ.durfee = 2 := by
    have hlt : 1 < μ.durfee :=
      lt_durfee_iff.mpr ((mem_ofRowLensFin_iff _ _).mpr ⟨by decide, by decide⟩)
    have hnot : ¬ 2 < μ.durfee := fun h ↦ by
      obtain ⟨h2lt, h2⟩ := (mem_ofRowLensFin_iff _ _).mp (lt_durfee_iff.mp h)
      rw [show (⟨2, h2lt⟩ : Fin 3) = 2 from rfl] at h2
      exact absurd h2 (by decide)
    omega
  have htop : μ.frobeniusTop = {4, 1} := by
    rw [frobeniusTop_def, hdur, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, frobeniusArm_eq_rowLen_sub]
    rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩, rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
  have hbot : μ.frobeniusBot = {2, 0} := by
    rw [frobeniusBot_def, hdur, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, frobeniusLeg_eq_colLen_sub]
    dsimp only [μ]
    rw [colLen_ofRowLensFin, colLen_ofRowLensFin]; decide
  ext r
  rw [pCoreVec_def, blackBeads_def, whiteBeads_def, htop, hbot]
  fin_cases r <;> decide

/-- Concrete conjugate $3$-core evaluation on `(3, 2, 2, 1, 1)`: it is a $3$-core with
`pCoreVec 3 = ![1, -2, 1]`. -/
theorem pCoreVec_threeTwoTwoOneOne_three :
    let ν := ofRowLensFin ![3, 2, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    ν.IsCore 3 ∧ ν.pCoreVec 3 = ![1, -2, 1] := by
  intro ν
  have hν : ν = (ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))).transpose :=
    fiveThreeOne_transpose_eq.symm
  refine ⟨hν ▸ isCore_transpose_iff.mpr isCore_fiveThreeOne_three, ?_⟩
  ext r
  rw [hν, pCoreVec_transpose, pCoreVec_fiveThreeOne_three]
  fin_cases r <;> decide

private theorem horizontal_frobenius_pos {n : ℕ} (hn : 0 < n) :
    (horizontal n).durfee = 1 ∧ (horizontal n).frobeniusTop = {n - 1} ∧
      (horizontal n).frobeniusBot = {0} := by
  have hdur : (horizontal n).durfee = 1 := by
    have hlt : 0 < (horizontal n).durfee := lt_durfee_iff.mpr (mem_horizontal.mpr ⟨rfl, hn⟩)
    have hnot : ¬ 1 < (horizontal n).durfee := fun h ↦ by
      have h1 := mem_horizontal.mp (lt_durfee_iff.mp h)
      exact one_ne_zero h1.1
    omega
  have htop : (horizontal n).frobeniusTop = {n - 1} := by
    rw [frobeniusTop_def, hdur, Finset.range_one, Finset.image_singleton,
      frobeniusArm_eq_rowLen_sub, rowLen_horizontal_zero]; rfl
  have hbot : (horizontal n).frobeniusBot = {0} := by
    rw [frobeniusBot_def, hdur, Finset.range_one, Finset.image_singleton,
      frobeniusLeg_eq_colLen_sub, colLen_horizontal_of_lt hn]
  exact ⟨hdur, htop, hbot⟩

/-- Non-$3$-core sharpness witness `YoungDiagram.horizontal 3`: it is not a $3$-core, yet shares
`pCoreVec 3 = 0` with $\bot$ and fails the $3$-core quadratic weight formula (`3 ≠ 0`). -/
theorem coreVec_horizontal_three_sharpness :
    ¬ (horizontal 3).IsCore 3 ∧ (horizontal 3).pCoreVec 3 = (⊥ : YoungDiagram).pCoreVec 3 ∧
      (horizontal 3).pCoreVec 3 = 0 ∧
      ((horizontal 3).card : ℤ) ≠
        3 * ((horizontal 3).pCoreVec 3 1) ^ 2 +
          3 * ((horizontal 3).pCoreVec 3 1) * ((horizontal 3).pCoreVec 3 2) +
          3 * ((horizontal 3).pCoreVec 3 2) ^ 2 +
          (horizontal 3).pCoreVec 3 1 + 2 * (horizontal 3).pCoreVec 3 2 := by
  obtain ⟨_, htop, hbot⟩ := horizontal_frobenius_pos (by decide : 0 < 3)
  have hvec : (horizontal 3).pCoreVec 3 = 0 := by
    ext r
    rw [pCoreVec_def, blackBeads_def, whiteBeads_def, htop, hbot]
    fin_cases r <;> decide
  refine ⟨not_isCore_horizontal (by decide) le_rfl, ?_, hvec, ?_⟩
  · ext r; rw [hvec, pCoreVec_bot]; rfl
  · rw [hvec, card_horizontal]; norm_num

/-- Non-$3$-core sharpness witness `YoungDiagram.horizontal 4`: it is not a $3$-core, has
`pCoreVec 3 = ![1, 0, -1]`, and fails the $3$-core quadratic weight formula (`4 ≠ 1`). -/
theorem coreVec_horizontal_four_sharpness :
    ¬ (horizontal 4).IsCore 3 ∧ (horizontal 4).pCoreVec 3 = ![1, 0, -1] ∧
      ((horizontal 4).card : ℤ) ≠
        3 * ((horizontal 4).pCoreVec 3 1) ^ 2 +
          3 * ((horizontal 4).pCoreVec 3 1) * ((horizontal 4).pCoreVec 3 2) +
          3 * ((horizontal 4).pCoreVec 3 2) ^ 2 +
          (horizontal 4).pCoreVec 3 1 + 2 * (horizontal 4).pCoreVec 3 2 := by
  obtain ⟨_, htop, hbot⟩ := horizontal_frobenius_pos (by decide : 0 < 4)
  have hvec : (horizontal 4).pCoreVec 3 = ![1, 0, -1] := by
    ext r
    rw [pCoreVec_def, blackBeads_def, whiteBeads_def, htop, hbot]
    fin_cases r <;> decide
  refine ⟨not_isCore_horizontal (by decide) (by decide), hvec, ?_⟩
  rw [hvec, card_horizontal]; norm_num

end YoungDiagram

/-- Concrete `Nat.Partition.threeCoreEquiv` evaluation at `n = 9`: the $3$-core partition
`(5, 3, 1) ⊢ 9` maps to `(2, -1)` and its conjugate `(3, 2, 2, 1, 1) ⊢ 9` maps to `(-2, 1)`. -/
theorem Nat.Partition.threeCoreEquiv_fiveThreeOne_witness :
    let μ := YoungDiagram.ofRowLensFin ![5, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let hcard : μ.card = 9 := by
      dsimp only [μ]; rw [YoungDiagram.card_ofRowLensFin]; decide
    let π : Nat.Partition 9 := μ.toPartition hcard
    have hcore : π.IsCore 3 := Nat.Partition.isCore_iff.mpr (by
      dsimp only [π]; rw [YoungDiagram.ofPartition_toPartition]
      exact YoungDiagram.isCore_fiveThreeOne_three)
    (Nat.Partition.threeCoreEquiv 9 ⟨π, hcore⟩).1 = (2, -1) ∧
      (Nat.Partition.threeCoreEquiv 9
        ⟨π.conjugate, Nat.Partition.isCore_conjugate_iff.mpr hcore⟩).1 = (-2, 1) := by
  intro μ hcard π hcore
  have hp1 : π.pCoreVec 3 1 = 2 := by
    rw [Nat.Partition.pCoreVec_def, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.pCoreVec_fiveThreeOne_three]; rfl
  have hp2 : π.pCoreVec 3 2 = -1 := by
    rw [Nat.Partition.pCoreVec_def, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.pCoreVec_fiveThreeOne_three]; rfl
  have hfst : (Nat.Partition.threeCoreEquiv 9 ⟨π, hcore⟩).1 = (2, -1) := by
    rw [Nat.Partition.threeCoreEquiv_apply, hp1, hp2]
  refine ⟨hfst, ?_⟩
  rw [Nat.Partition.threeCoreEquiv_conjugate 9 ⟨π, hcore⟩, hfst]
  norm_num

end
