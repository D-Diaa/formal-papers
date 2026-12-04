module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import PaperLib.Combinatorics.Young.BoundedCoreBijection

/-!
# Bounded Complete-Symmetric Subalgebras and Lapointe–Morse $k$-Schur Functions

Over any commutative ring `R` and bound `K : ℕ`, the polynomial subalgebra
$R[h_1, \dots, h_K] \subseteq \Lambda_R$ (`TauCeti.SymmetricFunction.boundedHsymmSubalgebra R K`)
has homogeneous degree-$n$ component spanned freely by $(h_\nu)_{\nu \vdash n,\, \nu_1 \le K}$.
Following Lapointe and Morse (*Adv. Math.* **213** (2007), 183–204), iterating the $K$-Pieri strip
relation along the rows of a $K$-bounded diagram defines an integer transition matrix
`YoungDiagram.kKostkaCount` that is unitriangular with respect to `YoungDiagram.Dominates`.
Inverting this unitriangular transition over `R` defines the $K$-Schur functions
`TauCeti.SymmetricFunction.kSchur R K μ` and the graded basis
`TauCeti.SymmetricFunction.kSchurBasis R K n`, establishing:

1. **$K$-Pieri strip steps and dominance unitriangularity**:
   `YoungDiagram.IsKPieriStep`, `YoungDiagram.kPieriFinset`, top-row diagonal witness
   `YoungDiagram.isKPieriStep_insertRow`, and dominance monotonicity
   `YoungDiagram.dominates_insertRow_of_interlacedBy`.
2. **Bounded complete-symmetric subalgebras and homogeneous bases**:
   `TauCeti.SymmetricFunction.boundedHsymmSubalgebra`,
   `TauCeti.SymmetricFunction.boundedHsymmSubmodule`,
   `TauCeti.SymmetricFunction.boundedHsymmBasis`, and graded membership
   `TauCeti.SymmetricFunction.mem_boundedHsymmSubalgebra_iff_forall_component`.
3. **Lapointe–Morse $K$-Schur basis and $K$-Pieri uniqueness**:
   `YoungDiagram.kKostkaCount`, `TauCeti.SymmetricFunction.kSchurBasis`,
   `TauCeti.SymmetricFunction.kSchur`, the $h$-to-$K$-Schur expansion
   `TauCeti.SymmetricFunction.of_stableHsymmPart_eq_sum_kKostkaCount_smul_kSchur`, and uniqueness
   under bounded $K$-Pieri multiplication `TauCeti.SymmetricFunction.eq_kSchur_of_kPieri_le`.
4. **Classical stabilization and levels $K = 1, 2$**:
   agreement `kSchur R K μ = s_μ` whenever $|\mu| \le K$, the level-$1$ evaluation
   $s_{(1^n)}^{(1)} = h_1^n$, and the level-$2$ rectangle evaluation
   $s_{(2^a, 1^b)}^{(2)} = h_2^a e_2^{\lfloor b/2 \rfloor} h_1^{b \bmod 2}$ together with the full
   level-$1$ and level-$2$ $K$-Pieri rules.

## Main declarations

- `YoungDiagram.IsKPieriStep`, `YoungDiagram.kPieriFinset`, `YoungDiagram.kKostkaCount`
- `TauCeti.SymmetricFunction.BoundedPartition`,
  `TauCeti.SymmetricFunction.boundedHsymmSubalgebra`,
  `TauCeti.SymmetricFunction.boundedHsymmSubmodule`,
  `TauCeti.SymmetricFunction.boundedHsymmBasis`
- `TauCeti.SymmetricFunction.kSchurBasis`, `TauCeti.SymmetricFunction.kSchur`,
  `TauCeti.SymmetricFunction.of_stableHsymmPart_eq_sum_kKostkaCount_smul_kSchur`,
  `TauCeti.SymmetricFunction.eq_kSchur_of_kPieri_le`
- `TauCeti.SymmetricFunction.kSchur_eq_of_stableSchur_of_card_le`,
  `TauCeti.SymmetricFunction.kSchur_one_vertical`,
  `TauCeti.SymmetricFunction.kSchur_two_twoOneDiagram`,
  `TauCeti.SymmetricFunction.of_stableHsymm_mul_kSchur_two`
-/

public section

open scoped BigOperators Finset

/-- Decidable equality on `YoungDiagram` via underlying cell sets. -/
local instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun μ ν ↦ decidable_of_iff (μ.cells = ν.cells)
    ⟨YoungDiagram.ext, congrArg YoungDiagram.cells⟩

namespace YoungDiagram

/-! ### 1. $K$-Pieri strip steps, dominance monotonicity, and ordered $K$-Kostka numbers -/

/-- **Lapointe–Morse $K$-Pieri step**: `mu` is obtained from `lam` by a $K$-bounded horizontal
`a`-strip whose $K$-conjugate is a vertical strip over
`PaperLib.YoungDiagram.kConjugate K lam`. -/
@[expose] def IsKPieriStep (K a : ℕ) (lam mu : YoungDiagram) : Prop :=
  mu.rowLen 0 ≤ K ∧ mu.card = lam.card + a ∧ mu.InterlacedBy lam ∧
    (PaperLib.YoungDiagram.kConjugate K mu).IsVerticalStrip
      (PaperLib.YoungDiagram.kConjugate K lam)

/-- Definitional formula for `YoungDiagram.IsKPieriStep`. -/
theorem isKPieriStep_def (K a : ℕ) (lam mu : YoungDiagram) :
    IsKPieriStep K a lam mu ↔
      mu.rowLen 0 ≤ K ∧ mu.card = lam.card + a ∧ mu.InterlacedBy lam ∧
        (PaperLib.YoungDiagram.kConjugate K mu).IsVerticalStrip
          (PaperLib.YoungDiagram.kConjugate K lam) := Iff.rfl

/-- Decidability of `YoungDiagram.IsKPieriStep`. -/
noncomputable instance decidableIsKPieriStep (K a : ℕ) (lam mu : YoungDiagram) :
    Decidable (IsKPieriStep K a lam mu) := by unfold IsKPieriStep; infer_instance

/-- Finite set of all Young diagrams `mu` satisfying `IsKPieriStep K a lam mu`. -/
@[expose] noncomputable def kPieriFinset (K a : ℕ) (lam : YoungDiagram) : Finset YoungDiagram :=
  ((Finset.univ : Finset (lam.card + a).Partition).map ⟨ofPartition, ofPartition_injective⟩).filter
    (IsKPieriStep K a lam)

/-- Membership in `kPieriFinset K a lam` is equivalent to `IsKPieriStep K a lam`. -/
@[simp, grind =] theorem mem_kPieriFinset {K a : ℕ} {lam mu : YoungDiagram} :
    mu ∈ kPieriFinset K a lam ↔ IsKPieriStep K a lam mu := by
  rw [kPieriFinset, Finset.mem_filter, Finset.mem_map]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨mu.toPartition h.2.1, Finset.mem_univ _,
    ofPartition_toPartition h.2.1⟩, h⟩⟩

/-- Prepending a row of length `a ∈ [lam.rowLen 0, K]` gives a valid $K$-Pieri step. -/
theorem isKPieriStep_insertRow {K a : ℕ} {lam : YoungDiagram} (hlam : lam.rowLen 0 ≤ a)
    (ha : a ≤ K) : IsKPieriStep K a lam (lam.insertRow a) :=
  ⟨by rw [rowLen_insertRow_zero_of_le hlam]; exact ha,
   card_insertRow lam a,
   PaperLib.YoungDiagram.interlacedBy_insertRow hlam,
   PaperLib.YoungDiagram.isVerticalStrip_kConjugate_insertRow hlam ha⟩

private theorem sum_range_rowLen_eq_card_of_ge {μ : YoungDiagram} {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    ∑ i ∈ Finset.range N, μ.rowLen i = μ.card := by
  have h := μ.sum_cells_eq_sum_range hN (fun _ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
  exact h.symm

/-- **Dominance monotonicity of horizontal strips**: if `lam₁` dominates `lam₂` at equal size,
`mu / lam₁` is a horizontal `a`-strip, and `lam₂.rowLen 0 ≤ a`, then `mu` dominates
`lam₂.insertRow a`. -/
theorem dominates_insertRow_of_interlacedBy {lam₁ lam₂ mu : YoungDiagram} {a : ℕ}
    (hcard : lam₁.card = lam₂.card) (hdom : lam₁.Dominates lam₂)
    (hmu_card : mu.card = lam₁.card + a) (hint : mu.InterlacedBy lam₁)
    (ha : lam₂.rowLen 0 ≤ a) : mu.Dominates (lam₂.insertRow a) := by
  rw [dominates_iff]
  intro m
  cases m with
  | zero => simp
  | succ r =>
    set N := max (mu.colLen 0) (max (lam₁.colLen 0) (lam₂.colLen 0)) + r + 1
    have hN_mu : mu.colLen 0 ≤ N + 1 := by omega
    have hN_lam₁ : lam₁.colLen 0 ≤ N := by omega
    have hN_lam₂ : lam₂.colLen 0 ≤ N := by omega
    have hrN : r ≤ N := by omega
    have hsum_mu := sum_range_rowLen_eq_card_of_ge hN_mu
    have hsum_lam₁ := sum_range_rowLen_eq_card_of_ge hN_lam₁
    have hsum_lam₂ := sum_range_rowLen_eq_card_of_ge hN_lam₂
    have hsplit_mu : ∑ i ∈ Finset.range (r + 1), mu.rowLen i +
        ∑ i ∈ Finset.Ico r N, mu.rowLen (i + 1) = mu.card := by
      have h1 := Finset.sum_range_add_sum_Ico mu.rowLen (Nat.succ_le_succ hrN)
      have h2 : ∑ j ∈ Finset.Ico (r + 1) (N + 1), mu.rowLen j =
          ∑ i ∈ Finset.Ico r N, mu.rowLen (i + 1) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1; omega)
          (fun i hi ↦ ⟨i + 1, by
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel i 1⟩)
          (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; exact congrArg mu.rowLen (by omega))
      rw [← h2, h1, hsum_mu]
    have htail_le : ∑ i ∈ Finset.Ico r N, mu.rowLen (i + 1) ≤
        ∑ i ∈ Finset.Ico r N, lam₁.rowLen i :=
      Finset.sum_le_sum fun i _ ↦ (interlacedBy_iff.mp hint i).1
    have hsplit_lam₁ := Finset.sum_range_add_sum_Ico lam₁.rowLen hrN
    have hsplit_lam₂ := Finset.sum_range_add_sum_Ico lam₂.rowLen hrN
    have hdom_r : ∑ i ∈ Finset.range r, lam₂.rowLen i ≤ ∑ i ∈ Finset.range r, lam₁.rowLen i :=
      dominates_iff.mp hdom r
    have hins_sum : ∑ j ∈ Finset.range (r + 1), (lam₂.insertRow a).rowLen j =
        a + ∑ i ∈ Finset.range r, lam₂.rowLen i := by
      rw [Finset.sum_range_succ', rowLen_insertRow_zero_of_le ha, add_comm]
      exact congrArg (a + ·) (Finset.sum_congr rfl fun i _ ↦ rowLen_insertRow_succ ha i)
    omega

private theorem eq_of_insertRow_interlacedBy {lam₁ lam₂ : YoungDiagram} {a : ℕ}
    (hcard : lam₁.card = lam₂.card) (ha : lam₂.rowLen 0 ≤ a)
    (hint : (lam₂.insertRow a).InterlacedBy lam₁) : lam₁ = lam₂ := by
  have hle : ∀ i, lam₂.rowLen i ≤ lam₁.rowLen i := fun i ↦ by
    have h := (interlacedBy_iff.mp hint i).1
    rwa [rowLen_insertRow_succ ha] at h
  set N := max (lam₁.colLen 0) (lam₂.colLen 0)
  have hsum₁ := sum_range_rowLen_eq_card_of_ge (le_max_left (lam₁.colLen 0) (lam₂.colLen 0))
  have hsum₂ := sum_range_rowLen_eq_card_of_ge (le_max_right (lam₁.colLen 0) (lam₂.colLen 0))
  have heq_on : ∀ i ∈ Finset.range N, lam₂.rowLen i = lam₁.rowLen i :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp (by rw [hsum₁, hsum₂, hcard])
  refine rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < N
  · exact (heq_on i (Finset.mem_range.mpr hi)).symm
  · rw [rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans (not_lt.mp hi)),
      rowLen_eq_zero_of_colLen_le ((le_max_right _ _).trans (not_lt.mp hi))]

private noncomputable def kKostkaAux (K : ℕ) : ℕ → YoungDiagram → YoungDiagram → ℕ
  | 0, _, mu => if mu = ⊥ then 1 else 0
  | c + 1, nu, mu =>
    if nu = ⊥ then (if mu = ⊥ then 1 else 0)
    else
      ∑ lam ∈ (Finset.univ : Finset nu.eraseFirstRow.card.Partition).image ofPartition,
        kKostkaAux K c nu.eraseFirstRow lam *
          if IsKPieriStep K (nu.rowLen 0) lam mu then 1 else 0

/-- **Ordered $K$-Kostka number** $K_{\mu, \nu}^{(K)}$: counts $K$-Pieri chains from $\varnothing$
to `mu` obtained by adding horizontal strips of sizes `nu_{r-1}, …, nu_0` from bottom row to top
row. -/
noncomputable def kKostkaCount (K : ℕ) (nu mu : YoungDiagram) : ℕ :=
  kKostkaAux K (nu.colLen 0) nu mu

private theorem kKostkaCount_bot (K : ℕ) (mu : YoungDiagram) :
    kKostkaCount K ⊥ mu = if mu = ⊥ then 1 else 0 := by
  rw [kKostkaCount, colLen_bot, kKostkaAux]

private theorem kKostkaCount_ne_bot (K : ℕ) {nu : YoungDiagram} (hnu : nu ≠ ⊥)
    (mu : YoungDiagram) :
    kKostkaCount K nu mu =
      ∑ lam ∈ (Finset.univ : Finset nu.eraseFirstRow.card.Partition).image ofPartition,
        kKostkaCount K nu.eraseFirstRow lam *
          if IsKPieriStep K (nu.rowLen 0) lam mu then 1 else 0 := by
  have hc_pos : 0 < nu.colLen 0 := Nat.pos_of_ne_zero fun h0 ↦ hnu (colLen_zero_eq_zero_iff.mp h0)
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hc_pos.ne'
  have he : nu.eraseFirstRow.colLen 0 = c := by rw [colLen_eraseFirstRow]; omega
  rw [kKostkaCount, hc, kKostkaAux, ite_eq_right hnu]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [kKostkaCount, he]

private theorem card_and_rowLen_of_kKostkaCount_ne_zero {K : ℕ} {nu mu : YoungDiagram}
    (hne : kKostkaCount K nu mu ≠ 0) : mu.card = nu.card ∧ mu.rowLen 0 ≤ K := by
  suffices ∀ c : ℕ, ∀ nu mu : YoungDiagram, nu.colLen 0 ≤ c → kKostkaCount K nu mu ≠ 0 →
      mu.card = nu.card ∧ mu.rowLen 0 ≤ K from
    this (nu.colLen 0) nu mu le_rfl hne
  intro c
  induction c with
  | zero =>
    intro nu mu hc h
    obtain rfl : nu = ⊥ := colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp hc)
    rw [kKostkaCount_bot] at h
    split_ifs at h with hmu
    · subst hmu; exact ⟨rfl, by simp⟩
    · exact False.elim (h rfl)
  | succ c ih =>
    intro nu mu hc h
    by_cases hbot : nu = ⊥
    · subst hbot
      rw [kKostkaCount_bot] at h
      split_ifs at h with hmu
      · subst hmu; exact ⟨rfl, by simp⟩
      · exact False.elim (h rfl)
    · rw [kKostkaCount_ne_bot K hbot] at h
      obtain ⟨lam, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at hterm with hstep
      · have hlam_ne : kKostkaCount K nu.eraseFirstRow lam ≠ 0 := by omega
        have he : nu.eraseFirstRow.colLen 0 ≤ c := by rw [colLen_eraseFirstRow]; omega
        obtain ⟨hcard_lam, _⟩ := ih nu.eraseFirstRow lam he hlam_ne
        refine ⟨?_, hstep.1⟩
        rw [hstep.2.1, hcard_lam, card_eraseFirstRow_add_rowLen_zero]
      · exact False.elim (hterm (mul_zero _))

/-- **Dominance triangularity of `kKostkaCount`**: whenever `nu` is $K$-bounded and
`kKostkaCount K nu mu ≠ 0`, `mu` dominates `nu` (`mu.Dominates nu`). -/
theorem dominates_of_kKostkaCount_ne_zero {K : ℕ} {nu mu : YoungDiagram}
    (hnu : nu.rowLen 0 ≤ K) (hne : kKostkaCount K nu mu ≠ 0) : mu.Dominates nu := by
  suffices ∀ c : ℕ, ∀ nu mu : YoungDiagram, nu.colLen 0 ≤ c → nu.rowLen 0 ≤ K →
      kKostkaCount K nu mu ≠ 0 → mu.Dominates nu from
    this (nu.colLen 0) nu mu le_rfl hnu hne
  intro c
  induction c with
  | zero =>
    intro nu mu hc _ _
    obtain rfl : nu = ⊥ := colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp hc)
    exact dominates_bot mu
  | succ c ih =>
    intro nu mu hc hnu_k h
    by_cases hbot : nu = ⊥
    · subst hbot; exact dominates_bot mu
    · rw [kKostkaCount_ne_bot K hbot] at h
      obtain ⟨lam, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at hterm with hstep
      · have hlam_ne : kKostkaCount K nu.eraseFirstRow lam ≠ 0 := by omega
        have he_col : nu.eraseFirstRow.colLen 0 ≤ c := by rw [colLen_eraseFirstRow]; omega
        have he_row : nu.eraseFirstRow.rowLen 0 ≤ nu.rowLen 0 := by
          rw [rowLen_eraseFirstRow]; exact nu.rowLen_anti 0 1 (Nat.zero_le 1)
        have hdom_lam := ih nu.eraseFirstRow lam he_col (he_row.trans hnu_k) hlam_ne
        have hcard_lam := (card_and_rowLen_of_kKostkaCount_ne_zero hlam_ne).1
        have hdom_ins := dominates_insertRow_of_interlacedBy hcard_lam hdom_lam
          hstep.2.1 hstep.2.2.1 he_row
        rwa [insertRow_eraseFirstRow] at hdom_ins
      · exact False.elim (hterm (mul_zero _))

/-- **Unit diagonal of `kKostkaCount`**: for every $K$-bounded diagram `nu`,
`kKostkaCount K nu nu = 1`. -/
@[simp, grind =]
theorem kKostkaCount_self {K : ℕ} {nu : YoungDiagram} (hnu : nu.rowLen 0 ≤ K) :
    kKostkaCount K nu nu = 1 := by
  suffices ∀ c : ℕ, ∀ nu : YoungDiagram, nu.colLen 0 ≤ c → nu.rowLen 0 ≤ K →
      kKostkaCount K nu nu = 1 from
    this (nu.colLen 0) nu le_rfl hnu
  intro c
  induction c with
  | zero =>
    intro nu hc _
    obtain rfl : nu = ⊥ := colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp hc)
    rw [kKostkaCount_bot, ite_eq_left rfl]
  | succ c ih =>
    intro nu hc hnu_k
    by_cases hbot : nu = ⊥
    · subst hbot; rw [kKostkaCount_bot, ite_eq_left rfl]
    · rw [kKostkaCount_ne_bot K hbot]
      have he_col : nu.eraseFirstRow.colLen 0 ≤ c := by rw [colLen_eraseFirstRow]; omega
      have he_row : nu.eraseFirstRow.rowLen 0 ≤ nu.rowLen 0 := by
        rw [rowLen_eraseFirstRow]; exact nu.rowLen_anti 0 1 (Nat.zero_le 1)
      have hmem : nu.eraseFirstRow ∈
          (Finset.univ : Finset nu.eraseFirstRow.card.Partition).image ofPartition :=
        Finset.mem_image.mpr ⟨TauCeti.shapePartition nu.eraseFirstRow, Finset.mem_univ _,
          TauCeti.ofPartition_shapePartition _⟩
      rw [Finset.sum_eq_single nu.eraseFirstRow]
      · have hstep : IsKPieriStep K (nu.rowLen 0) nu.eraseFirstRow nu := by
          conv_rhs => rw [← insertRow_eraseFirstRow nu]
          exact isKPieriStep_insertRow he_row hnu_k
        rw [ih nu.eraseFirstRow he_col (he_row.trans hnu_k), ite_eq_left hstep]
      · intro lam hlam_mem hne
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hlam_mem
        split_ifs with hstep
        · exfalso
          have hint : (nu.eraseFirstRow.insertRow (nu.rowLen 0)).InterlacedBy (ofPartition p) := by
            rw [insertRow_eraseFirstRow]; exact hstep.2.2.1
          exact hne (eq_of_insertRow_interlacedBy (card_ofPartition p) he_row hint)
        · exact mul_zero _
      · intro hnot
        exact False.elim (hnot hmem)

end YoungDiagram

namespace TauCeti.SymmetricFunction

open TauCeti DirectSum Finset MvPolynomial
open YoungDiagram (ofPartition card_ofPartition IsKPieriStep kPieriFinset kKostkaCount)

/-! ### 2. Bounded complete-symmetric subalgebras $R[h_1, \dots, h_K]$ and homogeneous bases -/

/-- The finite index type of $K$-bounded partitions of $n$ (`(ofPartition ν).rowLen 0 ≤ K`). -/
abbrev BoundedPartition (K n : ℕ) : Type :=
  {ν : n.Partition // (ofPartition ν).rowLen 0 ≤ K}

local notation "symOf" R:arg n:arg f:arg =>
  (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) n f : SymmetricFunction R)

/-- A partition `ν ⊢ n` is $K$-bounded (`(ofPartition ν).rowLen 0 ≤ K`) if and only if every part
of `ν` is at most $K$. -/
theorem rowLen_ofPartition_zero_le_iff {n K : ℕ} {ν : n.Partition} :
    (ofPartition ν).rowLen 0 ≤ K ↔ ∀ k ∈ ν.parts, k ≤ K := by
  rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.colLen_ofPartition, Nat.pos_iff_ne_zero, ne_eq, Multiset.card_eq_zero,
    Multiset.filter_eq_nil]
  simp

/-- **The $K$-bounded complete-symmetric subalgebra** $R[h_1, \dots, h_K] \subseteq \Lambda_R$. -/
@[expose]
noncomputable def boundedHsymmSubalgebra (R : Type*) [CommRing R] (K : ℕ) :
    Subalgebra R (SymmetricFunction R) :=
  Algebra.adjoin R {x | ∃ r : ℕ, 1 ≤ r ∧ r ≤ K ∧ x = DirectSum.of _ r (stableHsymm R r)}

/-- Definitional formula for `boundedHsymmSubalgebra`. -/
theorem boundedHsymmSubalgebra_def (R : Type*) [CommRing R] (K : ℕ) :
    boundedHsymmSubalgebra R K =
      Algebra.adjoin R {x | ∃ r : ℕ, 1 ≤ r ∧ r ≤ K ∧ x = DirectSum.of _ r (stableHsymm R r)} :=
  rfl

/-- Every generator $h_r$ with $r \le K$ (including $h_0 = 1$) belongs to
`boundedHsymmSubalgebra R K`. -/
theorem of_stableHsymm_mem_boundedHsymmSubalgebra {R : Type*} [CommRing R] {K r : ℕ}
    (hr : r ≤ K) :
    DirectSum.of _ r (stableHsymm R r) ∈ boundedHsymmSubalgebra R K := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [stableHsymm_zero, of_stableSymmetricOne]
    exact (boundedHsymmSubalgebra R K).one_mem
  · exact Algebra.subset_adjoin ⟨r, Nat.pos_of_ne_zero hr0, hr, rfl⟩

/-- Every elementary symmetric generator $e_r$ with $r \le K$ belongs to
`boundedHsymmSubalgebra R K`. -/
theorem of_stableEsymm_mem_boundedHsymmSubalgebra {R : Type*} [CommRing R] {K r : ℕ}
    (hr : r ≤ K) :
    DirectSum.of _ r (stableEsymm R r) ∈ boundedHsymmSubalgebra R K := by
  induction r using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [stableEsymm_zero, of_stableSymmetricOne]
      exact (boundedHsymmSubalgebra R K).one_mem
    · have hconv := sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R m
      rw [ite_eq_right hm0] at hconv
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [hk_eq, Nat.succ_eq_add_one] at hconv hr ⊢
      rw [Finset.sum_range_succ', stableHsymm_zero, of_stableSymmetricOne, one_mul,
        Nat.sub_zero] at hconv
      have hterm_mem :
          ∑ x ∈ Finset.range (k + 1),
            DirectSum.of _ (x + 1) (stableHsymm R (x + 1)) *
              ((-1 : SymmetricFunction R) ^ (k + 1 - (x + 1)) *
                DirectSum.of _ (k + 1 - (x + 1)) (stableEsymm R (k + 1 - (x + 1)))) ∈
            boundedHsymmSubalgebra R K := by
        refine Subalgebra.sum_mem _ fun x hx ↦ Subalgebra.mul_mem _ ?_ (Subalgebra.mul_mem _ ?_ ?_)
        · exact of_stableHsymm_mem_boundedHsymmSubalgebra (by have := Finset.mem_range.mp hx; omega)
        · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
        · exact ih (k + 1 - (x + 1)) (by omega) (by omega)
      have hneg_mem : (-1 : SymmetricFunction R) ^ (k + 1) *
          DirectSum.of _ (k + 1) (stableEsymm R (k + 1)) ∈ boundedHsymmSubalgebra R K := by
        have heq : (-1 : SymmetricFunction R) ^ (k + 1) *
            DirectSum.of _ (k + 1) (stableEsymm R (k + 1)) =
            -(∑ x ∈ Finset.range (k + 1),
              DirectSum.of _ (x + 1) (stableHsymm R (x + 1)) *
                ((-1 : SymmetricFunction R) ^ (k + 1 - (x + 1)) *
                  DirectSum.of _ (k + 1 - (x + 1)) (stableEsymm R (k + 1 - (x + 1))))) :=
          eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hconv)
        rw [heq]
        exact Subalgebra.neg_mem _ hterm_mem
      have hsign : (-1 : SymmetricFunction R) ^ (k + 1) *
          ((-1 : SymmetricFunction R) ^ (k + 1) *
            DirectSum.of _ (k + 1) (stableEsymm R (k + 1))) =
          DirectSum.of _ (k + 1) (stableEsymm R (k + 1)) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [← hsign]
      exact Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) hneg_mem

/-- **Homogeneous weight-$n$ submodule** of $R[h_1, \dots, h_K]$, spanned by
$(h_\nu)_{\nu \in \mathrm{BoundedPartition}\,K\,n}$. -/
@[expose]
noncomputable def boundedHsymmSubmodule (R : Type*) [CommRing R] (K n : ℕ) :
    Submodule R (stableSymmetricSubmodule R n) :=
  Submodule.span R (Set.range fun ν : BoundedPartition K n ↦ stableHsymmPart R ν.1)

/-- Definitional formula for `boundedHsymmSubmodule`. -/
theorem boundedHsymmSubmodule_def (R : Type*) [CommRing R] (K n : ℕ) :
    boundedHsymmSubmodule R K n =
      Submodule.span R (Set.range fun ν : BoundedPartition K n ↦ stableHsymmPart R ν.1) :=
  rfl

/-- **Basis of `boundedHsymmSubmodule R K n`** indexed by $K$-bounded partitions of $n$. -/
@[expose]
noncomputable def boundedHsymmBasis (R : Type*) [CommRing R] (K n : ℕ) :
    Module.Basis (BoundedPartition K n) R (boundedHsymmSubmodule R K n) :=
  Module.Basis.span
    (by
      have hli := (stableHsymmBasis R n).linearIndependent.comp
        (Subtype.val : BoundedPartition K n → n.Partition) Subtype.val_injective
      simpa only [Function.comp_def, stableHsymmBasis_apply] using hli)

@[simp, grind =]
theorem coe_boundedHsymmBasis_apply (R : Type*) [CommRing R] (K n : ℕ)
    (ν : BoundedPartition K n) :
    (boundedHsymmBasis R K n ν : stableSymmetricSubmodule R n) = stableHsymmPart R ν.1 := by
  unfold boundedHsymmBasis boundedHsymmSubmodule
  exact Module.Basis.coe_span_apply _ ν

private theorem of_stableHsymmPart_mem_boundedHsymmSubalgebra {R : Type*} [CommRing R] {K n : ℕ}
    (ν : BoundedPartition K n) :
    symOf R n (stableHsymmPart R ν.1) ∈ boundedHsymmSubalgebra R K := by
  rw [of_stableHsymmPart]
  exact multiset_prod_mem _ fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    exact of_stableHsymm_mem_boundedHsymmSubalgebra (rowLen_ofPartition_zero_le_iff.mp ν.2 k hk)

private theorem stableSymmetricMul_stableHsymmPart {R : Type*} [CommRing R] {m n : ℕ}
    (μ : m.Partition) (ν : n.Partition) :
    stableSymmetricMul R m n (stableHsymmPart R μ) (stableHsymmPart R ν) =
      stableHsymmPart R ⟨μ.parts + ν.parts,
        fun {k} hk ↦ (Multiset.mem_add.mp hk).elim (μ.parts_pos ·) (ν.parts_pos ·),
        by rw [Multiset.sum_add, μ.parts_sum, ν.parts_sum]⟩ := by
  apply DirectSum.of_injective (β := fun k ↦ stableSymmetricSubmodule R k)
  change symOf R (m + n)
    (@GradedMonoid.GMul.mul ℕ (fun k ↦ stableSymmetricSubmodule R k) _ _ m n
      (stableHsymmPart R μ) (stableHsymmPart R ν)) = _
  rw [← DirectSum.of_mul_of, of_stableHsymmPart, of_stableHsymmPart, of_stableHsymmPart,
    Multiset.map_add, Multiset.prod_add]

private theorem stableSymmetricMul_mem_boundedHsymmSubmodule {R : Type*} [CommRing R] {K p q : ℕ}
    {u : stableSymmetricSubmodule R p} {v : stableSymmetricSubmodule R q}
    (hu : u ∈ boundedHsymmSubmodule R K p) (hv : v ∈ boundedHsymmSubmodule R K q) :
    stableSymmetricMul R p q u v ∈ boundedHsymmSubmodule R K (p + q) := by
  refine Submodule.span_induction (fun _ hu' ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h₁) hu
  obtain ⟨μ, rfl⟩ := hu'
  refine Submodule.span_induction (fun _ hv' ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hv
  obtain ⟨ν, rfl⟩ := hv'
  rw [stableSymmetricMul_stableHsymmPart]
  exact Submodule.subset_span ⟨⟨⟨μ.1.parts + ν.1.parts,
    fun {k} hk ↦ (Multiset.mem_add.mp hk).elim (μ.1.parts_pos ·) (ν.1.parts_pos ·),
    by rw [Multiset.sum_add, μ.1.parts_sum, ν.1.parts_sum]⟩,
    rowLen_ofPartition_zero_le_iff.mpr fun k hk ↦
      (Multiset.mem_add.mp hk).elim (rowLen_ofPartition_zero_le_iff.mp μ.2 k)
        (rowLen_ofPartition_zero_le_iff.mp ν.2 k)⟩, rfl⟩

/-- **Graded decomposition of `boundedHsymmSubalgebra R K`**: a symmetric function lies in
$R[h_1, \dots, h_K]$ if and only if each of its homogeneous components lies in
`boundedHsymmSubmodule R K n`. -/
theorem mem_boundedHsymmSubalgebra_iff_forall_component {R : Type*} [CommRing R] {K : ℕ}
    {x : SymmetricFunction R} :
    x ∈ boundedHsymmSubalgebra R K ↔ ∀ n, x n ∈ boundedHsymmSubmodule R K n := by
  classical
  have hzero_mem : stableSymmetricOne R ∈ boundedHsymmSubmodule R K 0 := by
    let p₀ : (0 : ℕ).Partition := Nat.Partition.indiscrete 0
    have hp₀ : (ofPartition p₀).rowLen 0 ≤ K :=
      rowLen_ofPartition_zero_le_iff.mpr fun k hk ↦ by simp [p₀] at hk
    have h1 : stableSymmetricOne R = stableHsymmPart R p₀ := by
      apply DirectSum.of_injective (β := fun k ↦ stableSymmetricSubmodule R k)
      change symOf R 0 (stableSymmetricOne R) = symOf R 0 (stableHsymmPart R p₀)
      rw [of_stableSymmetricOne, of_stableHsymmPart]; simp [p₀]
    rw [h1]; exact Submodule.subset_span ⟨⟨p₀, hp₀⟩, rfl⟩
  let S : Subalgebra R (SymmetricFunction R) :=
    { carrier := {y | ∀ n, y n ∈ boundedHsymmSubmodule R K n}
      mul_mem' := fun {a b} ha hb n ↦ by
        rw [← DirectSum.sum_support_of a, ← DirectSum.sum_support_of b, Finset.sum_mul,
          DirectSum.sum_apply]
        refine Submodule.sum_mem _ fun p _ ↦ ?_
        rw [Finset.mul_sum, DirectSum.sum_apply]
        refine Submodule.sum_mem _ fun q _ ↦ ?_
        rw [DirectSum.of_mul_of]
        by_cases heq : n = p + q
        · subst heq; rw [DirectSum.of_eq_same]
          exact stableSymmetricMul_mem_boundedHsymmSubmodule (ha p) (hb q)
        · rw [DirectSum.of_eq_of_ne _ _ _ heq]; exact zero_mem _
      one_mem' := fun n ↦ by
        rw [← of_stableSymmetricOne]
        by_cases hn : n = 0
        · subst hn; rwa [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ hn]; exact zero_mem _
      add_mem' := fun ha hb n ↦ add_mem (ha n) (hb n)
      zero_mem' := fun _ ↦ zero_mem _
      algebraMap_mem' := fun r n ↦ by
        rw [Algebra.algebraMap_eq_smul_one, DirectSum.smul_apply, ← of_stableSymmetricOne]
        by_cases hn : n = 0
        · subst hn; rw [DirectSum.of_eq_same]; exact Submodule.smul_mem _ r hzero_mem
        · rw [DirectSum.of_eq_of_ne _ _ _ hn, smul_zero]; exact zero_mem _ }
  have hle : boundedHsymmSubalgebra R K ≤ S := by
    rw [boundedHsymmSubalgebra_def, Algebra.adjoin_le_iff]
    rintro _ ⟨r, hr1, hrK, rfl⟩ n
    by_cases hrn : n = r
    · subst hrn; rw [DirectSum.of_eq_same]
      let ν : BoundedPartition K n :=
        ⟨Nat.Partition.indiscrete n,
          rowLen_ofPartition_zero_le_iff.mpr fun k hk ↦ by
            rw [Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton] at hk
            exact hk ▸ hrK⟩
      have heq : stableHsymm R n = stableHsymmPart R ν.1 := by
        apply DirectSum.of_injective (β := fun k ↦ stableSymmetricSubmodule R k)
        change symOf R n (stableHsymm R n) = symOf R n (stableHsymmPart R ν.1)
        rw [of_stableHsymmPart, Nat.Partition.indiscrete_parts (by omega)]; simp
      rw [heq]; exact Submodule.subset_span ⟨ν, rfl⟩
    · rw [DirectSum.of_eq_of_ne _ _ _ hrn]; exact zero_mem _
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  rw [← DirectSum.sum_support_of x]
  refine Subalgebra.sum_mem _ fun n _ ↦ ?_
  refine Submodule.span_induction (fun _ hν ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [DirectSum.of_smul]; exact Subalgebra.smul_mem _ h₁ c) (hx n)
  obtain ⟨ν, rfl⟩ := hν
  exact of_stableHsymmPart_mem_boundedHsymmSubalgebra ν

/-! ### 3. Unitriangular inversion, the $K$-Schur basis, and $K$-Pieri uniqueness -/

private def strictDomUpper (K n : ℕ) (ν : BoundedPartition K n) : Finset (BoundedPartition K n) :=
  Finset.univ.filter fun μ ↦ (ofPartition μ.1).Dominates (ofPartition ν.1) ∧ μ ≠ ν

private theorem strictDomUpper_card_lt {K n : ℕ} {ν μ : BoundedPartition K n}
    (hμ : μ ∈ strictDomUpper K n ν) :
    (strictDomUpper K n μ).card < (strictDomUpper K n ν).card := by
  obtain ⟨hdom, hne⟩ := (Finset.mem_filter.mp hμ).2
  refine Finset.card_lt_card ⟨fun τ hτ ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨hτ_dom, _⟩ := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_dom.trans hdom, fun hEq ↦ ?_⟩
    subst hEq
    exact hne (Subtype.ext (YoungDiagram.ofPartition_injective (hdom.antisymm hτ_dom)))
  · exact (Finset.mem_filter.mp (hsub hμ)).2.2 rfl

private theorem sum_kKostka_eq_add_strictDomUpper (R : Type*) {V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] {K n : ℕ} (ν : BoundedPartition K n)
    (f : BoundedPartition K n → V) :
    ∑ μ : BoundedPartition K n,
        (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • f μ =
      f ν + ∑ μ ∈ strictDomUpper K n ν,
        (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • f μ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν), YoungDiagram.kKostkaCount_self ν.2,
    Nat.cast_one, one_smul]
  congr 1
  refine (Finset.sum_subset
    (fun μ hμ ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hμ).2.2, Finset.mem_univ μ⟩)
    fun μ hμ hnot ↦ ?_).symm
  have hne : μ ≠ ν := (Finset.mem_erase.mp hμ).1
  have hk0 : kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) = 0 := by
    by_contra hne0
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ μ,
      YoungDiagram.dominates_of_kKostkaCount_ne_zero ν.2 hne0, hne⟩)
  rw [hk0, Nat.cast_zero, zero_smul]

private noncomputable def kSchurDegAux (R : Type*) [CommRing R] (K n : ℕ)
    (ν : BoundedPartition K n) : boundedHsymmSubmodule R K n :=
  boundedHsymmBasis R K n ν -
    (strictDomUpper K n ν).attach.sum fun ⟨μ, hμ⟩ ↦
      have _ := strictDomUpper_card_lt hμ
      (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • kSchurDegAux R K n μ
termination_by (strictDomUpper K n ν).card

private theorem kSchurDegAux_eq (R : Type*) [CommRing R] (K n : ℕ) (ν : BoundedPartition K n) :
    kSchurDegAux R K n ν =
      boundedHsymmBasis R K n ν -
        ∑ μ ∈ strictDomUpper K n ν,
          (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • kSchurDegAux R K n μ := by
  conv_lhs => unfold kSchurDegAux
  exact congrArg (boundedHsymmBasis R K n ν - ·)
    (Finset.sum_attach (strictDomUpper K n ν) fun μ ↦
      (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • kSchurDegAux R K n μ)

private theorem sum_kKostkaCount_smul_kSchurDegAux (R : Type*) [CommRing R] (K n : ℕ)
    (ν : BoundedPartition K n) :
    ∑ μ : BoundedPartition K n,
        (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • kSchurDegAux R K n μ =
      boundedHsymmBasis R K n ν := by
  rw [sum_kKostka_eq_add_strictDomUpper R ν (kSchurDegAux R K n), kSchurDegAux_eq, sub_add_cancel]

private theorem eq_of_sum_kKostkaCount_smul_eq {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {K n : ℕ} {f g : BoundedPartition K n → V}
    (hfg : ∀ ν : BoundedPartition K n,
      ∑ μ : BoundedPartition K n,
          (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • f μ =
        ∑ μ : BoundedPartition K n,
          (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • g μ) :
    f = g := by
  suffices ∀ m : ℕ, ∀ ν : BoundedPartition K n, (strictDomUpper K n ν).card ≤ m → f ν = g ν from
    funext fun ν ↦ this _ ν le_rfl
  intro m
  induction m with
  | zero =>
    intro ν hm
    have hempty : strictDomUpper K n ν = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    have hEq := hfg ν
    rw [sum_kKostka_eq_add_strictDomUpper R ν f, sum_kKostka_eq_add_strictDomUpper R ν g,
      hempty] at hEq
    simpa only [Finset.sum_empty, add_zero] using hEq
  | succ m ih =>
    intro ν hm
    have hEq := hfg ν
    rw [sum_kKostka_eq_add_strictDomUpper R ν f, sum_kKostka_eq_add_strictDomUpper R ν g] at hEq
    have htail : ∑ μ ∈ strictDomUpper K n ν,
        (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • f μ =
        ∑ μ ∈ strictDomUpper K n ν,
          (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • g μ :=
      Finset.sum_congr rfl fun μ hμ ↦ by
        have := strictDomUpper_card_lt hμ
        rw [ih μ (by omega)]
    rw [htail] at hEq
    exact add_right_cancel hEq

private noncomputable def kKostkaToLin (R : Type*) [CommRing R] (K n : ℕ) :
    boundedHsymmSubmodule R K n →ₗ[R] boundedHsymmSubmodule R K n :=
  (boundedHsymmBasis R K n).constr R fun ν ↦
    ∑ μ : BoundedPartition K n,
      (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) • boundedHsymmBasis R K n μ

private noncomputable def kKostkaInvLin (R : Type*) [CommRing R] (K n : ℕ) :
    boundedHsymmSubmodule R K n →ₗ[R] boundedHsymmSubmodule R K n :=
  (boundedHsymmBasis R K n).constr R (kSchurDegAux R K n)

private theorem kKostkaToLin_kSchurDegAux (R : Type*) [CommRing R] (K n : ℕ)
    (ν : BoundedPartition K n) :
    kKostkaToLin R K n (kSchurDegAux R K n ν) = boundedHsymmBasis R K n ν := by
  suffices ∀ m : ℕ, ∀ τ : BoundedPartition K n, (strictDomUpper K n τ).card ≤ m →
      kKostkaToLin R K n (kSchurDegAux R K n τ) = boundedHsymmBasis R K n τ from
    this _ ν le_rfl
  intro m
  induction m with
  | zero =>
    intro τ hm
    have hempty : strictDomUpper K n τ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    rw [kSchurDegAux_eq, hempty, Finset.sum_empty, sub_zero, kKostkaToLin,
      Module.Basis.constr_basis, sum_kKostka_eq_add_strictDomUpper R τ (boundedHsymmBasis R K n),
      hempty, Finset.sum_empty, add_zero]
  | succ m ih =>
    intro τ hm
    rw [kSchurDegAux_eq, map_sub, map_sum, kKostkaToLin, Module.Basis.constr_basis,
      sum_kKostka_eq_add_strictDomUpper R τ (boundedHsymmBasis R K n)]
    have hsub : ∑ x ∈ strictDomUpper K n τ,
        (boundedHsymmBasis R K n).constr R
          (fun ν ↦ ∑ μ : BoundedPartition K n,
            (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) •
              boundedHsymmBasis R K n μ)
          ((kKostkaCount K (ofPartition τ.1) (ofPartition x.1) : R) • kSchurDegAux R K n x) =
        ∑ x ∈ strictDomUpper K n τ,
          (kKostkaCount K (ofPartition τ.1) (ofPartition x.1) : R) • boundedHsymmBasis R K n x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have := strictDomUpper_card_lt hx
        change kKostkaToLin R K n _ = _
        rw [map_smul, ih x (by omega)]
    rw [hsub, add_sub_cancel_right]

private noncomputable def kKostkaLinearEquiv (R : Type*) [CommRing R] (K n : ℕ) :
    boundedHsymmSubmodule R K n ≃ₗ[R] boundedHsymmSubmodule R K n :=
  LinearEquiv.ofLinearMap (kKostkaToLin R K n) (kKostkaInvLin R K n)
    ((boundedHsymmBasis R K n).ext fun ν ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, kKostkaInvLin, Module.Basis.constr_basis,
        kKostkaToLin_kSchurDegAux])
    ((boundedHsymmBasis R K n).ext fun ν ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, kKostkaToLin, Module.Basis.constr_basis,
        map_sum]
      simp only [map_smul, kKostkaInvLin, Module.Basis.constr_basis]
      exact sum_kKostkaCount_smul_kSchurDegAux R K n ν)

/-- **Lapointe–Morse $K$-Schur basis** of the weight-$n$ component `boundedHsymmSubmodule R K n` of
$R[h_1, \dots, h_K]$, indexed by $K$-bounded partitions of $n$. -/
noncomputable def kSchurBasis (R : Type*) [CommRing R] (K n : ℕ) :
    Module.Basis (BoundedPartition K n) R (boundedHsymmSubmodule R K n) :=
  (boundedHsymmBasis R K n).map (kKostkaLinearEquiv R K n).symm

private theorem kSchurBasis_eq_kSchurDegAux (R : Type*) [CommRing R] (K n : ℕ)
    (μ : BoundedPartition K n) :
    kSchurBasis R K n μ = kSchurDegAux R K n μ := by
  rw [kSchurBasis, Module.Basis.map_apply]
  change kKostkaInvLin R K n (boundedHsymmBasis R K n μ) = _
  rw [kKostkaInvLin, Module.Basis.constr_basis]

/-- **Lapointe–Morse $K$-Schur function** $s_\mu^{(K)} \in \Lambda_R$ of a Young diagram `μ`
(defined to be `0` when `K < μ.rowLen 0`). -/
noncomputable def kSchur (R : Type*) [CommRing R] (K : ℕ) (μ : YoungDiagram) :
    SymmetricFunction R :=
  if h : μ.rowLen 0 ≤ K then
    DirectSum.of _ μ.card
      (kSchurBasis R K μ.card ⟨shapePartition μ, by rwa [ofPartition_shapePartition]⟩).1
  else 0

private theorem kSchur_ofPartition (R : Type*) [CommRing R] {K m : ℕ}
    (μ : BoundedPartition K m) :
    kSchur R K (ofPartition μ.1) = symOf R m (kSchurBasis R K m μ).1 := by
  have h : ∀ (D : YoungDiagram) (hD : D.card = m) (hK : D.rowLen 0 ≤ K),
      kSchur R K D = symOf R m
        (kSchurBasis R K m
          ⟨D.toPartition hD, by rwa [YoungDiagram.ofPartition_toPartition]⟩).1 := by
    rintro D rfl hK
    rw [kSchur, dite_eq_left hK]
    exact congrArg (fun q ↦ symOf R D.card (kSchurBasis R K D.card q).1)
      (Subtype.ext (toPartition_eq_shapePartition D).symm)
  rw [h (ofPartition μ.1) (card_ofPartition μ.1) μ.2]
  exact congrArg (fun q ↦ symOf R m (kSchurBasis R K m q).1)
    (Subtype.ext YoungDiagram.toPartition_ofPartition)

/-- For `K < μ.rowLen 0`, `kSchur R K μ = 0`. -/
theorem kSchur_eq_zero_of_lt_rowLen {R : Type*} [CommRing R] {K : ℕ} {μ : YoungDiagram}
    (h : K < μ.rowLen 0) : kSchur R K μ = 0 := by
  rw [kSchur, dite_eq_right (not_le.mpr h)]

/-- Every $K$-Schur function belongs to $R[h_1, \dots, h_K]$ (`boundedHsymmSubalgebra R K`). -/
theorem kSchur_mem_boundedHsymmSubalgebra (R : Type*) [CommRing R] (K : ℕ) (μ : YoungDiagram) :
    kSchur R K μ ∈ boundedHsymmSubalgebra R K := by
  by_cases h : μ.rowLen 0 ≤ K
  · rw [kSchur, dite_eq_left h, mem_boundedHsymmSubalgebra_iff_forall_component]
    intro n
    by_cases hn : μ.card = n
    · subst hn; rw [DirectSum.of_eq_same]
      exact (kSchurBasis R K μ.card ⟨shapePartition μ, by rwa [ofPartition_shapePartition]⟩).2
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn)]; exact zero_mem _
  · rw [kSchur_eq_zero_of_lt_rowLen (not_le.mp h)]; exact zero_mem _

/-- **Unitriangular $h$-to-$K$-Schur expansion**: for every $K$-bounded partition `ν ⊢ n`,
$h_\nu = \sum_{\mu \vdash n,\, \mu_1 \le K} K_{\mu, \nu}^{(K)} s_\mu^{(K)}$. -/
theorem of_stableHsymmPart_eq_sum_kKostkaCount_smul_kSchur (R : Type*) [CommRing R] {K n : ℕ}
    (ν : BoundedPartition K n) :
    DirectSum.of _ n (stableHsymmPart R ν.1) =
      ∑ μ : BoundedPartition K n,
        (kKostkaCount K (ofPartition ν.1) (ofPartition μ.1) : R) •
          kSchur R K (ofPartition μ.1) := by
  have hdeg := congrArg (fun x : boundedHsymmSubmodule R K n ↦
      DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n x.1)
    (sum_kKostkaCount_smul_kSchurDegAux R K n ν)
  rw [coe_boundedHsymmBasis_apply] at hdeg
  change _ = symOf R n (stableHsymmPart R ν.1) at hdeg
  rw [← hdeg, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Submodule.coe_smul, map_smul, DirectSum.lof_eq_of, ← kSchurBasis_eq_kSchurDegAux,
    kSchur_ofPartition]

/-- The $K$-Schur function of the empty Young diagram equals $1$: $s_\varnothing^{(K)} = 1$. -/
@[simp, grind =]
theorem kSchur_bot (R : Type*) [CommRing R] (K : ℕ) : kSchur R K ⊥ = 1 := by
  let p₀ : (0 : ℕ).Partition := Nat.Partition.indiscrete 0
  have hp₀_bot : ofPartition p₀ = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_bot]
    simp [p₀]
  let ν₀ : BoundedPartition K 0 := ⟨p₀, by rw [hp₀_bot]; simp⟩
  have hsub : Subsingleton (BoundedPartition K 0) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hexp := of_stableHsymmPart_eq_sum_kKostkaCount_smul_kSchur R ν₀
  rw [Fintype.sum_subsingleton _ ν₀, show ofPartition ν₀.1 = ⊥ from hp₀_bot,
    YoungDiagram.kKostkaCount_self (by simp), Nat.cast_one, one_smul] at hexp
  have h1 : DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) 0 (stableHsymmPart R ν₀.1) = 1 := by
    rw [of_stableHsymmPart]
    simp [ν₀, p₀]
  exact hexp.symm.trans h1

private theorem rowLens_insertRow {μ : YoungDiagram} {a : ℕ} (ha : μ.rowLen 0 ≤ a)
    (ha_pos : 1 ≤ a) :
    ((μ.insertRow a).rowLens : Multiset ℕ) = a ::ₘ (μ.rowLens : Multiset ℕ) := by
  have hcol : (μ.insertRow a).colLen 0 = μ.colLen 0 + 1 := by
    rw [YoungDiagram.colLen_insertRow, ite_eq_left (by omega)]
  have hlist : (μ.insertRow a).rowLens = a :: μ.rowLens := by
    refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
    · rw [YoungDiagram.length_rowLens, List.length_cons, YoungDiagram.length_rowLens, hcol]
    · cases i with
      | zero =>
        rw [List.getElem_cons_zero]
        have hget := YoungDiagram.getD_rowLens (μ.insertRow a) 0
        rw [List.getD_eq_getElem _ _ hi₁, YoungDiagram.rowLen_insertRow_zero_of_le ha] at hget
        exact hget
      | succ i =>
        rw [List.getElem_cons_succ]
        have hget₁ := YoungDiagram.getD_rowLens (μ.insertRow a) (i + 1)
        have hi' : i < μ.rowLens.length := by rw [List.length_cons] at hi₂; omega
        have hget₂ := YoungDiagram.getD_rowLens μ i
        rw [List.getD_eq_getElem _ _ hi₁, YoungDiagram.rowLen_insertRow_succ ha] at hget₁
        rw [List.getD_eq_getElem _ _ hi'] at hget₂
        exact hget₁.trans hget₂.symm
  rw [hlist]; rfl

private theorem sum_bounded_eq_sum_partition {K m : ℕ} (g : m.Partition → ℕ)
    (hg : ∀ p : m.Partition, K < (ofPartition p).rowLen 0 → g p = 0) :
    (∑ lam : BoundedPartition K m, g lam.1) = ∑ p : m.Partition, g p := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : m.Partition ↦ (ofPartition p).rowLen 0 ≤ K)
    (fun _ ↦ by simp)]
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hnot ↦ hg p ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
  exact hnot

/-- **$K$-Pieri uniqueness up to weight $N$**: if `F : YoungDiagram → SymmetricFunction R`
satisfies `F ⊥ = 1` and the $K$-Pieri rule for every `1 ≤ a ≤ K` and $K$-bounded `lam` with
`lam.card + a ≤ N`, then `F μ = kSchur R K μ` for every $K$-bounded `μ` with `μ.card ≤ N`. -/
theorem eq_kSchur_of_kPieri_le {R : Type*} [CommRing R] {K N : ℕ}
    (F : YoungDiagram → SymmetricFunction R) (hbot : F ⊥ = 1)
    (hpieri : ∀ (lam : YoungDiagram) (a : ℕ), lam.rowLen 0 ≤ K → 1 ≤ a → a ≤ K →
      lam.card + a ≤ N →
      DirectSum.of _ a (stableHsymm R a) * F lam = ∑ mu ∈ kPieriFinset K a lam, F mu) :
    ∀ {mu : YoungDiagram}, mu.rowLen 0 ≤ K → mu.card ≤ N → F mu = kSchur R K mu := by
  have hexp : ∀ c : ℕ, ∀ nu : YoungDiagram, nu.colLen 0 ≤ c → nu.rowLen 0 ≤ K → nu.card ≤ N →
      symOf R nu.card (stableHsymmPart R (shapePartition nu)) =
        ∑ mu : BoundedPartition K nu.card,
          (kKostkaCount K nu (ofPartition mu.1) : R) • F (ofPartition mu.1) := by
    intro c
    induction c with
    | zero =>
      intro nu hc _ _
      obtain rfl : nu = ⊥ := YoungDiagram.colLen_zero_eq_zero_iff.mp (Nat.le_zero.mp hc)
      have hcard0 : (⊥ : YoungDiagram).card = 0 := Finset.card_empty
      let ν₀ : BoundedPartition K (⊥ : YoungDiagram).card := ⟨shapePartition ⊥, by simp⟩
      have hsub : Subsingleton (BoundedPartition K (⊥ : YoungDiagram).card) :=
        ⟨fun a b ↦ Subtype.ext <| YoungDiagram.ofPartition_injective <| by
          have ha' : ofPartition a.1 = ⊥ :=
            YoungDiagram.ext (Finset.card_eq_zero.mp ((card_ofPartition a.1).trans hcard0))
          have hb' : ofPartition b.1 = ⊥ :=
            YoungDiagram.ext (Finset.card_eq_zero.mp ((card_ofPartition b.1).trans hcard0))
          rw [ha', hb']⟩
      rw [Fintype.sum_subsingleton _ ν₀,
        show ofPartition ν₀.1 = ⊥ from ofPartition_shapePartition ⊥,
        YoungDiagram.kKostkaCount_self (by simp), Nat.cast_one, one_smul, hbot,
        of_stableHsymmPart, shapePartition_parts]
      have hrl : (⊥ : YoungDiagram).rowLens = [] := by
        rw [← List.length_eq_zero_iff, YoungDiagram.length_rowLens, YoungDiagram.colLen_bot]
      rw [hrl]; simp
    | succ c ih =>
      intro nu hc hnu_k hnu_N
      by_cases hbot_nu : nu = ⊥
      · subst hbot_nu; exact ih ⊥ (by simp) hnu_k hnu_N
      · set a := nu.rowLen 0
        set nu' := nu.eraseFirstRow
        have ha_pos : 1 ≤ a := by
          have hc_pos : 0 < nu.colLen 0 :=
            Nat.pos_of_ne_zero fun h0 ↦ hbot_nu (YoungDiagram.colLen_zero_eq_zero_iff.mp h0)
          exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hc_pos)
        have he_col : nu'.colLen 0 ≤ c := by rw [YoungDiagram.colLen_eraseFirstRow]; omega
        have he_row : nu'.rowLen 0 ≤ a := by
          rw [YoungDiagram.rowLen_eraseFirstRow]; exact nu.rowLen_anti 0 1 (Nat.zero_le 1)
        have hcard_add : nu'.card + a = nu.card :=
          YoungDiagram.card_eraseFirstRow_add_rowLen_zero nu
        have hparts : (shapePartition nu).parts = a ::ₘ (shapePartition nu').parts := by
          rw [shapePartition_parts, shapePartition_parts]
          conv_lhs => rw [← YoungDiagram.insertRow_eraseFirstRow nu]
          exact rowLens_insertRow he_row ha_pos
        have hprod : symOf R nu.card (stableHsymmPart R (shapePartition nu)) =
            symOf R a (stableHsymm R a) *
              symOf R nu'.card (stableHsymmPart R (shapePartition nu')) := by
          rw [of_stableHsymmPart, of_stableHsymmPart, hparts, Multiset.map_cons, Multiset.prod_cons]
        rw [hprod, ih nu' he_col (he_row.trans hnu_k) (by omega), Finset.mul_sum]
        have hstep_sum :
            ∑ lam : BoundedPartition K nu'.card,
              DirectSum.of _ a (stableHsymm R a) *
                ((kKostkaCount K nu' (ofPartition lam.1) : R) • F (ofPartition lam.1)) =
            ∑ lam : BoundedPartition K nu'.card,
              ∑ mu : BoundedPartition K nu.card,
                ((kKostkaCount K nu' (ofPartition lam.1) *
                  if IsKPieriStep K a (ofPartition lam.1) (ofPartition mu.1) then 1 else 0 : ℕ) :
                  R) • F (ofPartition mu.1) := by
          refine Finset.sum_congr rfl fun lam _ ↦ ?_
          rw [mul_smul_comm, hpieri (ofPartition lam.1) a lam.2 ha_pos hnu_k
            (by rw [card_ofPartition]; omega)]
          have hfinset :
              ∑ mu ∈ kPieriFinset K a (ofPartition lam.1), F mu =
                ∑ mu : BoundedPartition K nu.card,
                  (if IsKPieriStep K a (ofPartition lam.1) (ofPartition mu.1) then (1 : R)
                    else 0) • F (ofPartition mu.1) := by
            simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
            refine Finset.sum_bij'
              (fun d hd ↦
                have hs := YoungDiagram.mem_kPieriFinset.mp hd
                ⟨d.toPartition (by rw [hs.2.1, card_ofPartition, hcard_add]),
                  by rw [YoungDiagram.ofPartition_toPartition]; exact hs.1⟩)
              (fun mu _ ↦ ofPartition mu.1)
              (fun d hd ↦ by
                have hs := YoungDiagram.mem_kPieriFinset.mp hd
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rwa [YoungDiagram.ofPartition_toPartition])
              (fun mu hmu ↦ YoungDiagram.mem_kPieriFinset.mpr (Finset.mem_filter.mp hmu).2)
              (fun d hd ↦
                have hs := YoungDiagram.mem_kPieriFinset.mp hd
                YoungDiagram.ofPartition_toPartition (by rw [hs.2.1, card_ofPartition, hcard_add]))
              (fun mu _ ↦ Subtype.ext YoungDiagram.toPartition_ofPartition)
              (fun d hd ↦ by
                have hs := YoungDiagram.mem_kPieriFinset.mp hd
                rw [YoungDiagram.ofPartition_toPartition
                  (by rw [hs.2.1, card_ofPartition, hcard_add])])
          rw [hfinset, Finset.smul_sum]
          refine Finset.sum_congr rfl fun mu _ ↦ ?_
          rw [smul_smul, Nat.cast_mul]
          split_ifs <;> simp
        rw [hstep_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun mu _ ↦ ?_
        rw [← Finset.sum_smul, ← Nat.cast_sum]
        congr 2
        rw [YoungDiagram.kKostkaCount_ne_bot K hbot_nu,
          Finset.sum_image (fun _ _ _ _ h ↦ YoungDiagram.ofPartition_injective h)]
        exact sum_bounded_eq_sum_partition
          (fun p ↦ kKostkaCount K nu' (ofPartition p) *
            if IsKPieriStep K a (ofPartition p) (ofPartition mu.1) then 1 else 0)
          fun p hp ↦ by
            by_cases hk0 : kKostkaCount K nu' (ofPartition p) = 0
            · rw [hk0, zero_mul]
            · exact False.elim ((not_le.mpr hp)
                (YoungDiagram.card_and_rowLen_of_kKostkaCount_ne_zero hk0).2)
  intro mu hmu_k hmu_N
  have hexp_part : ∀ (m : ℕ) (ν : BoundedPartition K m), m ≤ N →
      DirectSum.of _ m (stableHsymmPart R ν.1) =
        ∑ τ : BoundedPartition K m,
          (kKostkaCount K (ofPartition ν.1) (ofPartition τ.1) : R) • F (ofPartition τ.1) := by
    intro m ν hmN
    have hD_exp : ∀ (D : YoungDiagram) (hD : D.card = m), D.rowLen 0 ≤ K →
        DirectSum.of _ m (stableHsymmPart R (D.toPartition hD)) =
          ∑ τ : BoundedPartition K m,
            (kKostkaCount K D (ofPartition τ.1) : R) • F (ofPartition τ.1) := by
      rintro D rfl hDK
      simpa only [toPartition_eq_shapePartition] using hexp (D.colLen 0) D le_rfl hDK hmN
    simpa only [YoungDiagram.toPartition_ofPartition] using
      hD_exp (ofPartition ν.1) (card_ofPartition ν.1) ν.2
  have hsys : ∀ ν : BoundedPartition K mu.card,
      ∑ τ : BoundedPartition K mu.card,
        (kKostkaCount K (ofPartition ν.1) (ofPartition τ.1) : R) • F (ofPartition τ.1) =
      ∑ τ : BoundedPartition K mu.card,
        (kKostkaCount K (ofPartition ν.1) (ofPartition τ.1) : R) •
          kSchur R K (ofPartition τ.1) := fun ν ↦
    (hexp_part mu.card ν hmu_N).symm.trans
      (of_stableHsymmPart_eq_sum_kKostkaCount_smul_kSchur R ν)
  have heval := congrFun (eq_of_sum_kKostkaCount_smul_eq hsys)
    ⟨shapePartition mu, by rwa [ofPartition_shapePartition]⟩
  simpa only [ofPartition_shapePartition] using heval

/-! ### 4. Classical stabilization ($|\mu| \le K$) and closed formulas at levels $K = 1, 2$ -/

private theorem of_stableSchur_toPartition (R : Type*) [CommRing R] (D : YoungDiagram)
    {m : ℕ} (hD : D.card = m) :
    symOf R D.card (stableSchur R (shapePartition D)) =
      symOf R m (stableSchur R (D.toPartition hD)) := by
  subst hD; rw [toPartition_eq_shapePartition]

/-- **Classical Schur stabilization**: whenever $|\mu| \le K$, the $K$-Schur function $s_\mu^{(K)}$
coincides with the classical Schur function $s_\mu$. -/
theorem kSchur_eq_of_stableSchur_of_card_le (R : Type*) [CommRing R] {K : ℕ} {μ : YoungDiagram}
    (hcard : μ.card ≤ K) :
    kSchur R K μ = DirectSum.of _ μ.card (stableSchur R (shapePartition μ)) := by
  have hhook_le_card : ∀ (D : YoungDiagram), ∀ c ∈ D, D.hookLength c ≤ D.card :=
    fun D ⟨i, j⟩ hc ↦ by
    have hj : j < D.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have hi : i < D.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
    let S : Finset (ℕ × ℕ) :=
      ((Finset.Ico j (D.rowLen i)).image fun y ↦ (i, y)) ∪
        ((Finset.Ico (i + 1) (D.colLen j)).image fun x ↦ (x, j))
    have hsub : S ⊆ D.cells := fun ⟨x, y⟩ hxy ↦ by
      rcases Finset.mem_union.mp hxy with hrow | hcol
      · obtain ⟨y', hy', heq⟩ := Finset.mem_image.mp hrow
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_Ico.mp hy').2
      · obtain ⟨x', hx', heq⟩ := Finset.mem_image.mp hcol
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_Ico.mp hx').2
    have hdisj : Disjoint ((Finset.Ico j (D.rowLen i)).image fun y ↦ (i, y))
        ((Finset.Ico (i + 1) (D.colLen j)).image fun x ↦ (x, j)) := by
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      obtain ⟨y', _, hy_eq⟩ := Finset.mem_image.mp hp₁
      obtain ⟨x', hx', hx_eq⟩ := Finset.mem_image.mp hp₂
      have hxeq : x' = i := congrArg Prod.fst (hx_eq.trans hy_eq.symm)
      have := (Finset.mem_Ico.mp hx').1
      omega
    have hcard_S : S.card = D.hookLength (i, j) := by
      dsimp only [S]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
        Nat.card_Ico, Nat.card_Ico]
      simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
        YoungDiagram.legLength_def]
      omega
    rw [← hcard_S]
    exact Finset.card_le_card hsub
  have hrow_le_card : ∀ D : YoungDiagram, D.rowLen 0 ≤ D.card := fun D ↦ by
    by_cases h0 : 0 < D.rowLen 0
    · have hc : (0, 0) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr h0
      have hh : D.rowLen 0 ≤ D.hookLength (0, 0) := by
        simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def]; omega
      exact hh.trans (hhook_le_card D (0, 0) hc)
    · omega
  symm
  refine eq_kSchur_of_kPieri_le (K := K) (N := K)
    (fun D ↦ symOf R D.card (stableSchur R (shapePartition D)))
    (ext_specialization fun d ↦ by
      rw [specialization_of, coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition]
      simp)
    (fun lam a _ _ _ hlam_le ↦ ?_)
    ((hrow_le_card μ).trans hcard) hcard
  rw [of_stableHsymm_mul_of_stableSchur]
  refine Finset.sum_bij'
    (fun p _ ↦ ofPartition p)
    (fun d hd ↦ d.toPartition (YoungDiagram.mem_kPieriFinset.mp hd).2.1)
    (fun p hp ↦ by
      have hint : (ofPartition p).InterlacedBy lam := by
        simpa only [ofPartition_shapePartition] using (Finset.mem_filter.mp hp).2
      have hp_card : (ofPartition p).card ≤ K := by rw [card_ofPartition]; exact hlam_le
      have hlam_card : lam.card ≤ K := le_trans (Nat.le_add_right _ _) hlam_le
      have hk_p : PaperLib.YoungDiagram.kConjugate K (ofPartition p) = (ofPartition p).transpose :=
        PaperLib.YoungDiagram.kConjugate_eq_transpose_of_forall_hookLength_le fun c hc ↦
          (hhook_le_card _ c hc).trans hp_card
      have hk_lam : PaperLib.YoungDiagram.kConjugate K lam = lam.transpose :=
        PaperLib.YoungDiagram.kConjugate_eq_transpose_of_forall_hookLength_le fun c hc ↦
          (hhook_le_card _ c hc).trans hlam_card
      refine YoungDiagram.mem_kPieriFinset.mpr
        ⟨(hrow_le_card _).trans hp_card, card_ofPartition p, hint, ?_⟩
      rw [hk_p, hk_lam, YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
        YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose]
      exact hint)
    (fun d hd ↦ by
      have hs := YoungDiagram.mem_kPieriFinset.mp hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [YoungDiagram.ofPartition_toPartition, ofPartition_shapePartition]
      exact hs.2.2.1)
    (fun _ _ ↦ YoungDiagram.toPartition_ofPartition)
    (fun _ _ ↦ YoungDiagram.ofPartition_toPartition _)
    (fun p _ ↦ by
      rw [of_stableSchur_toPartition R (ofPartition p) (card_ofPartition p),
        YoungDiagram.toPartition_ofPartition])

private theorem eq_vertical_of_rowLen_zero_le_one {D : YoungDiagram} (hD : D.rowLen 0 ≤ 1) :
    D = YoungDiagram.vertical (D.colLen 0) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_vertical]
  split_ifs with hi
  · have hpos : 0 < D.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    have hle : D.rowLen i ≤ 1 := (D.rowLen_anti 0 i i.zero_le).trans hD
    omega
  · exact D.rowLen_eq_zero_of_colLen_le (not_lt.mp hi)

private theorem kPieriFinset_one_one {D : YoungDiagram} (hD : D.rowLen 0 ≤ 1) :
    kPieriFinset 1 1 D = {YoungDiagram.vertical (D.colLen 0 + 1)} := by
  ext mu
  rw [YoungDiagram.mem_kPieriFinset, Finset.mem_singleton]
  refine ⟨fun hs ↦ ?_, fun hEq ↦ ?_⟩
  · have h1 := hs.2.1
    rw [eq_vertical_of_rowLen_zero_le_one hs.1, YoungDiagram.card_vertical,
      eq_vertical_of_rowLen_zero_le_one hD, YoungDiagram.card_vertical] at h1
    rw [eq_vertical_of_rowLen_zero_le_one hs.1, h1]
  · subst hEq
    have hins : YoungDiagram.vertical (D.colLen 0 + 1) = D.insertRow 1 := by
      nth_rw 2 [eq_vertical_of_rowLen_zero_le_one hD]
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      have hv_le : (YoungDiagram.vertical (D.colLen 0)).rowLen 0 ≤ 1 := by
        rw [YoungDiagram.rowLen_vertical]; split_ifs <;> omega
      cases i with
      | zero =>
        rw [YoungDiagram.rowLen_vertical, ite_eq_left (Nat.succ_pos _),
          YoungDiagram.rowLen_insertRow_zero_of_le hv_le]
      | succ i =>
        rw [YoungDiagram.rowLen_insertRow_succ hv_le, YoungDiagram.rowLen_vertical,
          YoungDiagram.rowLen_vertical]
        simp
    rw [hins]
    exact YoungDiagram.isKPieriStep_insertRow hD le_rfl

/-- **Level-$1$ $K$-Pieri rule**: for every $1$-bounded diagram `lam`,
$h_1 \cdot s_\lambda^{(1)} = \sum_{\mu \in \mathrm{KPieri}(1, 1, \lambda)} s_\mu^{(1)}$. -/
theorem of_stableHsymm_one_mul_kSchur_one (R : Type*) [CommRing R] {lam : YoungDiagram}
    (hlam : lam.rowLen 0 ≤ 1) :
    DirectSum.of _ 1 (stableHsymm R 1) * kSchur R 1 lam =
      ∑ mu ∈ kPieriFinset 1 1 lam, kSchur R 1 mu := by
  let F : YoungDiagram → SymmetricFunction R := fun D ↦
    (DirectSum.of _ 1 (stableHsymm R 1)) ^ D.card
  have hF_eq : ∀ D : YoungDiagram, D.rowLen 0 ≤ 1 → F D = kSchur R 1 D := fun D hD ↦
    eq_kSchur_of_kPieri_le (K := 1) (N := D.card) F
      (by have : (⊥ : YoungDiagram).card = 0 := Finset.card_empty; simp [F, this])
      (fun E a hE ha1 ha_hi _ ↦ by
        obtain rfl : a = 1 := by omega
        rw [kPieriFinset_one_one hE, Finset.sum_singleton]
        dsimp only [F]
        rw [YoungDiagram.card_vertical, pow_succ',
          show E.colLen 0 = E.card by
            conv_rhs => rw [eq_vertical_of_rowLen_zero_le_one hE, YoungDiagram.card_vertical]])
      hD le_rfl
  rw [← hF_eq lam hlam, kPieriFinset_one_one hlam, Finset.sum_singleton,
    ← hF_eq (YoungDiagram.vertical (lam.colLen 0 + 1))
      (by rw [YoungDiagram.rowLen_vertical]; split_ifs <;> omega)]
  dsimp only [F]
  rw [YoungDiagram.card_vertical, pow_succ',
    show lam.colLen 0 = lam.card by
      conv_rhs => rw [eq_vertical_of_rowLen_zero_le_one hlam, YoungDiagram.card_vertical]]

/-- **Level-$1$ $K$-Schur evaluation**: $s_{(1^n)}^{(1)} = h_1^n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem kSchur_one_vertical (R : Type*) [CommRing R] (n : ℕ) :
    kSchur R 1 (YoungDiagram.vertical n) = (DirectSum.of _ 1 (stableHsymm R 1)) ^ n := by
  induction n with
  | zero => rw [YoungDiagram.vertical_zero, kSchur_bot, pow_zero]
  | succ n ih =>
    have hv_le : (YoungDiagram.vertical n).rowLen 0 ≤ 1 := by
      rw [YoungDiagram.rowLen_vertical]; split_ifs <;> omega
    have hstep := of_stableHsymm_one_mul_kSchur_one R hv_le
    rw [kPieriFinset_one_one hv_le, YoungDiagram.colLen_vertical_zero,
      Finset.sum_singleton, ih, ← pow_succ'] at hstep
    exact hstep.symm

private theorem eq_twoOneDiagram_of_rowLen_zero_le_two {D : YoungDiagram} (hD : D.rowLen 0 ≤ 2) :
    D = PaperLib.YoungDiagram.twoOneDiagram (D.colLen 1) (D.colLen 0 - D.colLen 1) := by
  have hcol_le : D.colLen 1 ≤ D.colLen 0 := D.colLen_anti 0 1 (Nat.zero_le 1)
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram, Nat.add_sub_cancel' hcol_le]
  split_ifs with hi1 hi0
  · have h2 : 1 < D.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi1)
    have hle : D.rowLen i ≤ 2 := (D.rowLen_anti 0 i i.zero_le).trans hD
    omega
  · have h1 : 0 < D.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi0)
    have hn2 : ¬ (1 < D.rowLen i) := by
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; exact hi1
    omega
  · exact D.rowLen_eq_zero_of_colLen_le (not_lt.mp hi0)

private theorem colLen_twoOneDiagram_one (a b : ℕ) :
    (PaperLib.YoungDiagram.twoOneDiagram a b).colLen 1 = a := by
  apply le_antisymm
  · rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
      PaperLib.YoungDiagram.rowLen_twoOneDiagram]
    split_ifs <;> omega
  · rcases eq_or_ne a 0 with rfl | _
    · exact Nat.zero_le _
    · have hmem : (a - 1, 1) ∈ PaperLib.YoungDiagram.twoOneDiagram a b := by
        rw [YoungDiagram.mem_iff_lt_rowLen, PaperLib.YoungDiagram.rowLen_twoOneDiagram,
          ite_eq_left (by omega)]
        omega
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega

private theorem twoOne_interlaced_bounds {a b c d : ℕ}
    (hint : (PaperLib.YoungDiagram.twoOneDiagram c d).InterlacedBy
      (PaperLib.YoungDiagram.twoOneDiagram a b)) :
    a ≤ c ∧ c ≤ a + 1 ∧ c + d ≤ a + b + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_ne a 0 with rfl | _
    · exact Nat.zero_le c
    · have h := (YoungDiagram.interlacedBy_iff.mp hint (a - 1)).2
      rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram,
        PaperLib.YoungDiagram.rowLen_twoOneDiagram] at h
      split_ifs at h <;> omega
  · have h := (YoungDiagram.interlacedBy_iff.mp hint a).1
    rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram,
      PaperLib.YoungDiagram.rowLen_twoOneDiagram] at h
    split_ifs at h <;> omega
  · have h := (YoungDiagram.interlacedBy_iff.mp hint (a + b)).1
    rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram,
      PaperLib.YoungDiagram.rowLen_twoOneDiagram] at h
    split_ifs at h <;> omega

private theorem isKPieriStep_two_mk {r a b c d : ℕ} (hcard : 2 * c + d = 2 * a + b + r)
    (hint : ∀ i, (PaperLib.YoungDiagram.twoOneDiagram c d).rowLen (i + 1) ≤
        (PaperLib.YoungDiagram.twoOneDiagram a b).rowLen i ∧
      (PaperLib.YoungDiagram.twoOneDiagram a b).rowLen i ≤
        (PaperLib.YoungDiagram.twoOneDiagram c d).rowLen i)
    (hvert : ∀ i,
      (PaperLib.YoungDiagram.twoOneDiagram (b / 2) (2 * a + b % 2)).rowLen i ≤
        (PaperLib.YoungDiagram.twoOneDiagram (d / 2) (2 * c + d % 2)).rowLen i ∧
      (PaperLib.YoungDiagram.twoOneDiagram (d / 2) (2 * c + d % 2)).rowLen i ≤
        (PaperLib.YoungDiagram.twoOneDiagram (b / 2) (2 * a + b % 2)).rowLen i + 1) :
    IsKPieriStep 2 r (PaperLib.YoungDiagram.twoOneDiagram a b)
      (PaperLib.YoungDiagram.twoOneDiagram c d) :=
  ⟨by rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram]; split_ifs <;> omega,
   by rw [PaperLib.YoungDiagram.card_twoOneDiagram, PaperLib.YoungDiagram.card_twoOneDiagram]
      exact hcard,
   YoungDiagram.interlacedBy_iff.mpr hint,
   by rw [PaperLib.YoungDiagram.kConjugate_two_twoOneDiagram,
        PaperLib.YoungDiagram.kConjugate_two_twoOneDiagram]
      exact YoungDiagram.isVerticalStrip_iff.mpr hvert⟩

private theorem kPieriFinset_two_two (a b : ℕ) :
    kPieriFinset 2 2 (PaperLib.YoungDiagram.twoOneDiagram a b) =
      {PaperLib.YoungDiagram.twoOneDiagram (a + 1) b} := by
  ext mu
  rw [YoungDiagram.mem_kPieriFinset, Finset.mem_singleton]
  refine ⟨fun hs ↦ ?_, fun hEq ↦ ?_⟩
  · have hmu_eq := eq_twoOneDiagram_of_rowLen_zero_le_two hs.1
    set c := mu.colLen 1; set d := mu.colLen 0 - mu.colLen 1
    have hcard := hs.2.1; have hint := hs.2.2.1
    rw [hmu_eq, PaperLib.YoungDiagram.card_twoOneDiagram,
      PaperLib.YoungDiagram.card_twoOneDiagram] at hcard
    rw [hmu_eq] at hint
    obtain ⟨_, _, _⟩ := twoOne_interlaced_bounds hint
    rw [hmu_eq, show c = a + 1 by omega, show d = b by omega]
  · subst hEq
    exact isKPieriStep_two_mk (by omega)
      (fun i ↦ by
        rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram, PaperLib.YoungDiagram.rowLen_twoOneDiagram,
          PaperLib.YoungDiagram.rowLen_twoOneDiagram]; split_ifs <;> omega)
      (fun i ↦ by
        rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram, PaperLib.YoungDiagram.rowLen_twoOneDiagram]
        split_ifs <;> omega)

private theorem kPieriFinset_two_one_even (a q : ℕ) :
    kPieriFinset 2 1 (PaperLib.YoungDiagram.twoOneDiagram a (2 * q)) =
      {PaperLib.YoungDiagram.twoOneDiagram a (2 * q + 1)} := by
  ext mu
  rw [YoungDiagram.mem_kPieriFinset, Finset.mem_singleton]
  refine ⟨fun hs ↦ ?_, fun hEq ↦ ?_⟩
  · have hmu_eq := eq_twoOneDiagram_of_rowLen_zero_le_two hs.1
    set c := mu.colLen 1; set d := mu.colLen 0 - mu.colLen 1
    have hcard := hs.2.1; have hint := hs.2.2.1; have hv := hs.2.2.2
    rw [hmu_eq, PaperLib.YoungDiagram.card_twoOneDiagram,
      PaperLib.YoungDiagram.card_twoOneDiagram] at hcard
    rw [hmu_eq] at hint hv
    rw [PaperLib.YoungDiagram.kConjugate_two_twoOneDiagram,
      PaperLib.YoungDiagram.kConjugate_two_twoOneDiagram] at hv
    obtain ⟨_, _, _⟩ := twoOne_interlaced_bounds hint
    have hd_ge : 2 * q ≤ d := by
      rcases eq_or_ne q 0 with rfl | _
      · exact Nat.zero_le d
      · have hrow := (YoungDiagram.isVerticalStrip_iff.mp hv (q - 1)).1
        rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram, PaperLib.YoungDiagram.rowLen_twoOneDiagram,
          show (2 * q) / 2 = q by omega, ite_eq_left (by omega)] at hrow
        split_ifs at hrow <;> omega
    rw [hmu_eq, show c = a by omega, show d = 2 * q + 1 by omega]
  · subst hEq
    exact isKPieriStep_two_mk (by omega)
      (fun i ↦ by
        rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram, PaperLib.YoungDiagram.rowLen_twoOneDiagram,
          PaperLib.YoungDiagram.rowLen_twoOneDiagram]; split_ifs <;> omega)
      (fun i ↦ by
        rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram, PaperLib.YoungDiagram.rowLen_twoOneDiagram,
          show (2 * q) / 2 = q by omega, show (2 * q) % 2 = 0 by omega,
          show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega]
        split_ifs <;> omega)

private theorem kPieriFinset_two_one_odd (a q : ℕ) :
    kPieriFinset 2 1 (PaperLib.YoungDiagram.twoOneDiagram a (2 * q + 1)) =
      {PaperLib.YoungDiagram.twoOneDiagram a (2 * q + 2),
        PaperLib.YoungDiagram.twoOneDiagram (a + 1) (2 * q)} := by
  ext mu
  rw [YoungDiagram.mem_kPieriFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hs ↦ ?_, fun hEq ↦ ?_⟩
  · have hmu_eq := eq_twoOneDiagram_of_rowLen_zero_le_two hs.1
    set c := mu.colLen 1; set d := mu.colLen 0 - mu.colLen 1
    have hcard := hs.2.1; have hint := hs.2.2.1
    rw [hmu_eq, PaperLib.YoungDiagram.card_twoOneDiagram,
      PaperLib.YoungDiagram.card_twoOneDiagram] at hcard
    rw [hmu_eq] at hint
    obtain ⟨_, _, _⟩ := twoOne_interlaced_bounds hint
    rcases eq_or_ne c a with rfl | _
    · left; rw [hmu_eq]; congr 1; omega
    · right; rw [hmu_eq, show c = a + 1 by omega]; congr 1; omega
  · rcases hEq with rfl | rfl
    · exact isKPieriStep_two_mk (by omega)
        (fun i ↦ by
          rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram,
            PaperLib.YoungDiagram.rowLen_twoOneDiagram,
            PaperLib.YoungDiagram.rowLen_twoOneDiagram]; split_ifs <;> omega)
        (fun i ↦ by
          rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram,
            PaperLib.YoungDiagram.rowLen_twoOneDiagram,
            show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega,
            show (2 * q + 2) / 2 = q + 1 by omega, show (2 * q + 2) % 2 = 0 by omega]
          split_ifs <;> omega)
    · exact isKPieriStep_two_mk (by omega)
        (fun i ↦ by
          rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram,
            PaperLib.YoungDiagram.rowLen_twoOneDiagram,
            PaperLib.YoungDiagram.rowLen_twoOneDiagram]; split_ifs <;> omega)
        (fun i ↦ by
          rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram,
            PaperLib.YoungDiagram.rowLen_twoOneDiagram,
            show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega,
            show (2 * q) / 2 = q by omega, show (2 * q) % 2 = 0 by omega]
          split_ifs <;> omega)

private theorem hsymm_one_sq_eq (R : Type*) [CommRing R] :
    (symOf R 1 (stableHsymm R 1)) ^ 2 =
      symOf R 2 (stableEsymm R 2) + symOf R 2 (stableHsymm R 2) := by
  have h := sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R 2
  rw [ite_eq_right (by decide), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  change symOf R 0 (stableHsymm R 0) * ((-1) ^ 2 * symOf R 2 (stableEsymm R 2)) +
      symOf R 1 (stableHsymm R 1) * ((-1) ^ 1 * symOf R 1 (stableEsymm R 1)) +
      symOf R 2 (stableHsymm R 2) * ((-1) ^ 0 * symOf R 0 (stableEsymm R 0)) = 0 at h
  have h1 : symOf R 1 (stableEsymm R 1) = symOf R 1 (stableHsymm R 1) := by
    have h1' := sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R 1
    rw [ite_eq_right (by decide), Finset.sum_range_succ, Finset.sum_range_one] at h1'
    change symOf R 0 (stableHsymm R 0) * ((-1) ^ 1 * symOf R 1 (stableEsymm R 1)) +
        symOf R 1 (stableHsymm R 1) * ((-1) ^ 0 * symOf R 0 (stableEsymm R 0)) = 0 at h1'
    simp only [stableEsymm_zero, stableHsymm_zero, of_stableSymmetricOne, pow_zero, pow_one,
      one_mul, mul_one] at h1'
    linear_combination -h1'
  simp only [stableEsymm_zero, stableHsymm_zero, of_stableSymmetricOne, pow_zero, pow_one,
    neg_one_sq, one_mul, mul_one, h1] at h
  linear_combination -h

private noncomputable def twoOneCandidate (R : Type*) [CommRing R] (D : YoungDiagram) :
    SymmetricFunction R :=
  symOf R 2 (stableHsymm R 2) ^ (D.colLen 1) *
    symOf R 2 (stableEsymm R 2) ^ ((D.colLen 0 - D.colLen 1) / 2) *
    symOf R 1 (stableHsymm R 1) ^ ((D.colLen 0 - D.colLen 1) % 2)

private theorem twoOneCandidate_twoOneDiagram (R : Type*) [CommRing R] (a b : ℕ) :
    twoOneCandidate R (PaperLib.YoungDiagram.twoOneDiagram a b) =
      symOf R 2 (stableHsymm R 2) ^ a *
        symOf R 2 (stableEsymm R 2) ^ (b / 2) *
        symOf R 1 (stableHsymm R 1) ^ (b % 2) := by
  simp only [twoOneCandidate, colLen_twoOneDiagram_one,
    PaperLib.YoungDiagram.colLen_twoOneDiagram_zero, Nat.add_sub_cancel_left]

private theorem twoOneCandidate_pieri (R : Type*) [CommRing R] {lam : YoungDiagram}
    (hlam : lam.rowLen 0 ≤ 2) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    symOf R r (stableHsymm R r) * twoOneCandidate R lam =
      ∑ mu ∈ kPieriFinset 2 r lam, twoOneCandidate R mu := by
  set a := lam.colLen 1
  set b := lam.colLen 0 - lam.colLen 1
  rw [eq_twoOneDiagram_of_rowLen_zero_le_two hlam]
  change symOf R r (stableHsymm R r) *
      twoOneCandidate R (PaperLib.YoungDiagram.twoOneDiagram a b) =
      ∑ mu ∈ kPieriFinset 2 r (PaperLib.YoungDiagram.twoOneDiagram a b), twoOneCandidate R mu
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl
  · rcases Nat.even_or_odd' b with ⟨q, hbq | hbq⟩
    · rw [hbq, kPieriFinset_two_one_even, Finset.sum_singleton,
        twoOneCandidate_twoOneDiagram, twoOneCandidate_twoOneDiagram,
        show (2 * q) / 2 = q by omega, show (2 * q) % 2 = 0 by omega,
        show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega,
        pow_zero, pow_one, mul_one]
      ring
    · rw [hbq, kPieriFinset_two_one_odd]
      have hne : PaperLib.YoungDiagram.twoOneDiagram a (2 * q + 2) ≠
          PaperLib.YoungDiagram.twoOneDiagram (a + 1) (2 * q) := fun hEq ↦ by
        have hcol := congrArg (fun D : YoungDiagram ↦ D.colLen 1) hEq
        rw [colLen_twoOneDiagram_one, colLen_twoOneDiagram_one] at hcol
        omega
      rw [Finset.sum_pair hne, twoOneCandidate_twoOneDiagram, twoOneCandidate_twoOneDiagram,
        twoOneCandidate_twoOneDiagram, show (2 * q + 1) / 2 = q by omega,
        show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 2) / 2 = q + 1 by omega,
        show (2 * q + 2) % 2 = 0 by omega, show (2 * q) / 2 = q by omega,
        show (2 * q) % 2 = 0 by omega, pow_one, pow_zero, mul_one, mul_one]
      calc symOf R 1 (stableHsymm R 1) *
            (symOf R 2 (stableHsymm R 2) ^ a *
              symOf R 2 (stableEsymm R 2) ^ q *
              symOf R 1 (stableHsymm R 1))
          = symOf R 2 (stableHsymm R 2) ^ a *
              symOf R 2 (stableEsymm R 2) ^ q *
              symOf R 1 (stableHsymm R 1) ^ 2 := by ring
        _ = symOf R 2 (stableHsymm R 2) ^ a *
              symOf R 2 (stableEsymm R 2) ^ q *
              (symOf R 2 (stableEsymm R 2) + symOf R 2 (stableHsymm R 2)) := by
            rw [hsymm_one_sq_eq]
        _ = symOf R 2 (stableHsymm R 2) ^ a *
              symOf R 2 (stableEsymm R 2) ^ (q + 1) +
            symOf R 2 (stableHsymm R 2) ^ (a + 1) *
              symOf R 2 (stableEsymm R 2) ^ q := by ring
  · rw [kPieriFinset_two_two, Finset.sum_singleton, twoOneCandidate_twoOneDiagram,
      twoOneCandidate_twoOneDiagram]
    ring

/-- **Level-$2$ rectangle evaluation**: for all $a, b \in \mathbb{N}$,
$s_{(2^a, 1^b)}^{(2)} = h_2^a e_2^{\lfloor b/2 \rfloor} h_1^{b \bmod 2}$. -/
@[simp, grind =]
theorem kSchur_two_twoOneDiagram (R : Type*) [CommRing R] (a b : ℕ) :
    kSchur R 2 (PaperLib.YoungDiagram.twoOneDiagram a b) =
      (DirectSum.of _ 2 (stableHsymm R 2)) ^ a *
        (DirectSum.of _ 2 (stableEsymm R 2)) ^ (b / 2) *
        (DirectSum.of _ 1 (stableHsymm R 1)) ^ (b % 2) := by
  rw [← twoOneCandidate_twoOneDiagram]
  symm
  exact eq_kSchur_of_kPieri_le (K := 2) (N := (PaperLib.YoungDiagram.twoOneDiagram a b).card)
    (twoOneCandidate R)
    (by
      have h0 : (⊥ : YoungDiagram).colLen 0 = 0 := YoungDiagram.colLen_bot 0
      have h1 : (⊥ : YoungDiagram).colLen 1 = 0 := YoungDiagram.colLen_bot 1
      simp [twoOneCandidate, h0, h1])
    (fun lam r hlam hr1 hr2 _ ↦ twoOneCandidate_pieri R hlam hr1 hr2)
    (by rw [PaperLib.YoungDiagram.rowLen_twoOneDiagram]; split_ifs <;> omega)
    le_rfl

/-- **Level-$2$ $K$-Pieri rule**: for every $2$-bounded diagram `lam` and $r \in \{1, 2\}$,
$h_r \cdot s_\lambda^{(2)} = \sum_{\mu \in \mathrm{KPieri}(2, r, \lambda)} s_\mu^{(2)}$. -/
theorem of_stableHsymm_mul_kSchur_two (R : Type*) [CommRing R] {lam : YoungDiagram}
    (hlam : lam.rowLen 0 ≤ 2) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    DirectSum.of _ r (stableHsymm R r) * kSchur R 2 lam =
      ∑ mu ∈ kPieriFinset 2 r lam, kSchur R 2 mu := by
  have hbot : twoOneCandidate R ⊥ = 1 := by
    have h0 : (⊥ : YoungDiagram).colLen 0 = 0 := YoungDiagram.colLen_bot 0
    have h1 : (⊥ : YoungDiagram).colLen 1 = 0 := YoungDiagram.colLen_bot 1
    simp [twoOneCandidate, h0, h1]
  have heq : ∀ D : YoungDiagram, D.rowLen 0 ≤ 2 → twoOneCandidate R D = kSchur R 2 D :=
    fun D hD ↦ eq_kSchur_of_kPieri_le (K := 2) (N := D.card) (twoOneCandidate R) hbot
      (fun E s hE hs1 hs2 _ ↦ twoOneCandidate_pieri R hE hs1 hs2)
      hD le_rfl
  rw [← heq lam hlam, twoOneCandidate_pieri R hlam hr1 hr2]
  exact Finset.sum_congr rfl fun mu hmu ↦ heq mu (YoungDiagram.mem_kPieriFinset.mp hmu).1

end TauCeti.SymmetricFunction
