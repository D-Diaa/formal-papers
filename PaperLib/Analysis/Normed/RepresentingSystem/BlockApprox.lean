module

public import PaperLib.Analysis.Normed.RepresentingSystem.Basic
public import Mathlib.Order.Sigma

/-!
# Alphabetical Block Flattening and Greedy Telescoping Block Approximation

Lexicographical (alphabetical) flattening of single- and double-indexed finite blocks into
`ℕ`-indexed sequences, together with the greedy telescoping block-approximation criteria for
`PaperLib.NormedSpace.IsRepresentingSystem`.

## Main definitions

* Single-block alphabetical flattening:
  * `PaperLib.Nat.blockOffset`: cumulative block offset `∑ k ∈ Finset.range K, L k`.
  * `PaperLib.Nat.blockEquiv` and `PaperLib.Nat.blockOrderIso`: canonical bijection
    `(Σ k : ℕ, Fin (L k)) ≃ ℕ` and lexicographical order isomorphism
    `(Σₗ k : ℕ, Fin (L k)) ≃o ℕ` sending `⟨k, j⟩ ↦ blockOffset L k + j.1` when
    `{k : ℕ | 0 < L k}.Infinite`.
  * `PaperLib.Nat.blockFlatten`: alphabetical flattening `(∀ k, Fin (L k) → α) → ℕ → α`.
* Double-block row-major alphabetical flattening:
  * `PaperLib.Nat.finLexProdEquiv` and `PaperLib.Nat.finLexProdOrderIso`: row-major bijection
    `Fin M × Fin N ≃ Fin (M * N)` and lexicographical order isomorphism
    `(Fin M ×ₗ Fin N) ≃o Fin (M * N)` sending `(l, j) ↦ ⟨l.1 * N + j.1, _⟩` with inverse
    `q ↦ (⟨q.1 / N, _⟩, ⟨q.1 % N, _⟩)`.
  * `PaperLib.Nat.doubleBlockFlatten`: double-block alphabetical flattening
    `(∀ k, Fin (M k) → Fin (N k) → α) → ℕ → α`.

## Main results

* Single-block offset and flattening API:
  * `PaperLib.Nat.blockOffset_mono`, `PaperLib.Nat.tendsto_blockOffset_atTop`,
    `PaperLib.Nat.blockFlatten_blockOffset_add`, `PaperLib.Nat.range_blockFlatten`,
    `PaperLib.Nat.injective_blockFlatten`, `PaperLib.Nat.sum_range_blockOffset`, and
    `PaperLib.Nat.sum_range_eq_sum_blockOffset_add`.
* Double-block flattening and prefix-sum decompositions:
  * `PaperLib.Nat.sum_fin_mul_finLexProdEquiv_symm`,
    `PaperLib.Nat.sum_fin_lt_finLexProdEquiv_symm`,
    `PaperLib.Nat.doubleBlockFlatten_blockOffset_add`, `PaperLib.Nat.range_doubleBlockFlatten`,
    and `PaperLib.Nat.injective_doubleBlockFlatten`.
* Greedy telescoping block-approximation criteria:
  * `PaperLib.NormedSpace.isRepresentingSystem_of_block_approx`: single-block contractive
    approximation with uniform intermediate prefix bounds implies
    `PaperLib.NormedSpace.IsRepresentingSystem 𝕜 (PaperLib.Nat.blockFlatten x hL)`.
  * `PaperLib.NormedSpace.isRepresentingSystem_of_double_block_approx`: double-block contractive
    approximation with completed-outer-row and incomplete-inner-row bounds implies
    `PaperLib.NormedSpace.IsRepresentingSystem 𝕜 (PaperLib.Nat.doubleBlockFlatten x hMN)`.

## References

* Yu. F. Korobeĭnik, *Interpolation Problems, Nontrivial Expansions of Zero, and Representing
  Systems*, Mathematics of the USSR-Izvestiya 17 (1981), no. 2, 299–337,
  DOI: 10.1070/im1981v017n02abeh001355.
* A. V. Abanin, *Nontrivial expansions of zero and absolutely representing systems*, Mathematical
  Notes 57 (1995), no. 4, 335–344, DOI: 10.1007/bf02304161.
* C. Heil, *A Basis Theory Primer*, Expanded Edition, Birkhäuser, Boston, 2010,
  DOI: 10.1007/978-0-8176-4687-5.
* I. Singer, *Bases in Banach Spaces II*, Springer, Berlin–Heidelberg, 1981,
  DOI: 10.1007/978-3-642-67844-8.
-/

public section

open Filter Set Topology

/-! ### Single-block cumulative offsets and alphabetical flattening -/

namespace PaperLib.Nat

section SingleBlock

/-- Cumulative block offset `∑ k ∈ Finset.range K, L k` of a sequence of block lengths
`L : ℕ → ℕ`. -/
def blockOffset (L : ℕ → ℕ) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, L k

lemma blockOffset_def (L : ℕ → ℕ) (K : ℕ) :
    blockOffset L K = ∑ k ∈ Finset.range K, L k := by
  unfold blockOffset; rfl

@[simp, grind =]
lemma blockOffset_zero (L : ℕ → ℕ) : blockOffset L 0 = 0 := by
  simp [blockOffset_def]

@[simp, grind =]
lemma blockOffset_succ (L : ℕ → ℕ) (K : ℕ) :
    blockOffset L (K + 1) = blockOffset L K + L K := by
  simp [blockOffset_def, Finset.sum_range_succ]

/-- Cumulative block offsets are monotone in the block index. -/
theorem blockOffset_mono (L : ℕ → ℕ) : Monotone (blockOffset L) := fun _ _ h ↦ by
  simpa [blockOffset_def] using Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- If `{k : ℕ | 0 < L k}` is infinite, `blockOffset L` diverges to `atTop`. -/
theorem tendsto_blockOffset_atTop {L : ℕ → ℕ} (hL : {k : ℕ | 0 < L k}.Infinite) :
    Tendsto (blockOffset L) atTop atTop := by
  classical
  have hcount :
      ∀ K : ℕ, _root_.Nat.count (· ∈ {k : ℕ | 0 < L k}) K ≤ blockOffset L K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [_root_.Nat.count_succ, blockOffset_succ]
      by_cases hK : K ∈ {k : ℕ | 0 < L k}
      · simp only [hK, ite_true]
        have hpos : 0 < L K := hK
        omega
      · simp only [hK, ite_false, add_zero]
        exact ih.trans (_root_.Nat.le_add_right _ _)
  exact tendsto_atTop_mono hcount (_root_.NormedSpace.tendsto_count_atTop_of_infinite hL)

private lemma exists_lt_blockOffset_succ {L : ℕ → ℕ} (hL : {k : ℕ | 0 < L k}.Infinite) (n : ℕ) :
    ∃ k : ℕ, n < blockOffset L (k + 1) := by
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp (tendsto_blockOffset_atTop hL)) (n + 1)
  exact ⟨K,
    _root_.Nat.lt_of_lt_of_le (_root_.Nat.lt_succ_self n) (hK (K + 1) (_root_.Nat.le_succ K))⟩

private lemma blockOffset_find_le {L : ℕ → ℕ} (hL : {k : ℕ | 0 < L k}.Infinite) (n : ℕ) :
    blockOffset L (_root_.Nat.find (exists_lt_blockOffset_succ hL n)) ≤ n := by
  set k := _root_.Nat.find (exists_lt_blockOffset_succ hL n)
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  · obtain ⟨k', hk'⟩ := _root_.Nat.exists_eq_succ_of_ne_zero hk
    have hlt : k' < k := by omega
    have hge := _root_.Nat.le_of_not_lt (_root_.Nat.find_min (exists_lt_blockOffset_succ hL n) hlt)
    have hk_eq : k' + 1 = k := hk'.symm
    rwa [hk_eq] at hge

private lemma sub_blockOffset_find_lt {L : ℕ → ℕ} (hL : {k : ℕ | 0 < L k}.Infinite) (n : ℕ) :
    n - blockOffset L (_root_.Nat.find (exists_lt_blockOffset_succ hL n)) <
      L (_root_.Nat.find (exists_lt_blockOffset_succ hL n)) := by
  have hspec := _root_.Nat.find_spec (exists_lt_blockOffset_succ hL n)
  have hle := blockOffset_find_le hL n
  rw [blockOffset_succ] at hspec
  omega

private lemma find_blockOffset_add {L : ℕ → ℕ} (hL : {k : ℕ | 0 < L k}.Infinite)
    (k : ℕ) (j : Fin (L k)) :
    _root_.Nat.find (exists_lt_blockOffset_succ hL (blockOffset L k + j.1)) = k := by
  refine (_root_.Nat.find_eq_iff
    (exists_lt_blockOffset_succ hL (blockOffset L k + j.1))).mpr ⟨?_, ?_⟩
  · rw [blockOffset_succ]
    exact _root_.Nat.add_lt_add_left j.2 _
  · intro m hm
    have hle : blockOffset L (m + 1) ≤ blockOffset L k := blockOffset_mono L hm
    omega

/-- Alphabetical bijection `(Σ k : ℕ, Fin (L k)) ≃ ℕ` sending `⟨k, j⟩` to `blockOffset L k + j.1`
when infinitely many blocks have positive length. -/
noncomputable def blockEquiv (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite) :
    (Σ k : ℕ, Fin (L k)) ≃ ℕ where
  toFun p := blockOffset L p.1 + p.2.1
  invFun n :=
    ⟨_root_.Nat.find (exists_lt_blockOffset_succ hL n),
      ⟨n - blockOffset L (_root_.Nat.find (exists_lt_blockOffset_succ hL n)),
        sub_blockOffset_find_lt hL n⟩⟩
  left_inv := fun ⟨k, j⟩ ↦ by
    have hk := find_blockOffset_add hL k j
    refine Sigma.ext hk ((Fin.heq_ext_iff (congrArg L hk)).mpr ?_)
    dsimp only
    rw [hk, _root_.Nat.add_sub_cancel_left]
  right_inv n := by
    dsimp only
    have hle := blockOffset_find_le hL n
    omega

lemma blockEquiv_def (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite) (p : Σ k : ℕ, Fin (L k)) :
    blockEquiv L hL p = blockOffset L p.1 + p.2.1 := by
  unfold blockEquiv; rfl

@[simp, grind =]
lemma blockEquiv_apply (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite) (k : ℕ) (j : Fin (L k)) :
    blockEquiv L hL ⟨k, j⟩ = blockOffset L k + j.1 := by
  rw [blockEquiv_def]

@[simp, grind =]
lemma blockEquiv_symm_blockOffset_add (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite)
    (k : ℕ) (j : Fin (L k)) :
    (blockEquiv L hL).symm (blockOffset L k + j.1) = ⟨k, j⟩ := by
  simpa only [blockEquiv_apply] using (blockEquiv L hL).symm_apply_apply ⟨k, j⟩

/-- Decoding `N : ℕ` via `(blockEquiv L hL).symm` writes `N = blockOffset L p.1 + p.2.1`. -/
theorem blockOffset_add_symm_snd (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite) (N : ℕ) :
    blockOffset L ((blockEquiv L hL).symm N).1 + ((blockEquiv L hL).symm N).2.1 = N := by
  simpa only [blockEquiv_def] using (blockEquiv L hL).apply_symm_apply N

/-- Decoding `N : ℕ` via `(blockEquiv L hL).symm` satisfies `N < blockOffset L (p.1 + 1)`. -/
theorem lt_blockOffset_symm_fst_succ (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite) (N : ℕ) :
    N < blockOffset L (((blockEquiv L hL).symm N).1 + 1) := by
  have hN := (blockOffset_add_symm_snd L hL N).symm
  have _hj := ((blockEquiv L hL).symm N).2.2
  rw [blockOffset_succ]
  omega

/-- Lexicographical order isomorphism `(Σₗ k : ℕ, Fin (L k)) ≃o ℕ` upgrading `blockEquiv`. -/
noncomputable def blockOrderIso (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite) :
    (Σₗ k : ℕ, Fin (L k)) ≃o ℕ :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofStrictMono (fun p : Σₗ k : ℕ, Fin (L k) ↦ blockEquiv L hL (ofLex p))
      fun a b hab ↦ by
        induction a with | h a =>
        induction b with | h b =>
        rcases a with ⟨k₁, j₁⟩
        rcases b with ⟨k₂, j₂⟩
        have hab' := Sigma.Lex.lt_def.mp hab
        change blockEquiv L hL ⟨k₁, j₁⟩ < blockEquiv L hL ⟨k₂, j₂⟩
        rw [blockEquiv_apply, blockEquiv_apply]
        rcases hab' with hk | ⟨hk_eq, hj⟩
        · have hle : blockOffset L (k₁ + 1) ≤ blockOffset L k₂ := blockOffset_mono L hk
          rw [blockOffset_succ] at hle
          have hj1 : j₁.1 < L k₁ := j₁.2
          omega
        · change k₁ = k₂ at hk_eq
          subst hk_eq
          exact _root_.Nat.add_lt_add_left hj _)
    ((ofLex.trans (blockEquiv L hL)).surjective)

lemma blockOrderIso_def (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite)
    (p : Σₗ k : ℕ, Fin (L k)) :
    blockOrderIso L hL p = blockOffset L (ofLex p).1 + (ofLex p).2.1 := by
  unfold blockOrderIso
  simp [blockEquiv_def]

@[simp, grind =]
lemma blockOrderIso_apply (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite)
    (p : Σₗ k : ℕ, Fin (L k)) :
    blockOrderIso L hL p = blockOffset L (ofLex p).1 + (ofLex p).2.1 :=
  blockOrderIso_def L hL p

@[simp, grind =]
lemma blockOrderIso_toEquiv (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite) :
    (blockOrderIso L hL).toEquiv = ofLex.trans (blockEquiv L hL) := by
  ext p
  simp [blockOrderIso_apply, blockEquiv_def]

@[simp, grind =]
lemma blockOrderIso_symm_apply (L : ℕ → ℕ) (hL : {k : ℕ | 0 < L k}.Infinite) (n : ℕ) :
    (blockOrderIso L hL).symm n = toLex ((blockEquiv L hL).symm n) := by
  apply (blockOrderIso L hL).injective
  simp [blockOffset_add_symm_snd]

/-- Alphabetical (lexicographical) flattening of a family of finite blocks `x : ∀ k, Fin (L k) → α`
into a single sequence `ℕ → α`. -/
noncomputable def blockFlatten {α : Type*} {L : ℕ → ℕ} (x : ∀ k, Fin (L k) → α)
    (hL : {k : ℕ | 0 < L k}.Infinite) : ℕ → α :=
  fun n ↦ let p := (blockEquiv L hL).symm n; x p.1 p.2

lemma blockFlatten_def {α : Type*} {L : ℕ → ℕ} (x : ∀ k, Fin (L k) → α)
    (hL : {k : ℕ | 0 < L k}.Infinite) (n : ℕ) :
    blockFlatten x hL n = x ((blockEquiv L hL).symm n).1 ((blockEquiv L hL).symm n).2 := by
  unfold blockFlatten; rfl

/-- Evaluating `blockFlatten x hL` at `blockOffset L k + j.1` recovers `x k j`. -/
@[simp, grind =]
theorem blockFlatten_blockOffset_add {α : Type*} {L : ℕ → ℕ} (x : ∀ k, Fin (L k) → α)
    (hL : {k : ℕ | 0 < L k}.Infinite) (k : ℕ) (j : Fin (L k)) :
    blockFlatten x hL (blockOffset L k + j.1) = x k j := by
  rw [blockFlatten_def, blockEquiv_symm_blockOffset_add]

/-- The range of `blockFlatten x hL` is the union of the block ranges `⋃ k, Set.range (x k)`. -/
theorem range_blockFlatten {α : Type*} {L : ℕ → ℕ} (x : ∀ k, Fin (L k) → α)
    (hL : {k : ℕ | 0 < L k}.Infinite) :
    Set.range (blockFlatten x hL) = ⋃ k, Set.range (x k) := by
  ext a
  simp only [Set.mem_range, Set.mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨((blockEquiv L hL).symm n).1, ((blockEquiv L hL).symm n).2,
      hn ▸ (blockFlatten_def x hL n).symm⟩,
    fun ⟨k, j, hj⟩ ↦ ⟨blockOffset L k + j.1, by simpa using hj⟩⟩

/-- `blockFlatten x hL` is injective when each block `x k` is injective and distinct blocks have
disjoint ranges. -/
theorem injective_blockFlatten {α : Type*} {L : ℕ → ℕ} {x : ∀ k, Fin (L k) → α}
    (hL : {k : ℕ | 0 < L k}.Infinite) (hinj : ∀ k, Function.Injective (x k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (Set.range (x k₁)) (Set.range (x k₂))) :
    Function.Injective (blockFlatten x hL) := by
  intro n₁ n₂ heq
  rw [blockFlatten_def, blockFlatten_def] at heq
  set p₁ := (blockEquiv L hL).symm n₁
  set p₂ := (blockEquiv L hL).symm n₂
  have hk : p₁.1 = p₂.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) ⟨p₁.2, rfl⟩ ⟨p₂.2, heq.symm⟩
  have hp : p₁ = p₂ := by
    rcases p₁ with ⟨k₁, j₁⟩
    rcases p₂ with ⟨k₂, j₂⟩
    dsimp only at hk
    subst hk
    exact congrArg (Sigma.mk k₁) (hinj k₁ heq)
  exact (blockEquiv L hL).symm.injective hp

/-- Partial sum of `f` up to `blockOffset L K` equals the double sum over completed blocks
`0 ≤ k < K`. -/
theorem sum_range_blockOffset {M : Type*} [AddCommMonoid M] (L : ℕ → ℕ) (f : ℕ → M) (K : ℕ) :
    ∑ n ∈ Finset.range (blockOffset L K), f n =
      ∑ k ∈ Finset.range K, ∑ j : Fin (L k), f (blockOffset L k + j.1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [blockOffset_succ, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun j ↦ f (blockOffset L K + j)) (L K)]

/-- Partial-sum decomposition along `blockEquiv`: for any `N : ℕ`, letting
`p := (blockEquiv L hL).symm N`, `∑ n ∈ Finset.range N, f n` splits into completed blocks
`k < p.1` plus the active prefix `j.1 < p.2.1` on block `p.1`. -/
theorem sum_range_eq_sum_blockOffset_add {M : Type*} [AddCommMonoid M] {L : ℕ → ℕ}
    (hL : {k : ℕ | 0 < L k}.Infinite) (f : ℕ → M) (N : ℕ) :
    let p := (blockEquiv L hL).symm N
    N = blockOffset L p.1 + p.2.1 ∧ p.2.1 < L p.1 ∧
      ∑ n ∈ Finset.range N, f n =
        (∑ k ∈ Finset.range p.1, ∑ j : Fin (L k), f (blockOffset L k + j.1)) +
          ∑ j : Fin (L p.1) with j.1 < p.2.1, f (blockOffset L p.1 + j.1) := by
  dsimp only
  set p := (blockEquiv L hL).symm N
  have hN : N = blockOffset L p.1 + p.2.1 := (blockOffset_add_symm_snd L hL N).symm
  refine ⟨hN, p.2.2, ?_⟩
  conv_lhs => rw [hN]
  rw [Finset.sum_range_add, sum_range_blockOffset]
  congr 1
  symm
  refine Finset.sum_bij (fun (j : Fin (L p.1)) _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro m hm
    have hm_lt : m < p.2.1 := Finset.mem_range.mp hm
    exact ⟨⟨m, hm_lt.trans p.2.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
  · intro _ _
    rfl

end SingleBlock

/-! ### Row-major finite product equivalence and double-block alphabetical flattening -/

section DoubleBlock

private lemma fin_mul_add_lt_mul {M N : ℕ} (l : Fin M) (j : Fin N) :
    l.1 * N + j.1 < M * N :=
  calc l.1 * N + j.1 < l.1 * N + N := _root_.Nat.add_lt_add_left j.2 _
    _ = (l.1 + 1) * N := (_root_.Nat.succ_mul l.1 N).symm
    _ ≤ M * N := _root_.Nat.mul_le_mul_right N l.2

private lemma fin_div_lt_of_lt_mul {M N : ℕ} (q : Fin (M * N)) : q.1 / N < M := by
  have hN : 0 < N := _root_.Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ q : Fin (M * 0))
  exact (_root_.Nat.div_lt_iff_lt_mul hN).mpr q.2

private lemma fin_mod_lt_of_lt_mul {M N : ℕ} (q : Fin (M * N)) : q.1 % N < N := by
  have hN : 0 < N := _root_.Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ q : Fin (M * 0))
  exact _root_.Nat.mod_lt q.1 hN

/-- Explicit row-major (lexicographical) bijection `Fin M × Fin N ≃ Fin (M * N)` sending `(l, j)`
to `⟨l.1 * N + j.1, _⟩` with inverse `q ↦ (⟨q.1 / N, _⟩, ⟨q.1 % N, _⟩)`. -/
def finLexProdEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) where
  toFun p := ⟨p.1.1 * N + p.2.1, fin_mul_add_lt_mul p.1 p.2⟩
  invFun q := (⟨q.1 / N, fin_div_lt_of_lt_mul q⟩, ⟨q.1 % N, fin_mod_lt_of_lt_mul q⟩)
  left_inv := fun ⟨l, j⟩ ↦ by
    have hN : 0 < N := _root_.Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)
    ext
    · dsimp only
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_div_right _ _ hN,
        _root_.Nat.div_eq_of_lt j.2, _root_.Nat.zero_add]
    · dsimp only
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_right, _root_.Nat.mod_eq_of_lt j.2]
  right_inv q := by
    ext
    dsimp only
    rw [_root_.Nat.mul_comm _ N, _root_.Nat.div_add_mod]

lemma finLexProdEquiv_def (M N : ℕ) (p : Fin M × Fin N) :
    (finLexProdEquiv M N p).1 = p.1.1 * N + p.2.1 := by
  unfold finLexProdEquiv; rfl

@[simp, grind =]
lemma val_finLexProdEquiv (M N : ℕ) (l : Fin M) (j : Fin N) :
    (finLexProdEquiv M N (l, j)).1 = l.1 * N + j.1 :=
  finLexProdEquiv_def M N (l, j)

@[simp, grind =]
lemma val_fst_finLexProdEquiv_symm (M N : ℕ) (q : Fin (M * N)) :
    ((finLexProdEquiv M N).symm q).1.1 = q.1 / N := by
  unfold finLexProdEquiv; rfl

@[simp, grind =]
lemma val_snd_finLexProdEquiv_symm (M N : ℕ) (q : Fin (M * N)) :
    ((finLexProdEquiv M N).symm q).2.1 = q.1 % N := by
  unfold finLexProdEquiv; rfl

/-- Row-major lexicographical order isomorphism `(Fin M ×ₗ Fin N) ≃o Fin (M * N)` upgrading
`finLexProdEquiv`. -/
def finLexProdOrderIso (M N : ℕ) : (Fin M ×ₗ Fin N) ≃o Fin (M * N) :=
  OrderIso.ofRelIsoLT
    { toEquiv := ofLex.trans (finLexProdEquiv M N)
      map_rel_iff' := @fun a b ↦ by
        let hstrict : StrictMono (ofLex.trans (finLexProdEquiv M N)) := fun x y hxy ↦ by
          induction x with | h x =>
          induction y with | h y =>
          rcases x with ⟨l₁, j₁⟩
          rcases y with ⟨l₂, j₂⟩
          have hab := Prod.Lex.toLex_lt_toLex.mp hxy
          simp only [Equiv.trans_apply, ofLex_toLex, Fin.lt_def, val_finLexProdEquiv]
          rcases hab with hl | ⟨rfl, hj⟩
          · calc l₁.1 * N + j₁.1 < l₁.1 * N + N := _root_.Nat.add_lt_add_left j₁.2 _
              _ = (l₁.1 + 1) * N := (_root_.Nat.succ_mul l₁.1 N).symm
              _ ≤ l₂.1 * N := _root_.Nat.mul_le_mul_right N hl
              _ ≤ l₂.1 * N + j₂.1 := _root_.Nat.le_add_right _ _
          · exact _root_.Nat.add_lt_add_left hj _
        exact hstrict.lt_iff_lt }

lemma finLexProdOrderIso_def (M N : ℕ) (p : Fin M ×ₗ Fin N) :
    finLexProdOrderIso M N p = finLexProdEquiv M N (ofLex p) := by
  unfold finLexProdOrderIso
  rfl

@[simp, grind =]
lemma finLexProdOrderIso_toEquiv (M N : ℕ) :
    (finLexProdOrderIso M N).toEquiv = ofLex.trans (finLexProdEquiv M N) := by
  ext p
  exact congrArg Fin.val (finLexProdOrderIso_def M N p)

@[simp, grind =]
lemma val_finLexProdOrderIso (M N : ℕ) (p : Fin M ×ₗ Fin N) :
    (finLexProdOrderIso M N p).1 = (ofLex p).1.1 * N + (ofLex p).2.1 := by
  rw [finLexProdOrderIso_def, finLexProdEquiv_def]

@[simp, grind =]
lemma finLexProdOrderIso_symm_apply (M N : ℕ) (q : Fin (M * N)) :
    (finLexProdOrderIso M N).symm q = toLex ((finLexProdEquiv M N).symm q) := by
  apply (finLexProdOrderIso M N).injective
  simp [finLexProdOrderIso_def]

/-- Full-block sum along `(finLexProdEquiv M N).symm` equals the iterated outer-`l`, inner-`j`
sum. -/
theorem sum_fin_mul_finLexProdEquiv_symm {A : Type*} [AddCommMonoid A] (M N : ℕ)
    (g : Fin M → Fin N → A) :
    (∑ q : Fin (M * N), let p := (finLexProdEquiv M N).symm q; g p.1 p.2) =
      ∑ l : Fin M, ∑ j : Fin N, g l j := by
  rw [← (finLexProdEquiv M N).sum_comp]
  simp only [Equiv.symm_apply_apply]
  exact Fintype.sum_prod_type (fun p : Fin M × Fin N ↦ g p.1 p.2)

/-- Prefix sum over `r : Fin (M * N)` with `r < q` decomposes into completed outer rows
`l.1 < q.1 / N` plus the incomplete inner row `j.1 < q.1 % N` at `l₀ = ⟨q.1 / N, _⟩`. -/
theorem sum_fin_lt_finLexProdEquiv_symm {A : Type*} [AddCommMonoid A] {M N : ℕ}
    (g : Fin M → Fin N → A) (q : Fin (M * N)) :
    (∑ r : Fin (M * N) with r.1 < q.1,
        let p := (finLexProdEquiv M N).symm r; g p.1 p.2) =
      (∑ l : Fin M with l.1 < ((finLexProdEquiv M N).symm q).1.1, ∑ j : Fin N, g l j) +
        ∑ j : Fin N with j.1 < ((finLexProdEquiv M N).symm q).2.1,
          g ((finLexProdEquiv M N).symm q).1 j := by
  set p₀ := (finLexProdEquiv M N).symm q
  have hbij : (Finset.univ.filter fun r : Fin (M * N) ↦ r.1 < q.1) =
      (Finset.univ.filter fun p : Fin M × Fin N ↦ toLex p < toLex p₀).map
        (finLexProdEquiv M N).toEmbedding := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨fun hr ↦ ⟨(finLexProdEquiv M N).symm r, ?_, (finLexProdEquiv M N).apply_symm_apply r⟩,
      fun ⟨p, hp, hpr⟩ ↦ ?_⟩
    · have hlt : finLexProdOrderIso M N (toLex ((finLexProdEquiv M N).symm r)) <
          finLexProdOrderIso M N (toLex p₀) := by
        simp only [finLexProdOrderIso_def, ofLex_toLex, p₀, Equiv.apply_symm_apply]
        exact hr
      exact (finLexProdOrderIso M N).lt_iff_lt.mp hlt
    · subst hpr
      have hlt := (finLexProdOrderIso M N).lt_iff_lt.mpr hp
      simpa only [finLexProdOrderIso_def, ofLex_toLex, p₀, Equiv.apply_symm_apply,
        Fin.lt_def] using hlt
  rw [hbij, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  let s₁ : Finset (Fin M × Fin N) :=
    (Finset.univ.filter fun l : Fin M ↦ l.1 < p₀.1.1) ×ˢ (Finset.univ : Finset (Fin N))
  let s₂ : Finset (Fin M × Fin N) :=
    ({p₀.1} : Finset (Fin M)) ×ˢ (Finset.univ.filter fun j : Fin N ↦ j.1 < p₀.2.1)
  have hunion : (Finset.univ.filter fun p : Fin M × Fin N ↦ toLex p < toLex p₀) = s₁ ∪ s₂ := by
    ext ⟨l, j⟩
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, and_true, Prod.Lex.toLex_lt_toLex, Fin.lt_def]
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨l, j⟩ hl₁ hl₂
    simp only [s₁, s₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hl₁ hl₂
    exact (ne_of_lt hl₁.1) (congrArg Fin.val hl₂.1)
  rw [hunion, Finset.sum_union hdisj, Finset.sum_product, Finset.sum_product, Finset.sum_singleton]

/-- Alphabetical (lexicographical) flattening of a double-block family
`x : ∀ k, Fin (M k) → Fin (N k) → α` with outer index `k : ℕ`, middle index `l : Fin (M k)`, and
inner index `j : Fin (N k)`. -/
noncomputable def doubleBlockFlatten {α : Type*} {M N : ℕ → ℕ}
    (x : ∀ k, Fin (M k) → Fin (N k) → α) (hMN : {k : ℕ | 0 < M k * N k}.Infinite) : ℕ → α :=
  blockFlatten (L := fun k ↦ M k * N k)
    (fun k q ↦ let p := (finLexProdEquiv (M k) (N k)).symm q; x k p.1 p.2) hMN

lemma doubleBlockFlatten_def {α : Type*} {M N : ℕ → ℕ}
    (x : ∀ k, Fin (M k) → Fin (N k) → α) (hMN : {k : ℕ | 0 < M k * N k}.Infinite) :
    doubleBlockFlatten x hMN =
      blockFlatten (L := fun k ↦ M k * N k)
        (fun k q ↦ let p := (finLexProdEquiv (M k) (N k)).symm q; x k p.1 p.2) hMN := by
  unfold doubleBlockFlatten; rfl

/-- Evaluating `doubleBlockFlatten x hMN` at `blockOffset (fun r ↦ M r * N r) k + (l.1 * N k + j.1)`
recovers `x k l j`. -/
@[simp, grind =]
theorem doubleBlockFlatten_blockOffset_add {α : Type*} {M N : ℕ → ℕ}
    (x : ∀ k, Fin (M k) → Fin (N k) → α) (hMN : {k : ℕ | 0 < M k * N k}.Infinite)
    (k : ℕ) (l : Fin (M k)) (j : Fin (N k)) :
    doubleBlockFlatten x hMN (blockOffset (fun r ↦ M r * N r) k + (l.1 * N k + j.1)) =
      x k l j := by
  rw [doubleBlockFlatten_def]
  have hidx : l.1 * N k + j.1 = (finLexProdEquiv (M k) (N k) (l, j)).1 :=
    (val_finLexProdEquiv (M k) (N k) l j).symm
  rw [hidx, blockFlatten_blockOffset_add]
  simp

/-- The range of `doubleBlockFlatten x hMN` is `⋃ k, ⋃ l, Set.range (x k l)`. -/
theorem range_doubleBlockFlatten {α : Type*} {M N : ℕ → ℕ}
    (x : ∀ k, Fin (M k) → Fin (N k) → α) (hMN : {k : ℕ | 0 < M k * N k}.Infinite) :
    Set.range (doubleBlockFlatten x hMN) = ⋃ k, ⋃ l, Set.range (x k l) := by
  rw [doubleBlockFlatten_def, range_blockFlatten]
  ext a
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨fun ⟨k, q, hq⟩ ↦
      ⟨k, ((finLexProdEquiv (M k) (N k)).symm q).1,
        ((finLexProdEquiv (M k) (N k)).symm q).2, hq⟩,
    fun ⟨k, l, j, hlj⟩ ↦ ⟨k, finLexProdEquiv (M k) (N k) (l, j), by simpa using hlj⟩⟩

/-- `doubleBlockFlatten x hMN` is injective when each block `Function.uncurry (x k)` is injective
and distinct outer blocks `k₁ ≠ k₂` have disjoint images `⋃ l, Set.range (x k l)`. -/
theorem injective_doubleBlockFlatten {α : Type*} {M N : ℕ → ℕ}
    {x : ∀ k, Fin (M k) → Fin (N k) → α} (hMN : {k : ℕ | 0 < M k * N k}.Infinite)
    (hinj : ∀ k, Function.Injective (Function.uncurry (x k)))
    (hdisj : Pairwise fun k₁ k₂ ↦
      Disjoint (⋃ l, Set.range (x k₁ l)) (⋃ l, Set.range (x k₂ l))) :
    Function.Injective (doubleBlockFlatten x hMN) := by
  rw [doubleBlockFlatten_def]
  let y : ∀ k, Fin (M k * N k) → α :=
    fun k q ↦ x k ((finLexProdEquiv (M k) (N k)).symm q).1
      ((finLexProdEquiv (M k) (N k)).symm q).2
  have hrange : ∀ k, Set.range (y k) = ⋃ l, Set.range (x k l) := fun k ↦ by
    ext a
    simp only [y, Set.mem_range, Set.mem_iUnion]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨((finLexProdEquiv (M k) (N k)).symm q).1,
        ((finLexProdEquiv (M k) (N k)).symm q).2, hq⟩,
      fun ⟨l, j, hlj⟩ ↦ ⟨finLexProdEquiv (M k) (N k) (l, j), by simpa using hlj⟩⟩
  change Function.Injective (blockFlatten y hMN)
  refine injective_blockFlatten hMN (fun k q₁ q₂ hq ↦ ?_) (fun k₁ k₂ hk ↦ ?_)
  · have hp : (finLexProdEquiv (M k) (N k)).symm q₁ = (finLexProdEquiv (M k) (N k)).symm q₂ :=
      hinj k hq
    exact (finLexProdEquiv (M k) (N k)).symm.injective hp
  · dsimp only
    rw [hrange k₁, hrange k₂]
    exact hdisj hk

end DoubleBlock

end PaperLib.Nat

/-! ### Greedy telescoping block approximation in seminormed spaces -/

namespace PaperLib.NormedSpace

section GreedyBlockApprox

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private structure GreedyStep (𝕜 E : Type*) (L : ℕ → ℕ) where
  res : E
  idx : ℕ
  coeff : Fin (L idx) → 𝕜

/-- Single-block greedy telescoping block-approximation criterion: if every `v : E` can be
approximated at arbitrarily large block indices `k ≥ K₀` within `γ * ‖v‖` (`0 ≤ γ < 1`) with all
intermediate prefix sums on block `k` bounded by `B * ‖v‖` (`0 ≤ B`), then the alphabetically
flattened sequence `PaperLib.Nat.blockFlatten x hL` is a representing system for `E` over `𝕜`. -/
theorem isRepresentingSystem_of_block_approx {L : ℕ → ℕ} (hL : {k : ℕ | 0 < L k}.Infinite)
    (x : ∀ k, Fin (L k) → E) {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB : 0 ≤ B)
    (h_approx : ∀ (v : E) (K₀ : ℕ), ∃ k ≥ K₀, ∃ c : Fin (L k) → 𝕜,
      ‖v - ∑ j : Fin (L k), c j • x k j‖ ≤ γ * ‖v‖ ∧
      ∀ m ≤ L k, ‖∑ j : Fin (L k) with j.1 < m, c j • x k j‖ ≤ B * ‖v‖) :
    IsRepresentingSystem 𝕜 (Nat.blockFlatten x hL) := by
  classical
  rw [isRepresentingSystem_iff]
  choose kChoose hkChoose cChoose hContr hPref using h_approx
  intro v
  let step : ℕ → GreedyStep 𝕜 E L := fun s ↦
    _root_.Nat.rec
      ⟨v, kChoose v 0, cChoose v 0⟩
      (fun _ prev ↦
        let rNext := prev.res - ∑ j : Fin (L prev.idx), prev.coeff j • x prev.idx j
        ⟨rNext, kChoose rNext (prev.idx + 1), cChoose rNext (prev.idx + 1)⟩)
      s
  have hstep_zero : step 0 = ⟨v, kChoose v 0, cChoose v 0⟩ := rfl
  have hk_strict : StrictMono fun s ↦ (step s).idx :=
    strictMono_nat_of_lt_succ fun s ↦ by
      have hge := hkChoose (step (s + 1)).res ((step s).idx + 1)
      have hidx : (step (s + 1)).idx = kChoose (step (s + 1)).res ((step s).idx + 1) := rfl
      omega
  have hres_contr : ∀ s : ℕ, ‖(step (s + 1)).res‖ ≤ γ * ‖(step s).res‖ := fun s ↦ by
    cases s with
    | zero => exact hContr v 0
    | succ t => exact hContr (step (t + 1)).res ((step t).idx + 1)
  have hres_pow : ∀ s : ℕ, ‖(step s).res‖ ≤ γ ^ s * ‖v‖ := fun s ↦ by
    induction s with
    | zero => simp [hstep_zero]
    | succ s ih =>
      calc ‖(step (s + 1)).res‖ ≤ γ * ‖(step s).res‖ := hres_contr s
        _ ≤ γ * (γ ^ s * ‖v‖) := mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (s + 1) * ‖v‖ := by rw [pow_succ', mul_assoc]
  have hpref_step : ∀ (s m : ℕ), m ≤ L (step s).idx →
      ‖∑ j : Fin (L (step s).idx) with j.1 < m, (step s).coeff j • x (step s).idx j‖ ≤
        B * ‖(step s).res‖ := fun s m hm ↦ by
    cases s with
    | zero => exact hPref v 0 m hm
    | succ t => exact hPref (step (t + 1)).res ((step t).idx + 1) m hm
  have htele : ∀ s : ℕ,
      v - (∑ t ∈ Finset.range s, ∑ j : Fin (L (step t).idx),
        (step t).coeff j • x (step t).idx j) = (step s).res := fun s ↦ by
    induction s with
    | zero => simp [hstep_zero]
    | succ s ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
  let cBlock : ∀ k : ℕ, Fin (L k) → 𝕜 := fun k j ↦
    if hk : ∃ s : ℕ, (step s).idx = k then
      (step hk.choose).coeff (Fin.cast (congrArg L hk.choose_spec.symm) j)
    else 0
  let d : ℕ → 𝕜 := Nat.blockFlatten cBlock hL
  have hcBlock_step : ∀ (s : ℕ) (j : Fin (L (step s).idx)),
      cBlock (step s).idx j = (step s).coeff j := fun s j ↦ by
    have hex : ∃ t : ℕ, (step t).idx = (step s).idx := ⟨s, rfl⟩
    dsimp only [cBlock]
    rw [dite_eq_left hex]
    have hcast : ∀ (t : ℕ) (ht : (step t).idx = (step s).idx), t = s →
        (step t).coeff (Fin.cast (congrArg L ht.symm) j) = (step s).coeff j := by
      rintro t ht rfl
      rfl
    exact hcast hex.choose hex.choose_spec (hk_strict.injective hex.choose_spec)
  have hcBlock_notMem : ∀ (k : ℕ), (¬ ∃ s : ℕ, (step s).idx = k) → ∀ j : Fin (L k),
      cBlock k j = 0 := fun k hk j ↦ dite_eq_right hk
  have hex_ge : ∀ K : ℕ, ∃ s : ℕ, K ≤ (step s).idx := fun K ↦
    ⟨K, hk_strict.id_le K⟩
  let stepCount : ℕ → ℕ := fun K ↦ _root_.Nat.find (hex_ge K)
  have hlt_iff_stepCount : ∀ K s : ℕ, (step s).idx < K ↔ s < stepCount K := fun K s ↦ by
    refine ⟨fun hs ↦ ?_, fun hs ↦ not_le.mp (_root_.Nat.find_min (hex_ge K) hs)⟩
    by_contra hge
    have hle : stepCount K ≤ s := _root_.Nat.le_of_not_lt hge
    have hk_le : (step (stepCount K)).idx ≤ (step s).idx := hk_strict.monotone hle
    have hspec : K ≤ (step (stepCount K)).idx := _root_.Nat.find_spec (hex_ge K)
    omega
  have hcompleted_blocks : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, ∑ j : Fin (L k), cBlock k j • x k j) =
        ∑ s ∈ Finset.range (stepCount K),
          ∑ j : Fin (L (step s).idx), (step s).coeff j • x (step s).idx j := fun K ↦ by
    let g : ℕ → E := fun k ↦ ∑ j : Fin (L k), cBlock k j • x k j
    have hg_step : ∀ s : ℕ, g (step s).idx =
        ∑ j : Fin (L (step s).idx), (step s).coeff j • x (step s).idx j := fun s ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hcBlock_step s j]
    have himg : (Finset.range (stepCount K)).image (fun s ↦ (step s).idx) ⊆ Finset.range K := by
      intro k hk
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr ((hlt_iff_stepCount K s).mpr (Finset.mem_range.mp hs))
    have hzero_off : ∀ k ∈ Finset.range K,
        k ∉ (Finset.range (stepCount K)).image (fun s ↦ (step s).idx) → g k = 0 :=
      fun k hk hnot ↦ by
        have hno_s : ¬ ∃ s : ℕ, (step s).idx = k := by
          rintro ⟨s, rfl⟩
          have hsK : s < stepCount K := (hlt_iff_stepCount K s).mp (Finset.mem_range.mp hk)
          exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hsK, rfl⟩)
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hcBlock_notMem k hno_s j, zero_smul]
    calc (∑ k ∈ Finset.range K, g k)
        = ∑ k ∈ (Finset.range (stepCount K)).image (fun s ↦ (step s).idx), g k :=
          (Finset.sum_subset himg hzero_off).symm
      _ = ∑ s ∈ Finset.range (stepCount K), g (step s).idx :=
          Finset.sum_image fun s₁ _ s₂ _ h ↦ hk_strict.injective h
      _ = ∑ s ∈ Finset.range (stepCount K),
            ∑ j : Fin (L (step s).idx), (step s).coeff j • x (step s).idx j :=
          Finset.sum_congr rfl fun s _ ↦ hg_step s
  have hprefix_bound : ∀ (K m : ℕ), m ≤ L K →
      ‖∑ j : Fin (L K) with j.1 < m, cBlock K j • x K j‖ ≤ B * ‖(step (stepCount K)).res‖ :=
    fun K m hm ↦ by
      by_cases hex : ∃ s : ℕ, (step s).idx = K
      · obtain ⟨s, hs_eq⟩ := hex
        have hs_count : s = stepCount K := by
          apply le_antisymm
          · by_contra hgt
            have hlt : stepCount K < s := _root_.Nat.lt_of_not_ge hgt
            have hk_lt : (step (stepCount K)).idx < K := (hk_strict hlt).trans_eq hs_eq
            have hspec : K ≤ (step (stepCount K)).idx := _root_.Nat.find_spec (hex_ge K)
            omega
          · exact not_lt.mp fun hlt ↦ (ne_of_lt ((hlt_iff_stepCount K s).mpr hlt)) hs_eq
        have haux : ∀ (s₀ : ℕ), (step s₀).idx = K →
            ‖∑ j : Fin (L K) with j.1 < m, cBlock K j • x K j‖ ≤ B * ‖(step s₀).res‖ := by
          rintro s₀ rfl
          have hcongr : (∑ j : Fin (L (step s₀).idx) with j.1 < m,
              cBlock (step s₀).idx j • x (step s₀).idx j) =
              ∑ j : Fin (L (step s₀).idx) with j.1 < m,
                (step s₀).coeff j • x (step s₀).idx j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hcBlock_step s₀ j]
          rw [hcongr]
          exact hpref_step s₀ m hm
        rw [← hs_count]
        exact haux s hs_eq
      · have hzero : (∑ j : Fin (L K) with j.1 < m, cBlock K j • x K j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hcBlock_notMem K hex j, zero_smul]
        rw [hzero, norm_zero]
        exact mul_nonneg hB (norm_nonneg _)
  refine ⟨d, ?_⟩
  have herr : ∀ N : ℕ,
      let K := ((Nat.blockEquiv L hL).symm N).1
      ‖(∑ n ∈ Finset.range N, d n • Nat.blockFlatten x hL n) - v‖ ≤
        (1 + B) * ‖v‖ * γ ^ stepCount K := fun N ↦ by
    dsimp only
    obtain ⟨_, hm_lt, hdecomp⟩ :=
      Nat.sum_range_eq_sum_blockOffset_add hL (fun n ↦ d n • Nat.blockFlatten x hL n) N
    set p := (Nat.blockEquiv L hL).symm N
    have hsimp_blk : ∀ (k : ℕ) (j : Fin (L k)),
        d (Nat.blockOffset L k + j.1) • Nat.blockFlatten x hL (Nat.blockOffset L k + j.1) =
          cBlock k j • x k j := fun k j ↦ by
      simp [d]
    have hsum_eq : ∑ n ∈ Finset.range N, d n • Nat.blockFlatten x hL n =
        (∑ k ∈ Finset.range p.1, ∑ j : Fin (L k), cBlock k j • x k j) +
          ∑ j : Fin (L p.1) with j.1 < p.2.1, cBlock p.1 j • x p.1 j := by
      rw [hdecomp]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hsimp_blk k j
      · exact Finset.sum_congr rfl fun j _ ↦ hsimp_blk p.1 j
    rw [norm_sub_rev, hsum_eq, hcompleted_blocks p.1, ← sub_sub, htele (stepCount p.1)]
    calc ‖(step (stepCount p.1)).res -
            ∑ j : Fin (L p.1) with j.1 < p.2.1, cBlock p.1 j • x p.1 j‖
        ≤ ‖(step (stepCount p.1)).res‖ +
            ‖∑ j : Fin (L p.1) with j.1 < p.2.1, cBlock p.1 j • x p.1 j‖ := norm_sub_le _ _
      _ ≤ ‖(step (stepCount p.1)).res‖ + B * ‖(step (stepCount p.1)).res‖ :=
          add_le_add le_rfl (hprefix_bound p.1 p.2.1 (_root_.Nat.le_of_lt hm_lt))
      _ = (1 + B) * ‖(step (stepCount p.1)).res‖ := by ring
      _ ≤ (1 + B) * (γ ^ stepCount p.1 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hres_pow (stepCount p.1)) (by linarith)
      _ = (1 + B) * ‖v‖ * γ ^ stepCount p.1 := by ring
  have htend_step : Tendsto (fun N ↦ stepCount ((Nat.blockEquiv L hL).symm N).1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    rcases eq_or_ne M 0 with rfl | hM
    · exact ⟨0, fun _ _ ↦ _root_.Nat.zero_le _⟩
    · obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_succ_of_ne_zero hM
      refine ⟨Nat.blockOffset L ((step m).idx + 1), fun N hN ↦ ?_⟩
      have hlt_off : Nat.blockOffset L ((step m).idx + 1) <
          Nat.blockOffset L (((Nat.blockEquiv L hL).symm N).1 + 1) :=
        _root_.Nat.lt_of_le_of_lt hN (Nat.lt_blockOffset_symm_fst_succ L hL N)
      have hk_lt : (step m).idx < ((Nat.blockEquiv L hL).symm N).1 := by
        by_contra hge
        have hle : ((Nat.blockEquiv L hL).symm N).1 + 1 ≤ (step m).idx + 1 := by omega
        exact (not_le_of_gt hlt_off) (Nat.blockOffset_mono L hle)
      exact _root_.Nat.succ_le_of_lt ((hlt_iff_stepCount _ m).mp hk_lt)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) herr ?_
  have hzero : Tendsto (fun N ↦ (1 + B) * ‖v‖ * γ ^ stepCount ((Nat.blockEquiv L hL).symm N).1)
      atTop (𝓝 ((1 + B) * ‖v‖ * 0)) :=
    tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp htend_step)
  simpa using hzero

/-- Double-block greedy telescoping block-approximation criterion: deduced directly from
`isRepresentingSystem_of_block_approx` with intermediate prefix constant `B₁ + B₂`. -/
theorem isRepresentingSystem_of_double_block_approx {M N : ℕ → ℕ}
    (hMN : {k : ℕ | 0 < M k * N k}.Infinite) (x : ∀ k, Fin (M k) → Fin (N k) → E)
    {γ B₁ B₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h_approx : ∀ (v : E) (K₀ : ℕ), ∃ k ≥ K₀, ∃ c : Fin (M k) → Fin (N k) → 𝕜,
      ‖v - ∑ l : Fin (M k), ∑ j : Fin (N k), c l j • x k l j‖ ≤ γ * ‖v‖ ∧
      (∀ m₁ ≤ M k, ‖∑ l : Fin (M k) with l.1 < m₁, ∑ j : Fin (N k), c l j • x k l j‖ ≤
        B₁ * ‖v‖) ∧
      (∀ (l : Fin (M k)) (m₂ : ℕ), m₂ ≤ N k →
        ‖∑ j : Fin (N k) with j.1 < m₂, c l j • x k l j‖ ≤ B₂ * ‖v‖)) :
    IsRepresentingSystem 𝕜 (Nat.doubleBlockFlatten x hMN) := by
  rw [Nat.doubleBlockFlatten_def]
  refine isRepresentingSystem_of_block_approx hMN
    (fun k q ↦ let p := (Nat.finLexProdEquiv (M k) (N k)).symm q; x k p.1 p.2)
    hγ0 hγ1 (add_nonneg hB₁ hB₂) fun v K₀ ↦ ?_
  obtain ⟨k, hk, c, hfull, hrow, hcol⟩ := h_approx v K₀
  let cHat : Fin (M k * N k) → 𝕜 := fun q ↦
    let p := (Nat.finLexProdEquiv (M k) (N k)).symm q
    c p.1 p.2
  have hfull_eq : (∑ q : Fin (M k * N k),
      cHat q • (let p := (Nat.finLexProdEquiv (M k) (N k)).symm q; x k p.1 p.2)) =
      ∑ l : Fin (M k), ∑ j : Fin (N k), c l j • x k l j :=
    Nat.sum_fin_mul_finLexProdEquiv_symm (M k) (N k) (fun l j ↦ c l j • x k l j)
  refine ⟨k, hk, cHat, ?_, fun m hm ↦ ?_⟩
  · rwa [hfull_eq]
  · rcases lt_or_eq_of_le hm with hlt | rfl
    · let q : Fin (M k * N k) := ⟨m, hlt⟩
      have hsub : (∑ r : Fin (M k * N k) with r.1 < m,
          cHat r • (let p := (Nat.finLexProdEquiv (M k) (N k)).symm r; x k p.1 p.2)) =
          (∑ l : Fin (M k) with l.1 < ((Nat.finLexProdEquiv (M k) (N k)).symm q).1.1,
            ∑ j : Fin (N k), c l j • x k l j) +
            ∑ j : Fin (N k) with j.1 < ((Nat.finLexProdEquiv (M k) (N k)).symm q).2.1,
              c ((Nat.finLexProdEquiv (M k) (N k)).symm q).1 j •
                x k ((Nat.finLexProdEquiv (M k) (N k)).symm q).1 j :=
        Nat.sum_fin_lt_finLexProdEquiv_symm (fun l j ↦ c l j • x k l j) q
      rw [hsub]
      set p₀ := (Nat.finLexProdEquiv (M k) (N k)).symm q
      calc ‖(∑ l : Fin (M k) with l.1 < p₀.1.1, ∑ j : Fin (N k), c l j • x k l j) +
              ∑ j : Fin (N k) with j.1 < p₀.2.1, c p₀.1 j • x k p₀.1 j‖
          ≤ ‖∑ l : Fin (M k) with l.1 < p₀.1.1, ∑ j : Fin (N k), c l j • x k l j‖ +
              ‖∑ j : Fin (N k) with j.1 < p₀.2.1, c p₀.1 j • x k p₀.1 j‖ := norm_add_le _ _
        _ ≤ B₁ * ‖v‖ + B₂ * ‖v‖ :=
            add_le_add (hrow p₀.1.1 (_root_.Nat.le_of_lt p₀.1.2))
              (hcol p₀.1 p₀.2.1 (_root_.Nat.le_of_lt p₀.2.2))
        _ = (B₁ + B₂) * ‖v‖ := by ring
    · have hall : (Finset.univ.filter fun r : Fin (M k * N k) ↦ r.1 < M k * N k) = Finset.univ :=
        Finset.filter_true_of_mem fun r _ ↦ r.2
      have hfilt : (Finset.univ.filter fun l : Fin (M k) ↦ l.1 < M k) = Finset.univ :=
        Finset.filter_true_of_mem fun l _ ↦ l.2
      rw [hall, hfull_eq, ← hfilt]
      calc ‖∑ l : Fin (M k) with l.1 < M k, ∑ j : Fin (N k), c l j • x k l j‖
          ≤ B₁ * ‖v‖ := hrow (M k) le_rfl
        _ ≤ B₁ * ‖v‖ + B₂ * ‖v‖ := le_add_of_nonneg_right (mul_nonneg hB₂ (norm_nonneg v))
        _ = (B₁ + B₂) * ‖v‖ := by ring

end GreedyBlockApprox

end PaperLib.NormedSpace
