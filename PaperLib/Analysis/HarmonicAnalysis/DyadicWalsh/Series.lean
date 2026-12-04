module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicWalsh.Characters
public import PaperLib.Analysis.SequenceSpace.WellOrderedSeries.OrderedSeries

/-!
# Multiple Walsh Series, Convergence Modes, $M$-Sets, and $U$-Sets

This module formalizes multiple numerical and Walsh–Paley series on the $d$-dimensional dyadic
Cantor group $G^d$, their rectangular and cubic partial sums, dyadic frequency blocks $B_k$, the
hierarchy of Pringsheim rectangular, $\lambda$-restricted, cubic, and sequential iterated
convergence modes, and the associated notions of null-series, sets of multiplicity ($M$-sets), and
sets of uniqueness ($U$-sets):

1. **Partial Sums and Dyadic Frequency Blocks**: numerical rectangular partial sums
   `rectPartialSum`, Walsh rectangular and cubic partial sums `walshRectPartialSum` and
   `walshCubicPartialSum` with continuity and rank-$k$ dyadic-cube constancy when $N_l \le 2^k$,
   and dyadic frequency blocks `dyadicFreqBlock` / `dyadicFreqBlockFinset` with exact cardinality
   $2^{kd}$, pairwise disjointness, and exclusion of $0$ for $d \ge 1$.
2. **Convergence Modes and Block-Supported Equivalence**: Pringsheim rectangular convergence
   `TendstoRect`, cubic convergence `TendstoCubic`, $\lambda$-restricted convergence
   `TendstoLambda`, and ordinary sequential iterated convergence `HasIteratedSumAux` /
   `HasIteratedSum` (defined via sequential 1D partial sums `HasSeqSum` rather than unconditional
   `HasSum`), together with limit uniqueness, linearity, the implication chain
   `TendstoRect → TendstoLambda → TendstoCubic`, the equivalence `TendstoLambda 1 ↔ TendstoCubic`
   for $d \ge 1$, the 1D collapse of all four modes, and the block-supported
   rectangular-to-iterated convergence theorem `hasIteratedSum_of_tendstoRect_of_block_support`
   along every coordinate permutation $\sigma \in S_d$.
3. **Null-Series, $M$-Sets, and $U$-Sets**: pointwise Walsh convergence predicates across all five
   modes, null-series predicates, realization predicates `RealizesWalsh*MSet`, multiplicity
   predicates `IsWalsh*MSet`, uniqueness predicates `IsWalsh*USet`, subset monotonicity,
   null-series bridge for Haar-null $M$-sets, and mode-hierarchy implications.

## Main declarations

- `PaperLib.MeasureTheory.rectPartialSum`, `PaperLib.MeasureTheory.walshRectPartialSum`,
  `PaperLib.MeasureTheory.walshCubicPartialSum`: numerical and Walsh rectangular/cubic partial sums.
- `PaperLib.MeasureTheory.dyadicFreqBlock`, `PaperLib.MeasureTheory.dyadicFreqBlockFinset`: $k$-th
  dyadic frequency block $B_k = \{n : 2^k \le n_l < 2^{k+1}\}$.
- `PaperLib.MeasureTheory.TendstoRect`, `PaperLib.MeasureTheory.TendstoCubic`,
  `PaperLib.MeasureTheory.TendstoLambda`, `PaperLib.MeasureTheory.HasIteratedSumAux`,
  `PaperLib.MeasureTheory.HasIteratedSum`: multidimensional series convergence modes.
- `PaperLib.MeasureTheory.hasIteratedSum_of_tendstoRect_of_block_support`: rectangular-to-iterated
  convergence along every $\sigma \in S_d$ for series supported on $\{n < K \mathbf{1}\} \cup
  \bigcup_k B_k$.
- `PaperLib.MeasureTheory.IsWalshRectMSet`, `PaperLib.MeasureTheory.IsWalshRectUSet`,
  `PaperLib.MeasureTheory.IsWalshLambdaMSet`, `PaperLib.MeasureTheory.IsWalshLambdaUSet`,
  `PaperLib.MeasureTheory.IsWalshCubicMSet`, `PaperLib.MeasureTheory.IsWalshCubicUSet`,
  `PaperLib.MeasureTheory.IsWalshIteratedMSet`, `PaperLib.MeasureTheory.IsWalshIteratedUSet`,
  `PaperLib.MeasureTheory.IsWalshAllIteratedMSet`, `PaperLib.MeasureTheory.IsWalshAllIteratedUSet`:
  sets of multiplicity and sets of uniqueness for multiple Walsh series.
## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Section 1: Partial Sums and Dyadic Frequency Blocks -/

section PartialSumsAndBlocks

/-- Rectangular partial sum $S_N(c) = \sum_{n_0 < N_0, \dots, n_{d-1} < N_{d-1}} c_n$ of a $d$-fold
complex series $c : (\mathrm{Fin}\,d \to \mathbb{N}) \to \mathbb{C}$. -/
def rectPartialSum (d : ℕ) (c : (Fin d → ℕ) → ℂ) (N : Fin d → ℕ) : ℂ :=
  ∑ n ∈ Fintype.piFinset (fun l : Fin d ↦ Finset.range (N l)), c n

/-- Definitional formula for `PaperLib.MeasureTheory.rectPartialSum`. -/
lemma rectPartialSum_def (d : ℕ) (c : (Fin d → ℕ) → ℂ) (N : Fin d → ℕ) :
    rectPartialSum d c N = ∑ n ∈ Fintype.piFinset (fun l : Fin d ↦ Finset.range (N l)), c n := by
  rfl

/-- Rectangular partial sum $S_N(g) = \sum_{n < N} a_n W_n(g)$ of a multiple Walsh series with
coefficients $a : (\mathrm{Fin}\,d \to \mathbb{N}) \to \mathbb{C}$. -/
def walshRectPartialSum (d : ℕ) (a : (Fin d → ℕ) → ℂ) (N : Fin d → ℕ)
    (g : Fin d → DyadicGroup) : ℂ :=
  rectPartialSum d (fun n ↦ a n * walshPaleyMulti d n g) N

/-- Definitional formula for `PaperLib.MeasureTheory.walshRectPartialSum`. -/
lemma walshRectPartialSum_def (d : ℕ) (a : (Fin d → ℕ) → ℂ) (N : Fin d → ℕ)
    (g : Fin d → DyadicGroup) :
    walshRectPartialSum d a N g = rectPartialSum d (fun n ↦ a n * walshPaleyMulti d n g) N := by rfl

/-- Cubic partial sum $S_N(g) = S_{(N, \dots, N)}(g)$ of a multiple Walsh series. -/
def walshCubicPartialSum (d : ℕ) (a : (Fin d → ℕ) → ℂ) (N : ℕ) (g : Fin d → DyadicGroup) : ℂ :=
  walshRectPartialSum d a (fun _ ↦ N) g

/-- Definitional formula for `PaperLib.MeasureTheory.walshCubicPartialSum`. -/
lemma walshCubicPartialSum_def (d : ℕ) (a : (Fin d → ℕ) → ℂ) (N : ℕ)
    (g : Fin d → DyadicGroup) :
    walshCubicPartialSum d a N g = walshRectPartialSum d a (fun _ ↦ N) g := by rfl

/-- At $N = 0$, `walshCubicPartialSum d a 0 g` equals $0$ when $d \ge 1$. -/
@[simp, grind =]
lemma walshCubicPartialSum_zero {d : ℕ} [NeZero d] (a : (Fin d → ℕ) → ℂ)
    (g : Fin d → DyadicGroup) :
    walshCubicPartialSum d a 0 g = 0 := by
  have hemp : Fintype.piFinset (fun _ : Fin d ↦ Finset.range 0) = ∅ := by
    ext n
    simp only [Fintype.mem_piFinset, Finset.mem_range, not_lt_zero, Finset.notMem_empty, iff_false,
      not_forall]
    exact ⟨⟨0, NeZero.pos d⟩, not_false⟩
  rw [walshCubicPartialSum_def, walshRectPartialSum_def, rectPartialSum_def, hemp,
    Finset.sum_empty]

private lemma continuous_sum_finset_series {X α R : Type*} [TopologicalSpace X] [AddCommMonoid R]
    [TopologicalSpace R] [ContinuousAdd R] (s : Finset α) (f : α → X → R)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `walshRectPartialSum d a N : (Fin d → DyadicGroup) → ℂ`. -/
@[fun_prop]
theorem continuous_walshRectPartialSum (d : ℕ) (a : (Fin d → ℕ) → ℂ) (N : Fin d → ℕ) :
    Continuous (walshRectPartialSum d a N) := by
  unfold walshRectPartialSum rectPartialSum
  exact continuous_sum_finset_series _ _ fun n _ ↦
    continuous_const.mul (continuous_walshPaleyMulti d n)

/-- Continuity of `walshCubicPartialSum d a N : (Fin d → DyadicGroup) → ℂ`. -/
@[fun_prop]
theorem continuous_walshCubicPartialSum (d : ℕ) (a : (Fin d → ℕ) → ℂ) (N : ℕ) :
    Continuous (walshCubicPartialSum d a N) :=
  continuous_walshRectPartialSum d a (fun _ ↦ N)

/-- Constancy of `walshRectPartialSum d a N` on any rank-$k$ dyadic cube when $N_l \le 2^k$ for
all $l$. -/
theorem walshRectPartialSum_eq_of_mem {d k : ℕ} {a : (Fin d → ℕ) → ℂ} {N m : Fin d → ℕ}
    (hN : ∀ l, N l ≤ 2 ^ k) {g₁ g₂ : Fin d → DyadicGroup}
    (hg₁ : g₁ ∈ dyadicGroupCube d k m) (hg₂ : g₂ ∈ dyadicGroupCube d k m) :
    walshRectPartialSum d a N g₁ = walshRectPartialSum d a N g₂ := by
  rw [walshRectPartialSum_def, walshRectPartialSum_def, rectPartialSum_def, rectPartialSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : ∀ l, n l < 2 ^ k := fun l ↦
    (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn) l)).trans_le (hN l)
  rw [walshPaleyMulti_eq_walshMatrix_of_mem hn_lt hg₁,
    walshPaleyMulti_eq_walshMatrix_of_mem hn_lt hg₂]

/-- Constancy of `walshCubicPartialSum d a N` on any rank-$k$ dyadic cube when $N \le 2^k$. -/
theorem walshCubicPartialSum_eq_of_mem {d k N : ℕ} {a : (Fin d → ℕ) → ℂ} {m : Fin d → ℕ}
    (hN : N ≤ 2 ^ k) {g₁ g₂ : Fin d → DyadicGroup}
    (hg₁ : g₁ ∈ dyadicGroupCube d k m) (hg₂ : g₂ ∈ dyadicGroupCube d k m) :
    walshCubicPartialSum d a N g₁ = walshCubicPartialSum d a N g₂ :=
  walshRectPartialSum_eq_of_mem (fun _ ↦ hN) hg₁ hg₂

/-- Explicit matrix formula for `walshRectPartialSum d a N g` on $\Delta(k, m)$ when
$N_l \le 2^k$. -/
theorem walshRectPartialSum_eq_sum_walshMatrix_of_mem {d k : ℕ} {a : (Fin d → ℕ) → ℂ}
    {N m : Fin d → ℕ} (hN : ∀ l, N l ≤ 2 ^ k) {g : Fin d → DyadicGroup}
    (hg : g ∈ dyadicGroupCube d k m) :
    walshRectPartialSum d a N g =
      ∑ n ∈ Fintype.piFinset (fun l : Fin d ↦ Finset.range (N l)),
        a n * walshMatrix d k n m := by
  rw [walshRectPartialSum_def, rectPartialSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : ∀ l, n l < 2 ^ k := fun l ↦
    (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn) l)).trans_le (hN l)
  rw [walshPaleyMulti_eq_walshMatrix_of_mem hn_lt hg]

/-- The $k$-th dyadic frequency block
$B_k = \{n \in \mathbb{N}^d : \forall l,\, 2^k \le n_l < 2^{k+1}\}$. -/
def dyadicFreqBlock (d k : ℕ) : Set (Fin d → ℕ) :=
  {n | ∀ l : Fin d, 2 ^ k ≤ n l ∧ n l < 2 ^ (k + 1)}

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicFreqBlock`. -/
lemma dyadicFreqBlock_def (d k : ℕ) :
    dyadicFreqBlock d k = {n | ∀ l : Fin d, 2 ^ k ≤ n l ∧ n l < 2 ^ (k + 1)} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.dyadicFreqBlock`. -/
@[grind =]
lemma mem_dyadicFreqBlock {d k : ℕ} {n : Fin d → ℕ} :
    n ∈ dyadicFreqBlock d k ↔ ∀ l : Fin d, 2 ^ k ≤ n l ∧ n l < 2 ^ (k + 1) := Iff.rfl

/-- Finite-set version of the $k$-th dyadic frequency block $B_k$. -/
def dyadicFreqBlockFinset (d k : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicFreqBlockFinset`. -/
lemma dyadicFreqBlockFinset_def (d k : ℕ) :
    dyadicFreqBlockFinset d k =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by rfl

/-- Coercion bridge `(dyadicFreqBlockFinset d k : Set (Fin d → ℕ)) = dyadicFreqBlock d k`. -/
@[simp, grind =]
theorem coe_dyadicFreqBlockFinset (d k : ℕ) :
    (dyadicFreqBlockFinset d k : Set (Fin d → ℕ)) = dyadicFreqBlock d k := by
  ext n; simp [dyadicFreqBlockFinset_def, mem_dyadicFreqBlock]

/-- Membership bridge `n ∈ dyadicFreqBlockFinset d k ↔ n ∈ dyadicFreqBlock d k`. -/
@[simp, grind =]
lemma mem_dyadicFreqBlockFinset {d k : ℕ} {n : Fin d → ℕ} :
    n ∈ dyadicFreqBlockFinset d k ↔ n ∈ dyadicFreqBlock d k := by
  rw [← Finset.mem_coe, coe_dyadicFreqBlockFinset]

/-- Cardinality of `dyadicFreqBlockFinset d k` equals $2^{kd}$. -/
@[simp, grind =]
theorem card_dyadicFreqBlockFinset (d k : ℕ) :
    (dyadicFreqBlockFinset d k).card = 2 ^ (k * d) := by
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ']; omega
  rw [dyadicFreqBlockFinset_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.card_Ico, hsub, ← pow_mul]

/-- For $d \ge 1$ (`[NeZero d]`), the dyadic frequency blocks `dyadicFreqBlock d k` are pairwise
disjoint across $k \in \mathbb{N}$. -/
theorem pairwise_disjoint_dyadicFreqBlock (d : ℕ) [NeZero d] :
    Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (dyadicFreqBlock d k₁) (dyadicFreqBlock d k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro n hn₁ hn₂
  let l₀ : Fin d := ⟨0, NeZero.pos d⟩
  obtain ⟨hlo₁, hhi₁⟩ := hn₁ l₀
  obtain ⟨hlo₂, hhi₂⟩ := hn₂ l₀
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right two_pos hlt
    omega
  · have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right two_pos hgt
    omega

/-- For $d \ge 1$ (`[NeZero d]`), the zero multi-index never belongs to `dyadicFreqBlock d k`. -/
theorem zero_notMem_dyadicFreqBlock (d k : ℕ) [NeZero d] :
    (0 : Fin d → ℕ) ∉ dyadicFreqBlock d k := by
  intro h
  have ⟨hlo, _⟩ := h ⟨0, NeZero.pos d⟩
  have hpos : 0 < 2 ^ k := by positivity
  simp only [Pi.zero_apply] at hlo
  omega

end PartialSumsAndBlocks

/-! ### Section 2: Convergence Modes and Block-Supported Equivalence -/

section ConvergenceModes

/-- Pringsheim rectangular convergence of a multi-indexed family
$S_{\mathrm{fn}} : \mathbb{N}^d \to \mathbb{C}$ to $S \in \mathbb{C}$ along the product filter
`Filter.pi (fun _ ↦ Filter.atTop)`. -/
def TendstoRect {d : ℕ} (S_fn : (Fin d → ℕ) → ℂ) (S : ℂ) : Prop :=
  Filter.Tendsto S_fn (Filter.pi fun _ : Fin d ↦ Filter.atTop) (𝓝 S)

/-- Definitional formula for `PaperLib.MeasureTheory.TendstoRect`. -/
lemma tendstoRect_def {d : ℕ} (S_fn : (Fin d → ℕ) → ℂ) (S : ℂ) :
    TendstoRect S_fn S ↔ Filter.Tendsto S_fn (Filter.pi fun _ : Fin d ↦ Filter.atTop) (𝓝 S) :=
  Iff.rfl

/-- $\varepsilon$-$M$ characterization of Pringsheim rectangular convergence `TendstoRect`. -/
theorem tendstoRect_iff_forall_eps {d : ℕ} (S_fn : (Fin d → ℕ) → ℂ) (S : ℂ) :
    TendstoRect S_fn S ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ N : Fin d → ℕ, (∀ l, M ≤ N l) → ‖S_fn N - S‖ < ε := by
  rw [tendstoRect_def, Metric.tendsto_nhds]
  refine forall₂_congr fun ε hε ↦ ?_
  rw [Filter.Eventually, Filter.mem_pi']
  constructor
  · rintro ⟨I, t, ht, hsub⟩
    have hM : ∀ l : Fin d, ∃ M : ℕ, Set.Ici M ⊆ t l := fun l ↦ Filter.mem_atTop_sets.mp (ht l)
    choose M hM_sub using hM
    refine ⟨I.sup M, fun N hN ↦ ?_⟩
    have hmem : N ∈ (I : Set (Fin d)).pi t := fun l hl ↦
      hM_sub l (le_trans (Finset.le_sup hl) (hN l))
    simpa [dist_eq_norm] using hsub hmem
  · rintro ⟨M, hM⟩
    refine ⟨Finset.univ, fun _ ↦ Set.Ici M, fun _ ↦ Filter.mem_atTop M, fun N hN ↦ ?_⟩
    simpa [dist_eq_norm] using hM N fun l ↦ hN l (Finset.mem_coe.mpr (Finset.mem_univ l))

/-- Uniqueness of Pringsheim rectangular limits (valid for all $d \in \mathbb{N}$, including
$d = 0$). -/
theorem TendstoRect.unique {d : ℕ} {S_fn : (Fin d → ℕ) → ℂ} {S₁ S₂ : ℂ}
    (h₁ : TendstoRect S_fn S₁) (h₂ : TendstoRect S_fn S₂) : S₁ = S₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Linearity of `TendstoRect` under addition. -/
theorem TendstoRect.add {d : ℕ} {F G : (Fin d → ℕ) → ℂ} {S₁ S₂ : ℂ}
    (h₁ : TendstoRect F S₁) (h₂ : TendstoRect G S₂) :
    TendstoRect (fun N ↦ F N + G N) (S₁ + S₂) :=
  Filter.Tendsto.add h₁ h₂

/-- Linearity of `TendstoRect` under subtraction. -/
theorem TendstoRect.sub {d : ℕ} {F G : (Fin d → ℕ) → ℂ} {S₁ S₂ : ℂ}
    (h₁ : TendstoRect F S₁) (h₂ : TendstoRect G S₂) :
    TendstoRect (fun N ↦ F N - G N) (S₁ - S₂) :=
  Filter.Tendsto.sub h₁ h₂

/-- Linearity of `TendstoRect` under scalar multiplication. -/
theorem TendstoRect.const_mul {d : ℕ} {F : (Fin d → ℕ) → ℂ} {S : ℂ} (c : ℂ)
    (h : TendstoRect F S) :
    TendstoRect (fun N ↦ c * F N) (c * S) :=
  Filter.Tendsto.const_mul c h

/-- Cubic convergence of $S_{\mathrm{fn}} : \mathbb{N}^d \to \mathbb{C}$ to $S \in \mathbb{C}$ along
diagonal indices $N \mapsto (N, \dots, N)$. -/
def TendstoCubic {d : ℕ} (S_fn : (Fin d → ℕ) → ℂ) (S : ℂ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ S_fn (fun _ ↦ N)) Filter.atTop (𝓝 S)

/-- Definitional formula for `PaperLib.MeasureTheory.TendstoCubic`. -/
lemma tendstoCubic_def {d : ℕ} (S_fn : (Fin d → ℕ) → ℂ) (S : ℂ) :
    TendstoCubic S_fn S ↔ Filter.Tendsto (fun N : ℕ ↦ S_fn (fun _ ↦ N)) Filter.atTop (𝓝 S) :=
  Iff.rfl

/-- Uniqueness of cubic limits. -/
theorem TendstoCubic.unique {d : ℕ} {S_fn : (Fin d → ℕ) → ℂ} {S₁ S₂ : ℂ}
    (h₁ : TendstoCubic S_fn S₁) (h₂ : TendstoCubic S_fn S₂) : S₁ = S₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Linearity of `TendstoCubic` under addition. -/
theorem TendstoCubic.add {d : ℕ} {F G : (Fin d → ℕ) → ℂ} {S₁ S₂ : ℂ}
    (h₁ : TendstoCubic F S₁) (h₂ : TendstoCubic G S₂) :
    TendstoCubic (fun N ↦ F N + G N) (S₁ + S₂) :=
  Filter.Tendsto.add h₁ h₂

/-- Linearity of `TendstoCubic` under subtraction. -/
theorem TendstoCubic.sub {d : ℕ} {F G : (Fin d → ℕ) → ℂ} {S₁ S₂ : ℂ}
    (h₁ : TendstoCubic F S₁) (h₂ : TendstoCubic G S₂) :
    TendstoCubic (fun N ↦ F N - G N) (S₁ - S₂) :=
  Filter.Tendsto.sub h₁ h₂

/-- Linearity of `TendstoCubic` under scalar multiplication. -/
theorem TendstoCubic.const_mul {d : ℕ} {F : (Fin d → ℕ) → ℂ} {S : ℂ} (c : ℂ)
    (h : TendstoCubic F S) :
    TendstoCubic (fun N ↦ c * F N) (c * S) :=
  Filter.Tendsto.const_mul c h

/-- $\lambda$-restricted convergence of $S_{\mathrm{fn}} : \mathbb{N}^d \to \mathbb{C}$ to
$S \in \mathbb{C}$: for every $\varepsilon > 0$ there exists $M \in \mathbb{N}$ such that
$\|S_{\mathrm{fn}}(N) - S\| < \varepsilon$ whenever $N_l \ge M$, $N_l \ge 1$, and
$N_j / N_k \le \lambda$ for all coordinates $j, k$. -/
def TendstoLambda {d : ℕ} (lam : ℝ) (S_fn : (Fin d → ℕ) → ℂ) (S : ℂ) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ N : Fin d → ℕ,
    (∀ l, M ≤ N l) → (∀ l, 1 ≤ N l) → (∀ j k : Fin d, (N j : ℝ) / (N k : ℝ) ≤ lam) →
      ‖S_fn N - S‖ < ε

/-- Definitional formula for `PaperLib.MeasureTheory.TendstoLambda`. -/
lemma tendstoLambda_def {d : ℕ} (lam : ℝ) (S_fn : (Fin d → ℕ) → ℂ) (S : ℂ) :
    TendstoLambda lam S_fn S ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ N : Fin d → ℕ,
        (∀ l, M ≤ N l) → (∀ l, 1 ≤ N l) → (∀ j k : Fin d, (N j : ℝ) / (N k : ℝ) ≤ lam) →
          ‖S_fn N - S‖ < ε :=
  Iff.rfl

/-- Pringsheim rectangular convergence implies $\lambda$-restricted convergence for every real
parameter $\lambda$. -/
theorem TendstoRect.tendstoLambda {d : ℕ} {S_fn : (Fin d → ℕ) → ℂ} {S : ℂ}
    (h : TendstoRect S_fn S) (lam : ℝ) : TendstoLambda lam S_fn S := by
  intro ε hε
  obtain ⟨M, hM⟩ := (tendstoRect_iff_forall_eps S_fn S).mp h ε hε
  exact ⟨M, fun N hNM _ _ ↦ hM N hNM⟩

/-- Monotonicity of $\lambda$-restricted convergence: if $\lambda_1 \le \lambda_2$, then
$\lambda_2$-convergence implies $\lambda_1$-convergence. -/
theorem TendstoLambda.mono {d : ℕ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {S_fn : (Fin d → ℕ) → ℂ} {S : ℂ} (h : TendstoLambda lam₂ S_fn S) :
    TendstoLambda lam₁ S_fn S := by
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  exact ⟨M, fun N hNM hN1 hratio ↦ hM N hNM hN1 fun j k ↦ (hratio j k).trans hlam⟩

/-- For $\lambda \ge 1$, $\lambda$-restricted convergence implies cubic convergence. -/
theorem TendstoLambda.tendstoCubic {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    {S_fn : (Fin d → ℕ) → ℂ} {S : ℂ} (h : TendstoLambda lam S_fn S) :
    TendstoCubic S_fn S := by
  rw [tendstoCubic_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨max M 1, fun N hN ↦ ?_⟩
  have hNM : M ≤ N := (le_max_left M 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right M 1).trans hN
  have hpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt := hM (fun _ ↦ N) (fun _ ↦ hNM) (fun _ ↦ hN1) fun _ _ ↦ by
    rw [div_self hpos]; exact hlam
  simpa [dist_eq_norm] using hlt

/-- Pringsheim rectangular convergence implies cubic convergence. -/
theorem TendstoRect.tendstoCubic {d : ℕ} {S_fn : (Fin d → ℕ) → ℂ} {S : ℂ}
    (h : TendstoRect S_fn S) : TendstoCubic S_fn S :=
  (h.tendstoLambda 1).tendstoCubic le_rfl

/-- Uniqueness of $\lambda$-restricted limits for $\lambda \ge 1$. -/
theorem TendstoLambda.unique {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    {S_fn : (Fin d → ℕ) → ℂ} {S₁ S₂ : ℂ}
    (h₁ : TendstoLambda lam S_fn S₁) (h₂ : TendstoLambda lam S_fn S₂) : S₁ = S₂ :=
  (h₁.tendstoCubic hlam).unique (h₂.tendstoCubic hlam)

/-- For $d \ge 1$ (`[NeZero d]`), $1$-restricted convergence is equivalent to cubic convergence. -/
theorem tendstoLambda_one_iff_tendstoCubic {d : ℕ} [NeZero d] (S_fn : (Fin d → ℕ) → ℂ) (S : ℂ) :
    TendstoLambda 1 S_fn S ↔ TendstoCubic S_fn S := by
  refine ⟨fun h ↦ h.tendstoCubic le_rfl, fun h ε hε ↦ ?_⟩
  rw [tendstoCubic_def, Metric.tendsto_atTop] at h
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨max M 1, fun N hNM hN1 hratio ↦ ?_⟩
  let l₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hconst : N = fun _ ↦ N l₀ := funext fun l ↦ by
    have hpos_l₀ : (0 : ℝ) < (N l₀ : ℝ) := Nat.cast_pos.mpr (hN1 l₀)
    have hpos_l : (0 : ℝ) < (N l : ℝ) := Nat.cast_pos.mpr (hN1 l)
    have hle1 : (N l : ℝ) ≤ (N l₀ : ℝ) := by
      have := (div_le_iff₀ hpos_l₀).mp (hratio l l₀); linarith
    have hle2 : (N l₀ : ℝ) ≤ (N l : ℝ) := by
      have := (div_le_iff₀ hpos_l).mp (hratio l₀ l); linarith
    exact Nat.cast_injective (le_antisymm hle1 hle2)
  rw [hconst]
  have hNl₀ : M ≤ N l₀ := (le_max_left M 1).trans (hNM l₀)
  simpa [dist_eq_norm] using hM (N l₀) hNl₀

/-- Finite-support evaluation for `HasSeqSum`: if $b_n = 0$ for all $n \ge B$, then
`HasSeqSum b (∑ n ∈ Finset.range B, b n)`. -/
private lemma hasSeqSum_of_finite_support {b : ℕ → ℂ} (B : ℕ) (hb : ∀ n, B ≤ n → b n = 0) :
    HasSeqSum b (∑ n ∈ Finset.range B, b n) := by
  rw [hasSeqSum_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop B] with N hN
  rw [seqPartialSum_def]
  exact Finset.sum_subset (Finset.range_mono hN) fun n _ hnot ↦
    hb n (not_lt.mp (mt Finset.mem_range.mpr hnot))

/-- Recursive $m$-fold sequential iterated sum
$\sum_{k_0 = 0}^{\infty} \bigl(\sum_{k_1 = 0}^{\infty} \cdots c(k_0, \dots, k_{m-1})\bigr) = S$,
using sequential 1D convergence `HasSeqSum` (rather than unconditional `HasSum`). -/
@[expose]
def HasIteratedSumAux : {m : ℕ} → ((Fin m → ℕ) → ℂ) → ℂ → Prop
  | 0, c, S => c Fin.elim0 = S
  | _ + 1, c, S =>
      ∃ f : ℕ → ℂ, (∀ k : ℕ, HasIteratedSumAux (fun tail ↦ c (Fin.cons k tail)) (f k)) ∧
        HasSeqSum f S

/-- Sequential iterated sum of a $d$-fold series $c$ along a coordinate permutation
$\sigma \in S_d$: coordinate $\sigma(0)$ is the outermost sum and $\sigma(d - 1)$ is the innermost
sum. -/
def HasIteratedSum {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : (Fin d → ℕ) → ℂ) (S : ℂ) : Prop :=
  HasIteratedSumAux (fun m : Fin d → ℕ ↦ c (m ∘ σ.symm)) S

/-- Definitional formula for `PaperLib.MeasureTheory.HasIteratedSum`. -/
lemma hasIteratedSum_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (c : (Fin d → ℕ) → ℂ) (S : ℂ) :
    HasIteratedSum σ c S ↔ HasIteratedSumAux (fun m : Fin d → ℕ ↦ c (m ∘ σ.symm)) S := Iff.rfl

/-- Uniqueness of recursive $m$-fold iterated sums `HasIteratedSumAux`. -/
theorem HasIteratedSumAux.unique :
    ∀ {m : ℕ} {c : (Fin m → ℕ) → ℂ} {S₁ S₂ : ℂ},
      HasIteratedSumAux c S₁ → HasIteratedSumAux c S₂ → S₁ = S₂
  | 0, _, _, _, h₁, h₂ => h₁.symm.trans h₂
  | _ + 1, _, _, _, ⟨f₁, hf₁, hs₁⟩, ⟨f₂, hf₂, hs₂⟩ => by
    have hfeq : f₁ = f₂ := funext fun k ↦ HasIteratedSumAux.unique (hf₁ k) (hf₂ k)
    subst hfeq
    exact hs₁.unique hs₂

/-- Uniqueness of sequential iterated sums `HasIteratedSum` along any permutation $\sigma$. -/
theorem HasIteratedSum.unique {d : ℕ} {σ : Equiv.Perm (Fin d)} {c : (Fin d → ℕ) → ℂ}
    {S₁ S₂ : ℂ} (h₁ : HasIteratedSum σ c S₁) (h₂ : HasIteratedSum σ c S₂) : S₁ = S₂ :=
  HasIteratedSumAux.unique h₁ h₂

/-- Finite-support evaluation for `HasIteratedSumAux`: if $c(m) = 0$ whenever some coordinate
satisfies $B \le m_u$, then `HasIteratedSumAux c` evaluates to the box sum over
$\{0, \dots, B - 1\}^m$. -/
theorem hasIteratedSumAux_of_finite_support :
    ∀ {m : ℕ} {c : (Fin m → ℕ) → ℂ} (B : ℕ),
      (∀ u_vec : Fin m → ℕ, (∃ u : Fin m, B ≤ u_vec u) → c u_vec = 0) →
      HasIteratedSumAux c (∑ u_vec ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range B), c u_vec)
  | 0, c, B, _ => by
    have huniq : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range B) = {Fin.elim0} := by
      ext x
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim x Fin.elim0, fun _ i ↦ i.elim0⟩
    rw [HasIteratedSumAux, huniq, Finset.sum_singleton]
  | m + 1, c, B, hsupp => by
    let f : ℕ → ℂ := fun k ↦
      ∑ tail ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range B), c (Fin.cons k tail)
    refine ⟨f, fun k ↦ ?_, ?_⟩
    · exact hasIteratedSumAux_of_finite_support B fun tail ⟨u, hu⟩ ↦
        hsupp (Fin.cons k tail) ⟨u.succ, by simpa using hu⟩
    · have hf_supp : ∀ k, B ≤ k → f k = 0 := fun k hk ↦
        Finset.sum_eq_zero fun tail _ ↦
          hsupp (Fin.cons k tail) ⟨0, by simpa using hk⟩
      have hsum_eq : ∑ k ∈ Finset.range B, f k =
          ∑ u_vec ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ Finset.range B), c u_vec := by
        let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
          { toFun := fun p ↦ Fin.cons p.1 p.2
            invFun := fun v ↦ (v 0, Fin.tail v)
            left_inv := fun ⟨k, tail⟩ ↦ by simp
            right_inv := fun v ↦ Fin.cons_self_tail v }
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ ↦ e p) ?_ ?_ ?_ ?_
        · rintro ⟨k, tail⟩ hp
          rw [Finset.mem_product] at hp
          rw [Fintype.mem_piFinset]
          refine Fin.cases ?_ (fun u ↦ ?_)
          · simpa [e] using hp.1
          · simpa [e] using Fintype.mem_piFinset.mp hp.2 u
        · rintro ⟨k₁, t₁⟩ _ ⟨k₂, t₂⟩ _ heq
          exact e.injective heq
        · intro v hv
          refine ⟨(v 0, Fin.tail v), ?_, Fin.cons_self_tail v⟩
          rw [Finset.mem_product]
          exact ⟨Fintype.mem_piFinset.mp hv 0,
            Fintype.mem_piFinset.mpr fun u ↦ Fintype.mem_piFinset.mp hv u.succ⟩
        · rintro ⟨k, tail⟩ _; rfl
      rw [← hsum_eq]
      exact hasSeqSum_of_finite_support B hf_supp

private lemma rectPartialSum_one_dim (c : (Fin 1 → ℕ) → ℂ) (N : Fin 1 → ℕ) :
    rectPartialSum 1 c N = seqPartialSum (fun n ↦ c (fun _ ↦ n)) (N 0) := by
  rw [rectPartialSum_def, seqPartialSum_def]
  refine Finset.sum_bij (fun v _ ↦ v 0) ?_ ?_ ?_ ?_
  · intro v hv; exact Fintype.mem_piFinset.mp hv 0
  · intro v₁ _ v₂ _ heq; ext i; rw [Subsingleton.elim i 0, heq]
  · intro n hn
    refine ⟨fun _ ↦ n, Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
    rw [Subsingleton.elim i 0]; exact hn
  · intro v _; congr 1; ext i; rw [Subsingleton.elim i 0]

/-- In dimension $d = 1$, rectangular, $\lambda$-restricted ($\lambda \ge 1$), cubic, and iterated
convergence of partial sums all coincide with 1D sequential series convergence `HasSeqSum`. -/
theorem tendstoRect_one_dim_iff {c : (Fin 1 → ℕ) → ℂ} {S : ℂ} :
    TendstoRect (rectPartialSum 1 c) S ↔ HasSeqSum (fun n ↦ c (fun _ ↦ n)) S := by
  have hsum : ∀ N : Fin 1 → ℕ, rectPartialSum 1 c N =
      seqPartialSum (fun n ↦ c (fun _ ↦ n)) (N 0) := rectPartialSum_one_dim c
  rw [tendstoRect_iff_forall_eps, hasSeqSum_def, Metric.tendsto_atTop]
  refine forall₂_congr fun ε _hε ↦ ?_
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun N hN ↦ ?_⟩
    simpa [dist_eq_norm, hsum] using hM (fun _ ↦ N) fun _ ↦ hN
  · rintro ⟨M, hM⟩
    refine ⟨M, fun N hN ↦ ?_⟩
    simpa [dist_eq_norm, hsum] using hM (N 0) (hN 0)

/-- In dimension $d = 1$, cubic convergence of rectangular partial sums coincides with 1D
sequential series convergence `HasSeqSum`. -/
theorem tendstoCubic_one_dim_iff {c : (Fin 1 → ℕ) → ℂ} {S : ℂ} :
    TendstoCubic (rectPartialSum 1 c) S ↔ HasSeqSum (fun n ↦ c (fun _ ↦ n)) S := by
  simp only [tendstoCubic_def, hasSeqSum_def, rectPartialSum_one_dim]

/-- In dimension $d = 1$, $\lambda$-restricted convergence ($\lambda \ge 1$) of rectangular partial
sums coincides with 1D sequential series convergence `HasSeqSum`. -/
theorem tendstoLambda_one_dim_iff {lam : ℝ} (hlam : 1 ≤ lam) {c : (Fin 1 → ℕ) → ℂ} {S : ℂ} :
    TendstoLambda lam (rectPartialSum 1 c) S ↔ HasSeqSum (fun n ↦ c (fun _ ↦ n)) S :=
  ⟨fun h ↦ tendstoCubic_one_dim_iff.mp (h.tendstoCubic hlam),
    fun h ↦ (tendstoRect_one_dim_iff.mpr h).tendstoLambda lam⟩

/-- In dimension $d = 1$, sequential iterated convergence along any $\sigma \in S_1$ coincides
with 1D sequential series convergence `HasSeqSum`. -/
theorem hasIteratedSum_one_dim_iff (σ : Equiv.Perm (Fin 1)) {c : (Fin 1 → ℕ) → ℂ} {S : ℂ} :
    HasIteratedSum σ c S ↔ HasSeqSum (fun n ↦ c (fun _ ↦ n)) S := by
  have harg : ∀ k : ℕ, (Fin.cons k Fin.elim0 ∘ σ.symm) = fun _ : Fin 1 ↦ k := fun k ↦ by
    ext i
    rw [Function.comp_apply, Subsingleton.elim (σ.symm i) 0, Fin.cons_zero]
  rw [hasIteratedSum_def, HasIteratedSumAux]
  constructor
  · rintro ⟨f, hf, hsum⟩
    have hfeq : f = fun n ↦ c (fun _ ↦ n) := funext fun k ↦ by
      have hk := hf k
      rw [HasIteratedSumAux, harg k] at hk
      exact hk.symm
    rwa [← hfeq]
  · intro hsum
    refine ⟨fun n ↦ c (fun _ ↦ n), fun k ↦ ?_, hsum⟩
    rw [HasIteratedSumAux, harg k]

/-- **Block-Supported Rectangular-to-Iterated Convergence Theorem**: for $d \ge 1$ (`[NeZero d]`),
if $c : \mathbb{N}^d \to \mathbb{C}$ vanishes outside
$\Omega_K = \{n : \forall l,\, n_l < K\} \cup \bigcup_{k \in \mathbb{N}} B_k$ and its rectangular
partial sums converge in Pringsheim's sense to $S$, then $c$ converges iteratively to $S$ along
**every** coordinate permutation $\sigma \in S_d$. -/
theorem hasIteratedSum_of_tendstoRect_of_block_support {d : ℕ} [NeZero d]
    {c : (Fin d → ℕ) → ℂ} {S : ℂ}
    (hsupp : ∃ K : ℕ, ∀ n : Fin d → ℕ, c n ≠ 0 →
      (∀ l, n l < K) ∨ ∃ k : ℕ, n ∈ dyadicFreqBlock d k)
    (hrect : TendstoRect (rectPartialSum d c) S) (σ : Equiv.Perm (Fin d)) :
    HasIteratedSum σ c S := by
  obtain ⟨K, hK⟩ := hsupp
  obtain ⟨m, hd⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  subst hd
  rw [hasIteratedSum_def]
  let c' : (Fin (m + 1) → ℕ) → ℂ := fun v ↦ c (v ∘ σ.symm)
  let L : ℕ → ℕ := fun u₀ ↦ max K (2 * (u₀ + 1))
  have hbound : ∀ u₀ : ℕ, ∀ tail : Fin m → ℕ,
      (∃ j : Fin m, L u₀ ≤ tail j) → c' (Fin.cons u₀ tail) = 0 := by
    intro u₀ tail ⟨j, hj⟩
    by_contra hne
    have hmem := hK (Fin.cons u₀ tail ∘ σ.symm) hne
    have hcoord0 : (Fin.cons u₀ tail ∘ σ.symm) (σ 0) = u₀ := by simp
    have hcoordj : (Fin.cons u₀ tail ∘ σ.symm) (σ j.succ) = tail j := by simp
    rcases hmem with hlow | ⟨k, hblk⟩
    · have hlt := hlow (σ j.succ)
      rw [hcoordj] at hlt
      have : K ≤ L u₀ := le_max_left _ _
      omega
    · have ⟨hlo0, _⟩ := hblk (σ 0)
      have ⟨_, hhij⟩ := hblk (σ j.succ)
      rw [hcoord0] at hlo0
      rw [hcoordj] at hhij
      have h2 : 2 * (u₀ + 1) ≤ L u₀ := le_max_right _ _
      rw [pow_succ'] at hhij
      omega
  let f : ℕ → ℂ := fun u₀ ↦
    ∑ tail ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range (L u₀)), c' (Fin.cons u₀ tail)
  refine ⟨f, fun u₀ ↦ hasIteratedSumAux_of_finite_support (L u₀) (hbound u₀), ?_⟩
  rw [hasSeqSum_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (tendstoRect_iff_forall_eps (rectPartialSum (m + 1) c) S).mp hrect ε hε
  refine ⟨M₀, fun M₁ hM₁ ↦ ?_⟩
  let B : ℕ := max M₀ (max K (2 * M₁))
  let N_vec : Fin (m + 1) → ℕ := fun l ↦ if σ.symm l = 0 then M₁ else B
  have hN_ge : ∀ l, M₀ ≤ N_vec l := fun l ↦ by
    dsimp only [N_vec]
    split_ifs
    · exact hM₁
    · exact le_max_left _ _
  have hsum_eq : seqPartialSum f M₁ = rectPartialSum (m + 1) c N_vec := by
    rw [seqPartialSum_def]
    have hf_ext : ∀ u₀ ∈ Finset.range M₁,
        f u₀ = ∑ tail ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range B),
          c' (Fin.cons u₀ tail) := fun u₀ hu₀ ↦ by
      have hu₀_lt : u₀ < M₁ := Finset.mem_range.mp hu₀
      have hL_le : L u₀ ≤ B := by
        refine le_trans ?_ (le_max_right M₀ (max K (2 * M₁)))
        exact max_le (le_max_left _ _) (le_trans (by omega) (le_max_right _ _))
      have hsub : Fintype.piFinset (fun _ : Fin m ↦ Finset.range (L u₀)) ⊆
          Fintype.piFinset (fun _ : Fin m ↦ Finset.range B) :=
        Fintype.piFinset_subset _ _ fun _ ↦ Finset.range_mono hL_le
      exact Finset.sum_subset hsub fun tail _ hnot ↦ by
        rw [Fintype.mem_piFinset] at hnot
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        exact hbound u₀ tail ⟨j, not_lt.mp (mt Finset.mem_range.mpr hj)⟩
    rw [Finset.sum_congr rfl hf_ext, ← Finset.sum_product', rectPartialSum_def]
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2 ∘ σ.symm) ?_ ?_ ?_ ?_
    · rintro ⟨u₀, tail⟩ hp
      rw [Finset.mem_product] at hp
      rw [Fintype.mem_piFinset]
      intro l
      dsimp only [Function.comp_apply, N_vec]
      rcases Fin.eq_zero_or_eq_succ (σ.symm l) with h0 | ⟨j, hj⟩
      · simp [h0, hp.1]
      · simp [hj, Fin.succ_ne_zero, Fintype.mem_piFinset.mp hp.2 j]
    · rintro ⟨u₁, t₁⟩ _ ⟨u₂, t₂⟩ _ heq
      have hcons : Fin.cons u₁ t₁ = Fin.cons u₂ t₂ := funext fun r ↦ by
        simpa using congr_fun heq (σ r)
      have hu : u₁ = u₂ := by simpa using congr_fun hcons 0
      have ht : t₁ = t₂ := funext fun j ↦ by simpa using congr_fun hcons j.succ
      exact Prod.ext hu ht
    · intro n hn
      let v : Fin (m + 1) → ℕ := n ∘ σ
      refine ⟨(v 0, Fin.tail v), ?_, ?_⟩
      · rw [Finset.mem_product]
        refine ⟨?_, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
        · have h0 := Fintype.mem_piFinset.mp hn (σ 0)
          simpa [v, N_vec] using h0
        · have hj := Fintype.mem_piFinset.mp hn (σ j.succ)
          simpa [v, Fin.tail, N_vec, Fin.succ_ne_zero] using hj
      · ext l
        have hcons : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
        change Fin.cons (v 0) (Fin.tail v) (σ.symm l) = n l
        rw [hcons]
        simp [v]
    · rintro ⟨u₀, tail⟩ _; rfl
  rw [hsum_eq, dist_eq_norm]
  exact hM₀ N_vec hN_ge

/-- Specialization of `hasIteratedSum_of_tendstoRect_of_block_support` to series supported on
$\{0\} \cup \bigcup_{k \in \mathbb{N}} B_k$ ($K = 1$). -/
theorem hasIteratedSum_of_tendstoRect_of_zero_or_block {d : ℕ} [NeZero d]
    {c : (Fin d → ℕ) → ℂ} {S : ℂ}
    (hsupp : ∀ n : Fin d → ℕ, c n ≠ 0 → n = 0 ∨ ∃ k : ℕ, n ∈ dyadicFreqBlock d k)
    (hrect : TendstoRect (rectPartialSum d c) S) (σ : Equiv.Perm (Fin d)) :
    HasIteratedSum σ c S := by
  refine hasIteratedSum_of_tendstoRect_of_block_support ⟨1, fun n hn ↦ ?_⟩ hrect σ
  rcases hsupp n hn with rfl | hblk
  · exact Or.inl fun _ ↦ zero_lt_one
  · exact Or.inr hblk

end ConvergenceModes

/-! ### Section 3: Null-Series, $M$-Sets, and $U$-Sets on `Fin d → DyadicGroup` -/

section MSetsAndUSets

/-- Pointwise Pringsheim rectangular convergence of the multiple Walsh series with coefficients $a$
at $g \in G^d$ to $S \in \mathbb{C}$. -/
@[expose]
def WalshConvergesRectAt (d : ℕ) (a : (Fin d → ℕ) → ℂ) (g : Fin d → DyadicGroup) (S : ℂ) : Prop :=
  TendstoRect (fun N ↦ walshRectPartialSum d a N g) S

/-- Pointwise cubic convergence of the multiple Walsh series with coefficients $a$ at $g \in G^d$
to $S \in \mathbb{C}$. -/
@[expose]
def WalshConvergesCubicAt (d : ℕ) (a : (Fin d → ℕ) → ℂ) (g : Fin d → DyadicGroup) (S : ℂ) :
    Prop :=
  TendstoCubic (fun N ↦ walshRectPartialSum d a N g) S

/-- Pointwise $\lambda$-restricted convergence of the multiple Walsh series with coefficients $a$
at $g \in G^d$ to $S \in \mathbb{C}$. -/
@[expose]
def WalshConvergesLambdaAt (d : ℕ) (lam : ℝ) (a : (Fin d → ℕ) → ℂ) (g : Fin d → DyadicGroup)
    (S : ℂ) : Prop :=
  TendstoLambda lam (fun N ↦ walshRectPartialSum d a N g) S

/-- Pointwise sequential iterated convergence along $\sigma \in S_d$ of the multiple Walsh series
with coefficients $a$ at $g \in G^d$ to $S \in \mathbb{C}$. -/
@[expose]
def WalshConvergesIteratedAt (d : ℕ) (σ : Equiv.Perm (Fin d)) (a : (Fin d → ℕ) → ℂ)
    (g : Fin d → DyadicGroup) (S : ℂ) : Prop :=
  HasIteratedSum σ (fun n ↦ a n * walshPaleyMulti d n g) S

/-- Pointwise sequential iterated convergence along **all** coordinate permutations
$\sigma \in S_d$ simultaneously at $g \in G^d$ to $S \in \mathbb{C}$. -/
@[expose]
def WalshConvergesAllIteratedAt (d : ℕ) (a : (Fin d → ℕ) → ℂ) (g : Fin d → DyadicGroup)
    (S : ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin d), WalshConvergesIteratedAt d σ a g S

/-- Pointwise Walsh specialization of `hasIteratedSum_of_tendstoRect_of_block_support`: if $a$ is
supported on $\{n < K \mathbf{1}\} \cup \bigcup_k B_k$ and converges rectangularly at $g$ to $S$,
then it converges iteratively at $g$ to $S$ along every $\sigma \in S_d$. -/
theorem walshConvergesAllIteratedAt_of_rect_of_block_support {d : ℕ} [NeZero d]
    {a : (Fin d → ℕ) → ℂ} {g : Fin d → DyadicGroup} {S : ℂ}
    (hsupp : ∃ K : ℕ, ∀ n : Fin d → ℕ, a n ≠ 0 →
      (∀ l, n l < K) ∨ ∃ k : ℕ, n ∈ dyadicFreqBlock d k)
    (hrect : WalshConvergesRectAt d a g S) :
    WalshConvergesAllIteratedAt d a g S := by
  obtain ⟨K, hK⟩ := hsupp
  intro σ
  refine hasIteratedSum_of_tendstoRect_of_block_support ⟨K, fun n hn ↦ ?_⟩ hrect σ
  exact hK n (left_ne_zero_of_mul hn)

/-- A multiple Walsh series is a null-series for Pringsheim rectangular convergence if at least one
coefficient is nonzero and it converges rectangularly to $0$ $\mu_d$-almost everywhere. -/
@[expose]
def IsWalshRectNullSeries (d : ℕ) (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ᵐ g ∂dyadicGroupHaar d, WalshConvergesRectAt d a g 0

/-- A multiple Walsh series is a null-series for cubic convergence if it is nonzero and converges
cubically to $0$ $\mu_d$-almost everywhere. -/
@[expose]
def IsWalshCubicNullSeries (d : ℕ) (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ᵐ g ∂dyadicGroupHaar d, WalshConvergesCubicAt d a g 0

/-- A multiple Walsh series is a null-series for $\lambda$-restricted convergence if it is nonzero
and $\lambda$-converges to $0$ $\mu_d$-almost everywhere. -/
@[expose]
def IsWalshLambdaNullSeries (d : ℕ) (lam : ℝ) (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ᵐ g ∂dyadicGroupHaar d, WalshConvergesLambdaAt d lam a g 0

/-- A multiple Walsh series is a null-series for iterated convergence along $\sigma$ if it is
nonzero and converges iteratively along $\sigma$ to $0$ $\mu_d$-almost everywhere. -/
@[expose]
def IsWalshIteratedNullSeries (d : ℕ) (σ : Equiv.Perm (Fin d)) (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ᵐ g ∂dyadicGroupHaar d, WalshConvergesIteratedAt d σ a g 0

/-- A multiple Walsh series is a null-series for simultaneous iterated convergence along all
permutations $\sigma \in S_d$. -/
@[expose]
def IsWalshAllIteratedNullSeries (d : ℕ) (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ᵐ g ∂dyadicGroupHaar d, WalshConvergesAllIteratedAt d a g 0

/-- Coefficients $a$ realize $A \subseteq G^d$ as an $M$-set for Pringsheim rectangular convergence
if $a$ is nonzero and converges rectangularly to $0$ at every $g \notin A$. -/
@[expose]
def RealizesWalshRectMSet (d : ℕ) (A : Set (Fin d → DyadicGroup)) (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ g, g ∉ A → WalshConvergesRectAt d a g 0

/-- $A \subseteq G^d$ is an $M$-set (set of multiplicity) for Pringsheim rectangular convergence. -/
@[expose]
def IsWalshRectMSet (d : ℕ) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ∃ a, RealizesWalshRectMSet d A a

/-- $A \subseteq G^d$ is a $U$-set (set of uniqueness) for Pringsheim rectangular convergence. -/
@[expose]
def IsWalshRectUSet (d : ℕ) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ¬ IsWalshRectMSet d A

/-- Coefficients $a$ realize $A \subseteq G^d$ as an $M$-set for cubic convergence. -/
@[expose]
def RealizesWalshCubicMSet (d : ℕ) (A : Set (Fin d → DyadicGroup)) (a : (Fin d → ℕ) → ℂ) :
    Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ g, g ∉ A → WalshConvergesCubicAt d a g 0

/-- $A \subseteq G^d$ is an $M$-set for cubic convergence. -/
@[expose]
def IsWalshCubicMSet (d : ℕ) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ∃ a, RealizesWalshCubicMSet d A a

/-- $A \subseteq G^d$ is a $U$-set for cubic convergence. -/
@[expose]
def IsWalshCubicUSet (d : ℕ) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ¬ IsWalshCubicMSet d A

/-- Coefficients $a$ realize $A \subseteq G^d$ as an $M$-set for $\lambda$-restricted convergence.
-/
@[expose]
def RealizesWalshLambdaMSet (d : ℕ) (lam : ℝ) (A : Set (Fin d → DyadicGroup))
    (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ g, g ∉ A → WalshConvergesLambdaAt d lam a g 0

/-- $A \subseteq G^d$ is an $M$-set for $\lambda$-restricted convergence. -/
@[expose]
def IsWalshLambdaMSet (d : ℕ) (lam : ℝ) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ∃ a, RealizesWalshLambdaMSet d lam A a

/-- $A \subseteq G^d$ is a $U$-set for $\lambda$-restricted convergence. -/
@[expose]
def IsWalshLambdaUSet (d : ℕ) (lam : ℝ) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ¬ IsWalshLambdaMSet d lam A

/-- Coefficients $a$ realize $A \subseteq G^d$ as an $M$-set for iterated convergence along
$\sigma$. -/
@[expose]
def RealizesWalshIteratedMSet (d : ℕ) (σ : Equiv.Perm (Fin d)) (A : Set (Fin d → DyadicGroup))
    (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ g, g ∉ A → WalshConvergesIteratedAt d σ a g 0

/-- $A \subseteq G^d$ is an $M$-set for iterated convergence along $\sigma$. -/
@[expose]
def IsWalshIteratedMSet (d : ℕ) (σ : Equiv.Perm (Fin d)) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ∃ a, RealizesWalshIteratedMSet d σ A a

/-- $A \subseteq G^d$ is a $U$-set for iterated convergence along $\sigma$. -/
@[expose]
def IsWalshIteratedUSet (d : ℕ) (σ : Equiv.Perm (Fin d)) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ¬ IsWalshIteratedMSet d σ A

/-- Coefficients $a$ realize $A \subseteq G^d$ as an $M$-set for simultaneous iterated convergence
along all coordinate permutations $\sigma \in S_d$. -/
@[expose]
def RealizesWalshAllIteratedMSet (d : ℕ) (A : Set (Fin d → DyadicGroup))
    (a : (Fin d → ℕ) → ℂ) : Prop :=
  (∃ n, a n ≠ 0) ∧ ∀ g, g ∉ A → WalshConvergesAllIteratedAt d a g 0

/-- $A \subseteq G^d$ is an $M$-set for simultaneous iterated convergence along all
$\sigma \in S_d$. -/
@[expose]
def IsWalshAllIteratedMSet (d : ℕ) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ∃ a, RealizesWalshAllIteratedMSet d A a

/-- $A \subseteq G^d$ is a $U$-set for simultaneous iterated convergence along all
$\sigma \in S_d$. -/
@[expose]
def IsWalshAllIteratedUSet (d : ℕ) (A : Set (Fin d → DyadicGroup)) : Prop :=
  ¬ IsWalshAllIteratedMSet d A

/-- Subset monotonicity for `RealizesWalshRectMSet`. -/
theorem RealizesWalshRectMSet.mono {d : ℕ} {A B : Set (Fin d → DyadicGroup)}
    {a : (Fin d → ℕ) → ℂ} (hAB : A ⊆ B) (ha : RealizesWalshRectMSet d A a) :
    RealizesWalshRectMSet d B a :=
  ⟨ha.1, fun g hgB ↦ ha.2 g fun hgA ↦ hgB (hAB hgA)⟩

/-- Subset monotonicity for `IsWalshRectMSet`. -/
theorem IsWalshRectMSet.mono {d : ℕ} {A B : Set (Fin d → DyadicGroup)}
    (hAB : A ⊆ B) (hA : IsWalshRectMSet d A) : IsWalshRectMSet d B :=
  let ⟨a, ha⟩ := hA; ⟨a, ha.mono hAB⟩

/-- Downward subset closure for `IsWalshRectUSet`. -/
theorem IsWalshRectUSet.anti {d : ℕ} {A B : Set (Fin d → DyadicGroup)}
    (hAB : A ⊆ B) (hB : IsWalshRectUSet d B) : IsWalshRectUSet d A :=
  fun hA ↦ hB (hA.mono hAB)

/-- Subset monotonicity for `IsWalshCubicMSet`. -/
theorem IsWalshCubicMSet.mono {d : ℕ} {A B : Set (Fin d → DyadicGroup)}
    (hAB : A ⊆ B) (hA : IsWalshCubicMSet d A) : IsWalshCubicMSet d B :=
  let ⟨a, hn, hg⟩ := hA; ⟨a, hn, fun g hgB ↦ hg g fun hgA ↦ hgB (hAB hgA)⟩

/-- Downward subset closure for `IsWalshCubicUSet`. -/
theorem IsWalshCubicUSet.anti {d : ℕ} {A B : Set (Fin d → DyadicGroup)}
    (hAB : A ⊆ B) (hB : IsWalshCubicUSet d B) : IsWalshCubicUSet d A :=
  fun hA ↦ hB (hA.mono hAB)

/-- Subset monotonicity for `IsWalshLambdaMSet`. -/
theorem IsWalshLambdaMSet.mono {d : ℕ} {lam : ℝ} {A B : Set (Fin d → DyadicGroup)}
    (hAB : A ⊆ B) (hA : IsWalshLambdaMSet d lam A) : IsWalshLambdaMSet d lam B :=
  let ⟨a, hn, hg⟩ := hA; ⟨a, hn, fun g hgB ↦ hg g fun hgA ↦ hgB (hAB hgA)⟩

/-- Downward subset closure for `IsWalshLambdaUSet`. -/
theorem IsWalshLambdaUSet.anti {d : ℕ} {lam : ℝ} {A B : Set (Fin d → DyadicGroup)}
    (hAB : A ⊆ B) (hB : IsWalshLambdaUSet d lam B) : IsWalshLambdaUSet d lam A :=
  fun hA ↦ hB (hA.mono hAB)

/-- Subset monotonicity for `IsWalshIteratedMSet`. -/
theorem IsWalshIteratedMSet.mono {d : ℕ} {σ : Equiv.Perm (Fin d)}
    {A B : Set (Fin d → DyadicGroup)} (hAB : A ⊆ B) (hA : IsWalshIteratedMSet d σ A) :
    IsWalshIteratedMSet d σ B :=
  let ⟨a, hn, hg⟩ := hA; ⟨a, hn, fun g hgB ↦ hg g fun hgA ↦ hgB (hAB hgA)⟩

/-- Downward subset closure for `IsWalshIteratedUSet`. -/
theorem IsWalshIteratedUSet.anti {d : ℕ} {σ : Equiv.Perm (Fin d)}
    {A B : Set (Fin d → DyadicGroup)} (hAB : A ⊆ B) (hB : IsWalshIteratedUSet d σ B) :
    IsWalshIteratedUSet d σ A :=
  fun hA ↦ hB (hA.mono hAB)

/-- Subset monotonicity for `IsWalshAllIteratedMSet`. -/
theorem IsWalshAllIteratedMSet.mono {d : ℕ} {A B : Set (Fin d → DyadicGroup)}
    (hAB : A ⊆ B) (hA : IsWalshAllIteratedMSet d A) : IsWalshAllIteratedMSet d B :=
  let ⟨a, hn, hg⟩ := hA; ⟨a, hn, fun g hgB ↦ hg g fun hgA ↦ hgB (hAB hgA)⟩

/-- Downward subset closure for `IsWalshAllIteratedUSet`. -/
theorem IsWalshAllIteratedUSet.anti {d : ℕ} {A B : Set (Fin d → DyadicGroup)}
    (hAB : A ⊆ B) (hB : IsWalshAllIteratedUSet d B) : IsWalshAllIteratedUSet d A :=
  fun hA ↦ hB (hA.mono hAB)

private lemma ae_notMem_of_dyadicGroupHaar_eq_zero {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    (hA : dyadicGroupHaar d A = 0) : ∀ᵐ g ∂dyadicGroupHaar d, g ∉ A := by
  have hcompl : dyadicGroupHaar d {x | x ∉ A}ᶜ = 0 := by simpa [Set.compl_ofPred] using hA
  exact mem_ae_iff.mpr hcompl

/-- Any series realizing a Haar-null set $A$ ($\mu_d(A) = 0$) as a rectangular $M$-set is a
rectangular null-series. -/
theorem RealizesWalshRectMSet.isWalshRectNullSeries {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    {a : (Fin d → ℕ) → ℂ} (hA : dyadicGroupHaar d A = 0) (ha : RealizesWalshRectMSet d A a) :
    IsWalshRectNullSeries d a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ae_notMem_of_dyadicGroupHaar_eq_zero hA] with g hg using ha.2 g hg

/-- Any series realizing a Haar-null set $A$ ($\mu_d(A) = 0$) as a cubic $M$-set is a cubic
null-series. -/
theorem RealizesWalshCubicMSet.isWalshCubicNullSeries {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    {a : (Fin d → ℕ) → ℂ} (hA : dyadicGroupHaar d A = 0) (ha : RealizesWalshCubicMSet d A a) :
    IsWalshCubicNullSeries d a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ae_notMem_of_dyadicGroupHaar_eq_zero hA] with g hg using ha.2 g hg

/-- Any series realizing a Haar-null set $A$ ($\mu_d(A) = 0$) as a $\lambda$-restricted $M$-set is
a $\lambda$-restricted null-series. -/
theorem RealizesWalshLambdaMSet.isWalshLambdaNullSeries {d : ℕ} {lam : ℝ}
    {A : Set (Fin d → DyadicGroup)} {a : (Fin d → ℕ) → ℂ}
    (hA : dyadicGroupHaar d A = 0) (ha : RealizesWalshLambdaMSet d lam A a) :
    IsWalshLambdaNullSeries d lam a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ae_notMem_of_dyadicGroupHaar_eq_zero hA] with g hg using ha.2 g hg

/-- Any series realizing a Haar-null set $A$ ($\mu_d(A) = 0$) as an iterated $M$-set along
$\sigma \in S_d$ is an iterated null-series along $\sigma$. -/
theorem RealizesWalshIteratedMSet.isWalshIteratedNullSeries {d : ℕ} {σ : Equiv.Perm (Fin d)}
    {A : Set (Fin d → DyadicGroup)} {a : (Fin d → ℕ) → ℂ}
    (hA : dyadicGroupHaar d A = 0) (ha : RealizesWalshIteratedMSet d σ A a) :
    IsWalshIteratedNullSeries d σ a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ae_notMem_of_dyadicGroupHaar_eq_zero hA] with g hg using ha.2 g hg

/-- Any series realizing a Haar-null set $A$ ($\mu_d(A) = 0$) as a simultaneous iterated $M$-set
along all $\sigma \in S_d$ is a simultaneous iterated null-series. -/
theorem RealizesWalshAllIteratedMSet.isWalshAllIteratedNullSeries {d : ℕ}
    {A : Set (Fin d → DyadicGroup)} {a : (Fin d → ℕ) → ℂ}
    (hA : dyadicGroupHaar d A = 0) (ha : RealizesWalshAllIteratedMSet d A a) :
    IsWalshAllIteratedNullSeries d a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ae_notMem_of_dyadicGroupHaar_eq_zero hA] with g hg using ha.2 g hg

/-- Realizing $A$ as a rectangular $M$-set implies realizing $A$ as a $\lambda$-restricted $M$-set
for any real $\lambda$. -/
theorem RealizesWalshRectMSet.realizesWalshLambdaMSet {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    {a : (Fin d → ℕ) → ℂ} (ha : RealizesWalshRectMSet d A a) (lam : ℝ) :
    RealizesWalshLambdaMSet d lam A a :=
  ⟨ha.1, fun g hg ↦ (ha.2 g hg).tendstoLambda lam⟩

/-- If $\lambda_1 \le \lambda_2$, realizing $A$ as a $\lambda_2$-restricted $M$-set implies
realizing $A$ as a $\lambda_1$-restricted $M$-set. -/
theorem RealizesWalshLambdaMSet.mono_lambda {d : ℕ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {A : Set (Fin d → DyadicGroup)} {a : (Fin d → ℕ) → ℂ}
    (ha : RealizesWalshLambdaMSet d lam₂ A a) :
    RealizesWalshLambdaMSet d lam₁ A a :=
  ⟨ha.1, fun g hg ↦ (ha.2 g hg).mono hlam⟩

/-- For $\lambda \ge 1$, realizing $A$ as a $\lambda$-restricted $M$-set implies realizing $A$ as a
cubic $M$-set. -/
theorem RealizesWalshLambdaMSet.realizesWalshCubicMSet {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    {A : Set (Fin d → DyadicGroup)} {a : (Fin d → ℕ) → ℂ}
    (ha : RealizesWalshLambdaMSet d lam A a) :
    RealizesWalshCubicMSet d A a :=
  ⟨ha.1, fun g hg ↦ (ha.2 g hg).tendstoCubic hlam⟩

/-- Realizing $A$ as a rectangular $M$-set implies realizing $A$ as a cubic $M$-set. -/
theorem RealizesWalshRectMSet.realizesWalshCubicMSet {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    {a : (Fin d → ℕ) → ℂ} (ha : RealizesWalshRectMSet d A a) :
    RealizesWalshCubicMSet d A a :=
  (ha.realizesWalshLambdaMSet 1).realizesWalshCubicMSet le_rfl

/-- Every rectangular $M$-set is a $\lambda$-restricted $M$-set. -/
theorem IsWalshRectMSet.isWalshLambdaMSet {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    (h : IsWalshRectMSet d A) (lam : ℝ) : IsWalshLambdaMSet d lam A :=
  let ⟨a, ha⟩ := h; ⟨a, ha.realizesWalshLambdaMSet lam⟩

/-- If $\lambda_1 \le \lambda_2$, every $\lambda_2$-restricted $M$-set is a $\lambda_1$-restricted
$M$-set. -/
theorem IsWalshLambdaMSet.mono_lambda {d : ℕ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {A : Set (Fin d → DyadicGroup)} (h : IsWalshLambdaMSet d lam₂ A) :
    IsWalshLambdaMSet d lam₁ A :=
  let ⟨a, ha⟩ := h; ⟨a, ha.mono_lambda hlam⟩

/-- For $\lambda \ge 1$, every $\lambda$-restricted $M$-set is a cubic $M$-set. -/
theorem IsWalshLambdaMSet.isWalshCubicMSet {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    {A : Set (Fin d → DyadicGroup)} (h : IsWalshLambdaMSet d lam A) : IsWalshCubicMSet d A :=
  let ⟨a, ha⟩ := h; ⟨a, ha.realizesWalshCubicMSet hlam⟩

/-- Every rectangular $M$-set is a cubic $M$-set. -/
theorem IsWalshRectMSet.isWalshCubicMSet {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    (h : IsWalshRectMSet d A) : IsWalshCubicMSet d A :=
  (h.isWalshLambdaMSet 1).isWalshCubicMSet le_rfl

/-- Contrapositive $U$-set hierarchy: for $\lambda \ge 1$, every cubic $U$-set is a
$\lambda$-restricted $U$-set. -/
theorem IsWalshCubicUSet.isWalshLambdaUSet {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    {A : Set (Fin d → DyadicGroup)} (h : IsWalshCubicUSet d A) : IsWalshLambdaUSet d lam A :=
  fun hM ↦ h (hM.isWalshCubicMSet hlam)

/-- Contrapositive $U$-set hierarchy: if $\lambda_1 \le \lambda_2$, every $\lambda_1$-restricted
$U$-set is a $\lambda_2$-restricted $U$-set. -/
theorem IsWalshLambdaUSet.anti_lambda {d : ℕ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {A : Set (Fin d → DyadicGroup)} (h : IsWalshLambdaUSet d lam₁ A) :
    IsWalshLambdaUSet d lam₂ A :=
  fun hM ↦ h (hM.mono_lambda hlam)

/-- Contrapositive $U$-set hierarchy: every $\lambda$-restricted $U$-set is a Pringsheim
rectangular $U$-set. -/
theorem IsWalshLambdaUSet.isWalshRectUSet {d : ℕ} {lam : ℝ} {A : Set (Fin d → DyadicGroup)}
    (h : IsWalshLambdaUSet d lam A) : IsWalshRectUSet d A :=
  fun hM ↦ h (hM.isWalshLambdaMSet lam)

/-- Every cubic $U$-set is a Pringsheim rectangular $U$-set. -/
theorem IsWalshCubicUSet.isWalshRectUSet {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    (h : IsWalshCubicUSet d A) : IsWalshRectUSet d A :=
  (h.isWalshLambdaUSet (lam := 1) le_rfl).isWalshRectUSet

/-- For $d \ge 1$ (`[NeZero d]`), $1$-restricted $M$-sets coincide with cubic $M$-sets. -/
theorem isWalshLambdaMSet_one_iff_cubic {d : ℕ} [NeZero d] (A : Set (Fin d → DyadicGroup)) :
    IsWalshLambdaMSet d 1 A ↔ IsWalshCubicMSet d A := by
  refine ⟨fun h ↦ h.isWalshCubicMSet le_rfl, fun ⟨a, hn, hg⟩ ↦ ⟨a, hn, fun g hgA ↦ ?_⟩⟩
  exact (tendstoLambda_one_iff_tendstoCubic _ _).mpr (hg g hgA)

/-- For $d \ge 1$ (`[NeZero d]`), $1$-restricted $U$-sets coincide with cubic $U$-sets. -/
theorem isWalshLambdaUSet_one_iff_cubic {d : ℕ} [NeZero d] (A : Set (Fin d → DyadicGroup)) :
    IsWalshLambdaUSet d 1 A ↔ IsWalshCubicUSet d A :=
  not_congr (isWalshLambdaMSet_one_iff_cubic A)

/-- Realizing $A$ for simultaneous iterated convergence along all $\sigma \in S_d$ implies
realizing $A$ along any individual $\sigma \in S_d$. -/
theorem RealizesWalshAllIteratedMSet.realizesWalshIteratedMSet {d : ℕ}
    {A : Set (Fin d → DyadicGroup)} {a : (Fin d → ℕ) → ℂ}
    (ha : RealizesWalshAllIteratedMSet d A a) (σ : Equiv.Perm (Fin d)) :
    RealizesWalshIteratedMSet d σ A a :=
  ⟨ha.1, fun g hg ↦ ha.2 g hg σ⟩

/-- Every simultaneous iterated $M$-set is an iterated $M$-set along each $\sigma \in S_d$. -/
theorem IsWalshAllIteratedMSet.isWalshIteratedMSet {d : ℕ} {A : Set (Fin d → DyadicGroup)}
    (h : IsWalshAllIteratedMSet d A) (σ : Equiv.Perm (Fin d)) : IsWalshIteratedMSet d σ A :=
  let ⟨a, ha⟩ := h; ⟨a, ha.realizesWalshIteratedMSet σ⟩

/-- Contrapositively, an iterated $U$-set for some $\sigma \in S_d$ is a $U$-set for simultaneous
iterated convergence along all $\sigma \in S_d$. -/
theorem IsWalshIteratedUSet.isWalshAllIteratedUSet {d : ℕ} {σ : Equiv.Perm (Fin d)}
    {A : Set (Fin d → DyadicGroup)} (h : IsWalshIteratedUSet d σ A) :
    IsWalshAllIteratedUSet d A :=
  fun hM ↦ h (hM.isWalshIteratedMSet σ)

/-- **Block-Supported Rectangular-to-Iterated $M$-Set Realization**: for $d \ge 1$ (`[NeZero d]`),
any series supported on $\{n < K \mathbf{1}\} \cup \bigcup_k B_k$ that realizes $A$ as a Pringsheim
rectangular $M$-set also realizes $A$ as a simultaneous iterated $M$-set along all
$\sigma \in S_d$. -/
theorem RealizesWalshRectMSet.realizesWalshAllIteratedMSet_of_block_support {d : ℕ} [NeZero d]
    {A : Set (Fin d → DyadicGroup)} {a : (Fin d → ℕ) → ℂ}
    (hsupp : ∃ K : ℕ, ∀ n : Fin d → ℕ, a n ≠ 0 →
      (∀ l, n l < K) ∨ ∃ k : ℕ, n ∈ dyadicFreqBlock d k)
    (ha : RealizesWalshRectMSet d A a) :
    RealizesWalshAllIteratedMSet d A a :=
  ⟨ha.1, fun g hg ↦ walshConvergesAllIteratedAt_of_rect_of_block_support hsupp (ha.2 g hg)⟩

/-- Block-supported rectangular null-series are simultaneous iterated null-series along all
$\sigma \in S_d$. -/
theorem IsWalshRectNullSeries.isWalshAllIteratedNullSeries_of_block_support {d : ℕ} [NeZero d]
    {a : (Fin d → ℕ) → ℂ}
    (hsupp : ∃ K : ℕ, ∀ n : Fin d → ℕ, a n ≠ 0 →
      (∀ l, n l < K) ∨ ∃ k : ℕ, n ∈ dyadicFreqBlock d k)
    (ha : IsWalshRectNullSeries d a) :
    IsWalshAllIteratedNullSeries d a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ha.2] with g hg using
    walshConvergesAllIteratedAt_of_rect_of_block_support hsupp hg

/-- Every rectangular null-series is a $\lambda$-restricted null-series for any real $\lambda$. -/
theorem IsWalshRectNullSeries.isWalshLambdaNullSeries {d : ℕ} {a : (Fin d → ℕ) → ℂ}
    (ha : IsWalshRectNullSeries d a) (lam : ℝ) : IsWalshLambdaNullSeries d lam a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ha.2] with g hg using hg.tendstoLambda lam

/-- If $\lambda_1 \le \lambda_2$, every $\lambda_2$-restricted null-series is a
$\lambda_1$-restricted null-series. -/
theorem IsWalshLambdaNullSeries.mono_lambda {d : ℕ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {a : (Fin d → ℕ) → ℂ} (ha : IsWalshLambdaNullSeries d lam₂ a) :
    IsWalshLambdaNullSeries d lam₁ a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ha.2] with g hg using hg.mono hlam

/-- For $\lambda \ge 1$, every $\lambda$-restricted null-series is a cubic null-series. -/
theorem IsWalshLambdaNullSeries.isWalshCubicNullSeries {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    {a : (Fin d → ℕ) → ℂ} (ha : IsWalshLambdaNullSeries d lam a) :
    IsWalshCubicNullSeries d a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ha.2] with g hg using hg.tendstoCubic hlam

/-- Every rectangular null-series is a cubic null-series. -/
theorem IsWalshRectNullSeries.isWalshCubicNullSeries {d : ℕ} {a : (Fin d → ℕ) → ℂ}
    (ha : IsWalshRectNullSeries d a) : IsWalshCubicNullSeries d a :=
  (ha.isWalshLambdaNullSeries 1).isWalshCubicNullSeries le_rfl

/-- Every simultaneous iterated null-series is an iterated null-series along each
$\sigma \in S_d$. -/
theorem IsWalshAllIteratedNullSeries.isWalshIteratedNullSeries {d : ℕ}
    {a : (Fin d → ℕ) → ℂ} (ha : IsWalshAllIteratedNullSeries d a) (σ : Equiv.Perm (Fin d)) :
    IsWalshIteratedNullSeries d σ a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ha.2] with g hg using hg σ

-- Non-vacuity sanity checks for dyadic frequency blocks, convergence modes, and $M$-sets ($d = 2$).
example (k : ℕ) : (dyadicFreqBlock 2 k).Nonempty :=
  ⟨fun _ ↦ 2 ^ k, mem_dyadicFreqBlock.mpr fun _ ↦
    ⟨le_rfl, Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k)⟩⟩

example :
    let n₁ : Fin 2 → ℕ := fun l ↦ if l = 0 then 1 else 0
    let a : (Fin 2 → ℕ) → ℂ := fun n ↦ if n = 0 then 1 else if n = n₁ then -1 else 0
    let A : Set (Fin 2 → DyadicGroup) := {g | g 0 0 ≠ 0}
    A.Nonempty ∧ A ≠ Set.univ ∧ RealizesWalshRectMSet 2 A a ∧ IsWalshRectMSet 2 A ∧
      IsWalshLambdaMSet 2 2 A ∧ IsWalshCubicMSet 2 A ∧ IsWalshAllIteratedMSet 2 A ∧
      IsWalshIteratedMSet 2 (Equiv.refl _) A := by
  classical
  dsimp only
  let n₁ : Fin 2 → ℕ := fun l ↦ if l = 0 then 1 else 0
  let a : (Fin 2 → ℕ) → ℂ := fun n ↦ if n = 0 then 1 else if n = n₁ then -1 else 0
  let A : Set (Fin 2 → DyadicGroup) := {g | g 0 0 ≠ 0}
  have hn₁_ne : n₁ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [n₁] at this
  have hreal : RealizesWalshRectMSet 2 A a := by
    refine ⟨⟨0, by simp [a]⟩, fun g hgA ↦ ?_⟩
    have hg0 : g 0 0 = 0 := by simpa [A] using hgA
    rw [WalshConvergesRectAt, tendstoRect_iff_forall_eps]
    refine fun ε hε ↦ ⟨2, fun N hN ↦ ?_⟩
    have hsum0 : walshRectPartialSum 2 a N g = 0 := by
      rw [walshRectPartialSum_def, rectPartialSum_def]
      have hsub : ({0, n₁} : Finset (Fin 2 → ℕ)) ⊆
          Fintype.piFinset (fun l : Fin 2 ↦ Finset.range (N l)) := by
        intro n hn
        rw [Finset.mem_insert, Finset.mem_singleton] at hn
        rw [Fintype.mem_piFinset]
        intro l
        rcases hn with rfl | rfl
        · exact Finset.mem_range.mpr (lt_of_lt_of_le (by norm_num) (hN l))
        · fin_cases l <;> exact Finset.mem_range.mpr (lt_of_lt_of_le (by norm_num [n₁]) (hN _))
      have hzero : ∀ n ∈ Fintype.piFinset (fun l : Fin 2 ↦ Finset.range (N l)),
          n ∉ ({0, n₁} : Finset (Fin 2 → ℕ)) → a n * walshPaleyMulti 2 n g = 0 := by
        intro n _ hn
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [a, hn.1, hn.2]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hn₁_ne.symm]
      have hw1 : walshPaleyMulti 2 n₁ g = 1 := by
        rw [walshPaleyMulti_def, Fin.prod_univ_two]
        have h1 : n₁ 0 = 1 := rfl
        have h2 : n₁ 1 = 0 := rfl
        have hw10 : walshPaley1D 1 (g 0) = 1 := by
          have hr : walshPaley1D (2 ^ 0) (g 0) = rademacherDyadic1D 0 (g 0) :=
            (rademacherDyadic1D_def 0 (g 0)).symm
          rw [pow_zero] at hr
          rw [hr, rademacherDyadic1D_apply, hg0, ZMod.val_zero, pow_zero]
        rw [h1, h2, hw10, walshPaley1D_zero, mul_one]
      simp [a, hn₁_ne, hw1]
    simpa [hsum0] using hε
  have hA_ne : A.Nonempty := ⟨fun _ _ ↦ 1, by simp [A]⟩
  have hA_nu : A ≠ Set.univ := fun h ↦ by
    have h0 : (0 : Fin 2 → DyadicGroup) ∈ A := by rw [h]; trivial
    simp [A] at h0
  have hsupp : ∃ K : ℕ, ∀ n : Fin 2 → ℕ, a n ≠ 0 →
      (∀ l, n l < K) ∨ ∃ k : ℕ, n ∈ dyadicFreqBlock 2 k :=
    ⟨2, fun n hn ↦ Or.inl fun l ↦ by
      by_cases h0 : n = 0
      · subst h0; simp
      · by_cases h1 : n = n₁
        · subst h1; fin_cases l <;> simp [n₁]
        · simp [a, h0, h1] at hn⟩
  exact ⟨hA_ne, hA_nu, hreal, ⟨a, hreal⟩, ⟨a, hreal.realizesWalshLambdaMSet 2⟩,
    ⟨a, hreal.realizesWalshCubicMSet⟩,
    ⟨a, hreal.realizesWalshAllIteratedMSet_of_block_support hsupp⟩,
    ⟨a, (hreal.realizesWalshAllIteratedMSet_of_block_support hsupp).realizesWalshIteratedMSet
      (Equiv.refl _)⟩⟩

end MSetsAndUSets

end PaperLib.MeasureTheory
