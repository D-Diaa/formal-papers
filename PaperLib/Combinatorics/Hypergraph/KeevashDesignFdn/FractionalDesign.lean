module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.FractionalDesign

open scoped BigOperators

/-! ### Uniform Hypergraphs, Cliques, and Codegrees -/

/-- An `r`-uniform hypergraph on vertex type `V`, represented by a finite set of `r`-element
vertex subsets. -/
@[ext]
structure RGraph (V : Type*) (r : ℕ) where
  /-- The finite set of hyperedges. -/
  edges : Finset (Finset V)
  /-- Every hyperedge has cardinality `r`. -/
  card_eq : ∀ e ∈ edges, e.card = r

/-- The complete `r`-uniform hypergraph on a finite vertex type `V`, consisting of all
`r`-element subsets of `V`. -/
def completeRGraph (V : Type*) [Fintype V] (r : ℕ) : RGraph V r where
  edges := (Finset.univ : Finset V).powersetCard r
  card_eq := fun _ he => (Finset.mem_powersetCard.mp he).2

/-- The finite set of `q`-cliques (`K_q^r` copies) in an `r`-uniform hypergraph `H`. -/
def RGraph.cliques {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q : ℕ) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard q).filter (fun Q => Q.powersetCard r ⊆ H.edges)

/-- The codegree (shadow degree) of a vertex subset `I` in `H`: the number of hyperedges of `H`
containing `I`. -/
def RGraph.codeg {V : Type*} [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (I : Finset V) : ℕ :=
  (H.edges.filter (I ⊆ ·)).card

private lemma RGraph.mem_cliques {V : Type*} [Fintype V] [DecidableEq V] {r q : ℕ}
    {H : RGraph V r} {Q : Finset V} :
    Q ∈ H.cliques q ↔ Q.card = q ∧ Q.powersetCard r ⊆ H.edges := by
  simp [RGraph.cliques, Finset.mem_powersetCard]

private lemma completeRGraph_cliques {V : Type*} [Fintype V] [DecidableEq V] (r q : ℕ) :
    (completeRGraph V r).cliques q = (Finset.univ : Finset V).powersetCard q := by
  ext Q
  simp only [RGraph.mem_cliques, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    and_iff_left_iff_imp]
  intro _ e he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, (Finset.mem_powersetCard.mp he).2⟩

/-- Double counting `k`-subsets of `S` that contain a fixed subset `I ⊆ S`. -/
private lemma card_powersetCard_filter_subset {V : Type*} [DecidableEq V]
    {S I : Finset V} {k : ℕ} (hI : I ⊆ S) (hk : I.card ≤ k) :
    ((S.powersetCard k).filter (I ⊆ ·)).card = (S.card - I.card).choose (k - I.card) := by
  have hcard_sdiff : ∀ {A B : Finset V}, B ⊆ A → (A \ B).card = A.card - B.card := by
    intro A B hBA
    have h1 : (A \ B ∪ B).card = A.card := by rw [Finset.sdiff_union_of_subset hBA]
    rw [Finset.card_union_of_disjoint Finset.sdiff_disjoint] at h1
    omega
  rw [← hcard_sdiff hI, ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun T _ => I ∪ T) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    have hdisj : Disjoint I T := Finset.disjoint_left.mpr fun x hxI hxT =>
      (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxI
    refine ⟨⟨Finset.union_subset hI (hT.1.trans Finset.sdiff_subset), ?_⟩,
      Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hT.2]
    omega
  · intro T₁ hT₁ T₂ hT₂ h
    rw [Finset.mem_powersetCard] at hT₁ hT₂
    have hd₁ : Disjoint I T₁ := Finset.disjoint_left.mpr fun x hxI hxT =>
      (Finset.mem_sdiff.mp (hT₁.1 hxT)).2 hxI
    have hd₂ : Disjoint I T₂ := Finset.disjoint_left.mpr fun x hxI hxT =>
      (Finset.mem_sdiff.mp (hT₂.1 hxT)).2 hxI
    have h' : (I ∪ T₁) \ I = (I ∪ T₂) \ I := congrArg (· \ I) h
    rwa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at h'
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hE
    refine ⟨E \ I, ?_, Finset.union_sdiff_of_subset hE.2⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hE.1.1 (Finset.Subset.refl _), ?_⟩
    rw [hcard_sdiff hE.2, hE.1.2]

private lemma completeRGraph_codeg {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {I : Finset V} (hI : I.card ≤ r) :
    (completeRGraph V r).codeg I = (Fintype.card V - I.card).choose (r - I.card) := by
  simpa [RGraph.codeg, completeRGraph, Finset.card_univ] using
    card_powersetCard_filter_subset (Finset.subset_univ I) hI

/-! ### Integral Clique Decompositions and Necessary Divisibility Conditions -/

/-- A `lam`-fold `K_q^r`-decomposition of an `r`-uniform hypergraph `H` is a nonnegative integer
weight function `w` supported on `H.cliques q` such that every hyperedge `e ∈ H.edges` receives
total weight `lam`. -/
def RGraph.IsCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q lam : ℕ) (w : Finset V → ℕ) : Prop :=
  (∀ Q, w Q ≠ 0 → Q ∈ H.cliques q) ∧
    ∀ e ∈ H.edges, ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), w Q = lam

/-- An `r`-uniform hypergraph `H` admits a `lam`-fold `K_q^r`-decomposition. -/
def RGraph.HasCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q lam : ℕ) : Prop :=
  ∃ w : Finset V → ℕ, H.IsCliqueDecomp q lam w

/-- The local divisibility condition for a `lam`-fold `K_q^r`-decomposition of `H`: for every
vertex subset `I` of cardinality at most `r`, `(q - |I|).choose (r - |I|)` divides
`lam * H.codeg I`. -/
def RGraph.IsDivisible {V : Type*} [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q lam : ℕ) : Prop :=
  ∀ I : Finset V, I.card ≤ r → (q - I.card).choose (r - I.card) ∣ lam * H.codeg I

/-- The arithmetic divisibility conditions for a `lam`-fold `r`-design with block size `q` on
`n` vertices: for every `0 ≤ i ≤ r`, `(q - i).choose (r - i)` divides
`lam * (n - i).choose (r - i)`. -/
def DesignDivisible (n q r lam : ℕ) : Prop :=
  ∀ i ≤ r, (q - i).choose (r - i) ∣ lam * (n - i).choose (r - i)

/-- Double-counting identity relating the codegree of any `I` with `|I| ≤ r` to the total weight
of cliques containing `I` in a `lam`-fold `K_q^r`-decomposition. -/
lemma RGraph.IsCliqueDecomp.codeg_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam : ℕ} {H : RGraph V r} {w : Finset V → ℕ}
    (hw : H.IsCliqueDecomp q lam w) (I : Finset V) (hI : I.card ≤ r) :
    lam * H.codeg I =
      (q - I.card).choose (r - I.card) * ∑ Q ∈ (H.cliques q).filter (I ⊆ ·), w Q := by
  have h1 : lam * H.codeg I =
      ∑ e ∈ H.edges.filter (I ⊆ ·), ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), w Q := by
    rw [RGraph.codeg, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    exact (hw.2 e (Finset.mem_filter.mp he).1).symm
  have h2 : ∑ e ∈ H.edges.filter (I ⊆ ·), ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), w Q =
      ∑ Q ∈ (H.cliques q).filter (I ⊆ ·),
        ∑ e ∈ (H.edges.filter (I ⊆ ·)).filter (· ⊆ Q), w Q := by
    calc
      ∑ e ∈ H.edges.filter (I ⊆ ·), ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), w Q
        = ∑ e ∈ H.edges.filter (I ⊆ ·),
            ∑ Q ∈ (H.cliques q).filter (I ⊆ ·), if e ⊆ Q then w Q else 0 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext Q
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hQ, heQ⟩ => ⟨⟨hQ, (Finset.mem_filter.mp he).2.trans heQ⟩, heQ⟩,
            fun ⟨⟨hQ, _⟩, heQ⟩ => ⟨hQ, heQ⟩⟩
      _ = ∑ Q ∈ (H.cliques q).filter (I ⊆ ·),
            ∑ e ∈ H.edges.filter (I ⊆ ·), if e ⊆ Q then w Q else 0 := Finset.sum_comm
      _ = ∑ Q ∈ (H.cliques q).filter (I ⊆ ·),
            ∑ e ∈ (H.edges.filter (I ⊆ ·)).filter (· ⊆ Q), w Q := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [← Finset.sum_filter]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Finset.sum_const, smul_eq_mul]
  congr 1
  rcases Finset.mem_filter.mp hQ with ⟨hQ_clq, hIQ⟩
  rcases RGraph.mem_cliques.mp hQ_clq with ⟨hQ_card, hQ_sub⟩
  have hfilter : (H.edges.filter (I ⊆ ·)).filter (· ⊆ Q) = (Q.powersetCard r).filter (I ⊆ ·) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨he, hIe⟩, heQ⟩ => ⟨⟨heQ, H.card_eq e he⟩, hIe⟩,
      fun ⟨⟨heQ, hcard⟩, hIe⟩ =>
        ⟨⟨hQ_sub (Finset.mem_powersetCard.mpr ⟨heQ, hcard⟩), hIe⟩, heQ⟩⟩
  rw [hfilter, card_powersetCard_filter_subset hIQ hI, hQ_card]

/-- Every `r`-uniform hypergraph admitting a `lam`-fold `K_q^r`-decomposition satisfies the
local divisibility conditions. -/
theorem RGraph.HasCliqueDecomp.isDivisible {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam : ℕ} {H : RGraph V r} (h : H.HasCliqueDecomp q lam) :
    H.IsDivisible q lam := by
  rcases h with ⟨w, hw⟩
  intro I hI
  exact ⟨∑ Q ∈ (H.cliques q).filter (I ⊆ ·), w Q, hw.codeg_mul_eq I hI⟩

/-- Necessary divisibility conditions for `lam`-fold `K_q^r`-decompositions of the complete
`r`-uniform hypergraph on `V`. -/
theorem completeRGraph_hasCliqueDecomp_designDivisible (V : Type*) [Fintype V] [DecidableEq V]
    (q r lam : ℕ) (h : (completeRGraph V r).HasCliqueDecomp q lam) :
    DesignDivisible (Fintype.card V) q r lam := by
  intro i hi
  rcases le_or_gt i (Fintype.card V) with hiV | hiV
  · obtain ⟨I, -, hIcard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa using hiV)
    have hdiv := h.isDivisible I (by omega)
    rw [completeRGraph_codeg (by omega), hIcard] at hdiv
    exact hdiv
  · rcases eq_or_lt_of_le hi with rfl | hir
    · simp
    · have h0 : (Fintype.card V - i).choose (r - i) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]

/-- Total clique weight identity for a `lam`-fold `K_q^r`-decomposition. -/
lemma RGraph.IsCliqueDecomp.total_weight_mul {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam : ℕ} {H : RGraph V r} {w : Finset V → ℕ}
    (hw : H.IsCliqueDecomp q lam w) :
    q.choose r * ∑ Q ∈ H.cliques q, w Q = lam * H.edges.card := by
  have h := hw.codeg_mul_eq ∅ (Nat.zero_le r)
  simpa [RGraph.codeg] using h.symm

/-- In a `lam`-fold `K_q^r`-decomposition with `r ≤ q`, every `q`-clique receives weight at most
`lam`. In particular, every `1`-fold decomposition is simple. -/
lemma RGraph.IsCliqueDecomp.le_lam {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam : ℕ} {H : RGraph V r} {w : Finset V → ℕ}
    (hw : H.IsCliqueDecomp q lam w) (hrq : r ≤ q) (Q : Finset V) (hQ : Q ∈ H.cliques q) :
    w Q ≤ lam := by
  obtain ⟨hQcard, hQsub⟩ := RGraph.mem_cliques.mp hQ
  obtain ⟨e, heQ, hecard⟩ := Finset.exists_subset_card_eq (hQcard ▸ hrq)
  have he : e ∈ H.edges := hQsub (Finset.mem_powersetCard.mpr ⟨heQ, hecard⟩)
  calc
    w Q ≤ ∑ Q' ∈ (H.cliques q).filter (e ⊆ ·), w Q' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hQ, heQ⟩)
    _ = lam := hw.2 e he

/-! ### Fractional Clique Decompositions and the Exact Complete-Clique Kernel -/

/-- The total weight assigned to an edge `e` by a real clique weighting `w` on `H.cliques q`. -/
def RGraph.cliqueCover {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q : ℕ) (w : Finset V → ℝ) (e : Finset V) : ℝ :=
  ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), w Q

/-- A fractional `K_q^r`-decomposition of `H` is a nonnegative real weighting supported on
`H.cliques q` covering every hyperedge of `H` with total weight `1`. -/
def RGraph.IsFracDecomp {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q : ℕ) (w : Finset V → ℝ) : Prop :=
  (∀ Q ∈ H.cliques q, 0 ≤ w Q) ∧
    (∀ Q, Q ∉ H.cliques q → w Q = 0) ∧
    (∀ e ∈ H.edges, H.cliqueCover q w e = 1)

/-- A fractional `K_q^r`-decomposition of `H` whose weights on `H.cliques q` lie in `[L, U]`. -/
def RGraph.IsBoundedFracDecomp {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q : ℕ) (w : Finset V → ℝ) (L U : ℝ) : Prop :=
  H.IsFracDecomp q w ∧ ∀ Q ∈ H.cliques q, L ≤ w Q ∧ w Q ≤ U

/-- The complete `r`-uniform hypergraph admits a uniform fractional `K_q^r`-decomposition
whenever `r ≤ q ≤ |V|`. -/
theorem exists_fracDecomp_completeRGraph (V : Type*) [Fintype V] [DecidableEq V]
    (r q : ℕ) (hrq : r ≤ q) (hqn : q ≤ Fintype.card V) :
    ∃ w : Finset V → ℝ,
      (completeRGraph V r).IsBoundedFracDecomp q w
        (((Fintype.card V - r).choose (q - r) : ℝ)⁻¹)
        (((Fintype.card V - r).choose (q - r) : ℝ)⁻¹) := by
  refine ⟨fun Q => if Q ∈ (completeRGraph V r).cliques q
    then (((Fintype.card V - r).choose (q - r) : ℝ)⁻¹) else 0, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      simp only [hQ, ↓reduceIte]
      positivity
    · intro Q hQ
      simp only [hQ, ↓reduceIte]
    · intro e he
      have he_card : e.card = r := (completeRGraph V r).card_eq e he
      have hc_pos : (0 : ℝ) < ((Fintype.card V - r).choose (q - r) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hcard :
          (((completeRGraph V r).cliques q).filter (e ⊆ ·)).card =
            (Fintype.card V - r).choose (q - r) := by
        rw [completeRGraph_cliques,
          card_powersetCard_filter_subset (Finset.subset_univ e) (by omega),
          Finset.card_univ, he_card]
      rw [RGraph.cliqueCover]
      have hsum :
          ∑ Q ∈ ((completeRGraph V r).cliques q).filter (e ⊆ ·),
            (if Q ∈ (completeRGraph V r).cliques q
              then (((Fintype.card V - r).choose (q - r) : ℝ)⁻¹) else 0) =
          ∑ _Q ∈ ((completeRGraph V r).cliques q).filter (e ⊆ ·),
            (((Fintype.card V - r).choose (q - r) : ℝ)⁻¹) := by
        refine Finset.sum_congr rfl ?_
        intro Q hQ
        simp only [(Finset.mem_filter.mp hQ).1, ↓reduceIte]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ (ne_of_gt hc_pos)]
  · intro Q hQ
    simp only [hQ, ↓reduceIte, le_refl, and_self]

/-- Exact signed kernel coefficient `c_i(q, r)` on a `(q + r)`-element vertex set: weighting
each `q`-subset `Q` by `cliqueKernelCoeff q r |Q ∩ e|` covers `e` with weight `1` and every
other `r`-subset `e' ≠ e` with weight `0`. -/
noncomputable def cliqueKernelCoeff (q r i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (r - i) *
    (((q - i - 1).choose (r - i) : ℝ) / ((r.choose i : ℝ) * (q.choose r : ℝ)))

/-- The pure `(q, r)`-constant controlling the `ℓ¹` norm of the single-edge kernel on a
`(q + r)`-clique. -/
def cliqueKernelConst (q r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), (q.choose (r - k) : ℝ) * ((q - r + k - 1).choose k : ℝ)

/-- Positivity lower bound `1 ≤ cliqueKernelConst q r` whenever `r ≤ q`. -/
lemma one_le_cliqueKernelConst (q r : ℕ) (hrq : r ≤ q) :
    1 ≤ cliqueKernelConst q r := by
  unfold cliqueKernelConst
  have h0 :
      (q.choose (r - 0) : ℝ) * ((q - r + 0 - 1).choose 0 : ℝ) ≤
        ∑ k ∈ Finset.range (r + 1), (q.choose (r - k) : ℝ) * ((q - r + k - 1).choose k : ℝ) :=
    Finset.single_le_sum
      (f := fun k => (q.choose (r - k) : ℝ) * ((q - r + k - 1).choose k : ℝ))
      (fun k _ => by positivity)
      (Finset.mem_range.mpr (Nat.zero_lt_succ r))
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
  have h1 : (1 : ℝ) ≤ (q.choose r : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hrq)
  exact h1.trans h0

/-- Finite-difference vanishing identity: the `k`-th alternating binomial sum of the
degree-`d` binomial polynomial vanishes whenever `d < k`. -/
private lemma alternating_choose_mul_choose_eq_zero {k d a : ℕ} (hdk : d < k) :
    ∑ m ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ m * (k.choose m : ℝ) * ((a + m).choose d : ℝ) = 0 := by
  induction k generalizing d a with
  | zero => omega
  | succ k ih =>
    have hsplit :
        ∑ m ∈ Finset.range (k + 2),
            (-1 : ℝ) ^ m * ((k + 1).choose m : ℝ) * ((a + m).choose d : ℝ) =
          ∑ m ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ m * (k.choose m : ℝ) *
              (((a + m).choose d : ℝ) - ((a + m + 1).choose d : ℝ)) := by
      have h1 :
          ∑ m ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ (m + 1) * ((k + 1).choose (m + 1) : ℝ) * ((a + (m + 1)).choose d : ℝ) =
            (∑ m ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ (m + 1) * (k.choose (m + 1) : ℝ) * ((a + (m + 1)).choose d : ℝ)) -
              ∑ m ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ m * (k.choose m : ℝ) * ((a + m + 1).choose d : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, ← add_assoc]
        ring
      have h2 :
          (∑ m ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ (m + 1) * (k.choose (m + 1) : ℝ) * ((a + (m + 1)).choose d : ℝ)) +
            (-1 : ℝ) ^ 0 * ((k + 1).choose 0 : ℝ) * ((a + 0).choose d : ℝ) =
          ∑ m ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ m * (k.choose m : ℝ) * ((a + m).choose d : ℝ) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ']
        simp
      rw [Finset.sum_range_succ', h1, sub_add_eq_add_sub, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hsplit]
    cases d with
    | zero => simp
    | succ d =>
      have hsub :
          ∑ m ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ m * (k.choose m : ℝ) *
                (((a + m).choose (d + 1) : ℝ) - ((a + m + 1).choose (d + 1) : ℝ)) =
            - ∑ m ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ m * (k.choose m : ℝ) * ((a + m).choose d : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.choose_succ_succ (a + m) d, Nat.cast_add]
        ring
      rw [hsub, ih (by omega), neg_zero]

/-- Counting `m`-subsets of a disjoint union `A ∪ B` meeting `A` in exactly `t` elements. -/
private lemma card_powersetCard_filter_inter_card {V : Type*} [DecidableEq V]
    {A B : Finset V} {m t : ℕ} (hAB : Disjoint A B) (htm : t ≤ m) :
    (((A ∪ B).powersetCard m).filter (fun T => (T ∩ A).card = t)).card =
      A.card.choose t * B.card.choose (m - t) := by
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_bij (fun T _ => (T ∩ A, T ∩ B)) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTAB, hTcard⟩, hTA⟩
    have hTunion : T ∩ A ∪ T ∩ B = T := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hTAB]
    have hdisj : Disjoint (T ∩ A) (T ∩ B) :=
      hAB.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard : (T ∩ A).card + (T ∩ B).card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hTunion, hTcard]
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨⟨Finset.inter_subset_right, hTA⟩, ⟨Finset.inter_subset_right, by omega⟩⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
    simp only [Prod.mk.injEq] at heq
    have h1 : T₁ = T₁ ∩ A ∪ T₁ ∩ B := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT₁.1.1]
    have h2 : T₂ = T₂ ∩ A ∪ T₂ ∩ B := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT₂.1.1]
    rw [h1, h2, heq.1, heq.2]
  · intro p hp
    rcases p with ⟨S, U⟩
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hSA, hScard⟩, ⟨hUB, hUcard⟩⟩
    have hdisjSU : Disjoint S U := hAB.mono hSA hUB
    have hUA : U ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hUB)
    have hSB : S ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hSA)
    have hinterA : (S ∪ U) ∩ A = S := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hSA, hUA, Finset.union_empty]
    have hinterB : (S ∪ U) ∩ B = U := by
      rw [Finset.union_inter_distrib_right, hSB, Finset.empty_union, Finset.inter_eq_left.mpr hUB]
    refine ⟨S ∪ U, ?_, Prod.ext hinterA hinterB⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset_union hSA hUB, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjSU, hScard, hUcard]
      omega
    · rw [hinterA, hScard]

/-- Counting `q`-subsets `Q ⊆ S` containing `e'` and intersecting `e \ e'` in `t` vertices. -/
private lemma card_powersetCard_filter_subset_and_inter_card {V : Type*} [DecidableEq V]
    {S e e' : Finset V} {q r t : ℕ}
    (he : e ⊆ S) (he' : e' ⊆ S) (hcard' : e'.card = r) (hrq : r ≤ q) (ht : t ≤ q - r) :
    ((S.powersetCard q).filter (fun Q => e' ⊆ Q ∧ (Q ∩ (e \ e')).card = t)).card =
      (e \ e').card.choose t * (S \ (e ∪ e')).card.choose (q - r - t) := by
  have hdisj : Disjoint (e \ e') (S \ (e ∪ e')) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx₁ hx₂
    exact hx₂.2 (Or.inl hx₁.1)
  have hunion : (e \ e') ∪ (S \ (e ∪ e')) = S \ e' := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hxe, hxe'⟩ | ⟨hxS, hx⟩)
      · exact ⟨he hxe, hxe'⟩
      · exact ⟨hxS, fun h => hx (Or.inr h)⟩
    · rintro ⟨hxS, hxe'⟩
      by_cases hxe : x ∈ e
      · exact Or.inl ⟨hxe, hxe'⟩
      · exact Or.inr ⟨hxS, by tauto⟩
  rw [← card_powersetCard_filter_inter_card hdisj ht, hunion]
  refine Finset.card_bij (fun Q _ => Q \ e') ?_ ?_ ?_
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ ⊢
    rcases hQ with ⟨⟨hQS, hQcard⟩, he'Q, hQinter⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_sdiff] at hx ⊢
      exact ⟨hQS hx.1, hx.2⟩
    · have hadd := Finset.card_sdiff_add_card_eq_card he'Q
      omega
    · convert hQinter using 2
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      tauto
  · intro Q₁ hQ₁ Q₂ hQ₂ hEq
    simp only [Finset.mem_filter] at hQ₁ hQ₂
    rw [← Finset.sdiff_union_of_subset hQ₁.2.1, ← Finset.sdiff_union_of_subset hQ₂.2.1, hEq]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTS, hTcard⟩, hTinter⟩
    have hdisjT : Disjoint T e' := by
      rw [Finset.disjoint_left]
      intro x hxT hxe'
      exact (Finset.mem_sdiff.mp (hTS hxT)).2 hxe'
    refine ⟨T ∪ e', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, Finset.subset_union_right, ?_⟩
      · exact Finset.union_subset (hTS.trans Finset.sdiff_subset) he'
      · rw [Finset.card_union_of_disjoint hdisjT, hTcard, hcard']
        omega
      · convert hTinter using 2
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        tauto
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxT | hxe', hne'⟩
        · exact hxT
        · exact absurd hxe' hne'
      · intro hxT
        exact ⟨Or.inl hxT, Finset.disjoint_left.mp hdisjT hxT⟩

/-- Algebraic reduction of each intersection-size term in the `(q + r)`-clique kernel sum to
an alternating binomial polynomial term. -/
private lemma cliqueKernel_term_eq {q r k m : ℕ}
    (hrq : r < q) (hk1 : 1 ≤ k) (hkr : k ≤ r) (hmk : m ≤ k) :
    (if k - m ≤ q - r then
      cliqueKernelCoeff q r (r - m) *
        ((k.choose (k - m) : ℝ) * ((q - k).choose (q - r - (k - m)) : ℝ))
    else 0) =
    (((q - k).factorial * (k - 1).factorial : ℝ) /
      ((r.factorial : ℝ) * ((q - r - 1).factorial : ℝ) * (q.choose r : ℝ))) *
      ((-1 : ℝ) ^ m * (k.choose m : ℝ) * ((q - r + m - 1).choose (k - 1) : ℝ)) := by
  by_cases h : k - m ≤ q - r
  · simp only [ite_eq_left h, cliqueKernelCoeff]
    have hrm_sub : r - (r - m) = m := by omega
    have hqrm_sub : q - (r - m) - 1 = q - r + m - 1 := by omega
    rw [hrm_sub, hqrm_sub, Nat.choose_symm (by omega : m ≤ r), Nat.choose_symm hmk]
    have h1 : r.choose m * m.factorial * (r - m).factorial = r.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have h2 :
        (q - r + m - 1).choose m * m.factorial * (q - r - 1).factorial =
          (q - r + m - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := q - r + m - 1) (k := m) (by omega)
      rwa [show q - r + m - 1 - m = q - r - 1 by omega] at this
    have h3 :
        (q - k).choose (q - r - (k - m)) * (q - r - (k - m)).factorial * (r - m).factorial =
          (q - k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial
        (n := q - k) (k := q - r - (k - m)) (by omega)
      rwa [show q - k - (q - r - (k - m)) = r - m by omega] at this
    have h4 :
        (q - r + m - 1).choose (k - 1) * (k - 1).factorial * (q - r - (k - m)).factorial =
          (q - r + m - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial
        (n := q - r + m - 1) (k := k - 1) (by omega)
      rwa [show q - r + m - 1 - (k - 1) = q - r - (k - m) by omega] at this
    have hnat :
        (q - r + m - 1).choose m * (q - k).choose (q - r - (k - m)) *
          r.factorial * (q - r - 1).factorial =
        (q - k).factorial * (k - 1).factorial *
          (q - r + m - 1).choose (k - 1) * r.choose m := by
      apply Nat.mul_right_cancel
        (show 0 < m.factorial * (r - m).factorial * (q - r - (k - m)).factorial by positivity)
      calc
        (q - r + m - 1).choose m * (q - k).choose (q - r - (k - m)) *
            r.factorial * (q - r - 1).factorial *
            (m.factorial * (r - m).factorial * (q - r - (k - m)).factorial)
        _ = ((q - r + m - 1).choose m * m.factorial * (q - r - 1).factorial) *
            ((q - k).choose (q - r - (k - m)) * (q - r - (k - m)).factorial * (r - m).factorial) *
            r.factorial := by ring
        _ = (q - r + m - 1).factorial * (q - k).factorial * r.factorial := by rw [h2, h3]
        _ = ((q - r + m - 1).choose (k - 1) * (k - 1).factorial * (q - r - (k - m)).factorial) *
            (q - k).factorial * (r.choose m * m.factorial * (r - m).factorial) := by rw [h4, h1]
        _ = (q - k).factorial * (k - 1).factorial *
            (q - r + m - 1).choose (k - 1) * r.choose m *
            (m.factorial * (r - m).factorial * (q - r - (k - m)).factorial) := by ring
    have hreal :
        ((q - r + m - 1).choose m : ℝ) * ((q - k).choose (q - r - (k - m)) : ℝ) *
          (r.factorial : ℝ) * ((q - r - 1).factorial : ℝ) =
        ((q - k).factorial : ℝ) * ((k - 1).factorial : ℝ) *
          ((q - r + m - 1).choose (k - 1) : ℝ) * (r.choose m : ℝ) := by
      exact_mod_cast hnat
    have hrm_ne : (r.choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : m ≤ r)).ne'
    have hdiv :
        ((q - r + m - 1).choose m : ℝ) * ((q - k).choose (q - r - (k - m)) : ℝ) /
          (r.choose m : ℝ) =
        ((q - k).factorial : ℝ) * ((k - 1).factorial : ℝ) *
          ((q - r + m - 1).choose (k - 1) : ℝ) /
          ((r.factorial : ℝ) * ((q - r - 1).factorial : ℝ)) := by
      rw [div_eq_div_iff hrm_ne (by positivity)]
      linear_combination hreal
    calc
      (-1 : ℝ) ^ m * (((q - r + m - 1).choose m : ℝ) / ((r.choose m : ℝ) * (q.choose r : ℝ))) *
          ((k.choose m : ℝ) * ((q - k).choose (q - r - (k - m)) : ℝ))
      _ = (-1 : ℝ) ^ m * (k.choose m : ℝ) / (q.choose r : ℝ) *
          (((q - r + m - 1).choose m : ℝ) * ((q - k).choose (q - r - (k - m)) : ℝ) /
            (r.choose m : ℝ)) := by ring
      _ = (-1 : ℝ) ^ m * (k.choose m : ℝ) / (q.choose r : ℝ) *
          (((q - k).factorial : ℝ) * ((k - 1).factorial : ℝ) *
            ((q - r + m - 1).choose (k - 1) : ℝ) /
            ((r.factorial : ℝ) * ((q - r - 1).factorial : ℝ))) := by rw [hdiv]
      _ = ((q - k).factorial * (k - 1).factorial : ℝ) /
            ((r.factorial : ℝ) * ((q - r - 1).factorial : ℝ) * (q.choose r : ℝ)) *
          ((-1 : ℝ) ^ m * (k.choose m : ℝ) * ((q - r + m - 1).choose (k - 1) : ℝ)) := by ring
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (by omega : q - r + m - 1 < k - 1)]
    simp

/-- Exact delta-function property of `cliqueKernelCoeff` on any `(q + r)`-element vertex set `S`:
for `r < q` and `r`-subsets `e, e' ⊆ S`, summing `cliqueKernelCoeff q r |Q ∩ e|` over all
`q`-subsets `Q ⊆ S` containing `e'` gives `1` if `e' = e` and `0` otherwise. -/
theorem cliqueKernel_sum_eq_ite {V : Type*} [DecidableEq V]
    (q r : ℕ) (hrq : r < q) (S e e' : Finset V)
    (hS : S.card = q + r) (he : e ∈ S.powersetCard r) (he' : e' ∈ S.powersetCard r) :
    ∑ Q ∈ (S.powersetCard q).filter (e' ⊆ ·), cliqueKernelCoeff q r (Q ∩ e).card =
      if e' = e then 1 else 0 := by
  rw [Finset.mem_powersetCard] at he he'
  rcases he with ⟨he_sub, he_card⟩
  rcases he' with ⟨he'_sub, he'_card⟩
  split_ifs with hee'
  · subst hee'
    have hconst : ∀ Q ∈ (S.powersetCard q).filter (e' ⊆ ·),
        cliqueKernelCoeff q r (Q ∩ e').card = cliqueKernelCoeff q r r := by
      intro Q hQ
      have hsub : e' ⊆ Q := (Finset.mem_filter.mp hQ).2
      rw [Finset.inter_eq_right.mpr hsub, he'_card]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [card_powersetCard_filter_subset he'_sub (by omega), hS, he'_card]
    have hchoose : (q + r - r).choose (q - r) = q.choose r := by
      have : q + r - r = q := by omega
      rw [this, Nat.choose_symm (le_of_lt hrq)]
    rw [hchoose]
    unfold cliqueKernelCoeff
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one]
    have hpos : (q.choose r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (le_of_lt hrq)).ne'
    field_simp [hpos]
  · set k := (e \ e').card with hk_def
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq : (e \ e').card = 0 := by omega
      have hsub : e ⊆ e' := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk_eq)
      exact hee' (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hkr : k ≤ r := by
      calc k = (e \ e').card := rfl
        _ ≤ e.card := Finset.card_le_card Finset.sdiff_subset
        _ = r := he_card
    have hinter_card : (e' ∩ e).card = r - k := by
      have h := Finset.card_sdiff_add_card_inter e e'
      rw [Finset.inter_comm] at h
      omega
    have hunion_card : (e ∪ e').card = r + k := by
      have h1 : e ∪ e' = e' ∪ (e \ e') := by ext x; simp; tauto
      have h2 : Disjoint e' (e \ e') := Finset.disjoint_sdiff
      rw [h1, Finset.card_union_of_disjoint h2, he'_card, hk_def]
    have hsdiff_card : (S \ (e ∪ e')).card = q - k := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.union_subset he_sub he'_sub)
      omega
    have hQ_inter : ∀ Q : Finset V, e' ⊆ Q →
        (Q ∩ e).card = r - k + (Q ∩ (e \ e')).card := by
      intro Q hQ
      have hsplit : Q ∩ e = (e' ∩ e) ∪ (Q ∩ (e \ e')) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxQ, hxe⟩
          by_cases hxe' : x ∈ e'
          · exact Or.inl ⟨hxe', hxe⟩
          · exact Or.inr ⟨hxQ, hxe, hxe'⟩
        · rintro (⟨hxe', hxe⟩ | ⟨hxQ, hxe, _⟩)
          · exact ⟨hQ hxe', hxe⟩
          · exact ⟨hxQ, hxe⟩
      have hdisj : Disjoint (e' ∩ e) (Q ∩ (e \ e')) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).1
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hinter_card]
    have hgroup :
        ∑ Q ∈ (S.powersetCard q).filter (e' ⊆ ·), cliqueKernelCoeff q r (Q ∩ e).card =
          ∑ t ∈ Finset.range (k + 1),
            ∑ Q ∈ (S.powersetCard q).filter (fun Q => e' ⊆ Q ∧ (Q ∩ (e \ e')).card = t),
              cliqueKernelCoeff q r (Q ∩ e).card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun Q => (Q ∩ (e \ e')).card)
        (t := Finset.range (k + 1))]
      · apply Finset.sum_congr rfl
        intro t _
        congr 1
        rw [Finset.filter_filter]
      · intro Q _
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right))
    have hterm : ∀ t ∈ Finset.range (k + 1),
        ∑ Q ∈ (S.powersetCard q).filter (fun Q => e' ⊆ Q ∧ (Q ∩ (e \ e')).card = t),
          cliqueKernelCoeff q r (Q ∩ e).card =
        if t ≤ q - r then
          cliqueKernelCoeff q r (r - k + t) *
            ((k.choose t : ℝ) * ((q - k).choose (q - r - t) : ℝ))
        else 0 := by
      intro t _
      split_ifs with ht
      · have hconst : ∀ Q ∈ (S.powersetCard q).filter (fun Q => e' ⊆ Q ∧ (Q ∩ (e \ e')).card = t),
            cliqueKernelCoeff q r (Q ∩ e).card = cliqueKernelCoeff q r (r - k + t) := by
          intro Q hQ
          rcases (Finset.mem_filter.mp hQ).2 with ⟨hsub, hcard⟩
          rw [hQ_inter Q hsub, hcard]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [card_powersetCard_filter_subset_and_inter_card he_sub he'_sub he'_card
          (le_of_lt hrq) ht]
        rw [← hk_def, hsdiff_card, Nat.cast_mul, mul_comm]
      · apply Finset.sum_eq_zero
        intro Q hQ
        exfalso
        rcases Finset.mem_filter.mp hQ with ⟨hQ_mem, hsub, hcard⟩
        have hQ_card : Q.card = q := (Finset.mem_powersetCard.mp hQ_mem).2
        have hle : Q ∩ (e \ e') ⊆ Q \ e' := by
          intro x hx
          simp only [Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
          exact ⟨hx.1, hx.2.2⟩
        have h1 : t ≤ (Q \ e').card := by
          rw [← hcard]
          exact Finset.card_le_card hle
        have h2 := Finset.card_sdiff_add_card_eq_card hsub
        omega
    rw [hgroup, Finset.sum_congr rfl hterm]
    rw [← Finset.sum_range_reflect]
    have hreindex : ∀ m ∈ Finset.range (k + 1),
        (if k + 1 - 1 - m ≤ q - r then
          cliqueKernelCoeff q r (r - k + (k + 1 - 1 - m)) *
            ((k.choose (k + 1 - 1 - m) : ℝ) * ((q - k).choose (q - r - (k + 1 - 1 - m)) : ℝ))
        else 0) =
        (((q - k).factorial * (k - 1).factorial : ℝ) /
          ((r.factorial : ℝ) * ((q - r - 1).factorial : ℝ) * (q.choose r : ℝ))) *
          ((-1 : ℝ) ^ m * (k.choose m : ℝ) * (((q - r - 1) + m).choose (k - 1) : ℝ)) := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : k + 1 - 1 - m = k - m := by omega
      have h2 : r - k + (k - m) = r - m := by omega
      have h3 : q - r + m - 1 = (q - r - 1) + m := by omega
      rw [h1, h2, cliqueKernel_term_eq hrq hk1 hkr hmk, h3]
    rw [Finset.sum_congr rfl hreindex, ← Finset.mul_sum]
    rw [alternating_choose_mul_choose_eq_zero (by omega : k - 1 < k), mul_zero]

/-- Exact `ℓ¹` sum of `|cliqueKernelCoeff q r |Q ∩ e||` over all `r`-subsets `e` of a
`(q + r)`-element set `S` containing a fixed `q`-subset `Q`. -/
theorem cliqueKernel_abs_sum_eq {V : Type*} [DecidableEq V]
    (q r : ℕ) (hrq : r < q) (S Q : Finset V)
    (hS : S.card = q + r) (hQ : Q ∈ S.powersetCard q) :
    ∑ e ∈ S.powersetCard r, |cliqueKernelCoeff q r (Q ∩ e).card| =
      cliqueKernelConst q r / (q.choose r : ℝ) := by
  rcases Finset.mem_powersetCard.mp hQ with ⟨hQS, hQcard⟩
  have hSQ : Q ∪ S \ Q = S := Finset.union_sdiff_of_subset hQS
  have hdisj : Disjoint Q (S \ Q) := disjoint_sdiff_self_right
  have hScard : (S \ Q).card = r := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hSQ, hS, hQcard] at h
    omega
  rw [show ∑ e ∈ S.powersetCard r, |cliqueKernelCoeff q r (Q ∩ e).card| =
      ∑ k ∈ Finset.range (r + 1),
        ∑ e ∈ (S.powersetCard r).filter (fun e => r - (Q ∩ e).card = k),
          |cliqueKernelCoeff q r (Q ∩ e).card| by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro e _
    exact Finset.mem_range.mpr (by omega)]
  rw [cliqueKernelConst, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfilt :
      (S.powersetCard r).filter (fun e => r - (Q ∩ e).card = k) =
        (S.powersetCard r).filter (fun e => (e ∩ Q).card = r - k) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, and_congr_right_iff]
    intro ⟨_, hecard⟩
    have hle : (Q ∩ e).card ≤ r := by
      calc (Q ∩ e).card ≤ e.card := Finset.card_le_card Finset.inter_subset_right
      _ = r := hecard
    rw [Finset.inter_comm e Q]
    omega
  have hinner :
      ∑ e ∈ (S.powersetCard r).filter (fun e => r - (Q ∩ e).card = k),
        |cliqueKernelCoeff q r (Q ∩ e).card| =
      (((S.powersetCard r).filter (fun e => (e ∩ Q).card = r - k)).card : ℝ) *
        |cliqueKernelCoeff q r (r - k)| := by
    rw [hfilt]
    trans ∑ _e ∈ (S.powersetCard r).filter (fun e => (e ∩ Q).card = r - k),
        |cliqueKernelCoeff q r (r - k)|
    · refine Finset.sum_congr rfl fun e he => ?_
      have heq : (e ∩ Q).card = r - k := (Finset.mem_filter.mp he).2
      rw [Finset.inter_comm Q e, heq]
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [hinner]
  have hcard :
      ((S.powersetCard r).filter (fun e => (e ∩ Q).card = r - k)).card =
        q.choose (r - k) * r.choose k := by
    have h := card_powersetCard_filter_inter_card (m := r) (t := r - k) hdisj (Nat.sub_le r k)
    rw [hSQ, hQcard, hScard, show r - (r - k) = k by omega] at h
    exact h
  rw [hcard, Nat.cast_mul]
  have habs :
      |cliqueKernelCoeff q r (r - k)| =
        ((q - r + k - 1).choose k : ℝ) / ((r.choose k : ℝ) * (q.choose r : ℝ)) := by
    rw [cliqueKernelCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
    have h1 : r - (r - k) = k := by omega
    have h2 : q - (r - k) - 1 = q - r + k - 1 := by omega
    rw [h1, h2, Nat.choose_symm hkr]
  rw [habs]
  have hrk_ne : (r.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkr).ne'
  calc
    (q.choose (r - k) : ℝ) * (r.choose k : ℝ) *
        (((q - r + k - 1).choose k : ℝ) / ((r.choose k : ℝ) * (q.choose r : ℝ)))
      = (q.choose (r - k) : ℝ) * ((q - r + k - 1).choose k : ℝ) *
          ((r.choose k : ℝ) / ((r.choose k : ℝ) * (q.choose r : ℝ))) := by ring
    _ = (q.choose (r - k) : ℝ) * ((q - r + k - 1).choose k : ℝ) * (1 / (q.choose r : ℝ)) := by
          rw [← div_div, div_self hrk_ne]
    _ = (q.choose (r - k) : ℝ) * ((q - r + k - 1).choose k : ℝ) / (q.choose r : ℝ) := by ring

/-! ### Quasirandom Hypergraphs and Bounded Fractional Clique Decompositions -/

/-- Clique-extension quasirandomness of an `r`-uniform hypergraph `H` at density `p` and
relative error `ε`: `q`-clique degrees of edges and `(q + r)`-clique extension counts match the
random `r`-graph expectations `p ^ (q.choose r - 1) * (n - r).choose (q - r)`,
`p ^ ((q + r).choose r - 1) * (n - r).choose q`, and
`p ^ ((q + r).choose r - q.choose r) * (n - q).choose r` up to relative error `ε`. -/
structure RGraph.IsCliqueQuasirandom {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q : ℕ) (p ε : ℝ) : Prop where
  /-- Edge density `p` is positive. -/
  p_pos : 0 < p
  /-- Edge density `p` is at most `1`. -/
  p_le_one : p ≤ 1
  /-- Relative error parameter `ε` is nonnegative. -/
  eps_nonneg : 0 ≤ ε
  /-- Every edge lies in `(1 ± ε)` times the expected number of `q`-cliques. -/
  edge_qClique_approx : ∀ e ∈ H.edges,
    |(((H.cliques q).filter (e ⊆ ·)).card : ℝ) -
      p ^ (q.choose r - 1) * ((Fintype.card V - r).choose (q - r) : ℝ)| ≤
    ε * (p ^ (q.choose r - 1) * ((Fintype.card V - r).choose (q - r) : ℝ))
  /-- Every edge lies in at least `(1 - ε)` times the expected number of `(q + r)`-cliques. -/
  edge_extClique_lower : ∀ e ∈ H.edges,
    (1 - ε) * (p ^ ((q + r).choose r - 1) * ((Fintype.card V - r).choose q : ℝ)) ≤
      (((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)
  /-- Every `q`-clique lies in at most `(1 + ε)` times the expected number of `(q + r)`-cliques. -/
  qClique_extClique_upper : ∀ Q ∈ H.cliques q,
    (((H.cliques (q + r)).filter (Q ⊆ ·)).card : ℝ) ≤
      (1 + ε) * (p ^ ((q + r).choose r - q.choose r) * ((Fintype.card V - q).choose r : ℝ))

/-- The complete `r`-uniform hypergraph is `(q, 1, 0)`-clique-quasirandom whenever
`r ≤ q` and `q + r ≤ |V|`. -/
theorem completeRGraph_isCliqueQuasirandom (V : Type*) [Fintype V] [DecidableEq V]
    (r q : ℕ) (hrq : r ≤ q) (_hqrn : q + r ≤ Fintype.card V) :
    (completeRGraph V r).IsCliqueQuasirandom q 1 0 := by
  refine ⟨zero_lt_one, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · intro e he
    have he_card : e.card = r := (completeRGraph V r).card_eq e he
    rw [completeRGraph_cliques,
      card_powersetCard_filter_subset (Finset.subset_univ e) (by omega),
      Finset.card_univ, he_card]
    simp
  · intro e he
    have he_card : e.card = r := (completeRGraph V r).card_eq e he
    rw [completeRGraph_cliques,
      card_powersetCard_filter_subset (Finset.subset_univ e) (by omega),
      Finset.card_univ, he_card, Nat.add_sub_cancel]
    simp
  · intro Q hQ
    have hQ_card : Q.card = q := (RGraph.mem_cliques.mp hQ).1
    rw [completeRGraph_cliques,
      card_powersetCard_filter_subset (Finset.subset_univ Q) (by omega),
      Finset.card_univ, hQ_card, Nat.add_sub_cancel_left]
    simp

/-- Explicit corrected fractional `K_q^r`-weight on a hypergraph `H` with baseline `q`-clique
degree `μ`, obtained by adding the averaged `(q + r)`-clique kernel correction to the uniform
baseline `μ⁻¹`. -/
noncomputable def RGraph.quasirandomFracWeight {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (H : RGraph V r) (q : ℕ) (μ : ℝ) (Q : Finset V) : ℝ :=
  if Q ∈ H.cliques q then
    μ⁻¹ + ∑ e ∈ H.edges,
      (1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ) *
        ((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹ *
          ∑ _S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
            cliqueKernelCoeff q r (Q ∩ e).card)
  else 0

/-- Exact edge-coverage identity: whenever `r < q`, `μ ≠ 0`, and every edge of `H` lies in at
least one `(q + r)`-clique, `H.quasirandomFracWeight q μ` covers every edge with total weight
exactly `1`. -/
lemma RGraph.cliqueCover_quasirandomFracWeight {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (H : RGraph V r) (q : ℕ) (μ : ℝ) (hrq : r < q) (_hμ : μ ≠ 0)
    (hM : ∀ e ∈ H.edges, ((H.cliques (q + r)).filter (e ⊆ ·)).Nonempty)
    (e' : Finset V) (he' : e' ∈ H.edges) :
    H.cliqueCover q (H.quasirandomFracWeight q μ) e' = 1 := by
  rw [RGraph.cliqueCover]
  have h1 :
      ∑ Q ∈ (H.cliques q).filter (e' ⊆ ·), H.quasirandomFracWeight q μ Q =
      ∑ Q ∈ (H.cliques q).filter (e' ⊆ ·),
        (μ⁻¹ + ∑ e ∈ H.edges,
          (1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ) *
            ((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹ *
              ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
                cliqueKernelCoeff q r (Q ∩ e).card)) := by
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [RGraph.quasirandomFracWeight, ite_eq_left (Finset.mem_filter.mp hQ).1]
  rw [h1, Finset.sum_add_distrib]
  have h2 :
      ∑ Q ∈ (H.cliques q).filter (e' ⊆ ·),
        ∑ e ∈ H.edges,
          (1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ) *
            ((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹ *
              ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
                cliqueKernelCoeff q r (Q ∩ e).card) =
      1 - (((H.cliques q).filter (e' ⊆ ·)).card : ℝ) / μ := by
    rw [Finset.sum_comm]
    have hinner :
        ∀ e ∈ H.edges,
          ∑ Q ∈ (H.cliques q).filter (e' ⊆ ·),
            (1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ) *
              ((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹ *
                ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
                  cliqueKernelCoeff q r (Q ∩ e).card) =
          if e' = e then 1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ else 0 := by
      intro e he
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hswap :
          ∑ Q ∈ (H.cliques q).filter (e' ⊆ ·),
            ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
              cliqueKernelCoeff q r (Q ∩ e).card =
          ∑ S ∈ (H.cliques (q + r)).filter (e ⊆ ·),
            ∑ Q ∈ ((H.cliques q).filter (e' ⊆ ·)).filter (· ⊆ S),
              cliqueKernelCoeff q r (Q ∩ e).card := by
        calc
          ∑ Q ∈ (H.cliques q).filter (e' ⊆ ·),
              ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
                cliqueKernelCoeff q r (Q ∩ e).card
            = ∑ Q ∈ (H.cliques q).filter (e' ⊆ ·),
                ∑ S ∈ (H.cliques (q + r)).filter (e ⊆ ·),
                  if Q ⊆ S then cliqueKernelCoeff q r (Q ∩ e).card else 0 := by
              refine Finset.sum_congr rfl fun Q _ => ?_
              rw [Finset.sum_filter]
          _ = ∑ S ∈ (H.cliques (q + r)).filter (e ⊆ ·),
                ∑ Q ∈ (H.cliques q).filter (e' ⊆ ·),
                  if Q ⊆ S then cliqueKernelCoeff q r (Q ∩ e).card else 0 := by
              rw [Finset.sum_comm]
          _ = ∑ S ∈ (H.cliques (q + r)).filter (e ⊆ ·),
                ∑ Q ∈ ((H.cliques q).filter (e' ⊆ ·)).filter (· ⊆ S),
                  cliqueKernelCoeff q r (Q ∩ e).card := by
              refine Finset.sum_congr rfl fun S _ => ?_
              symm
              rw [Finset.sum_filter]
      rw [hswap]
      have hS_sum :
          ∀ S ∈ (H.cliques (q + r)).filter (e ⊆ ·),
            ∑ Q ∈ ((H.cliques q).filter (e' ⊆ ·)).filter (· ⊆ S),
              cliqueKernelCoeff q r (Q ∩ e).card =
            if e' = e then 1 else 0 := by
        intro S hS
        have hS_mem := Finset.mem_filter.mp hS
        have hS_clq := RGraph.mem_cliques.mp hS_mem.1
        by_cases he'S : e' ⊆ S
        · have hset :
              ((H.cliques q).filter (e' ⊆ ·)).filter (· ⊆ S) =
              (S.powersetCard q).filter (e' ⊆ ·) := by
            ext Q
            simp only [Finset.mem_filter, RGraph.mem_cliques, Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨⟨hQcard, _⟩, he'Q⟩, hQS⟩
              exact ⟨⟨hQS, hQcard⟩, he'Q⟩
            · rintro ⟨⟨hQS, hQcard⟩, he'Q⟩
              exact ⟨⟨⟨hQcard, (Finset.powersetCard_mono hQS).trans hS_clq.2⟩, he'Q⟩, hQS⟩
          rw [hset]
          exact cliqueKernel_sum_eq_ite q r hrq S e e' hS_clq.1
            (Finset.mem_powersetCard.mpr ⟨hS_mem.2, H.card_eq e he⟩)
            (Finset.mem_powersetCard.mpr ⟨he'S, H.card_eq e' he'⟩)
        · have hemp : ((H.cliques q).filter (e' ⊆ ·)).filter (· ⊆ S) = ∅ := by
            ext Q
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hQ hQS
            exact he'S (hQ.2.trans hQS)
          have hne : e' ≠ e := fun h => he'S (h ▸ hS_mem.2)
          rw [hemp, Finset.sum_empty, ite_eq_right hne]
      rw [Finset.sum_congr rfl hS_sum]
      have hM_ne : (((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos (hM e he)).ne'
      split_ifs <;> simp [inv_mul_cancel₀ hM_ne]
    rw [Finset.sum_congr rfl hinner]
    simp [he']
  rw [h2]
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Pointwise perturbation bound on `|H.quasirandomFracWeight q μ Q - μ⁻¹|` for every
`q`-clique `Q ∈ H.cliques q`. -/
lemma RGraph.abs_quasirandomFracWeight_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (H : RGraph V r) (q : ℕ) (μ ε m_min M_max : ℝ)
    (hrq : r < q) (hμ : 0 < μ) (hε : 0 ≤ ε) (hm : 0 < m_min)
    (hdeg : ∀ e ∈ H.edges,
      |(((H.cliques q).filter (e ⊆ ·)).card : ℝ) - μ| ≤ ε * μ)
    (hlow : ∀ e ∈ H.edges,
      m_min ≤ (((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ))
    (hup : ∀ Q ∈ H.cliques q,
      (((H.cliques (q + r)).filter (Q ⊆ ·)).card : ℝ) ≤ M_max)
    (Q : Finset V) (hQ : Q ∈ H.cliques q) :
    |H.quasirandomFracWeight q μ Q - μ⁻¹| ≤
      ε * m_min⁻¹ * M_max * (cliqueKernelConst q r / (q.choose r : ℝ)) := by
  simp only [RGraph.quasirandomFracWeight, hQ, ↓reduceIte, add_sub_cancel_left]
  have hswap :
      ∑ e ∈ H.edges, ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
        |cliqueKernelCoeff q r (Q ∩ e).card| =
      (((H.cliques (q + r)).filter (Q ⊆ ·)).card : ℝ) *
        (cliqueKernelConst q r / (q.choose r : ℝ)) := by
    calc
      ∑ e ∈ H.edges, ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
          |cliqueKernelCoeff q r (Q ∩ e).card|
        = ∑ e ∈ H.edges, ∑ S ∈ (H.cliques (q + r)).filter (Q ⊆ ·),
            if e ⊆ S then |cliqueKernelCoeff q r (Q ∩ e).card| else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext S
          simp [and_comm, and_left_comm]
      _ = ∑ S ∈ (H.cliques (q + r)).filter (Q ⊆ ·), ∑ e ∈ H.edges,
            if e ⊆ S then |cliqueKernelCoeff q r (Q ∩ e).card| else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ (H.cliques (q + r)).filter (Q ⊆ ·),
            (cliqueKernelConst q r / (q.choose r : ℝ)) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.mem_filter] at hS
          rcases hS with ⟨hS_cl, hQS⟩
          have hS_mem := RGraph.mem_cliques.mp hS_cl
          have hQ_mem := RGraph.mem_cliques.mp hQ
          rw [← Finset.sum_filter]
          have hfilt : H.edges.filter (· ⊆ S) = S.powersetCard r := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_powersetCard]
            constructor
            · rintro ⟨he, heS⟩
              exact ⟨heS, H.card_eq e he⟩
            · intro he
              exact ⟨hS_mem.2 (Finset.mem_powersetCard.mpr he), he.1⟩
          rw [hfilt]
          exact cliqueKernel_abs_sum_eq q r hrq S Q hS_mem.1
            (Finset.mem_powersetCard.mpr ⟨hQS, hQ_mem.1⟩)
      _ = (((H.cliques (q + r)).filter (Q ⊆ ·)).card : ℝ) *
            (cliqueKernelConst q r / (q.choose r : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hK_nonneg : 0 ≤ cliqueKernelConst q r / (q.choose r : ℝ) := by
    have h1 : (1 : ℝ) ≤ cliqueKernelConst q r := one_le_cliqueKernelConst q r hrq.le
    positivity
  calc
    |∑ e ∈ H.edges,
        (1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ) *
          ((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹ *
            ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
              cliqueKernelCoeff q r (Q ∩ e).card)|
      ≤ ∑ e ∈ H.edges,
          |(1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ) *
            ((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹ *
              ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
                cliqueKernelCoeff q r (Q ∩ e).card)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ H.edges,
          (ε * m_min⁻¹) *
            ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
              |cliqueKernelCoeff q r (Q ∩ e).card| := by
        refine Finset.sum_le_sum fun e he => ?_
        have h1 : |1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ| ≤ ε := by
          have hsub : 1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ =
              -((((H.cliques q).filter (e ⊆ ·)).card : ℝ) - μ) / μ := by
            field_simp
            ring
          rw [hsub, abs_div, abs_neg, abs_of_pos hμ]
          exact (div_le_iff₀ hμ).mpr (hdeg e he)
        have h2 : |((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹)| ≤ m_min⁻¹ := by
          have hMpos : 0 < (((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ) :=
            lt_of_lt_of_le hm (hlow e he)
          rw [abs_of_pos (inv_pos.mpr hMpos)]
          exact inv_anti₀ hm (hlow e he)
        have h3 : |∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
            cliqueKernelCoeff q r (Q ∩ e).card| ≤
            ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
              |cliqueKernelCoeff q r (Q ∩ e).card| :=
          Finset.abs_sum_le_sum_abs _ _
        have h12 : |1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ| *
            |((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹)| ≤ ε * m_min⁻¹ :=
          mul_le_mul h1 h2 (abs_nonneg _) hε
        rw [abs_mul, abs_mul]
        calc
          |1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ| *
              (|((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹)| *
                |∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
                  cliqueKernelCoeff q r (Q ∩ e).card|)
            = (|1 - (((H.cliques q).filter (e ⊆ ·)).card : ℝ) / μ| *
                |((((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ)⁻¹)|) *
              |∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
                cliqueKernelCoeff q r (Q ∩ e).card| := by ring
          _ ≤ (ε * m_min⁻¹) *
              ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
                |cliqueKernelCoeff q r (Q ∩ e).card| :=
            mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
    _ = (ε * m_min⁻¹) *
          ∑ e ∈ H.edges, ∑ S ∈ ((H.cliques (q + r)).filter (e ⊆ ·)).filter (Q ⊆ ·),
            |cliqueKernelCoeff q r (Q ∩ e).card| := by
        rw [← Finset.mul_sum]
    _ = (ε * m_min⁻¹) *
          ((((H.cliques (q + r)).filter (Q ⊆ ·)).card : ℝ) *
            (cliqueKernelConst q r / (q.choose r : ℝ))) := by
        rw [hswap]
    _ ≤ (ε * m_min⁻¹) * (M_max * (cliqueKernelConst q r / (q.choose r : ℝ))) := by
        gcongr
        exact hup Q hQ
    _ = ε * m_min⁻¹ * M_max * (cliqueKernelConst q r / (q.choose r : ℝ)) := by ring

/-- Binomial identity relating `(q, r)`-clique extension counts across sizes `r`, `q`, and
`q + r`. -/
private lemma binomial_ratio_clique_ext {n q r : ℕ} (hrq : r ≤ q) (hqn : q ≤ n) :
    (n - r).choose (q - r) * (n - q).choose r = (n - r).choose q * q.choose r := by
  have h := Nat.choose_mul (n := n - r) (k := q) (s := q - r) (Nat.sub_le q r)
  have h1 : n - r - (q - r) = n - q := by omega
  have h2 : q - (q - r) = r := by omega
  rw [Nat.choose_symm hrq, h1, h2] at h
  exact h.symm

/-- Existence of a bounded fractional `K_q^r`-decomposition for every `(q, p, ε)`-clique-quasirandom
`r`-uniform hypergraph with `r ≤ q`, `q + r ≤ |V|`, and `ε ≤ 1 / (6 * cliqueKernelConst q r)`.
The resulting clique weights all lie in `[1 / (2 * μ), 3 / (2 * μ)]`, where
`μ = p ^ (q.choose r - 1) * (|V| - r).choose (q - r)`. -/
theorem RGraph.exists_boundedFracDecomp_of_isCliqueQuasirandom
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (H : RGraph V r) (q : ℕ) (p ε : ℝ)
    (hrq : r ≤ q) (hqrn : q + r ≤ Fintype.card V)
    (hqr : H.IsCliqueQuasirandom q p ε)
    (hε : ε ≤ 1 / (6 * cliqueKernelConst q r)) :
    ∃ w : Finset V → ℝ,
      H.IsBoundedFracDecomp q w
        (1 / (2 * (p ^ (q.choose r - 1) * ((Fintype.card V - r).choose (q - r) : ℝ))))
        (3 / (2 * (p ^ (q.choose r - 1) * ((Fintype.card V - r).choose (q - r) : ℝ)))) := by
  rcases eq_or_lt_of_le hrq with rfl | hrq_lt
  · refine ⟨fun Q => if Q ∈ H.cliques r then 1 else 0, ?_, ?_⟩
    · refine ⟨fun Q hQ => by simp [hQ], fun Q hQ => by simp [hQ], fun e he => ?_⟩
      have he_card : e.card = r := H.card_eq e he
      have he_cl : e ∈ H.cliques r := by
        rw [RGraph.mem_cliques]
        refine ⟨he_card, fun e' he' => ?_⟩
        rw [Finset.mem_powersetCard] at he'
        have : e' = e := Finset.eq_of_subset_of_card_le he'.1 (by omega)
        rwa [this]
      have hfilt : (H.cliques r).filter (e ⊆ ·) = {e} := by
        ext Q
        simp only [Finset.mem_filter, RGraph.mem_cliques, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hQcard, _⟩, heQ⟩
          exact (Finset.eq_of_subset_of_card_le heQ (by omega)).symm
        · rintro rfl
          exact ⟨(RGraph.mem_cliques).mp he_cl, Finset.Subset.rfl⟩
      simp [RGraph.cliqueCover, hfilt, he_cl]
    · intro Q hQ
      simp [hQ]
      norm_num
  set μ : ℝ := p ^ (q.choose r - 1) * ((Fintype.card V - r).choose (q - r) : ℝ)
  set C : ℝ := cliqueKernelConst q r
  have hC1 : 1 ≤ C := one_le_cliqueKernelConst q r hrq
  have hCpos : 0 < C := by linarith
  have hε_le_sixth : ε ≤ 1 / 6 := by
    have : 1 / (6 * C) ≤ 1 / 6 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hμ_pos : 0 < μ := by
    have hch : 0 < (Fintype.card V - r).choose (q - r) := Nat.choose_pos (by omega)
    exact mul_pos (pow_pos hqr.p_pos _) (Nat.cast_pos.mpr hch)
  set m_min : ℝ := (1 - ε) * (p ^ ((q + r).choose r - 1) * ((Fintype.card V - r).choose q : ℝ))
  set M_max : ℝ :=
    (1 + ε) * (p ^ ((q + r).choose r - q.choose r) * ((Fintype.card V - q).choose r : ℝ))
  have hm_pos : 0 < m_min := by
    have hch : 0 < (Fintype.card V - r).choose q := Nat.choose_pos (by omega)
    exact mul_pos h1mε_pos (mul_pos (pow_pos hqr.p_pos _) (Nat.cast_pos.mpr hch))
  have hM : ∀ e ∈ H.edges, ((H.cliques (q + r)).filter (e ⊆ ·)).Nonempty := by
    intro e he
    have hle := hqr.edge_extClique_lower e he
    have hpos : (0 : ℝ) < (((H.cliques (q + r)).filter (e ⊆ ·)).card : ℝ) :=
      lt_of_lt_of_le hm_pos hle
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hqr_pos : (0 : ℝ) < (q.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrq)
  have hp_exp : p ^ ((q + r).choose r - q.choose r) * p ^ (q.choose r - 1) =
      p ^ ((q + r).choose r - 1) := by
    rw [← pow_add]
    congr 1
    have h1 : 1 ≤ q.choose r := Nat.choose_pos hrq
    have h2 : q.choose r ≤ (q + r).choose r := Nat.choose_le_choose r (Nat.le_add_right q r)
    omega
  have hbin : ((Fintype.card V - r).choose (q - r) : ℝ) * ((Fintype.card V - q).choose r : ℝ) =
      ((Fintype.card V - r).choose q : ℝ) * (q.choose r : ℝ) := by
    exact_mod_cast binomial_ratio_clique_ext hrq (by omega)
  have hratio : m_min⁻¹ * M_max * (C / (q.choose r : ℝ)) = ((1 + ε) / (1 - ε)) * C * μ⁻¹ := by
    have hkey : M_max * μ * (1 - ε) = m_min * (q.choose r : ℝ) * (1 + ε) := by
      simp only [M_max, m_min, μ]
      calc (1 + ε) * (p ^ ((q + r).choose r - q.choose r) * ↑((Fintype.card V - q).choose r)) *
            (p ^ (q.choose r - 1) * ↑((Fintype.card V - r).choose (q - r))) * (1 - ε)
          = (1 - ε) * ((p ^ ((q + r).choose r - q.choose r) * p ^ (q.choose r - 1)) *
            (↑((Fintype.card V - r).choose (q - r)) * ↑((Fintype.card V - q).choose r))) * (1
                + ε) := by
            ring
        _ = (1 - ε) * (p ^ ((q + r).choose r - 1) *
            (↑((Fintype.card V - r).choose q) * ↑(q.choose r))) * (1 + ε) := by
            rw [hp_exp, hbin]
        _ = (1 - ε) * (p ^ ((q + r).choose r - 1) * ↑((Fintype.card V - r).choose q)) *
            ↑(q.choose r) * (1 + ε) := by
            ring
    have h1 : m_min⁻¹ * M_max * (C / (q.choose r : ℝ)) * (m_min * (q.choose r : ℝ) * (1 - ε) * μ) =
        ((1 + ε) / (1 - ε)) * C * μ⁻¹ * (m_min * (q.choose r : ℝ) * (1 - ε) * μ) := by
      calc m_min⁻¹ * M_max * (C / (q.choose r : ℝ)) * (m_min * (q.choose r : ℝ) * (1 - ε) * μ)
          = (m_min⁻¹ * m_min) * ((q.choose r : ℝ)⁻¹ * (q.choose r : ℝ)) * C *
              (M_max * μ * (1 - ε)) := by
            rw [div_eq_mul_inv]; ring
        _ = 1 * 1 * C * (m_min * (q.choose r : ℝ) * (1 + ε)) := by
            rw [inv_mul_cancel₀ hm_pos.ne', inv_mul_cancel₀ hqr_pos.ne', hkey]
        _ = ((1 + ε) * ((1 - ε)⁻¹ * (1 - ε))) * C * (μ⁻¹ * μ) * (m_min * (q.choose r : ℝ)) := by
            rw [inv_mul_cancel₀ h1mε_pos.ne', inv_mul_cancel₀ hμ_pos.ne']; ring
        _ = ((1 + ε) / (1 - ε)) * C * μ⁻¹ * (m_min * (q.choose r : ℝ) * (1 - ε) * μ) := by
            rw [div_eq_mul_inv]; ring
    exact mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hm_pos.ne' hqr_pos.ne') h1mε_pos.ne') hμ_pos.ne') h1
  have hbound : ∀ Q ∈ H.cliques q,
      1 / (2 * μ) ≤ H.quasirandomFracWeight q μ Q ∧
        H.quasirandomFracWeight q μ Q ≤ 3 / (2 * μ) := by
    intro Q hQ
    have habs := H.abs_quasirandomFracWeight_sub_le q μ ε m_min M_max hrq_lt hμ_pos
      hqr.eps_nonneg hm_pos hqr.edge_qClique_approx hqr.edge_extClique_lower
      hqr.qClique_extClique_upper Q hQ
    have hεC : ε * C ≤ 1 / 6 := by
      have h1 : ε * (6 * C) ≤ 1 := (le_div_iff₀ (by linarith)).mp hε
      linarith
    have hfrac : (1 + ε) / (1 - ε) ≤ 3 := by
      rw [div_le_iff₀ h1mε_pos]
      linarith
    have hhalf : ε * (((1 + ε) / (1 - ε)) * C * μ⁻¹) ≤ (1 / 2) * μ⁻¹ := by
      have h1 : ε * C * ((1 + ε) / (1 - ε)) ≤ (1 / 6) * 3 := by
        apply mul_le_mul hεC hfrac (div_nonneg (by linarith [hqr.eps_nonneg]) h1mε_pos.le)
          (by norm_num)
      have h2 : ε * C * ((1 + ε) / (1 - ε)) ≤ 1 / 2 := by linarith
      have h3 : ε * (((1 + ε) / (1 - ε)) * C * μ⁻¹) =
          (ε * C * ((1 + ε) / (1 - ε))) * μ⁻¹ := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hμ_pos.le)
    have habs' : |H.quasirandomFracWeight q μ Q - μ⁻¹| ≤ (1 / 2) * μ⁻¹ := by
      calc |H.quasirandomFracWeight q μ Q - μ⁻¹|
          ≤ ε * m_min⁻¹ * M_max * (C / (q.choose r : ℝ)) := habs
        _ = ε * (m_min⁻¹ * M_max * (C / (q.choose r : ℝ))) := by ring
        _ = ε * (((1 + ε) / (1 - ε)) * C * μ⁻¹) := by rw [hratio]
        _ ≤ (1 / 2) * μ⁻¹ := hhalf
    rw [abs_sub_le_iff] at habs'
    have hL : 1 / (2 * μ) = μ⁻¹ - (1 / 2) * μ⁻¹ := by
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      field_simp
      ring
    have hU : 3 / (2 * μ) = μ⁻¹ + (1 / 2) * μ⁻¹ := by
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      field_simp
      ring
    constructor <;> linarith
  refine ⟨H.quasirandomFracWeight q μ, ⟨?_, ?_, ?_⟩, hbound⟩
  · intro Q hQ
    have hL := (hbound Q hQ).1
    have hpos : 0 ≤ 1 / (2 * μ) := by positivity
    linarith
  · intro Q hQ
    simp [RGraph.quasirandomFracWeight, hQ]
  · intro e he
    exact H.cliqueCover_quasirandomFracWeight q μ hrq_lt hμ_pos.ne' hM e he

end PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.FractionalDesign
