module

public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic

/-!
# Gyürki's π-Join Construction of Directed Strongly Regular Graphs

This module develops Gyürki's `π`-join construction of infinite families of directed strongly
regular graphs from equitable vertex partitions, proved under standard Lean axioms:

1. **π-join partitions (`PaperLib.Digraph.IsPiJoinPartition`)**:
   A vertex partition `part : V → Fin a` of a finite digraph `D` into `a` fibers each of size `b`
   (hence `|V| = a * b`) such that for every vertex `p : V` and part index `i : Fin a`, the number
   of arcs from fiber `i` into `p` equals `l + b - k` (in `ℤ`) when `part p = i` and `μ` when
   `part p ≠ i`. Allowing `l : ℤ` covers degenerate base digraphs such as empty graphs (`l = -1`).
2. **The π-join digraph (`PaperLib.Digraph.piJoin`)**:
   On vertex set `V × ZMod (u * a + 1)`, each layer `V × {g}` carries a copy of `D`, and between
   distinct layers there is an arc `(x, g) → (y, h)` whenever
   `(h - g).val ∈ Set.Icc ((part y).val * u + 1) (((part y).val + 1) * u)`.
3. **DSRG parameter theorem**:
   - `PaperLib.Digraph.piJoin_isDSRGWith_int`: general integer-`l` theorem producing a DSRG with
     parameters `(v + u * a * v, k + u * v, t + u * b, (l + u * b).toNat, μ + u * b)`.
   - `PaperLib.Digraph.IsDSRGWith.piJoin` and `PaperLib.Digraph.IsProperDSRGWith.piJoin`:
     `ℕ`-parameter corollaries for `(v, k, t, l, μ)`-DSRGs.
   - `PaperLib.Digraph.piJoin_bot_fin_two`: applying `π`-join to `⊥ : Digraph (Fin 2)` with
     `part = id` (`a = 2, b = 1, l = -1`) yields an infinite family of proper
     `(4 * u + 2, 2 * u, u, u - 1, u)`-DSRGs for all `u ≥ 1`.

## Main definitions

- `PaperLib.Digraph.IsPiJoinPartition`: equitable `π`-join partition predicate on a digraph.
- `PaperLib.Digraph.piJoin`: Gyürki's `π`-join digraph on `V × ZMod (u * a + 1)`.

## Main results

- `PaperLib.Digraph.isPiJoinPartition_iff`, `PaperLib.Digraph.isPiJoinPartition_iff_filter_card`,
  `PaperLib.Digraph.IsPiJoinPartition.card_eq`: characterizations and cardinality of a `π`-join
  partition.
- `PaperLib.Digraph.piJoin_adj`, `PaperLib.Digraph.isLoopless_piJoin`: adjacency and looplessness
  of the `π`-join digraph.
- `PaperLib.Digraph.piJoin_isDSRGWith_int`, `PaperLib.Digraph.IsDSRGWith.piJoin`,
  `PaperLib.Digraph.IsProperDSRGWith.piJoin`: DSRG and proper-DSRG parameter theorems for `π`-joins.
- `PaperLib.Digraph.piJoin_bot_fin_two`, `PaperLib.Digraph.exists_isPiJoinPartition_and_not`:
  infinite family from `⊥` on `Fin 2` and positive/negative partition witnesses.

## References

- A. M. Duval, *A directed graph version of strongly regular graphs*, J. Combin. Theory Ser. A
  **47** (1988), 71–100, doi:10.1016/0097-3165(88)90043-x.
- C. D. Godsil, *Compact graphs and equitable partitions*, Linear Algebra Appl. **255** (1997),
  259–266, doi:10.1016/s0024-3795(97)83595-1.
- M. Klin, A. Munemasa, M. Muzychuk, and P.-H. Zieschang, *Directed strongly regular graphs
  obtained from coherent algebras*, Linear Algebra Appl. **377** (2004), 83–109,
  doi:10.1016/j.laa.2003.06.020.
- L. K. Jørgensen, *New mixed Moore graphs and directed strongly regular graphs*, Discrete Math.
  **338** (2015), 1011–1016, doi:10.1016/j.disc.2015.01.013.
- C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, New York, 2001,
  doi:10.1007/978-1-4613-0163-9.
-/

public section

open Finset Function

namespace PaperLib.Digraph

open _root_.Digraph

section PiJoinDefs

/-- A `π`-join partition of a digraph `D` into `a` parts of equal size `b`:
every fiber `{w | part w = i}` has cardinality `b`, and for every vertex `p` and part index `i`,
the number of arcs from fiber `i` to `p` equals `l + b - k` (in `ℤ`) if `part p = i` and `μ`
otherwise. -/
@[expose] def IsPiJoinPartition {V : Type*} {a : ℕ} (D : _root_.Digraph V) (part : V → Fin a)
    (b k : ℕ) (l : ℤ) (μ : ℕ) : Prop :=
  (∀ i : Fin a, {w : V | part w = i}.ncard = b) ∧
    ∀ (p : V) (i : Fin a),
      ({w : V | part w = i ∧ D.Adj w p}.ncard : ℤ) = if part p = i then l + b - k else μ

/-- Definitional unfolding of `PaperLib.Digraph.IsPiJoinPartition`. -/
lemma isPiJoinPartition_def {V : Type*} {a : ℕ} (D : _root_.Digraph V) (part : V → Fin a)
    (b k : ℕ) (l : ℤ) (μ : ℕ) :
    IsPiJoinPartition D part b k l μ =
      ((∀ i : Fin a, {w : V | part w = i}.ncard = b) ∧
        ∀ (p : V) (i : Fin a),
          ({w : V | part w = i ∧ D.Adj w p}.ncard : ℤ) = if part p = i then l + b - k else μ) :=
  rfl

/-- Characterization of `PaperLib.Digraph.IsPiJoinPartition`. -/
theorem isPiJoinPartition_iff {V : Type*} {a : ℕ} {D : _root_.Digraph V}
    {part : V → Fin a} {b k : ℕ} {l : ℤ} {μ : ℕ} :
    IsPiJoinPartition D part b k l μ ↔
      (∀ i : Fin a, {w : V | part w = i}.ncard = b) ∧
        ∀ (p : V) (i : Fin a),
          ({w : V | part w = i ∧ D.Adj w p}.ncard : ℤ) = if part p = i then l + b - k else μ :=
  .rfl

/-- Equivalent `Finset.filter`-cardinality characterization of `PaperLib.Digraph.IsPiJoinPartition`
when `D.Adj` is decidable. -/
theorem isPiJoinPartition_iff_filter_card {V : Type*} [Fintype V] {a : ℕ} {D : _root_.Digraph V}
    [DecidableRel D.Adj] {part : V → Fin a} {b k : ℕ} {l : ℤ} {μ : ℕ} :
    IsPiJoinPartition D part b k l μ ↔
      (∀ i : Fin a, (Finset.univ.filter fun w : V ↦ part w = i).card = b) ∧
        ∀ (p : V) (i : Fin a),
          ((Finset.univ.filter fun w : V ↦ part w = i ∧ D.Adj w p).card : ℤ) =
            if part p = i then l + b - k else μ := by
  have h1 : ∀ i : Fin a,
      {w : V | part w = i}.ncard = (Finset.univ.filter fun w : V ↦ part w = i).card := fun i ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  have h2 : ∀ (p : V) (i : Fin a),
      {w : V | part w = i ∧ D.Adj w p}.ncard =
        (Finset.univ.filter fun w : V ↦ part w = i ∧ D.Adj w p).card := fun p i ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  simp only [isPiJoinPartition_iff, h1, h2]

/-- Every fiber of a `π`-join partition has cardinality `b`. -/
theorem IsPiJoinPartition.ncard_fiber {V : Type*} {a : ℕ} {D : _root_.Digraph V}
    {part : V → Fin a} {b k : ℕ} {l : ℤ} {μ : ℕ}
    (h : IsPiJoinPartition D part b k l μ) (i : Fin a) :
    {w : V | part w = i}.ncard = b := h.1 i

/-- Number of arcs from fiber `i` into vertex `p` in a `π`-join partition. -/
theorem IsPiJoinPartition.ncard_inNeighbor_fiber {V : Type*} {a : ℕ} {D : _root_.Digraph V}
    {part : V → Fin a} {b k : ℕ} {l : ℤ} {μ : ℕ}
    (h : IsPiJoinPartition D part b k l μ) (p : V) (i : Fin a) :
    ({w : V | part w = i ∧ D.Adj w p}.ncard : ℤ) = if part p = i then l + b - k else μ :=
  h.2 p i

/-- The vertex set of a digraph admitting an `(a, b)` `π`-join partition has size `a * b`. -/
theorem IsPiJoinPartition.card_eq {V : Type*} [Fintype V] {a : ℕ} {D : _root_.Digraph V}
    {part : V → Fin a} {b k : ℕ} {l : ℤ} {μ : ℕ}
    (h : IsPiJoinPartition D part b k l μ) : Fintype.card V = a * b := by
  have hfib : ∀ i : Fin a, (Finset.univ.filter fun w : V ↦ part w = i).card = b := fun i ↦ by
    rw [← h.ncard_fiber i, ← Set.ncard_coe_finset]; congr 1; ext w; simp
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ = ∑ i : Fin a, (Finset.univ.filter fun w : V ↦ part w = i).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := part) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    _ = ∑ _i : Fin a, b := Finset.sum_congr rfl fun i _ ↦ hfib i
    _ = a * b := by simp

/-- Gyürki's `π`-join digraph `piJoin D part u` on `V × ZMod (u * a + 1)`:
each layer `V × {g}` carries a copy of `D`, and between distinct layers `(x, g) → (y, h)` iff
`(h - g).val ∈ Set.Icc ((part y).val * u + 1) (((part y).val + 1) * u)`. -/
@[expose] def piJoin {V : Type*} {a : ℕ} (D : _root_.Digraph V) (part : V → Fin a) (u : ℕ) :
    _root_.Digraph (V × ZMod (u * a + 1)) where
  Adj p q :=
    (p.2 = q.2 ∧ D.Adj p.1 q.1) ∨
      (p.2 ≠ q.2 ∧ (q.2 - p.2).val ∈ Set.Icc ((part q.1).val * u + 1) (((part q.1).val + 1) * u))

/-- Definitional unfolding of `PaperLib.Digraph.piJoin`. -/
lemma piJoin_def {V : Type*} {a : ℕ} (D : _root_.Digraph V) (part : V → Fin a) (u : ℕ) :
    piJoin D part u =
      ⟨fun p q ↦ (p.2 = q.2 ∧ D.Adj p.1 q.1) ∨
        (p.2 ≠ q.2 ∧
          (q.2 - p.2).val ∈ Set.Icc ((part q.1).val * u + 1) (((part q.1).val + 1) * u))⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.piJoin`. -/
@[simp, grind =] theorem piJoin_adj {V : Type*} {a : ℕ} (D : _root_.Digraph V) (part : V → Fin a)
    (u : ℕ) (p q : V × ZMod (u * a + 1)) :
    (piJoin D part u).Adj p q ↔
      (p.2 = q.2 ∧ D.Adj p.1 q.1) ∨
        (p.2 ≠ q.2 ∧
          (q.2 - p.2).val ∈ Set.Icc ((part q.1).val * u + 1) (((part q.1).val + 1) * u)) := .rfl

/-- The `π`-join of a loopless digraph is loopless. -/
theorem isLoopless_piJoin {V : Type*} {a : ℕ} {D : _root_.Digraph V} (h : D.IsLoopless)
    (part : V → Fin a) (u : ℕ) : (piJoin D part u).IsLoopless := by
  rintro p (⟨_, hadj⟩ | ⟨hne, _⟩)
  · exact h p.1 hadj
  · exact hne rfl

end PiJoinDefs

section PiJoinMain

private def piInterval {a : ℕ} (u : ℕ) (i : Fin a) : Set (ZMod (u * a + 1)) :=
  {d | d.val ∈ Set.Icc (i.val * u + 1) ((i.val + 1) * u)}

private lemma piInterval_zero_notMem {a : ℕ} (u : ℕ) (i : Fin a) :
    (0 : ZMod (u * a + 1)) ∉ piInterval u i := by
  intro h
  have h1 : i.val * u + 1 ≤ (0 : ZMod (u * a + 1)).val := h.1
  rw [ZMod.val_zero] at h1
  omega

private lemma piInterval_ncard {a : ℕ} (u : ℕ) (i : Fin a) :
    (piInterval u i).ncard = u := by
  have hbound : (i.val + 1) * u < u * a + 1 := by
    have hi : i.val + 1 ≤ a := i.isLt
    have hmul : (i.val + 1) * u ≤ a * u := Nat.mul_le_mul_right u hi
    linarith [mul_comm a u]
  have hbij : Set.BijOn (fun k : ℕ ↦ (k : ZMod (u * a + 1)))
      (Finset.Icc (i.val * u + 1) ((i.val + 1) * u) : Set ℕ) (piInterval u i) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      have hklt : k < u * a + 1 := lt_of_le_of_lt hk.2 hbound
      change ((k : ZMod (u * a + 1)).val) ∈ Set.Icc (i.val * u + 1) ((i.val + 1) * u)
      rw [ZMod.val_natCast_of_lt hklt]
      exact hk
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      have h1 : k₁ < u * a + 1 := lt_of_le_of_lt hk₁.2 hbound
      have h2 : k₂ < u * a + 1 := lt_of_le_of_lt hk₂.2 hbound
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · intro d hd
      refine ⟨d.val, ?_, ZMod.natCast_zmod_val d⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact hd
  rw [← hbij.ncard_eq, Set.ncard_coe_finset, Nat.card_Icc, add_mul, one_mul]
  omega

private lemma piInterval_existsUnique {a : ℕ} (u : ℕ) {d : ZMod (u * a + 1)} (hd : d ≠ 0) :
    ∃! i : Fin a, d ∈ piInterval u i := by
  have hpos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0)
  have hlt : d.val < u * a + 1 := ZMod.val_lt d
  have hu : 0 < u := by
    by_contra hu0
    have hu_eq : u = 0 := Nat.eq_zero_of_not_pos hu0
    subst hu_eq
    omega
  set q := (d.val - 1) / u
  have hqlt : q < a := by
    rw [Nat.div_lt_iff_lt_mul hu]
    have hlt' : d.val - 1 < u * a := by omega
    linarith [mul_comm u a]
  have hqmem : d ∈ piInterval u ⟨q, hqlt⟩ := by
    change q * u + 1 ≤ d.val ∧ d.val ≤ (q + 1) * u
    have hdiv : u * q + (d.val - 1) % u = d.val - 1 := Nat.div_add_mod (d.val - 1) u
    have hmod : (d.val - 1) % u < u := Nat.mod_lt (d.val - 1) hu
    have hcomm : q * u = u * q := mul_comm q u
    rw [add_mul, one_mul, hcomm]
    omega
  refine ⟨⟨q, hqlt⟩, hqmem, ?_⟩
  intro j hj
  ext
  have h1 : j.val * u + 1 ≤ d.val := hj.1
  have h2 : d.val ≤ (j.val + 1) * u := hj.2
  have h3 : q * u + 1 ≤ d.val := hqmem.1
  have h4 : d.val ≤ (q + 1) * u := hqmem.2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
  · have : (j.val + 1) * u ≤ q * u := Nat.mul_le_mul_right u hlt'
    omega
  · have : (q + 1) * u ≤ j.val * u := Nat.mul_le_mul_right u hgt'
    omega

private lemma piJoin_adj_iff_piInterval {V : Type*} {a : ℕ} (D : _root_.Digraph V) (part : V →
    Fin a)
    (u : ℕ) (p q : V × ZMod (u * a + 1)) :
    (piJoin D part u).Adj p q ↔
      (p.2 = q.2 ∧ D.Adj p.1 q.1) ∨ q.2 - p.2 ∈ piInterval u (part q.1) := by
  simp only [piJoin_adj, piInterval, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · refine .inr ⟨fun heq ↦ ?_, h⟩
      rw [heq, sub_self] at h
      exact piInterval_zero_notMem u (part q.1) h

private lemma ncard_piJoin_cross_step {V : Type*} [Finite V] {a b u : ℕ}
    {part : V → Fin a} (hfib : ∀ i : Fin a, {w : V | part w = i}.ncard = b)
    (g : ZMod (u * a + 1)) (R : Set (ZMod (u * a + 1))) (hgR : g ∉ R) :
    ({w : V × ZMod (u * a + 1) | w.2 - g ∈ piInterval u (part w.1) ∧ w.2 ∈ R}).ncard =
      R.ncard * b := by
  classical
  have hRfin : R.Finite := Set.toFinite R
  have hSfin : ({w : V × ZMod (u * a + 1) |
      w.2 - g ∈ piInterval u (part w.1) ∧ w.2 ∈ R}).Finite := Set.toFinite _
  have hbiU : hSfin.toFinset = hRfin.toFinset.biUnion fun r ↦
      (Set.toFinite {w : V × ZMod (u * a + 1) |
        w.2 = r ∧ w.2 - g ∈ piInterval u (part w.1)}).toFinset := by
    ext ⟨z, r⟩
    simp [Set.Finite.mem_toFinset, and_comm]
  have hdisj : (hRfin.toFinset : Set (ZMod (u * a + 1))).PairwiseDisjoint fun r ↦
      (Set.toFinite {w : V × ZMod (u * a + 1) |
        w.2 = r ∧ w.2 - g ∈ piInterval u (part w.1)}).toFinset := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    rw [Set.Finite.mem_toFinset] at hw1 hw2
    exact hne (hw1.1.symm.trans hw2.1)
  have hterm : ∀ r ∈ hRfin.toFinset,
      (Set.toFinite {w : V × ZMod (u * a + 1) |
        w.2 = r ∧ w.2 - g ∈ piInterval u (part w.1)}).toFinset.card = b := by
    intro r hr
    rw [Set.Finite.mem_toFinset] at hr
    rw [← Set.ncard_eq_toFinset_card]
    have hne : r - g ≠ 0 := sub_ne_zero.mpr fun hrg ↦ hgR (hrg ▸ hr)
    obtain ⟨i, hi, huniq⟩ := piInterval_existsUnique u hne
    have hbij : Set.BijOn (fun w : V × ZMod (u * a + 1) ↦ w.1)
        {w : V × ZMod (u * a + 1) | w.2 = r ∧ w.2 - g ∈ piInterval u (part w.1)}
        {z : V | part z = i} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨z, r'⟩ ⟨hr', hmem⟩
        dsimp only at hr' hmem; subst hr'
        exact huniq (part z) hmem
      · rintro ⟨z₁, r₁⟩ ⟨hr₁, _⟩ ⟨z₂, r₂⟩ ⟨hr₂, _⟩ heq
        dsimp only at hr₁ hr₂ heq; exact Prod.ext heq (hr₁.trans hr₂.symm)
      · intro z hz
        exact ⟨(z, r), ⟨rfl, hz.symm ▸ hi⟩, rfl⟩
    rw [hbij.ncard_eq, hfib i]
  rw [Set.ncard_eq_toFinset_card _ hSfin, hbiU, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    Set.ncard_eq_toFinset_card R hRfin]

private lemma piInterval_sub_left_ncard {a : ℕ} (u : ℕ) (h : ZMod (u * a + 1)) (i : Fin a) :
    ({r : ZMod (u * a + 1) | h - r ∈ piInterval u i}).ncard = u := by
  have hbij : Set.BijOn (fun r : ZMod (u * a + 1) ↦ h - r)
      {r : ZMod (u * a + 1) | h - r ∈ piInterval u i} (piInterval u i) :=
    ⟨fun _ hr ↦ hr, fun r₁ _ r₂ _ heq ↦ sub_right_injective heq,
      fun d hd ↦ ⟨h - d, by simpa using hd, by ring⟩⟩
  rw [hbij.ncard_eq, piInterval_ncard]

private lemma piInterval_sub_right_ncard {a : ℕ} (u : ℕ) (g : ZMod (u * a + 1)) (i : Fin a) :
    ({r : ZMod (u * a + 1) | r - g ∈ piInterval u i}).ncard = u := by
  have hbij : Set.BijOn (fun r : ZMod (u * a + 1) ↦ r - g)
      {r : ZMod (u * a + 1) | r - g ∈ piInterval u i} (piInterval u i) :=
    ⟨fun _ hr ↦ hr, fun r₁ _ r₂ _ heq ↦ sub_left_injective heq,
      fun d hd ↦ ⟨d + g, by simpa using hd, by ring⟩⟩
  rw [hbij.ncard_eq, piInterval_ncard]

private lemma isRegularOfDegree_piJoin {V : Type*} [Fintype V] {a : ℕ} {D : _root_.Digraph V}
    {part : V → Fin a} {v k u : ℕ} (hv : Fintype.card V = v) (hreg : D.IsRegularOfDegree k) :
    (piJoin D part u).IsRegularOfDegree (k + u * v) := by
  classical
  have hreg_out : ∀ x : V, (D.outNeighborSet x).ncard = k := fun x ↦ by
    rw [← outDegree_eq_ncard, hreg.outDegree_eq]
  have hreg_in : ∀ x : V, (D.inNeighborSet x).ncard = k := fun x ↦ by
    rw [← inDegree_eq_ncard, hreg.inDegree_eq]
  intro ⟨x, g⟩
  constructor
  · rw [outDegree_eq_ncard]
    have hset : (piJoin D part u).outNeighborSet (x, g) =
        (D.outNeighborSet x ×ˢ {g}) ∪
          {q : V × ZMod (u * a + 1) | q.2 - g ∈ piInterval u (part q.1)} := by
      ext ⟨y, h⟩
      simp only [mem_outNeighborSet_iff, piJoin_adj_iff_piInterval, Set.mem_union,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq, eq_comm]
      exact ⟨fun hh ↦ hh.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) id,
        fun hh ↦ hh.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) id⟩
    have hdisj : Disjoint (D.outNeighborSet x ×ˢ ({g} : Set (ZMod (u * a + 1))))
        {q : V × ZMod (u * a + 1) | q.2 - g ∈ piInterval u (part q.1)} :=
      Set.disjoint_left.mpr fun ⟨y, h⟩ h1 h2 ↦ by
        have hg : h = g := h1.2
        have h2' : h - g ∈ piInterval u (part y) := h2
        rw [hg, sub_self] at h2'
        exact piInterval_zero_notMem u (part y) h2'
    have hcross : ({q : V × ZMod (u * a + 1) | q.2 - g ∈ piInterval u (part q.1)}).ncard =
        u * v := by
      have hCfin : ({q : V × ZMod (u * a + 1) |
          q.2 - g ∈ piInterval u (part q.1)}).Finite := Set.toFinite _
      have hbiU : hCfin.toFinset = Finset.univ.biUnion fun y : V ↦
          (Set.toFinite (({y} : Set V) ×ˢ
            {h : ZMod (u * a + 1) | h - g ∈ piInterval u (part y)})).toFinset := by
        ext ⟨y, h⟩; simp
      have hdisjU : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint fun y : V ↦
          (Set.toFinite (({y} : Set V) ×ˢ
            {h : ZMod (u * a + 1) | h - g ∈ piInterval u (part y)})).toFinset := by
        intro y₁ _ y₂ _ hne
        refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
        rw [Set.Finite.mem_toFinset] at hq1 hq2
        exact hne (hq1.1.symm.trans hq2.1)
      have hterm : ∀ y ∈ (Finset.univ : Finset V),
          (Set.toFinite (({y} : Set V) ×ˢ
            {h : ZMod (u * a + 1) | h - g ∈ piInterval u (part y)})).toFinset.card = u := by
        intro y _
        rw [← Set.ncard_eq_toFinset_card, Set.ncard_prod, Set.ncard_singleton, one_mul,
          piInterval_sub_right_ncard]
      rw [Set.ncard_eq_toFinset_card _ hCfin, hbiU, Finset.card_biUnion hdisjU,
        Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, hv,
        mul_comm]
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_prod,
      hreg_out x, Set.ncard_singleton, mul_one, hcross]
  · rw [inDegree_eq_ncard]
    have hset : (piJoin D part u).inNeighborSet (x, g) =
        (D.inNeighborSet x ×ˢ {g}) ∪
          (Set.univ ×ˢ {h : ZMod (u * a + 1) | g - h ∈ piInterval u (part x)}) := by
      ext ⟨y, h⟩
      simp only [mem_inNeighborSet_iff, piJoin_adj_iff_piInterval, Set.mem_union,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun hh ↦ hh.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) id,
        fun hh ↦ hh.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) id⟩
    have hdisj : Disjoint (D.inNeighborSet x ×ˢ ({g} : Set (ZMod (u * a + 1))))
        ((Set.univ : Set V) ×ˢ {h : ZMod (u * a + 1) | g - h ∈ piInterval u (part x)}) :=
      Set.disjoint_left.mpr fun ⟨y, h⟩ h1 h2 ↦ by
        have hg : h = g := h1.2
        have h2' : g - h ∈ piInterval u (part x) := h2.2
        rw [hg, sub_self] at h2'
        exact piInterval_zero_notMem u (part x) h2'
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_prod,
      hreg_in x, Set.ncard_singleton, mul_one, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card, hv, piInterval_sub_left_ncard, mul_comm]

private lemma ncard_piJoin_same_layer {V : Type*} [Finite V] {a b k μ u : ℕ} {l : ℤ}
    {D : _root_.Digraph V} {part : V → Fin a} (hpart : IsPiJoinPartition D part b k l μ)
    (x y : V) (g : ZMod (u * a + 1)) :
    ((piJoin D part u).outNeighborSet (x, g) ∩ (piJoin D part u).inNeighborSet (y, g)).ncard =
      (D.outNeighborSet x ∩ D.inNeighborSet y).ncard + u * b := by
  let R : Set (ZMod (u * a + 1)) := {r | g - r ∈ piInterval u (part y)}
  have hgR : g ∉ R := by
    intro hg; change g - g ∈ piInterval u (part y) at hg
    rw [sub_self] at hg; exact piInterval_zero_notMem u (part y) hg
  have hset :
      (piJoin D part u).outNeighborSet (x, g) ∩ (piJoin D part u).inNeighborSet (y, g) =
        ((D.outNeighborSet x ∩ D.inNeighborSet y) ×ˢ {g}) ∪
          {w : V × ZMod (u * a + 1) | w.2 - g ∈ piInterval u (part w.1) ∧ w.2 ∈ R} := by
    ext ⟨z, r⟩
    simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
      piJoin_adj_iff_piInterval, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, R]
    constructor
    · rintro ⟨(⟨h1, h2⟩ | h1), (⟨h3, h4⟩ | h3)⟩
      · exact .inl ⟨⟨h2, h4⟩, h1.symm⟩
      · rw [← h1, sub_self] at h3; exact (piInterval_zero_notMem u (part y) h3).elim
      · rw [h3, sub_self] at h1; exact (piInterval_zero_notMem u (part z) h1).elim
      · exact .inr ⟨h1, h3⟩
    · rintro (⟨⟨h1, h2⟩, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨.inl ⟨rfl, h1⟩, .inl ⟨rfl, h2⟩⟩
      · exact ⟨.inr h1, .inr h2⟩
  have hdisj : Disjoint
      ((D.outNeighborSet x ∩ D.inNeighborSet y) ×ˢ ({g} : Set (ZMod (u * a + 1))))
      {w : V × ZMod (u * a + 1) | w.2 - g ∈ piInterval u (part w.1) ∧ w.2 ∈ R} :=
    Set.disjoint_left.mpr fun w hw1 hw2 ↦ hgR (hw1.2 ▸ hw2.2)
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_prod,
    Set.ncard_singleton, mul_one, ncard_piJoin_cross_step hpart.ncard_fiber g R hgR,
    piInterval_sub_left_ncard u g (part y)]

private lemma ncard_piJoin_diff_layer {V : Type*} [Fintype V] {a b k μ u : ℕ} {l : ℤ}
    {D : _root_.Digraph V} {part : V → Fin a} (hreg : D.IsRegularOfDegree k)
    (hpart : IsPiJoinPartition D part b k l μ) (x y : V) {g h : ZMod (u * a + 1)} (hgh : g ≠ h)
    [Decidable (h - g ∈ piInterval u (part y))] :
    (((piJoin D part u).outNeighborSet (x, g) ∩
      (piJoin D part u).inNeighborSet (y, h)).ncard : ℤ) =
        if h - g ∈ piInterval u (part y) then l + (u * b : ℕ) else (μ + u * b : ℕ) := by
  classical
  have hreg_out : (D.outNeighborSet x).ncard = k := by rw [← outDegree_eq_ncard, hreg.outDegree_eq]
  have hsub_ne : h - g ≠ 0 := sub_ne_zero.mpr hgh.symm
  obtain ⟨j₀, hj₀, hj₀uniq⟩ := piInterval_existsUnique u hsub_ne
  have hmem_iff : h - g ∈ piInterval u (part y) ↔ part y = j₀ :=
    ⟨fun hm ↦ hj₀uniq (part y) hm, fun heq ↦ heq.symm ▸ hj₀⟩
  let S₁ : Set (V × ZMod (u * a + 1)) :=
    if part y = j₀ then D.outNeighborSet x ×ˢ {g} else ∅
  let S₂ : Set (V × ZMod (u * a + 1)) :=
    {z : V | part z = j₀ ∧ D.Adj z y} ×ˢ {h}
  let R : Set (ZMod (u * a + 1)) := {r | h - r ∈ piInterval u (part y) ∧ r ≠ g}
  let S₃ : Set (V × ZMod (u * a + 1)) :=
    {w : V × ZMod (u * a + 1) | w.2 - g ∈ piInterval u (part w.1) ∧ w.2 ∈ R}
  have hset :
      (piJoin D part u).outNeighborSet (x, g) ∩ (piJoin D part u).inNeighborSet (y, h) =
        (S₁ ∪ S₂) ∪ S₃ := by
    ext ⟨z, r⟩
    simp only [Set.mem_inter_iff, mem_outNeighborSet_iff, mem_inNeighborSet_iff,
      piJoin_adj_iff_piInterval, Set.mem_union]
    constructor
    · rintro ⟨(⟨h1, h2⟩ | h1), (⟨h3, h4⟩ | h3)⟩
      · exact (hgh (h1.trans h3)).elim
      · left; left
        have hr : r = g := h1.symm; subst hr
        have hpy : part y = j₀ := hmem_iff.mp h3
        simpa [S₁, hpy] using h2
      · left; right
        have hr : r = h := h3; subst hr
        exact ⟨⟨hj₀uniq (part z) h1, h4⟩, rfl⟩
      · right
        refine ⟨h1, h3, fun hrg ↦ ?_⟩
        dsimp only at hrg
        rw [hrg, sub_self] at h1
        exact piInterval_zero_notMem u (part z) h1
    · rintro ((h1 | h2) | h3)
      · dsimp only [S₁] at h1
        split_ifs at h1 with hpy
        · rcases h1 with ⟨hxz, hrg⟩
          have hrg' : r = g := hrg; subst hrg'
          exact ⟨.inl ⟨rfl, hxz⟩, .inr (hmem_iff.mpr hpy)⟩
        · exact h1.elim
      · rcases h2 with ⟨⟨hpz, hzy⟩, hrh⟩
        have hrh' : r = h := hrh; subst hrh'
        exact ⟨.inr (hpz.symm ▸ hj₀), .inl ⟨rfl, hzy⟩⟩
      · exact ⟨.inr h3.1, .inr h3.2.1⟩
  have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨z, r⟩ h1 h2 ↦ by
    dsimp only [S₁] at h1
    split_ifs at h1 with hpy
    · exact hgh (h1.2.symm.trans h2.2)
    · exact h1
  have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.mpr fun ⟨z, r⟩ h12 h3 ↦ by
    rcases h12 with h1 | h2
    · dsimp only [S₁] at h1
      split_ifs at h1 with hpy
      · exact h3.2.2 h1.2
      · exact h1
    · have hrh : r = h := h2.2
      have hmem := h3.2.1; rw [hrh, sub_self] at hmem
      exact piInterval_zero_notMem u (part y) hmem
  have hgR : g ∉ R := fun hg ↦ hg.2 rfl
  have hS₂_card : (S₂.ncard : ℤ) = if part y = j₀ then l + b - k else μ := by
    rw [Set.ncard_prod, Set.ncard_singleton, mul_one]
    exact hpart.ncard_inNeighbor_fiber y j₀
  have hS₃_card : S₃.ncard = R.ncard * b :=
    ncard_piJoin_cross_step hpart.ncard_fiber g R hgR
  rw [hset, Set.ncard_union_eq hdisj12_3 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _), hS₃_card]
  push_cast
  rw [hS₂_card]
  by_cases hcond : h - g ∈ piInterval u (part y)
  · have hpy : part y = j₀ := hmem_iff.mp hcond
    have hS₁ : S₁.ncard = k := by
      simp only [S₁, hpy, ↓reduceIte, Set.ncard_prod, Set.ncard_singleton, mul_one, hreg_out]
    have hg_mem : g ∈ {r : ZMod (u * a + 1) | h - r ∈ piInterval u (part y)} := hcond
    have hR_eq : R = {r : ZMod (u * a + 1) | h - r ∈ piInterval u (part y)} \ {g} := by
      ext r; simp [R]
    have hR_card : R.ncard = u - 1 := by
      rw [hR_eq, Set.ncard_sdiff_singleton_of_mem hg_mem, piInterval_sub_left_ncard u h (part y)]
    have hu1 : 1 ≤ u := by
      have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨g, hg_mem⟩
      rwa [piInterval_sub_left_ncard u h (part y)] at hpos
    simp only [hpy, hj₀, ↓reduceIte, hS₁, hR_card, Nat.cast_sub hu1, Nat.cast_one]
    ring
  · have hpy : part y ≠ j₀ := mt hmem_iff.mpr hcond
    have hS₁ : S₁.ncard = 0 := by simp [S₁, hpy]
    have hR_eq : R = {r : ZMod (u * a + 1) | h - r ∈ piInterval u (part y)} := by
      ext r; simp only [R, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hmem hrg; subst hrg; exact hcond hmem
    have hR_card : R.ncard = u := by rw [hR_eq, piInterval_sub_left_ncard u h (part y)]
    simp only [hcond, hpy, ↓reduceIte, hS₁, hR_card]
    push_cast; ring

/-- **Gyürki's `π`-join DSRG theorem (integer-`l` form)**:
if `D` is a loopless `k`-regular digraph on `v` vertices with constant `2`-walk counts
`(t, l, μ)` (allowing `l : ℤ`, e.g. `l = -1` for an edgeless digraph) admitting a `π`-join
partition `part : V → Fin a` with parameters `(b, k, l, μ)`, and `0 ≤ l + u * b`, then
`piJoin D part u` is a DSRG with parameters
`(v + u * a * v, k + u * v, t + u * b, (l + u * b).toNat, μ + u * b)`. -/
theorem piJoin_isDSRGWith_int {V : Type*} [Fintype V] {a : ℕ} {D : _root_.Digraph V}
    {part : V → Fin a} {v b k t μ : ℕ} {l : ℤ} {u : ℕ}
    (hv : Fintype.card V = v) (hloop : D.IsLoopless) (hreg : D.IsRegularOfDegree k)
    (ht : ∀ x : V, (D.outNeighborSet x ∩ D.inNeighborSet x).ncard = t)
    (hl : ∀ x y : V, D.Adj x y → ((D.outNeighborSet x ∩ D.inNeighborSet y).ncard : ℤ) = l)
    (hμ : ∀ x y : V, x ≠ y → ¬ D.Adj x y → (D.outNeighborSet x ∩ D.inNeighborSet y).ncard = μ)
    (hpart : IsPiJoinPartition D part b k l μ) (hlnn : 0 ≤ l + (u * b : ℕ)) :
    IsDSRGWith (piJoin D part u) (v + u * a * v) (k + u * v) (t + u * b)
      (l + (u * b : ℕ)).toNat (μ + u * b) := by
  classical
  have hcard : Fintype.card (V × ZMod (u * a + 1)) = v + u * a * v := by
    rw [Fintype.card_prod, hv, ZMod.card]; ring
  refine ⟨hcard, isLoopless_piJoin hloop part u, isRegularOfDegree_piJoin hv hreg, fun ⟨x, g⟩ ↦ ?_,
    fun ⟨x, g⟩ ⟨y, h⟩ _ hadj ↦ ?_, fun ⟨x, g⟩ ⟨y, h⟩ hne hna ↦ ?_⟩
  · rw [ncard_piJoin_same_layer hpart, ht x]
  · rw [piJoin_adj_iff_piInterval] at hadj
    rcases hadj with ⟨rfl, hxy⟩ | hcross
    · have hwalk := ncard_piJoin_same_layer (u := u) hpart x y g
      have hl' := hl x y hxy
      have hcast : (((piJoin D part u).outNeighborSet (x, g) ∩
          (piJoin D part u).inNeighborSet (y, g)).ncard : ℤ) = l + (u * b : ℕ) := by
        rw [hwalk]; push_cast; linarith
      exact Int.ofNat.inj (hcast.trans (Int.toNat_of_nonneg hlnn).symm)
    · have hgh : g ≠ h := fun heq ↦ by
        rw [heq, sub_self] at hcross; exact piInterval_zero_notMem u (part y) hcross
      have hwalk := ncard_piJoin_diff_layer hreg hpart x y hgh
      simp only [hcross, ↓reduceIte] at hwalk
      exact Int.ofNat.inj (hwalk.trans (Int.toNat_of_nonneg hlnn).symm)
  · rw [piJoin_adj_iff_piInterval] at hna
    push Not at hna
    by_cases hgh : g = h
    · subst hgh
      have hxy : x ≠ y := fun h1 ↦ hne (Prod.ext h1 rfl)
      have hnaD : ¬ D.Adj x y := fun hadj ↦ hna.1 rfl hadj
      rw [ncard_piJoin_same_layer hpart, hμ x y hxy hnaD]
    · have hwalk := ncard_piJoin_diff_layer hreg hpart x y hgh
      simp only [hna.2, ↓reduceIte] at hwalk
      exact Int.ofNat.inj hwalk

/-- **Gyürki's `π`-join DSRG theorem (`ℕ`-parameter form)**:
if `D` is a `(v, k, t, l, μ)`-DSRG admitting a `π`-join partition `part : V → Fin a` with fiber
size `b`, then for every `u : ℕ`, `piJoin D part u` is a
`(v + u * a * v, k + u * v, t + u * b, l + u * b, μ + u * b)`-DSRG. -/
theorem IsDSRGWith.piJoin {V : Type*} [Fintype V] {a : ℕ} {D : _root_.Digraph V}
    {part : V → Fin a} {v k t l μ b : ℕ} (h : IsDSRGWith D v k t l μ)
    (hpart : IsPiJoinPartition D part b k l μ) (u : ℕ) :
    IsDSRGWith (PaperLib.Digraph.piJoin D part u) (v + u * a * v) (k + u * v) (t + u * b)
      (l + u * b) (μ + u * b) := by
  have hnn : (0 : ℤ) ≤ (l : ℤ) + (u * b : ℕ) := by positivity
  have hmain := piJoin_isDSRGWith_int h.card_eq h.isLoopless h.isRegularOfDegree
    h.ncard_inter_self (fun _ _ hadj ↦ by exact_mod_cast h.ncard_inter_of_adj hadj)
    (fun _ _ hne hna ↦ h.ncard_inter_of_not_adj hne hna) hpart hnn
  have htoNat : ((l : ℤ) + (u * b : ℕ)).toNat = l + u * b := by
    rw [← Nat.cast_add, Int.toNat_natCast]
  rwa [htoNat] at hmain

/-- The `π`-join of a nonempty proper `(v, k, t, l, μ)`-DSRG is proper for every `u : ℕ`. -/
theorem IsProperDSRGWith.piJoin {V : Type*} [Fintype V] [Nonempty V] {a : ℕ}
    {D : _root_.Digraph V} {part : V → Fin a} {v k t l μ b : ℕ}
    (h : IsProperDSRGWith D v k t l μ) (hpart : IsPiJoinPartition D part b k l μ) (u : ℕ) :
    IsProperDSRGWith (PaperLib.Digraph.piJoin D part u) (v + u * a * v) (k + u * v) (t + u * b)
      (l + u * b) (μ + u * b) := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have ha1 : 1 ≤ a := Fin.pos (part x₀)
  have hv : v = a * b := h.isDSRGWith.card_eq.symm.trans hpart.card_eq
  have hbv : b ≤ v := by rw [hv]; exact Nat.le_mul_of_pos_left b ha1
  exact ⟨h.isDSRGWith.piJoin hpart u, Nat.add_pos_left h.t_pos _,
    Nat.add_lt_add_of_lt_of_le h.t_lt_k (Nat.mul_le_mul_left u hbv)⟩

/-- Applying Gyürki's `π`-join to the empty digraph on `Fin 2` (`a = 2, b = 1, l = -1`) yields an
infinite family of proper `(4 * u + 2, 2 * u, u, u - 1, u)`-DSRGs for all `u ≥ 1`. -/
theorem piJoin_bot_fin_two {u : ℕ} (hu : 1 ≤ u) :
    IsProperDSRGWith (piJoin (⊥ : _root_.Digraph (Fin 2)) id u)
      (4 * u + 2) (2 * u) u (u - 1) u := by
  have hpart : IsPiJoinPartition (⊥ : _root_.Digraph (Fin 2)) id 1 0 (-1) 0 := by
    rw [isPiJoinPartition_iff_filter_card]
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun p i ↦ ?_⟩
    fin_cases p <;> fin_cases i <;> decide
  have hreg : (⊥ : _root_.Digraph (Fin 2)).IsRegularOfDegree 0 := fun x ↦ by
    constructor
    · rw [outDegree_eq_ncard]; simp
    · rw [inDegree_eq_ncard]; simp
  have hnn : (0 : ℤ) ≤ (-1 : ℤ) + (u * 1 : ℕ) := by omega
  have hdsrg := piJoin_isDSRGWith_int (t := 0) (μ := 0) (Fintype.card_fin 2) isLoopless_bot hreg
    (fun _ ↦ by simp) (fun _ _ hadj ↦ hadj.elim) (fun _ _ _ _ ↦ by simp) hpart hnn
  have hv_eq : 2 + u * 2 * 2 = 4 * u + 2 := by ring
  have hk_eq : 0 + u * 2 = 2 * u := by ring
  have ht_eq : 0 + u * 1 = u := by ring
  have hl_eq : ((-1 : ℤ) + (u * 1 : ℕ)).toNat = u - 1 := by omega
  rw [hv_eq, hk_eq, ht_eq, hl_eq] at hdsrg
  exact ⟨hdsrg, by omega, by omega⟩

/-- Nontrivial positive and negative witnesses for `PaperLib.Digraph.IsPiJoinPartition` on `Fin 2`.
-/
theorem exists_isPiJoinPartition_and_not :
    (∃ (D : _root_.Digraph (Fin 2)) (part : Fin 2 → Fin 2), IsPiJoinPartition D part 1 0 (-1) 0) ∧
      ∃ (D : _root_.Digraph (Fin 2)) (part : Fin 2 →
        Fin 2), ¬ IsPiJoinPartition D part 1 0 0 0 := by
  refine ⟨⟨⊥, id, ?_⟩, ⟨⊥, id, ?_⟩⟩
  · rw [isPiJoinPartition_iff_filter_card]
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun p i ↦ ?_⟩
    fin_cases p <;> fin_cases i <;> decide
  · rw [isPiJoinPartition_iff_filter_card]
    intro h
    have h0 := h.2 0 0
    norm_num at h0

end PiJoinMain

end PaperLib.Digraph
