module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Restricted Tower of Hanoi Digraphs

This module develops the foundational configuration-space and structural theory of restricted Tower
of Hanoi state digraphs `PaperLib.Digraph.restrictedHanoi D ι` associated to an arbitrary movement
digraph `D : Digraph V` on a peg type `V` and a linearly ordered disc type `ι` (where smaller
elements of `ι` represent smaller discs):

1. **Peg disc sets and operational puzzle transitions**:
   `PaperLib.Digraph.hanoiPegDiscs u p` records the set of discs resting on peg `p` in
   configuration `u : ι → V`, together with single-disc fiber updates under `Function.update`,
   and `PaperLib.Digraph.restrictedHanoi D ι` defines the directed state graph directly from the
   three operational rules of the restricted Tower of Hanoi puzzle: a single disc `k` moves along a
   directed arc `(p, q)` of `D` between distinct pegs `p ≠ q`, all other discs remain stationary,
   `k` is the smallest disc on source peg `p`, and every disc on target peg `q` is strictly larger
   than `k`.
2. **Unique-disc four-condition characterization and decidability**:
   `PaperLib.Digraph.restrictedHanoi_adj_iff_existsUnique` and
   `PaperLib.Digraph.restrictedHanoi_adj_iff` prove that operational Hanoi moves coincide with
   pairs of configurations differing at a unique disc `k` that avoids smaller discs on both its
   source and target pegs and traverses an arc of `D`;
   `PaperLib.Digraph.instDecidableRelRestrictedHanoiAdj` derives decidability on finite disc sets;
   and `PaperLib.Digraph.restrictedHanoi_adj_update_iff` characterizes single-coordinate updates
   `Function.update u k q`.
3. **Structural algebra, symmetry reflection, and functoriality**:
   irreflexivity (`PaperLib.Digraph.isLoopless_restrictedHanoi`), invariance under deleting
   self-loops of `D` (`PaperLib.Digraph.restrictedHanoi_loopless`), monotonicity in `D`
   (`PaperLib.Digraph.restrictedHanoi_mono`), boundary annihilation on `⊥` and empty disc types
   (`PaperLib.Digraph.restrictedHanoi_bot`, `PaperLib.Digraph.restrictedHanoi_of_isEmpty`),
   commutation with arc reversal (`PaperLib.Digraph.restrictedHanoi_reverse`), preservation and
   least-disc reflection of symmetry (`PaperLib.Digraph.IsSymmetric.restrictedHanoi`,
   `PaperLib.Digraph.isSymmetric_restrictedHanoi_iff`, with sharpness on `ℤ` via
   `PaperLib.Digraph.restrictedHanoi_int_twoPeg_not_isSymmetric`), and canonical digraph
   isomorphisms `PaperLib.Digraph.Iso.restrictedHanoi` induced by peg digraph isomorphisms and disc
   order isomorphisms.

## Main declarations

- `PaperLib.Digraph.hanoiPegDiscs`, `PaperLib.Digraph.mem_hanoiPegDiscs_iff`,
  `PaperLib.Digraph.disjoint_hanoiPegDiscs`, `PaperLib.Digraph.iUnion_hanoiPegDiscs`,
  `PaperLib.Digraph.hanoiPegDiscs_update_same`, `PaperLib.Digraph.hanoiPegDiscs_update_of_ne`,
  `PaperLib.Digraph.hanoiPegDiscs_update_source`
- `PaperLib.Digraph.restrictedHanoi`, `PaperLib.Digraph.restrictedHanoi_adj_iff_existsUnique`,
  `PaperLib.Digraph.restrictedHanoi_adj_iff`, `PaperLib.Digraph.restrictedHanoi_adj_and_ne_iff`,
  `PaperLib.Digraph.restrictedHanoi_adj_update_iff`,
  `PaperLib.Digraph.restrictedHanoi_isLeast_source_dest`,
  `PaperLib.Digraph.instDecidableRelRestrictedHanoiAdj`
- `PaperLib.Digraph.isLoopless_restrictedHanoi`, `PaperLib.Digraph.restrictedHanoi_loopless`,
  `PaperLib.Digraph.restrictedHanoi_mono`, `PaperLib.Digraph.restrictedHanoi_bot`,
  `PaperLib.Digraph.restrictedHanoi_of_isEmpty`, `PaperLib.Digraph.restrictedHanoi_reverse`,
  `PaperLib.Digraph.IsSymmetric.restrictedHanoi`,
  `PaperLib.Digraph.isSymmetric_loopless_of_isSymmetric_restrictedHanoi`,
  `PaperLib.Digraph.isSymmetric_restrictedHanoi_iff`,
  `PaperLib.Digraph.restrictedHanoi_int_twoPeg_not_isSymmetric`,
  `PaperLib.Digraph.Iso.restrictedHanoi`

## References

- A. M. Hinz, S. Klavžar, U. Milutinović, and C. Petr, *The Tower of Hanoi – Myths and Maths*,
  Birkhäuser, 2013, doi:10.1007/978-3-0348-0237-6.
- A. Sapir, *The Tower of Hanoi with Forbidden Moves*, The Computer Journal 47 (2004), 20–24,
  doi:10.1093/comjnl/47.1.20.
- S. Klavžar and U. Milutinović, *Graphs $S(n, k)$ and a Variant of the Tower of Hanoi Problem*,
  Czechoslovak Math. J. 47 (1997), 95–104, doi:10.1023/A:1022444205860.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, doi:10.1007/978-1-4612-0619-4.
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph

section PegDiscs
variable {ι V : Type*}

/-- The set `{d : ι | u d = p}` of discs resting on peg `p` in configuration `u : ι → V`. -/
@[expose] def hanoiPegDiscs (u : ι → V) (p : V) : Set ι := {d | u d = p}

/-- A disc `d` belongs to `hanoiPegDiscs u p` if and only if `u d = p`. -/
@[simp, grind =]
theorem mem_hanoiPegDiscs_iff {u : ι → V} {p : V} {d : ι} :
    d ∈ hanoiPegDiscs u p ↔ u d = p := .rfl

/-- Distinct pegs hold disjoint sets of discs in any configuration `u : ι → V`. -/
theorem disjoint_hanoiPegDiscs {u : ι → V} {p q : V} (hpq : p ≠ q) :
    Disjoint (hanoiPegDiscs u p) (hanoiPegDiscs u q) :=
  Set.disjoint_left.mpr fun _ hup huq ↦ hpq (hup.symm.trans huq)

/-- Every disc rests on a unique peg, so the sets `hanoiPegDiscs u p` cover `Set.univ`. -/
@[simp]
theorem iUnion_hanoiPegDiscs (u : ι → V) : (⋃ p : V, hanoiPegDiscs u p) = Set.univ :=
  Set.ext fun d ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨u d, rfl⟩⟩

/-- Updating disc `k` to peg `q` inserts `k` into the disc fiber of `q`. -/
@[simp]
theorem hanoiPegDiscs_update_same [DecidableEq ι] (u : ι → V) (k : ι) (q : V) :
    hanoiPegDiscs (Function.update u k q) q = insert k (hanoiPegDiscs u q) := by
  ext d
  by_cases hdk : d = k
  · subst hdk; simp
  · simp [hdk]

/-- Updating disc `k` to peg `q` leaves every other peg `r ∉ {q, u k}` with the same disc fiber.
-/
theorem hanoiPegDiscs_update_of_ne [DecidableEq ι] {u : ι → V} {k : ι} {q r : V}
    (hrq : r ≠ q) (hru : r ≠ u k) :
    hanoiPegDiscs (Function.update u k q) r = hanoiPegDiscs u r := by
  ext d
  by_cases hdk : d = k
  · subst hdk; simp [hrq.symm, hru.symm]
  · simp [Function.update_of_ne hdk]

/-- Updating disc `k` from `u k` to a distinct peg `q` removes `k` from the source peg fiber. -/
theorem hanoiPegDiscs_update_source [DecidableEq ι] {u : ι → V} {k : ι} {q : V} (hne : u k ≠ q) :
    hanoiPegDiscs (Function.update u k q) (u k) = hanoiPegDiscs u (u k) \ {k} := by
  ext d
  by_cases hdk : d = k
  · subst hdk; simp [hne.symm]
  · simp [hdk]

end PegDiscs

section RestrictedHanoi
variable {V : Type*}

/-- The restricted Tower of Hanoi digraph on configurations `ι → V` over a movement digraph
`D : Digraph V` and linearly ordered disc type `ι` (smaller indices represent smaller discs):
there is a directed arc from `u` to `v` when some disc `k : ι` moves along an arc `(p, q)` of `D`
between distinct pegs `p ≠ q`, all other discs remain fixed, `k` is the smallest disc on source
peg `p` in `u`, and every disc on target peg `q` in `u` is strictly larger than `k`. -/
@[expose] def restrictedHanoi (D : _root_.Digraph V) (ι : Type*) [LinearOrder ι] :
    _root_.Digraph (ι → V) where
  Adj u v :=
    ∃ (k : ι) (p q : V), p ≠ q ∧ D.Adj p q ∧
      (u k = p ∧ v k = q ∧ ∀ d, d ≠ k → v d = u d) ∧
      (∀ d, u d = p → k ≤ d) ∧
      (∀ d, u d = q → k < d)

/-- Existential four-condition characterization of legal moves in `restrictedHanoi D ι`: `u`
moves to `v` if and only if some disc `k` changes peg along an arc of `D`, all other discs stay
fixed, and no smaller disc shares `u k` in `u` or `v k` in `v`. -/
theorem restrictedHanoi_adj_iff {D : _root_.Digraph V} {ι : Type*} [LinearOrder ι] {u v : ι → V} :
    (restrictedHanoi D ι).Adj u v ↔
      ∃ k : ι,
        (u k ≠ v k ∧ ∀ d, d ≠ k → u d = v d) ∧
        (∀ d < k, u d ≠ u k) ∧
        (∀ d < k, v d ≠ v k) ∧
        D.Adj (u k) (v k) := by
  constructor
  · rintro ⟨k, p, q, hpq, hadj, ⟨rfl, rfl, hfix⟩, hsrc, hdst⟩
    refine ⟨k, ⟨hpq, fun d hd ↦ (hfix d hd).symm⟩, ?_, ?_, hadj⟩
    · intro d hdk hud
      exact not_le_of_gt hdk (hsrc d hud)
    · intro d hdk hvd
      have hd_ne : d ≠ k := ne_of_lt hdk
      exact lt_asymm hdk (hdst d ((hfix d hd_ne).symm.trans hvd))
  · rintro ⟨k, ⟨hne, hfix⟩, hmin_u, hmin_v, hadj⟩
    refine ⟨k, u k, v k, hne, hadj, ⟨rfl, rfl, fun d hd ↦ (hfix d hd).symm⟩, ?_, ?_⟩
    · intro d hud
      exact not_lt.mp fun hdk ↦ hmin_u d hdk hud
    · intro d hud
      have hd_ne : d ≠ k := fun h ↦ hne (h ▸ hud)
      have hvd : v d = v k := (hfix d hd_ne).symm.trans hud
      exact lt_of_le_of_ne (not_lt.mp fun hdk ↦ hmin_v d hdk hvd) hd_ne.symm

/-- **Unique-disc characterization of restricted Hanoi moves**: `u` moves to `v` in
`restrictedHanoi D ι` if and only if there exists a unique disc `k : ι` such that `u` and `v`
differ solely at `k`, no disc smaller than `k` occupies `u k` in `u` or `v k` in `v`, and
`(u k, v k)` is an arc of `D`. -/
theorem restrictedHanoi_adj_iff_existsUnique {D : _root_.Digraph V} {ι : Type*} [LinearOrder ι]
    {u v : ι → V} :
    (restrictedHanoi D ι).Adj u v ↔
      ∃! k : ι,
        (u k ≠ v k ∧ ∀ d, d ≠ k → u d = v d) ∧
        (∀ d < k, u d ≠ u k) ∧
        (∀ d < k, v d ≠ v k) ∧
        D.Adj (u k) (v k) := by
  rw [restrictedHanoi_adj_iff]
  refine ⟨?_, fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩⟩
  rintro ⟨k, hk⟩
  refine ⟨k, hk, fun k' hk' ↦ by_contra fun hne ↦ hk'.1.1 (hk.1.2 k' hne)⟩

/-- Characterizes a legal move `(restrictedHanoi D ι).Adj u v` moving a specified disc `k`
(`u k ≠ v k`). -/
theorem restrictedHanoi_adj_and_ne_iff {D : _root_.Digraph V} {ι : Type*} [LinearOrder ι]
    {u v : ι → V} {k : ι} :
    (restrictedHanoi D ι).Adj u v ∧ u k ≠ v k ↔
      u k ≠ v k ∧ D.Adj (u k) (v k) ∧ (∀ d, d ≠ k → v d = u d) ∧
        (∀ d < k, u d ≠ u k) ∧ (∀ d < k, u d ≠ v k) := by
  rw [restrictedHanoi_adj_iff]
  constructor
  · rintro ⟨⟨k', ⟨hne', hfix'⟩, hmin_u, hmin_v, hadj⟩, hne⟩
    have hkk' : k = k' := by_contra fun h ↦ hne (hfix' k h)
    subst hkk'
    refine ⟨hne, hadj, fun d hd ↦ (hfix' d hd).symm, hmin_u, fun d hdk ↦ ?_⟩
    rw [hfix' d (ne_of_lt hdk)]
    exact hmin_v d hdk
  · rintro ⟨hne, hadj, hfix, hmin_u, hmin_q⟩
    refine ⟨⟨k, ⟨hne, fun d hd ↦ (hfix d hd).symm⟩, hmin_u, fun d hdk ↦ ?_, hadj⟩, hne⟩
    rw [hfix d (ne_of_lt hdk)]
    exact hmin_q d hdk

/-- Whenever a legal move `(restrictedHanoi D ι).Adj u v` moves disc `k` (`u k ≠ v k`), `k` is the
least element of both the pre-move source peg fiber `hanoiPegDiscs u (u k)` and the post-move
destination peg fiber `hanoiPegDiscs v (v k)`. -/
theorem restrictedHanoi_isLeast_source_dest {D : _root_.Digraph V} {ι : Type*} [LinearOrder ι]
    {u v : ι → V} {k : ι} (hadj : (restrictedHanoi D ι).Adj u v) (hk : u k ≠ v k) :
    IsLeast (hanoiPegDiscs u (u k)) k ∧ IsLeast (hanoiPegDiscs v (v k)) k := by
  obtain ⟨k', ⟨_, hfix⟩, hmin_u, hmin_v, _⟩ := restrictedHanoi_adj_iff.mp hadj
  have hkk' : k = k' := by_contra fun h ↦ hk (hfix k h)
  subst hkk'
  refine ⟨⟨rfl, fun d hd ↦ not_lt.mp fun hlt ↦ hmin_u d hlt hd⟩,
    ⟨rfl, fun d hd ↦ not_lt.mp fun hlt ↦ hmin_v d hlt hd⟩⟩

/-- Characterizes when updating disc `k` of `u` to peg `q` produces a legal move in
`restrictedHanoi D ι`. -/
theorem restrictedHanoi_adj_update_iff {D : _root_.Digraph V} {ι : Type*} [LinearOrder ι]
    {u : ι → V} {k : ι} {q : V} :
    (restrictedHanoi D ι).Adj u (Function.update u k q) ↔
      u k ≠ q ∧ D.Adj (u k) q ∧ (∀ d < k, u d ≠ u k) ∧ (∀ d < k, u d ≠ q) := by
  rw [restrictedHanoi_adj_iff]
  constructor
  · rintro ⟨k', ⟨hne, _⟩, hmin_u, hmin_v, hadj⟩
    have hk' : k' = k := by_contra fun h ↦ hne (by simp [Function.update_of_ne h])
    subst hk'
    simp only [Function.update_self] at hne hmin_v hadj
    refine ⟨hne, hadj, hmin_u, fun d hdk ↦ ?_⟩
    simpa [Function.update_of_ne (ne_of_lt hdk)] using hmin_v d hdk
  · rintro ⟨hne, hadj, hmin_u, hmin_q⟩
    refine ⟨k, ⟨by simpa using hne, fun d hd ↦ by simp [Function.update_of_ne hd]⟩,
      hmin_u, fun d hdk ↦ ?_, by simpa using hadj⟩
    simpa [Function.update_of_ne (ne_of_lt hdk)] using hmin_q d hdk

/-- Adjacency in `restrictedHanoi D ι` is decidable when `ι` is finite and equality on `V` and
adjacency in `D` are decidable. -/
instance instDecidableRelRestrictedHanoiAdj {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq V] (D : _root_.Digraph V) [DecidableRel D.Adj] :
    DecidableRel (restrictedHanoi D ι).Adj :=
  fun _ _ ↦ decidable_of_iff _ restrictedHanoi_adj_iff.symm

/-- Adjacency in `D.loopless` is decidable when equality on `V` and adjacency in `D` are
decidable. -/
instance instDecidableRelLooplessAdj [DecidableEq V] (D : _root_.Digraph V) [DecidableRel D.Adj] :
    DecidableRel D.loopless.Adj :=
  fun u v ↦ decidable_of_iff (D.Adj u v ∧ u ≠ v) (loopless_adj D u v).symm

/-- Every restricted Tower of Hanoi digraph is loopless (no move leaves the configuration
unchanged). -/
theorem isLoopless_restrictedHanoi (D : _root_.Digraph V) (ι : Type*) [LinearOrder ι] :
    (restrictedHanoi D ι).IsLoopless := by
  rw [isLoopless_iff]
  rintro u ⟨k, p, q, hpq, _, ⟨rfl, hvk, _⟩, _, _⟩
  exact hpq hvk

/-- Deleting self-loops from the movement digraph `D` leaves `restrictedHanoi D ι` unchanged. -/
@[simp]
theorem restrictedHanoi_loopless (D : _root_.Digraph V) (ι : Type*) [LinearOrder ι] :
    restrictedHanoi D.loopless ι = restrictedHanoi D ι := by
  ext u v
  simp only [restrictedHanoi_adj_iff, loopless_adj, ne_eq]
  exact exists_congr fun k ↦ ⟨fun ⟨h1, h2, h3, hadj, _⟩ ↦ ⟨h1, h2, h3, hadj⟩,
    fun ⟨h1, h2, h3, hadj⟩ ↦ ⟨h1, h2, h3, hadj, h1.1⟩⟩

/-- `PaperLib.Digraph.restrictedHanoi` is monotone with respect to spanning subdigraph inclusion on
`D`. -/
@[gcongr, mono]
theorem restrictedHanoi_mono {ι : Type*} [LinearOrder ι] {D₁ D₂ : _root_.Digraph V}
    (h : D₁ ≤ D₂) :
    restrictedHanoi D₁ ι ≤ restrictedHanoi D₂ ι :=
  fun _ _ ⟨k, p, q, hpq, hadj, hcfg, hsrc, hdst⟩ ↦ ⟨k, p, q, hpq, h hadj, hcfg, hsrc, hdst⟩

/-- Over the empty movement digraph `⊥`, `restrictedHanoi` has no arcs. -/
@[simp]
theorem restrictedHanoi_bot (V ι : Type*) [LinearOrder ι] :
    restrictedHanoi (⊥ : _root_.Digraph V) ι = ⊥ := by
  ext u v
  refine ⟨?_, False.elim⟩
  rintro ⟨_, _, _, _, hadj, _⟩
  exact hadj

/-- With an empty disc type `ι`, `restrictedHanoi D ι` has no arcs. -/
@[simp]
theorem restrictedHanoi_of_isEmpty (D : _root_.Digraph V) (ι : Type*) [LinearOrder ι]
    [IsEmpty ι] :
    restrictedHanoi D ι = ⊥ := by
  ext u v
  refine ⟨?_, False.elim⟩
  rintro ⟨k, _⟩
  exact isEmptyElim k

/-- Reversing all arcs of the movement digraph `D` reverses all arcs of `restrictedHanoi D ι`. -/
@[simp]
theorem restrictedHanoi_reverse (D : _root_.Digraph V) (ι : Type*) [LinearOrder ι] :
    restrictedHanoi D.reverse ι = (restrictedHanoi D ι).reverse := by
  ext u v
  simp only [reverse_adj, restrictedHanoi_adj_iff]
  refine exists_congr fun k ↦ ?_
  exact ⟨fun ⟨⟨hne, hfix⟩, hu, hv, hadj⟩ ↦ ⟨⟨hne.symm, fun d hd ↦ (hfix d hd).symm⟩, hv, hu, hadj⟩,
    fun ⟨⟨hne, hfix⟩, hv, hu, hadj⟩ ↦ ⟨⟨hne.symm, fun d hd ↦ (hfix d hd).symm⟩, hu, hv, hadj⟩⟩

/-- If the movement digraph `D` is symmetric, then `restrictedHanoi D ι` is symmetric. -/
theorem IsSymmetric.restrictedHanoi {D : _root_.Digraph V} (h : D.IsSymmetric) (ι : Type*)
    [LinearOrder ι] : (restrictedHanoi D ι).IsSymmetric := by
  rw [isSymmetric_iff_reverse_eq, ← restrictedHanoi_reverse, isSymmetric_iff_reverse_eq.mp h]

/-- Whenever the disc linear order `ι` has a least element (`[OrderBot ι]`), symmetry of
`restrictedHanoi D ι` reflects back to symmetry of the loopless truncation `D.loopless`. -/
theorem isSymmetric_loopless_of_isSymmetric_restrictedHanoi {D : _root_.Digraph V} {ι : Type*}
    [LinearOrder ι] [OrderBot ι] (h : (restrictedHanoi D ι).IsSymmetric) :
    D.loopless.IsSymmetric := by
  intro p q hpq
  rcases (loopless_adj D p q).mp hpq with ⟨hadj, hpq_ne⟩
  have h1 : (restrictedHanoi D ι).Adj (fun _ ↦ p) (Function.update (fun _ ↦ p) ⊥ q) := by
    rw [restrictedHanoi_adj_update_iff]
    exact ⟨hpq_ne, hadj, fun d hd ↦ absurd hd not_lt_bot, fun d hd ↦ absurd hd not_lt_bot⟩
  have h2 := h h1
  rw [restrictedHanoi_adj_iff] at h2
  obtain ⟨k, ⟨hne, _⟩, _, _, hadj'⟩ := h2
  have hk : k = ⊥ := by_contra fun hk_ne ↦ hne (by simp [Function.update_of_ne hk_ne])
  subst hk
  simp only [Function.update_self] at hadj'
  exact (loopless_adj D q p).mpr ⟨hadj', hpq_ne.symm⟩

/-- When the disc linear order `ι` possesses a least element (`[OrderBot ι]`),
`restrictedHanoi D ι` is symmetric if and only if `D.loopless` is symmetric. -/
theorem isSymmetric_restrictedHanoi_iff {D : _root_.Digraph V} (ι : Type*)
    [LinearOrder ι] [OrderBot ι] :
    (restrictedHanoi D ι).IsSymmetric ↔ D.loopless.IsSymmetric := by
  refine ⟨isSymmetric_loopless_of_isSymmetric_restrictedHanoi, fun h ↦ ?_⟩
  rw [← restrictedHanoi_loopless]
  exact IsSymmetric.restrictedHanoi h ι

/-- Sharpness of `[OrderBot ι]` for converse symmetry reflection: over the unbounded order `ℤ`
and the two-peg asymmetric arrow `0 → 1`, `restrictedHanoi D ℤ = ⊥` is vacuously symmetric even
though `D.loopless` is not symmetric. -/
theorem restrictedHanoi_int_twoPeg_not_isSymmetric :
    let D : _root_.Digraph (Fin 2) := { Adj := fun a b ↦ a = 0 ∧ b = 1 }
    restrictedHanoi D ℤ = ⊥ ∧ (restrictedHanoi D ℤ).IsSymmetric ∧ ¬ D.loopless.IsSymmetric := by
  intro D
  have hbot : restrictedHanoi D ℤ = ⊥ := by
    ext u v
    refine ⟨?_, False.elim⟩
    rw [restrictedHanoi_adj_iff]
    rintro ⟨k, ⟨_, hfix⟩, hu, hv, huk, hvk⟩
    have hu_lt : u (k - 1) ≠ 0 := huk ▸ hu (k - 1) (by omega)
    have hv_lt : v (k - 1) ≠ 1 := hvk ▸ hv (k - 1) (by omega)
    have hfix_lt : u (k - 1) = v (k - 1) := hfix (k - 1) (by omega)
    rw [← hfix_lt] at hv_lt
    have h01 : (u (k - 1)).val = 0 ∨ (u (k - 1)).val = 1 := by omega
    rcases h01 with h | h
    · exact hu_lt (Fin.ext h)
    · exact hv_lt (Fin.ext h)
  refine ⟨hbot, by rw [hbot]; exact fun _ _ h ↦ h, fun hsym ↦ ?_⟩
  have h01 : D.loopless.Adj 0 1 := ⟨⟨rfl, rfl⟩, Fin.zero_ne_one⟩
  exact absurd (hsym h01).1.1 Fin.zero_ne_one.symm

end RestrictedHanoi

section Iso
variable {V W ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
variable {D : _root_.Digraph V} {E : _root_.Digraph W}

/-- A digraph isomorphism `φ : D.Iso E` together with an order isomorphism `e : ι ≃o κ` induces a
digraph isomorphism `(restrictedHanoi D ι).Iso (restrictedHanoi E κ)` mapping `u ↦ φ ∘ u ∘ e.symm`.
-/
@[expose] def Iso.restrictedHanoi (φ : D.Iso E) (e : ι ≃o κ) :
    (restrictedHanoi D ι).Iso (restrictedHanoi E κ) where
  toFun u := φ ∘ u ∘ e.symm
  invFun w := φ.symm ∘ w ∘ e
  left_inv u := by ext d; simp
  right_inv w := by ext d; simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, restrictedHanoi_adj_iff, Function.comp_apply,
      ne_eq, φ.injective.eq_iff, φ.map_rel_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k', ⟨hne, hfix⟩, hu, hv, hadj⟩
      refine ⟨e.symm k', ⟨hne, fun d hd ↦ ?_⟩, fun d hdk ↦ ?_, fun d hdk ↦ ?_, hadj⟩
      · simpa using hfix (e d) (fun h ↦ hd (by simpa using congrArg e.symm h))
      · simpa using hu (e d) ((e.lt_symm_apply).mp hdk)
      · simpa using hv (e d) ((e.lt_symm_apply).mp hdk)
    · rintro ⟨k, ⟨hne, hfix⟩, hu, hv, hadj⟩
      refine ⟨e k, ?_⟩
      simp only [OrderIso.symm_apply_apply]
      refine ⟨⟨hne, fun d' hd' ↦ hfix (e.symm d') fun h ↦ hd' (by simpa using congrArg e h)⟩,
        fun d' hd' ↦ hu (e.symm d') ((e.symm_apply_lt).mpr hd'),
        fun d' hd' ↦ hv (e.symm d') ((e.symm_apply_lt).mpr hd'), hadj⟩

/-- Evaluation of `Iso.restrictedHanoi φ e` on a configuration `u`. -/
@[simp]
theorem Iso.restrictedHanoi_apply (φ : D.Iso E) (e : ι ≃o κ) (u : ι → V) :
    Iso.restrictedHanoi φ e u = φ ∘ u ∘ e.symm := rfl

/-- Evaluation of `(Iso.restrictedHanoi φ e).symm` on a configuration `w`. -/
@[simp]
theorem Iso.restrictedHanoi_symm_apply (φ : D.Iso E) (e : ι ≃o κ) (w : κ → W) :
    (Iso.restrictedHanoi φ e).symm w = φ.symm ∘ w ∘ e := rfl

end Iso

end PaperLib.Digraph
