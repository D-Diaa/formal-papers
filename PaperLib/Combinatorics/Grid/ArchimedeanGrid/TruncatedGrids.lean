module

public import PaperLib.Combinatorics.Grid.ArchimedeanGrid.TriangularSubgrids

/-!
# The Square Grid ($4^4$) and the Three Truncated Archimedean Grids ($3.12.12$, $4.8.8$, $4.6.12$)

This module establishes the Euclidean unit-distance realization, cyclic neighbor ordering, dihedral
dart-transitivity, and twin-freeness of the planar square grid $4^4$ (`SimpleGraph.intLatticeGraph`
at dimension `2`) and constructs the three cubic truncated Euclidean Archimedean grids together with
their faithful unit-distance embeddings in `ℂ`, structural properties, and `ℤ × ℤ`-periodic models:

1. **General truncation helpers**: twin-freeness of `PaperLib.SimpleGraph.truncation H c` for
   `3 ≤ d` (`PaperLib.SimpleGraph.isClosedTwinFree_truncation`) and triangle-freeness of $4$-regular
   truncations (`PaperLib.SimpleGraph.cliqueFree_four_truncation`).
2. **Square grid ($4^4$, `SimpleGraph.intLatticeGraph 2`)**: Gaussian placement
   `PaperLib.SimpleGraph.squareLatticeEmbed`, faithful unit-distance realization,
   vertex-transitivity, triangle-freeness, twin-freeness, cyclic neighbors
   `PaperLib.SimpleGraph.squareCyclicNeighbors`, and dihedral dart-transitivity
   `PaperLib.SimpleGraph.exists_squareAut_truncationAutPerm`.
3. **Truncated hexagonal grid ($3.12.12$, `PaperLib.SimpleGraph.truncatedHexagonalGrid`)**: defined
   as `truncation hexagonalGrid hexagonalCyclicNeighbors`, faithful unit-distance placement
   `PaperLib.SimpleGraph.truncatedHexagonalEmbed`, cubicity, connectedness, unique $3$-cycle
   incidence, vertex-transitivity, twin-freeness, and periodic equivalence
   `PaperLib.SimpleGraph.truncatedHexagonalPeriodicEquiv` intertwining shifts with
   `PaperLib.SimpleGraph.truncationIsoOfAut` of `PaperLib.SimpleGraph.hexagonalShiftIso`.
4. **Truncated square grid ($4.8.8$, `PaperLib.SimpleGraph.truncatedSquareGrid`)**: explicit cubic
   graph on `(ℤ × ℤ) × Fin 4`, isomorphism `PaperLib.SimpleGraph.truncatedSquareIsoTruncation` with
   `truncation (intLatticeGraph 2) squareCyclicNeighbors`, faithful unit-distance placement
   `PaperLib.SimpleGraph.truncatedSquareEmbed`, cubicity, connectedness, triangle-freeness, unique
   $4$-cycle incidence, vertex-transitivity, and twin-freeness.
5. **Truncated trihexagonal grid ($4.6.12$, `PaperLib.SimpleGraph.truncatedTrihexagonalGrid`)**:
   explicit cubic graph on `(ℤ × ℤ) × Fin 12`, isomorphism
   `PaperLib.SimpleGraph.truncatedTrihexagonalIsoTruncation` with
   `truncation trihexagonalGrid trihexagonalCyclicNeighbors`, faithful unit-distance placement
   `PaperLib.SimpleGraph.truncatedTrihexagonalEmbed` via `PaperLib.SimpleGraph.dodecOffset`,
   cubicity, connectedness, triangle-freeness, unique $4$-cycle incidence, vertex-transitivity, and
   twin-freeness.

## Main definitions

* Square grid ($4^4$): `PaperLib.SimpleGraph.squareLatticeEmbed`,
  `PaperLib.SimpleGraph.squareStep`, `PaperLib.SimpleGraph.squareCyclicNeighbors`.
* Truncated hexagonal grid ($3.12.12$): `PaperLib.SimpleGraph.truncatedHexagonalGrid`,
  `PaperLib.SimpleGraph.truncatedHexagonalEmbed`,
  `PaperLib.SimpleGraph.truncatedHexagonalShiftIso`,
  `PaperLib.SimpleGraph.finTwoProdFinThreeEquiv`,
  `PaperLib.SimpleGraph.truncatedHexagonalPeriodicEquiv`.
* Truncated square grid ($4.8.8$): `PaperLib.SimpleGraph.truncatedSquareBridge`,
  `PaperLib.SimpleGraph.truncatedSquareGrid`, `PaperLib.SimpleGraph.truncatedSquareNeighbors`,
  `PaperLib.SimpleGraph.truncatedSquareTranslateIso`,
  `PaperLib.SimpleGraph.truncatedSquareIsoTruncation`,
  `PaperLib.SimpleGraph.truncatedSquareOffset`, `PaperLib.SimpleGraph.truncatedSquareEmbed`.
* Truncated trihexagonal grid ($4.6.12$):
  `PaperLib.SimpleGraph.truncatedTrihexagonalNeighborOffsets`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalGrid`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalNeighbors`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalTranslateIso`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalKagomeCoords`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalSlot`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalEquiv`,
  `PaperLib.SimpleGraph.truncatedTrihexagonalIsoTruncation`,
  `PaperLib.SimpleGraph.dodecOffset`, `PaperLib.SimpleGraph.truncatedTrihexagonalEmbed`.

## Main results

* General truncation: `PaperLib.SimpleGraph.adj_iff_of_adj_of_degree`,
  `PaperLib.SimpleGraph.isClosedTwinFree_truncation`,
  `PaperLib.SimpleGraph.cliqueFree_four_truncation`.
* Square grid ($4^4$): `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_intLatticeGraph_two`,
  `PaperLib.SimpleGraph.isVertexTransitive_intLatticeGraph_two`,
  `PaperLib.SimpleGraph.cliqueFree_intLatticeGraph_two`,
  `PaperLib.SimpleGraph.isClosedTwinFree_intLatticeGraph_two`,
  `PaperLib.SimpleGraph.exists_squareAut_truncationAutPerm`.
* Truncated hexagonal grid ($3.12.12$):
  `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_truncatedHexagonalGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_truncatedHexagonalGrid`,
  `PaperLib.SimpleGraph.connected_truncatedHexagonalGrid`,
  `PaperLib.SimpleGraph.hasUniqueCycleThrough_truncatedHexagonalGrid`,
  `PaperLib.SimpleGraph.isVertexTransitive_truncatedHexagonalGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_truncatedHexagonalGrid`,
  `PaperLib.SimpleGraph.truncatedHexagonalPeriodicEquiv_add`.
* Truncated square grid ($4.8.8$):
  `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_truncatedSquareGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_truncatedSquareGrid`,
  `PaperLib.SimpleGraph.connected_truncatedSquareGrid`,
  `PaperLib.SimpleGraph.cliqueFree_truncatedSquareGrid`,
  `PaperLib.SimpleGraph.hasUniqueCycleThrough_truncatedSquareGrid`,
  `PaperLib.SimpleGraph.isVertexTransitive_truncatedSquareGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_truncatedSquareGrid`.
* Truncated trihexagonal grid ($4.6.12$):
  `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_truncatedTrihexagonalGrid`,
  `PaperLib.SimpleGraph.isRegularOfDegree_truncatedTrihexagonalGrid`,
  `PaperLib.SimpleGraph.connected_truncatedTrihexagonalGrid`,
  `PaperLib.SimpleGraph.cliqueFree_truncatedTrihexagonalGrid`,
  `PaperLib.SimpleGraph.hasUniqueCycleThrough_truncatedTrihexagonalGrid`,
  `PaperLib.SimpleGraph.isVertexTransitive_truncatedTrihexagonalGrid`,
  `PaperLib.SimpleGraph.isClosedTwinFree_truncatedTrihexagonalGrid`.

## References

* J. H. Conway and N. J. A. Sloane, *Proc. R. Soc. Lond. A* 453 (1997), 2369–2389
  (DOI: 10.1098/rspa.1997.0126).
* P. N. Suding and R. M. Ziff, *Phys. Rev. E* 60 (1999), 275–283 (DOI: 10.1103/physreve.60.275).
* R. Shrock and S.-H. Tsai, *Phys. Rev. E* 56 (1997), 4111–4124 (DOI: 10.1103/physreve.56.4111).
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002 (DOI: 10.1007/978-1-4613-0039-7).
* P. McMullen, *Geometric Regular Polytopes*, Cambridge, 2020 (DOI: 10.1017/9781108778992).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph _root_.Combinatorics.Grid

/-! ### 0. Shared Truncation, Quadratic-Irrational, and Isomorphism Helpers -/

section SharedHelpers

private lemma iso_connected_iff {V W : Type*} {G : _root_.SimpleGraph V} {G' : _root_.SimpleGraph W}
    (e : G ≃g G') : G.Connected ↔ G'.Connected := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Nonempty V := h.nonempty
    have : Nonempty W := Nonempty.map e inferInstance
    exact ⟨fun x y ↦ let ⟨p⟩ := h.preconnected (e.symm x) (e.symm y)
      ⟨(p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩⟩
  · have : Nonempty W := h.nonempty
    have : Nonempty V := Nonempty.map e.symm inferInstance
    exact ⟨fun u v ↦ let ⟨p⟩ := h.preconnected (e u) (e v)
      ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩⟩

private lemma iso_cliqueFree_iff {V W : Type*} {G : _root_.SimpleGraph V}
    {G' : _root_.SimpleGraph W} (e : G ≃g G') (n : ℕ) : G.CliqueFree n ↔ G'.CliqueFree n := by
  refine ⟨fun h t ht ↦ h (t.map e.symm.toEquiv.toEmbedding) ?_,
    fun h t ht ↦ h (t.map e.toEquiv.toEmbedding) ?_⟩
  · refine ⟨fun x hx y hy hxy ↦ ?_, by simp [ht.card_eq]⟩
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    exact e.symm.map_adj_iff.mpr (ht.isClique hx' hy' fun h' ↦ hxy (congrArg e.symm h'))
  · refine ⟨fun x hx y hy hxy ↦ ?_, by simp [ht.card_eq]⟩
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    exact e.map_adj_iff.mpr (ht.isClique hx' hy' fun h' ↦ hxy (congrArg e h'))

/-- On locally finite simple graphs of equal constant degree `d`, any bijection preserving forward
adjacency automatically reflects adjacency as well. -/
theorem adj_iff_of_adj_of_degree {V W : Type*} {G : _root_.SimpleGraph V}
    {G' : _root_.SimpleGraph W} [G.LocallyFinite] [G'.LocallyFinite] (e : V ≃ W) {d : ℕ}
    (hdeg : ∀ x : V, G.degree x = d) (hdeg' : ∀ y : W, G'.degree y = d)
    (hfwd : ∀ ⦃x y : V⦄, G.Adj x y → G'.Adj (e x) (e y)) {x y : V} :
    G'.Adj (e x) (e y) ↔ G.Adj x y := by
  refine ⟨fun h' ↦ ?_, fun h ↦ hfwd h⟩
  let f : G.neighborSet x → G'.neighborSet (e x) := fun u ↦ ⟨e u.1, hfwd u.2⟩
  have hf_inj : Function.Injective f := fun _ _ huv ↦
    Subtype.ext (e.injective (congrArg Subtype.val huv))
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree, hdeg x, hdeg' (e x)]⟩
  obtain ⟨u, hu⟩ := hf_bij.2 ⟨e y, h'⟩
  exact (e.injective (congrArg Subtype.val hu)) ▸ u.2

private lemma cycleGraph_adj_succ_of_three_le {d : ℕ} (hd : 3 ≤ d) (a : Fin d) :
    (cycleGraph d).Adj a ⟨(a.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 3 := ⟨d - 3, by omega⟩
  have hb_eq : (⟨(a.1 + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = a + 1 := by
    ext; simp [Fin.val_add]
  rw [hb_eq, cycleGraph_adj]; exact Or.inr (add_sub_cancel_left a 1)

/-- For every `3 ≤ d`, the cyclic-order truncation `truncation H c` is twin-free. -/
theorem isClosedTwinFree_truncation {W : Type*} {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (hd : 3 ≤ d) :
    (truncation H c).IsClosedTwinFree := by
  refine isClosedTwinFree_of_exists_adj_not_adj fun x y hxy ↦ ?_
  by_cases hfst : x.1 = y.1
  · let z : W × Fin d := truncationBridge H c x
    have hxz : (truncation H c).Adj x z := truncation_adj_truncationBridge c x
    have hzfst : z.1 ≠ y.1 := fun h ↦ truncationBridge_fst_ne c x (h.trans hfst.symm)
    refine ⟨z, hxz, fun hzy ↦ hzfst (congrArg Prod.fst hzy), fun hyz ↦ ?_⟩
    have hz_eq := (truncation_adj_iff_eq_truncationBridge_of_fst_ne hzfst.symm).mp hyz
    exact (truncation H c).ne_of_adj hxy ((truncationBridge_involutive c x).symm.trans
      ((congrArg (truncationBridge H c) hz_eq).trans (truncationBridge_involutive c y)))
  · let z : W × Fin d := (x.1, ⟨(x.2.1 + 1) % d, Nat.mod_lt _ (by omega)⟩)
    have hxz : (truncation H c).Adj x z :=
      truncation_adj.mpr (Or.inl ⟨rfl, cycleGraph_adj_succ_of_three_le hd x.2⟩)
    have hyz_fst : y.1 ≠ z.1 := Ne.symm hfst
    refine ⟨z, hxz, fun hzy ↦ hfst (by simpa [z] using congrArg Prod.fst hzy), fun hyz ↦ ?_⟩
    have hy_eq := (truncation_adj_iff_eq_truncationBridge_of_fst_ne hfst).mp hxy
    have hz_eq := (truncation_adj_iff_eq_truncationBridge_of_fst_ne hyz_fst).mp hyz
    rw [hy_eq, truncationBridge_involutive c x] at hz_eq
    exact (truncation H c).ne_of_adj hxz hz_eq.symm

/-- Every `4`-regular cyclic-order truncation `truncation H c` is triangle-free
(`CliqueFree 3`). -/
theorem cliqueFree_four_truncation {W : Type*} {H : _root_.SimpleGraph W}
    (c : ∀ w : W, Fin 4 ≃ H.neighborSet w) : (truncation H c).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩ := Finset.card_eq_three.mp ht.card_eq
  have hadj_xy : (truncation H c).Adj x y := ht.isClique (by simp [ht_eq]) (by simp [ht_eq]) hxy
  have hadj_xz : (truncation H c).Adj x z := ht.isClique (by simp [ht_eq]) (by simp [ht_eq]) hxz
  have hadj_yz : (truncation H c).Adj y z := ht.isClique (by simp [ht_eq]) (by simp [ht_eq]) hyz
  have hfst_xy : x.1 = y.1 := by
    by_contra hne
    have hy_br := (truncation_adj_iff_eq_truncationBridge_of_fst_ne hne).mp hadj_xy
    have hx_br := (truncation_adj_iff_eq_truncationBridge_of_fst_ne (Ne.symm hne)).mp hadj_xy.symm
    have hxz_fst : x.1 = z.1 := by
      by_contra hne_xz; exact hyz (hy_br.trans
        ((truncation_adj_iff_eq_truncationBridge_of_fst_ne hne_xz).mp hadj_xz).symm)
    have hyz_fst : y.1 = z.1 := by
      by_contra hne_yz; exact hxz (hx_br.trans
        ((truncation_adj_iff_eq_truncationBridge_of_fst_ne hne_yz).mp hadj_yz).symm)
    exact hne (hxz_fst.trans hyz_fst.symm)
  have hfst_xz : x.1 = z.1 := by
    by_contra hne
    have hz_br := (truncation_adj_iff_eq_truncationBridge_of_fst_ne hne).mp hadj_xz
    have hz_br_y := (truncation_adj_iff_eq_truncationBridge_of_fst_ne (hfst_xy ▸ hne)).mp hadj_yz
    exact hxy ((truncationBridge_involutive c x).symm.trans
      ((congrArg (truncationBridge H c) (hz_br.symm.trans hz_br_y)).trans
        (truncationBridge_involutive c y)))
  have hc_xy := (truncation_adj.mp hadj_xy).elim And.right (fun ⟨hne, _⟩ ↦ False.elim (hne hfst_xy))
  have hc_xz := (truncation_adj.mp hadj_xz).elim And.right (fun ⟨hne, _⟩ ↦ False.elim (hne hfst_xz))
  have hc_yz := (truncation_adj.mp hadj_yz).elim And.right
    (fun ⟨hne, _⟩ ↦ False.elim (hne (hfst_xy.symm.trans hfst_xz)))
  exact (by decide : ∀ a b d : Fin 4, ¬ ((cycleGraph 4).Adj a b ∧
    (cycleGraph 4).Adj a d ∧ (cycleGraph 4).Adj b d))
    x.2 y.2 z.2 ⟨hc_xy, hc_xz, hc_yz⟩

private lemma mod_zero_of_sq_mod_zero {p m : ℕ} (hp : p = 2 ∨ p = 3) (h : (m % p) ^ 2 % p = 0) :
    m % p = 0 := by
  rcases hp with rfl | rfl
  · exact (by decide : ∀ r : Fin 2, r.1 ^ 2 % 2 = 0 → r.1 = 0) ⟨m % 2, Nat.mod_lt m (by omega)⟩ h
  · exact (by decide : ∀ r : Fin 3, r.1 ^ 2 % 3 = 0 → r.1 = 0) ⟨m % 3, Nat.mod_lt m (by omega)⟩ h

private lemma nat_sq_eq_mul_sq {p : ℕ} (hp : p = 2 ∨ p = 3) :
    ∀ m n : ℕ, m ^ 2 = p * n ^ 2 → m = 0 ∧ n = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n hmn
    by_cases hm0 : m = 0
    · subst hm0; have : n ^ 2 = 0 := by rcases hp with rfl | rfl <;> omega
      exact ⟨rfl, by nlinarith⟩
    · have hmod_m := mod_zero_of_sq_mod_zero hp (by rw [← Nat.pow_mod, hmn, Nat.mul_mod_right])
      let m' := m / p
      have hm_eq : m = p * m' := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_m)).symm
      have hn_sq : n ^ 2 = p * m' ^ 2 := by
        rw [hm_eq] at hmn; rcases hp with rfl | rfl <;> nlinarith
      have hlt : m' < m :=
        Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by rcases hp with rfl | rfl <;> omega)
      have hmod_n := mod_zero_of_sq_mod_zero hp (by rw [← Nat.pow_mod, hn_sq, Nat.mul_mod_right])
      have hn_eq : n = p * (n / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod_n)).symm
      have hm'_sq : m' ^ 2 = p * (n / p) ^ 2 := by
        rw [hn_eq] at hn_sq; rcases hp with rfl | rfl <;> nlinarith
      exact False.elim (hm0 (by rw [hm_eq, (ih m' hlt (n / p) hm'_sq).1, mul_zero]))

private lemma int_add_mul_sqrt_eq_zero_iff {p : ℕ} (hp : p = 2 ∨ p = 3) {a b : ℤ} :
    (a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ) = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have hsq_p : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt (by rcases hp with rfl | rfl <;> norm_num)
  have hsq_r : ((a ^ 2 : ℤ) : ℝ) = (((p : ℤ) * b ^ 2 : ℤ) : ℝ) := by
    push_cast; have ha_eq : (a : ℝ) = -(b : ℝ) * Real.sqrt (p : ℝ) := by linarith
    calc (a : ℝ) ^ 2 = (b : ℝ) ^ 2 * Real.sqrt (p : ℝ) ^ 2 := by rw [ha_eq]; ring
      _ = (p : ℝ) * (b : ℝ) ^ 2 := by rw [hsq_p]; ring
  have hsq_z : a ^ 2 = (p : ℤ) * b ^ 2 := Int.cast_injective hsq_r
  have hsq_n : a.natAbs ^ 2 = p * b.natAbs ^ 2 := by
    refine Int.ofNat.inj ?_
    calc ((a.natAbs ^ 2 : ℕ) : ℤ) = (a.natAbs : ℤ) * (a.natAbs : ℤ) := by push_cast; ring
      _ = (p : ℤ) * (b * b) := by rw [Int.natAbs_mul_self']; simpa [sq] using hsq_z
      _ = ((p * b.natAbs ^ 2 : ℕ) : ℤ) := by rw [← Int.natAbs_mul_self' b]; push_cast; ring
  obtain ⟨ha0, hb0⟩ := nat_sq_eq_mul_sq hp a.natAbs b.natAbs hsq_n
  exact ⟨Int.natAbs_eq_zero.mp ha0, Int.natAbs_eq_zero.mp hb0⟩

private noncomputable def evalZSqrt (p : ℕ) (u : (ℤ × ℤ) × (ℤ × ℤ)) : ℂ :=
  ⟨((u.1.1 : ℝ) + (u.1.2 : ℝ) * Real.sqrt (p : ℝ)) / 2,
    ((u.2.1 : ℝ) + (u.2.2 : ℝ) * Real.sqrt (p : ℝ)) / 2⟩

private lemma evalZSqrt_sub (p : ℕ) (u v : (ℤ × ℤ) × (ℤ × ℤ)) :
    evalZSqrt p (u - v) = evalZSqrt p u - evalZSqrt p v := by
  apply _root_.Complex.ext <;> (dsimp [evalZSqrt]; push_cast; ring)

private lemma evalZSqrt_eq_zero_iff {p : ℕ} (hp : p = 2 ∨ p = 3) {u : (ℤ × ℤ) × (ℤ × ℤ)} :
    evalZSqrt p u = 0 ↔ u = ((0, 0), (0, 0)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; apply _root_.Complex.ext <;> simp [evalZSqrt]⟩
  have hre : (u.1.1 : ℝ) + (u.1.2 : ℝ) * Real.sqrt (p : ℝ) = 0 := by
    have := congrArg _root_.Complex.re h; dsimp [evalZSqrt] at this; linarith
  have him : (u.2.1 : ℝ) + (u.2.2 : ℝ) * Real.sqrt (p : ℝ) = 0 := by
    have := congrArg _root_.Complex.im h; dsimp [evalZSqrt] at this; linarith
  obtain ⟨h11, h12⟩ := (int_add_mul_sqrt_eq_zero_iff hp).mp hre
  obtain ⟨h21, h22⟩ := (int_add_mul_sqrt_eq_zero_iff hp).mp him
  exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)

private def zSqrtNormPred (p t : ℤ) (u : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  u.1.1 ^ 2 + p * u.1.2 ^ 2 + u.2.1 ^ 2 + p * u.2.2 ^ 2 = 4 * t ∧
    u.1.1 * u.1.2 + u.2.1 * u.2.2 = 0

private instance instDecidableZSqrtNormPred (p t : ℤ) (u : (ℤ × ℤ) × (ℤ × ℤ)) :
    Decidable (zSqrtNormPred p t u) := inferInstanceAs (Decidable (_ ∧ _))

private lemma normSq_evalZSqrt_eq_iff {p : ℕ} (hp : p = 2 ∨ p = 3) (t : ℤ)
    {u : (ℤ × ℤ) × (ℤ × ℤ)} :
    _root_.Complex.normSq (evalZSqrt p u) = (t : ℝ) ↔ zSqrtNormPred (p : ℤ) t u := by
  have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
    Real.mul_self_sqrt (by rcases hp with rfl | rfl <;> norm_num)
  have h4 : 4 * _root_.Complex.normSq (evalZSqrt p u) =
      ((u.1.1 ^ 2 + (p : ℤ) * u.1.2 ^ 2 + u.2.1 ^ 2 + (p : ℤ) * u.2.2 ^ 2 : ℤ) : ℝ) +
        ((2 * (u.1.1 * u.1.2 + u.2.1 * u.2.2) : ℤ) : ℝ) * Real.sqrt (p : ℝ) := by
    rw [_root_.Complex.normSq_apply]; dsimp [evalZSqrt]; push_cast
    calc 4 * (((u.1.1 : ℝ) + (u.1.2 : ℝ) * Real.sqrt (p : ℝ)) / 2 *
            (((u.1.1 : ℝ) + (u.1.2 : ℝ) * Real.sqrt (p : ℝ)) / 2) +
          ((u.2.1 : ℝ) + (u.2.2 : ℝ) * Real.sqrt (p : ℝ)) / 2 *
            (((u.2.1 : ℝ) + (u.2.2 : ℝ) * Real.sqrt (p : ℝ)) / 2))
        = (u.1.1 : ℝ) ^ 2 + (u.1.2 : ℝ) ^ 2 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) +
            (u.2.1 : ℝ) ^ 2 + (u.2.2 : ℝ) ^ 2 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) +
            2 * ((u.1.1 : ℝ) * (u.1.2 : ℝ) + (u.2.1 : ℝ) * (u.2.2 : ℝ)) *
              Real.sqrt (p : ℝ) := by ring
      _ = _ := by rw [hsq]; ring
  calc _root_.Complex.normSq (evalZSqrt p u) = (t : ℝ) ↔
        4 * _root_.Complex.normSq (evalZSqrt p u) - 4 * (t : ℝ) = 0 :=
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ (((u.1.1 ^ 2 + (p : ℤ) * u.1.2 ^ 2 + u.2.1 ^ 2 + (p : ℤ) * u.2.2 ^ 2 - 4 * t : ℤ) : ℝ) +
          ((2 * (u.1.1 * u.1.2 + u.2.1 * u.2.2) : ℤ) : ℝ) * Real.sqrt (p : ℝ)) = 0 := by
        rw [h4]; push_cast; ring_nf
    _ ↔ zSqrtNormPred (p : ℤ) t u := by
        rw [int_add_mul_sqrt_eq_zero_iff hp]; dsimp [zSqrtNormPred]; omega

end SharedHelpers

/-! ### 1. Square Grid ($4^4$, `SimpleGraph.intLatticeGraph 2`) -/

section SquareGrid

/-- Gaussian integer placement `x ↦ (x 0) + (x 1) i` embedding `Fin 2 → ℤ` into `ℂ`. -/
@[expose] noncomputable def squareLatticeEmbed : (Fin 2 → ℤ) ↪ ℂ where
  toFun x := ⟨(x 0 : ℝ), (x 1 : ℝ)⟩
  inj' x y h := by
    ext i; fin_cases i
    · exact Int.cast_injective (congrArg _root_.Complex.re h)
    · exact Int.cast_injective (congrArg _root_.Complex.im h)
/-- Definitional unfolding of `PaperLib.SimpleGraph.squareLatticeEmbed`. -/
theorem squareLatticeEmbed_def (x : Fin 2 → ℤ) :
    squareLatticeEmbed x = ⟨(x 0 : ℝ), (x 1 : ℝ)⟩ := rfl
@[simp, grind =]
theorem squareLatticeEmbed_re (x : Fin 2 → ℤ) : (squareLatticeEmbed x).re = (x 0 : ℝ) := rfl
@[simp, grind =]
theorem squareLatticeEmbed_im (x : Fin 2 → ℤ) : (squareLatticeEmbed x).im = (x 1 : ℝ) := rfl
/-- Additivity of `PaperLib.SimpleGraph.squareLatticeEmbed`. -/
theorem squareLatticeEmbed_add (x y : Fin 2 → ℤ) :
    squareLatticeEmbed (x + y) = squareLatticeEmbed x + squareLatticeEmbed y :=
  _root_.Complex.ext (by simp) (by simp)
/-- Subtraction preservation of `PaperLib.SimpleGraph.squareLatticeEmbed`. -/
theorem squareLatticeEmbed_sub (x y : Fin 2 → ℤ) :
    squareLatticeEmbed (x - y) = squareLatticeEmbed x - squareLatticeEmbed y :=
  _root_.Complex.ext (by simp) (by simp)
/-- Squared Euclidean modulus of `PaperLib.SimpleGraph.squareLatticeEmbed`. -/
theorem normSq_squareLatticeEmbed (x : Fin 2 → ℤ) :
    _root_.Complex.normSq (squareLatticeEmbed x) = ((x 0 ^ 2 + x 1 ^ 2 : ℤ) : ℝ) := by
  rw [_root_.Complex.normSq_apply, squareLatticeEmbed_re, squareLatticeEmbed_im]; push_cast; ring

private lemma abs_add_abs_eq_one_iff_sq_add_sq_eq_one (a b : ℤ) :
    |a| + |b| = 1 ↔ a ^ 2 + b ^ 2 = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [← Int.natCast_natAbs] at h
    have hc : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
    have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
    have hne : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; norm_num at h
    have hne2 : ¬ ((a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1)) := by
      rintro ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num at h
    simp only [← Int.natCast_natAbs]; omega

/-- `PaperLib.SimpleGraph.squareLatticeEmbed` is a faithful Euclidean unit-distance embedding of
the planar square grid `SimpleGraph.intLatticeGraph 2` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_intLatticeGraph_two :
    IsFaithfulUnitDistEmbedding (intLatticeGraph 2) squareLatticeEmbed := by
  rw [isFaithfulUnitDistEmbedding_iff_normSq]; intro x y _
  rw [intLatticeGraph_adj, Fin.sum_univ_two, ← squareLatticeEmbed_sub, normSq_squareLatticeEmbed]
  norm_cast; exact abs_add_abs_eq_one_iff_sq_add_sq_eq_one (x 0 - y 0) (x 1 - y 1)

/-- The planar square grid `SimpleGraph.intLatticeGraph 2` is vertex-transitive. -/
theorem isVertexTransitive_intLatticeGraph_two : (intLatticeGraph 2).IsVertexTransitive := by
  rw [isVertexTransitive_iff]; exact fun u v ↦ ⟨intLatticeTranslateIso (v - u), by simp⟩

/-- The planar square grid `SimpleGraph.intLatticeGraph 2` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_intLatticeGraph_two : (intLatticeGraph 2).CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩ := Finset.card_eq_three.mp ht.card_eq
  have h1 := ht.isClique (by simp [ht_eq]) (by simp [ht_eq]) hxy
  have h2 := ht.isClique (by simp [ht_eq]) (by simp [ht_eq]) hxz
  have h3 := ht.isClique (by simp [ht_eq]) (by simp [ht_eq]) hyz
  simp only [intLatticeGraph_adj, Fin.sum_univ_two, ← Int.natCast_natAbs] at h1 h2 h3; omega

/-- The planar square grid `SimpleGraph.intLatticeGraph 2` is twin-free. -/
theorem isClosedTwinFree_intLatticeGraph_two : (intLatticeGraph 2).IsClosedTwinFree := by
  refine isClosedTwinFree_of_exists_adj_not_adj fun u v huv ↦ ?_
  let w : Fin 2 → ℤ := fun i ↦ 2 * u i - v i
  rw [intLatticeGraph_adj, Fin.sum_univ_two] at huv; simp only [← Int.natCast_natAbs] at huv
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [intLatticeGraph_adj, Fin.sum_univ_two]; dsimp [w]; simp only [← Int.natCast_natAbs]; omega
  · intro hEq; have h0 := congr_fun hEq 0; have h1' := congr_fun hEq 1; dsimp [w] at h0 h1'; omega
  · rw [intLatticeGraph_adj, Fin.sum_univ_two]; dsimp [w]; simp only [← Int.natCast_natAbs]; omega

/-- Counterclockwise unit step vectors `![1, 0], ![0, 1], ![-1, 0], ![0, -1]` of
`SimpleGraph.intLatticeGraph 2`. -/
@[expose] def squareStep : Fin 4 → Fin 2 → ℤ
  | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![-1, 0] | 3 => ![0, -1]
/-- Definitional unfolding of `PaperLib.SimpleGraph.squareStep`. -/
theorem squareStep_def (k : Fin 4) : squareStep k = match k with
  | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![-1, 0] | 3 => ![0, -1] := rfl
/-- Adding any `squareStep k` yields an adjacent vertex in `SimpleGraph.intLatticeGraph 2`. -/
theorem intLatticeGraph_two_adj_add_squareStep (w : Fin 2 → ℤ) (k : Fin 4) :
    (intLatticeGraph 2).Adj w (w + squareStep k) := by
  rw [intLatticeGraph_adj, Fin.sum_univ_two]; fin_cases k <;> simp [squareStep]

/-- Counterclockwise cyclic neighbor equivalence `Fin 4 ≃ (intLatticeGraph 2).neighborSet w` sending
`0 ↦ w + ![1, 0]`, `1 ↦ w + ![0, 1]`, `2 ↦ w + ![-1, 0]`, and `3 ↦ w + ![0, -1]`. -/
@[expose] def squareCyclicNeighbors (w : Fin 2 →
  ℤ) : Fin 4 ≃ (intLatticeGraph 2).neighborSet w where
  toFun k := ⟨w + squareStep k, intLatticeGraph_two_adj_add_squareStep w k⟩
  invFun u :=
    if u.1 0 - w 0 = 1 then 0 else if u.1 1 - w 1 = 1 then 1
    else if u.1 0 - w 0 = -1 then 2 else 3
  left_inv k := by fin_cases k <;> simp [squareStep]
  right_inv u := by
    have hu : (intLatticeGraph 2).Adj w u.1 := u.2
    rw [intLatticeGraph_adj, Fin.sum_univ_two] at hu; simp only [← Int.natCast_natAbs] at hu
    have hc : (u.1 0 - w 0 = 1 ∧ u.1 1 - w 1 = 0) ∨ (u.1 0 - w 0 = 0 ∧ u.1 1 - w 1 = 1) ∨
        (u.1 0 - w 0 = -1 ∧ u.1 1 - w 1 = 0) ∨ (u.1 0 - w 0 = 0 ∧ u.1 1 - w 1 = -1) := by omega
    apply Subtype.ext
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [h0, h1, ↓reduceIte, show ¬(0 : ℤ) = 1 by decide,
        show ¬(-1 : ℤ) = 1 by decide, show ¬(0 : ℤ) = -1 by decide] <;>
      (ext i; fin_cases i <;> simp [squareStep] <;> omega)
@[simp, grind =]
theorem squareCyclicNeighbors_apply_coe (w : Fin 2 → ℤ) (k : Fin 4) :
    ((squareCyclicNeighbors w k).1 : Fin 2 → ℤ) = w + squareStep k := rfl

private def squareRot : Fin 4 → (Fin 2 → ℤ) → (Fin 2 → ℤ)
  | 0, x => ![x 0, x 1] | 1, x => ![-x 1, x 0]
  | 2, x => ![-x 0, -x 1] | 3, x => ![x 1, -x 0]

private def squareRotInv : Fin 4 → (Fin 2 → ℤ) → (Fin 2 → ℤ)
  | 0, x => ![x 0, x 1] | 1, x => ![x 1, -x 0]
  | 2, x => ![-x 0, -x 1] | 3, x => ![-x 1, x 0]

private lemma squareRot_add (s : Fin 4) (x y : Fin 2 → ℤ) :
    squareRot s (x + y) = squareRot s x + squareRot s y := by
  fin_cases s <;> (ext i; fin_cases i <;> simp [squareRot] <;> ring)

private lemma squareRot_squareStep (s a : Fin 4) :
    squareRot s (squareStep a) = squareStep (a + s) := by
  fin_cases s <;> fin_cases a <;> (ext i; fin_cases i <;> rfl)

private def squareRotIso (s : Fin 4) : intLatticeGraph 2 ≃g intLatticeGraph 2 where
  toFun := squareRot s
  invFun := squareRotInv s
  left_inv x := by fin_cases s <;> (ext i; fin_cases i <;> simp [squareRot, squareRotInv])
  right_inv x := by fin_cases s <;> (ext i; fin_cases i <;> simp [squareRot, squareRotInv])
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, intLatticeGraph_adj, Fin.sum_univ_two]
    rcases s with ⟨_ | _ | _ | _ | _, hs⟩
    · rfl
    · dsimp [squareRot]; simp only [← Int.natCast_natAbs]; omega
    · dsimp [squareRot]; simp only [← Int.natCast_natAbs]; omega
    · dsimp [squareRot]; simp only [← Int.natCast_natAbs]; omega
    · omega

private lemma truncationAutPerm_squareRot_trans_translate (s : Fin 4) (t w : Fin 2 → ℤ)
    (a : Fin 4) :
    truncationAutPerm squareCyclicNeighbors
      ((squareRotIso s).trans (intLatticeTranslateIso t)) w a = a + s := by
  apply (squareCyclicNeighbors (((squareRotIso s).trans (intLatticeTranslateIso t)) w)).injective
  apply Subtype.ext; rw [truncationAutPerm_apply]
  change squareRot s (w + squareStep a) + t = (squareRot s w + t) + squareStep (a + s)
  rw [squareRot_add, squareRot_squareStep]; abel

/-- Dihedral dart-transitivity of `SimpleGraph.intLatticeGraph 2` with respect to
`PaperLib.SimpleGraph.squareCyclicNeighbors`, in the exact form consumed by
`PaperLib.SimpleGraph.isVertexTransitive_truncation`. -/
theorem exists_squareAut_truncationAutPerm (x y : (Fin 2 → ℤ) × Fin 4) :
    ∃ φ : intLatticeGraph 2 ≃g intLatticeGraph 2,
      (∀ w : Fin 2 → ℤ, ∀ a b : Fin 4,
        (cycleGraph 4).Adj (truncationAutPerm squareCyclicNeighbors φ w a)
          (truncationAutPerm squareCyclicNeighbors φ w b) ↔
          (cycleGraph 4).Adj a b) ∧
      φ x.1 = y.1 ∧ truncationAutPerm squareCyclicNeighbors φ x.1 x.2 = y.2 := by
  let s : Fin 4 := y.2 - x.2
  let t : Fin 2 → ℤ := y.1 - squareRot s x.1
  refine ⟨(squareRotIso s).trans (intLatticeTranslateIso t), fun w a b ↦ ?_,
    add_sub_cancel (squareRot s x.1) y.1, ?_⟩
  · rw [truncationAutPerm_squareRot_trans_translate, truncationAutPerm_squareRot_trans_translate]
    simp only [cycleGraph_adj]
    have hsub : ∀ u v : Fin 4, (u + s) - (v + s) = u - v := fun u v ↦ by abel
    rw [hsub, hsub]
  · rw [truncationAutPerm_squareRot_trans_translate]; exact add_sub_cancel x.2 y.2

end SquareGrid

/-! ### 2. Truncated Hexagonal Grid ($3.12.12$, `PaperLib.SimpleGraph.truncatedHexagonalGrid`) -/

section TruncatedHexagonalGrid

/-- The **truncated hexagonal grid** ($3.12.12$), constructed as the cyclic-order truncation
`truncation hexagonalGrid hexagonalCyclicNeighbors` on `HexagonalVertex × Fin 3`. -/
@[expose] def truncatedHexagonalGrid : _root_.SimpleGraph (HexagonalVertex × Fin 3) :=
  truncation hexagonalGrid hexagonalCyclicNeighbors
/-- Definitional unfolding of `PaperLib.SimpleGraph.truncatedHexagonalGrid`. -/
theorem truncatedHexagonalGrid_def :
    truncatedHexagonalGrid = truncation hexagonalGrid hexagonalCyclicNeighbors := rfl
@[simp, grind =]
theorem truncatedHexagonalGrid_adj {x y : HexagonalVertex × Fin 3} :
    truncatedHexagonalGrid.Adj x y ↔
      (x.1 = y.1 ∧ (cycleGraph 3).Adj x.2 y.2) ∨
        (x.1 ≠ y.1 ∧ (hexagonalCyclicNeighbors x.1 x.2).1 = y.1 ∧
          (hexagonalCyclicNeighbors y.1 y.2).1 = x.1) := truncation_adj
/-- Local finiteness of `PaperLib.SimpleGraph.truncatedHexagonalGrid`. -/
noncomputable instance instLocallyFiniteTruncatedHexagonalGrid :
    truncatedHexagonalGrid.LocallyFinite :=
  instLocallyFiniteTruncation hexagonalCyclicNeighbors

private def truncHexCellZ (p : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((6 * p.1 - 3 * p.2, 4 * p.1 - 2 * p.2), (6 * p.2, 3 * p.2))
private def truncHexStepZ (s : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((0, 2 * s.1 - s.2), (3 * s.2, 0))
private def hexStepIdx (r : Bool) (i : Fin 3) : Fin 6 :=
  if r then ⟨2 * i.1, by omega⟩ else ⟨2 * i.1 + 1, by omega⟩
private def hexStepAt (w : HexagonalVertex) (i : Fin 3) : ℤ × ℤ :=
  triangularStep (hexStepIdx (decide ((w.coords.1 + w.coords.2) % 3 = 1)) i)

private lemma hexStepAt_eq_sub (w : HexagonalVertex) (i : Fin 3) :
    (hexagonalCyclicNeighbors w i).1.coords - w.coords = hexStepAt w i := by
  rw [hexagonalCyclicNeighbors_apply_coe, add_sub_cancel_left]
  dsimp [hexStepAt, hexStepIdx]; by_cases h1 : (w.coords.1 + w.coords.2) % 3 = 1 <;> simp [h1]

private lemma three_mul_truncHex_eq_evalZSqrt (w : HexagonalVertex) (i : Fin 3) :
    (3 : ℂ) * (((1 + 2 / Real.sqrt 3 : ℝ) : ℂ) * hexagonalEmbed w +
        ((1 / Real.sqrt 3 : ℝ) : ℂ) *
          (triangularLatticeEmbed (hexagonalCyclicNeighbors w i).1.coords - hexagonalEmbed w)) =
      evalZSqrt 3 (truncHexCellZ w.coords + truncHexStepZ (hexStepAt w i)) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdiv : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
    rw [div_eq_div_iff hs_ne (by norm_num)]; nlinarith
  have hd2 : 2 / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) := by ring
  rw [hexagonalEmbed_apply, ← triangularLatticeEmbed_sub, hexStepAt_eq_sub]
  apply _root_.Complex.ext
  · simp only [_root_.Complex.mul_re, _root_.Complex.mul_im, _root_.Complex.add_re,
      _root_.Complex.add_im, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im,
      _root_.Complex.re_ofNat, _root_.Complex.im_ofNat, zero_mul, sub_zero, add_zero,
      triangularLatticeEmbed_re, hd2, hdiv, evalZSqrt, truncHexCellZ, truncHexStepZ, Prod.fst_add,
      Prod.snd_add]
    push_cast; ring
  · simp only [_root_.Complex.mul_re, _root_.Complex.mul_im, _root_.Complex.add_re,
      _root_.Complex.add_im, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im,
      _root_.Complex.re_ofNat, _root_.Complex.im_ofNat, zero_mul, sub_zero, add_zero,
      triangularLatticeEmbed_im, hd2, hdiv, evalZSqrt, truncHexCellZ, truncHexStepZ, Prod.fst_add,
      Prod.snd_add]
    push_cast
    calc 3 * ((1 + 2 * (Real.sqrt 3 / 3)) * ((w.coords.2 : ℝ) * Real.sqrt 3 / 2) +
            Real.sqrt 3 / 3 * ((hexStepAt w i).2 * Real.sqrt 3 / 2))
        = (w.coords.2 : ℝ) * (Real.sqrt 3 * Real.sqrt 3) +
            3 * (w.coords.2 : ℝ) * Real.sqrt 3 / 2 +
            (hexStepAt w i).2 * (Real.sqrt 3 * Real.sqrt 3) / 2 := by ring
      _ = _ := by rw [hsq]; ring

/-- Faithful Euclidean unit-distance placement of `PaperLib.SimpleGraph.truncatedHexagonalGrid` in
`ℂ`. -/
@[expose] noncomputable def truncatedHexagonalEmbed : (HexagonalVertex × Fin 3) ↪ ℂ where
  toFun x :=
    ((1 + 2 / Real.sqrt 3 : ℝ) : ℂ) * hexagonalEmbed x.1 +
      ((1 / Real.sqrt 3 : ℝ) : ℂ) *
        (triangularLatticeEmbed (hexagonalCyclicNeighbors x.1 x.2).1.coords - hexagonalEmbed x.1)
  inj' := fun ⟨w, i⟩ ⟨w', j⟩ h ↦ by
    have h3 := congrArg ((3 : ℂ) * ·) h
    dsimp only at h3
    rw [three_mul_truncHex_eq_evalZSqrt, three_mul_truncHex_eq_evalZSqrt, ← sub_eq_zero,
      ← evalZSqrt_sub] at h3
    have hz := (evalZSqrt_eq_zero_iff (Or.inr rfl)).mp h3
    have him1 := congrArg (Prod.snd ∘ Prod.snd) hz
    have hre0 := congrArg (Prod.fst ∘ Prod.fst) hz
    have hy : w.coords.2 = w'.coords.2 := by
      change 3 * w.coords.2 + 0 - (3 * w'.coords.2 + 0) = 0 at him1; omega
    have hx : w.coords.1 = w'.coords.1 := by
      change (6 * w.coords.1 - 3 * w.coords.2) + 0 -
        ((6 * w'.coords.1 - 3 * w'.coords.2) + 0) = 0 at hre0
      omega
    have hw : w = w' := HexagonalVertex.ext (Prod.ext hx hy); subst hw
    rw [add_sub_add_left_eq_sub] at hz
    exact Prod.ext rfl ((by decide : ∀ (r : Bool) (a b : Fin 3),
      truncHexStepZ (triangularStep (hexStepIdx r a)) -
        truncHexStepZ (triangularStep (hexStepIdx r b)) = ((0, 0), (0, 0)) → a = b)
      (decide ((w.coords.1 + w.coords.2) % 3 = 1)) i j hz)
/-- Definitional unfolding of `PaperLib.SimpleGraph.truncatedHexagonalEmbed`. -/
theorem truncatedHexagonalEmbed_def (w : HexagonalVertex) (i : Fin 3) :
    truncatedHexagonalEmbed (w, i) =
      ((1 + 2 / Real.sqrt 3 : ℝ) : ℂ) * hexagonalEmbed w +
        ((1 / Real.sqrt 3 : ℝ) : ℂ) *
          (triangularLatticeEmbed (hexagonalCyclicNeighbors w i).1.coords - hexagonalEmbed w) := rfl
@[simp, grind =]
theorem truncatedHexagonalEmbed_apply (w : HexagonalVertex) (i : Fin 3) :
    truncatedHexagonalEmbed (w, i) =
      ((1 + 2 / Real.sqrt 3 : ℝ) : ℂ) * hexagonalEmbed w +
        ((1 / Real.sqrt 3 : ℝ) : ℂ) *
          (triangularLatticeEmbed (hexagonalCyclicNeighbors w i).1.coords - hexagonalEmbed w) := rfl

/-- `PaperLib.SimpleGraph.truncatedHexagonalEmbed` is a faithful Euclidean unit-distance embedding
of `PaperLib.SimpleGraph.truncatedHexagonalGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_truncatedHexagonalGrid :
    IsFaithfulUnitDistEmbedding truncatedHexagonalGrid truncatedHexagonalEmbed := by
  rw [isFaithfulUnitDistEmbedding_iff_normSq]; rintro ⟨w, i⟩ ⟨w', j⟩ hxy
  have hnorm9 :
      (_root_.Complex.normSq (truncatedHexagonalEmbed (w, i) -
          truncatedHexagonalEmbed (w', j)) = 1) ↔
        _root_.Complex.normSq ((3 : ℂ) * (truncatedHexagonalEmbed (w, i) -
          truncatedHexagonalEmbed (w', j))) = (9 : ℤ) := by
    rw [map_mul, show _root_.Complex.normSq (3 : ℂ) = 9 by norm_num, Int.cast_ofNat]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h3diff_z : (3 : ℂ) * (truncatedHexagonalEmbed (w, i) - truncatedHexagonalEmbed (w', j)) =
      evalZSqrt 3 (truncHexCellZ (w.coords - w'.coords) +
        (truncHexStepZ (hexStepAt w i) - truncHexStepZ (hexStepAt w' j))) := by
    rw [mul_sub, truncatedHexagonalEmbed_apply, truncatedHexagonalEmbed_apply,
      three_mul_truncHex_eq_evalZSqrt, three_mul_truncHex_eq_evalZSqrt, ← evalZSqrt_sub]
    congr 1; ext <;> (dsimp [truncHexCellZ]; ring)
  rw [hnorm9, h3diff_z, normSq_evalZSqrt_eq_iff (Or.inr rfl)]
  by_cases hw : w = w'
  · subst hw; have hij : i ≠ j := fun h ↦ hxy (Prod.ext rfl h)
    rw [sub_self w.coords, show truncHexCellZ 0 = 0 from rfl, zero_add, truncatedHexagonalGrid_adj]
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, cycleGraph_three_eq_top,
      top_adj]
    exact ⟨fun h ↦ (by decide : ∀ (r : Bool) (a b : Fin 3), a ≠ b →
        zSqrtNormPred 3 9 (truncHexStepZ (triangularStep (hexStepIdx r a)) -
          truncHexStepZ (triangularStep (hexStepIdx r b))))
      (decide ((w.coords.1 + w.coords.2) % 3 = 1)) i j h, fun _ ↦ hij⟩
  · by_cases hdw2 :
        2 ≤ (w.coords - w'.coords).1 ^ 2 - (w.coords - w'.coords).1 * (w.coords - w'.coords).2 +
          (w.coords - w'.coords).2 ^ 2
    · refine ⟨fun h ↦ False.elim ?_, fun ⟨hsum, _⟩ ↦ ?_⟩
      · rcases truncatedHexagonalGrid_adj.mp h with ⟨heq, _⟩ | ⟨_, hc1, _⟩
        · exact hw heq
        · have hn1 := isFaithfulUnitDistEmbedding_hexagonalGrid.adj_iff_normSq.mp
            (hc1 ▸ (hexagonalCyclicNeighbors w i).2)
          rw [hexagonalEmbed_apply, hexagonalEmbed_apply, ← triangularLatticeEmbed_sub,
            normSq_triangularLatticeEmbed] at hn1
          have : (w.coords - w'.coords).1 ^ 2 -
              (w.coords - w'.coords).1 * (w.coords - w'.coords).2 +
              (w.coords - w'.coords).2 ^ 2 = 1 := by exact_mod_cast hn1
          omega
      · dsimp only [truncHexCellZ, truncHexStepZ, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub] at hsum hdw2
        push_cast at hsum
        nlinarith [sq_nonneg ((4 * (w.coords.1 - w'.coords.1) - 2 * (w.coords.2 - w'.coords.2)) +
            ((2 * (hexStepAt w i).1 - (hexStepAt w i).2) -
              (2 * (hexStepAt w' j).1 - (hexStepAt w' j).2))),
          sq_nonneg (6 * (w.coords.2 - w'.coords.2) +
            (3 * (hexStepAt w i).2 - 3 * (hexStepAt w' j).2))]
    · have hq1 : (w.coords - w'.coords).1 ^ 2 -
          (w.coords - w'.coords).1 * (w.coords - w'.coords).2 +
          (w.coords - w'.coords).2 ^ 2 = 1 := by
        set dx := (w.coords - w'.coords).1; set dy := (w.coords - w'.coords).2
        have hnn : 0 ≤ dx ^ 2 - dx * dy + dy ^ 2 := by
          nlinarith [sq_nonneg dx, sq_nonneg dy, sq_nonneg (dx - dy)]
        have hne0 : ¬ (dx = 0 ∧ dy = 0) := fun ⟨h1, h2⟩ ↦
          hw (HexagonalVertex.ext (sub_eq_zero.mp (Prod.ext h1 h2)))
        have hpos : dx ^ 2 - dx * dy + dy ^ 2 ≠ 0 := fun hz ↦ hne0
          ⟨by nlinarith [sq_nonneg dx, sq_nonneg dy, sq_nonneg (dx - dy)],
            by nlinarith [sq_nonneg dx, sq_nonneg dy, sq_nonneg (dx - dy)]⟩
        omega
      have hadj_tri : triangularLatticeGraph.Adj w'.coords w.coords := by
        refine isFaithfulUnitDistEmbedding_triangularLatticeGraph.adj_iff_normSq.mpr ?_
        rw [← triangularLatticeEmbed_sub, normSq_triangularLatticeEmbed]
        have : (w'.coords - w.coords).1 ^ 2 -
              (w'.coords - w.coords).1 * (w'.coords - w.coords).2 +
              (w'.coords - w.coords).2 ^ 2 =
            (w.coords - w'.coords).1 ^ 2 -
              (w.coords - w'.coords).1 * (w.coords - w'.coords).2 +
              (w.coords - w'.coords).2 ^ 2 := by dsimp; ring
        rw [this, hq1]; norm_num
      obtain ⟨m, hm⟩ := triangularLatticeGraph_adj_iff_exists_triangularStep.mp hadj_tri
      have hsub_m : w.coords - w'.coords = triangularStep m := by rw [hm, add_sub_cancel_left]
      rw [hsub_m, truncatedHexagonalGrid_adj]
      simp only [hw, ne_eq, not_false_eq_true, false_and, false_or, true_and]
      have hbr_eq : ((hexagonalCyclicNeighbors w i).1 = w' ∧
          (hexagonalCyclicNeighbors w' j).1 = w) ↔
          hexStepAt w i = -triangularStep m ∧ hexStepAt w' j = triangularStep m := by
        refine and_congr ?_ ?_
        · rw [HexagonalVertex.ext_iff, ← sub_eq_zero (b := w'.coords)]
          have : (hexagonalCyclicNeighbors w i).1.coords - w'.coords =
              hexStepAt w i + triangularStep m := by
            rw [← hexStepAt_eq_sub, ← hsub_m, sub_add_sub_cancel]
          rw [this, add_eq_zero_iff_eq_neg]
        · rw [HexagonalVertex.ext_iff, ← sub_eq_zero (b := w.coords)]
          have : (hexagonalCyclicNeighbors w' j).1.coords - w.coords =
              hexStepAt w' j - triangularStep m := by
            rw [← hexStepAt_eq_sub, ← hsub_m, sub_sub_sub_cancel_right]
          rw [this, sub_eq_zero]
      rw [hbr_eq]; dsimp [hexStepAt]
      exact (by decide : ∀ (r1 r2 : Bool) (s : Fin 6) (a b : Fin 3),
        (triangularStep (hexStepIdx r1 a) = -triangularStep s ∧
          triangularStep (hexStepIdx r2 b) = triangularStep s) ↔
          zSqrtNormPred 3 9 (truncHexCellZ (triangularStep s) +
            (truncHexStepZ (triangularStep (hexStepIdx r1 a)) -
              truncHexStepZ (triangularStep (hexStepIdx r2 b)))))
        (decide ((w.coords.1 + w.coords.2) % 3 = 1))
        (decide ((w'.coords.1 + w'.coords.2) % 3 = 1)) m i j

/-- `PaperLib.SimpleGraph.truncatedHexagonalGrid` is cubic ($3$-regular). -/
theorem isRegularOfDegree_truncatedHexagonalGrid :
    truncatedHexagonalGrid.IsRegularOfDegree 3 :=
  isRegularOfDegree_truncation hexagonalCyclicNeighbors (by decide)
@[simp]
theorem degree_truncatedHexagonalGrid (x : HexagonalVertex × Fin 3) :
    truncatedHexagonalGrid.degree x = 3 := isRegularOfDegree_truncatedHexagonalGrid x
/-- `PaperLib.SimpleGraph.truncatedHexagonalGrid` is connected. -/
theorem connected_truncatedHexagonalGrid : truncatedHexagonalGrid.Connected :=
  Connected.truncation connected_hexagonalGrid (by decide)
/-- Every vertex of `PaperLib.SimpleGraph.truncatedHexagonalGrid` lies on a unique `3`-cycle
subgraph. -/
theorem hasUniqueCycleThrough_truncatedHexagonalGrid :
    HasUniqueCycleThrough truncatedHexagonalGrid 3 :=
  hasUniqueCycleThrough_three_truncation hexagonalCyclicNeighbors
/-- `PaperLib.SimpleGraph.truncatedHexagonalGrid` is vertex-transitive. -/
theorem isVertexTransitive_truncatedHexagonalGrid :
    truncatedHexagonalGrid.IsVertexTransitive :=
  isVertexTransitive_truncation_three hexagonalCyclicNeighbors exists_hexagonalAut_map_neighbor
/-- `PaperLib.SimpleGraph.truncatedHexagonalGrid` is twin-free. -/
theorem isClosedTwinFree_truncatedHexagonalGrid : truncatedHexagonalGrid.IsClosedTwinFree :=
  isClosedTwinFree_truncation hexagonalCyclicNeighbors (by decide)

/-- Each lattice shift `PaperLib.SimpleGraph.hexagonalShiftIso d` induces the identity fiber
permutation on `Fin 3` under `PaperLib.SimpleGraph.hexagonalCyclicNeighbors`. -/
@[simp]
theorem truncationAutPerm_hexagonalShiftIso (d : ℤ × ℤ) (w : HexagonalVertex) (a : Fin 3) :
    truncationAutPerm hexagonalCyclicNeighbors (hexagonalShiftIso d) w a = a := by
  apply (hexagonalCyclicNeighbors (hexagonalShiftIso d w)).injective
  apply Subtype.ext; apply HexagonalVertex.ext
  rw [truncationAutPerm_apply, hexagonalShiftIso_apply_coe, hexagonalCyclicNeighbors_apply_coe,
    hexagonalCyclicNeighbors_apply_coe, hexagonalShiftIso_apply_coe]
  have hmod : ((w.coords + (d.1, 3 * d.2 - d.1)).1 + (w.coords + (d.1, 3 * d.2 - d.1)).2) % 3 =
      (w.coords.1 + w.coords.2) % 3 := by dsimp; omega
  rw [hmod]; exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- `PaperLib.SimpleGraph.hexagonalShiftIso d` preserves `cycleGraph 3` on every truncation
fiber. -/
theorem hexagonalShiftIso_cycleGraph_adj (d : ℤ × ℤ) (w : HexagonalVertex) (a b : Fin 3) :
    (cycleGraph 3).Adj
        (truncationAutPerm hexagonalCyclicNeighbors (hexagonalShiftIso d) w a)
        (truncationAutPerm hexagonalCyclicNeighbors (hexagonalShiftIso d) w b) ↔
      (cycleGraph 3).Adj a b := by simp

/-- Sublattice shift automorphism of `PaperLib.SimpleGraph.truncatedHexagonalGrid`, lifted from
`PaperLib.SimpleGraph.hexagonalShiftIso d` via `PaperLib.SimpleGraph.truncationIsoOfAut`. -/
@[expose] def truncatedHexagonalShiftIso (d : ℤ × ℤ) :
    truncatedHexagonalGrid ≃g truncatedHexagonalGrid :=
  truncationIsoOfAut hexagonalCyclicNeighbors (hexagonalShiftIso d)
    (hexagonalShiftIso_cycleGraph_adj d)
@[simp, grind =]
theorem truncatedHexagonalShiftIso_apply (d : ℤ × ℤ) (x : HexagonalVertex × Fin 3) :
    truncatedHexagonalShiftIso d x = (hexagonalShiftIso d x.1, x.2) := by
  change (hexagonalShiftIso d x.1,
    truncationAutPerm hexagonalCyclicNeighbors (hexagonalShiftIso d) x.1 x.2) = _
  rw [truncationAutPerm_hexagonalShiftIso]

/-- Equivalence `(Fin 2 × Fin 3) ≃ Fin 6` sending `(k, a) ↦ 3 * k + a`. -/
@[expose] def finTwoProdFinThreeEquiv : Fin 2 × Fin 3 ≃ Fin 6 where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun m := (⟨m.1 / 3, by omega⟩, ⟨m.1 % 3, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv m := Fin.ext (by dsimp; omega)

/-- Periodic carrier equivalence `((ℤ × ℤ) × Fin 6) ≃ (HexagonalVertex × Fin 3)` combining
`PaperLib.SimpleGraph.hexagonalPeriodicEquiv` with
`PaperLib.SimpleGraph.finTwoProdFinThreeEquiv`. -/
@[expose] def truncatedHexagonalPeriodicEquiv : ((ℤ × ℤ) × Fin 6) ≃ (HexagonalVertex × Fin 3) where
  toFun x := (hexagonalPeriodicEquiv (x.1, (finTwoProdFinThreeEquiv.symm x.2).1),
    (finTwoProdFinThreeEquiv.symm x.2).2)
  invFun y :=
    let p := hexagonalPeriodicEquiv.symm y.1
    (p.1, finTwoProdFinThreeEquiv (p.2, y.2))
  left_inv x := by
    dsimp only; rw [hexagonalPeriodicEquiv.symm_apply_apply]
    exact Prod.ext rfl (finTwoProdFinThreeEquiv.apply_symm_apply x.2)
  right_inv y := by
    dsimp only; rw [finTwoProdFinThreeEquiv.symm_apply_apply]
    exact Prod.ext (hexagonalPeriodicEquiv.apply_symm_apply y.1) rfl
@[simp, grind =]
theorem truncatedHexagonalPeriodicEquiv_apply (p : ℤ × ℤ) (m : Fin 6) :
    truncatedHexagonalPeriodicEquiv (p, m) =
      (hexagonalPeriodicEquiv (p, ⟨m.1 / 3, by omega⟩), ⟨m.1 % 3, by omega⟩) := rfl
/-- Shifting `(a, b)` by `d` in `PaperLib.SimpleGraph.truncatedHexagonalPeriodicEquiv` intertwines
with `PaperLib.SimpleGraph.truncationIsoOfAut` of `PaperLib.SimpleGraph.hexagonalShiftIso d`. -/
theorem truncatedHexagonalPeriodicEquiv_add (p d : ℤ × ℤ) (m : Fin 6) :
    truncatedHexagonalPeriodicEquiv (p + d, m) =
      truncationIsoOfAut hexagonalCyclicNeighbors (hexagonalShiftIso d)
        (hexagonalShiftIso_cycleGraph_adj d) (truncatedHexagonalPeriodicEquiv (p, m)) := by
  rw [truncationIsoOfAut_apply, truncatedHexagonalPeriodicEquiv_apply,
    truncatedHexagonalPeriodicEquiv_apply, hexagonalPeriodicEquiv_add,
    truncationAutPerm_hexagonalShiftIso]

end TruncatedHexagonalGrid

/-! ### 3. Truncated Square Grid ($4.8.8$, `PaperLib.SimpleGraph.truncatedSquareGrid`) -/

section TruncatedSquareGrid

/-- Involutive bridge neighbor map on `(ℤ × ℤ) × Fin 4` for
`PaperLib.SimpleGraph.truncatedSquareGrid`: `0 ↦ ((u + 1, v), 2)`, `1 ↦ ((u, v + 1), 3)`,
`2 ↦ ((u - 1, v), 0)`, `3 ↦ ((u, v - 1), 1)`. -/
@[expose] def truncatedSquareBridge (x : (ℤ × ℤ) × Fin 4) : (ℤ × ℤ) × Fin 4 :=
  match x.2 with
  | 0 => ((x.1.1 + 1, x.1.2), 2) | 1 => ((x.1.1, x.1.2 + 1), 3)
  | 2 => ((x.1.1 - 1, x.1.2), 0) | 3 => ((x.1.1, x.1.2 - 1), 1)
/-- Definitional unfolding of `PaperLib.SimpleGraph.truncatedSquareBridge`. -/
theorem truncatedSquareBridge_def (x : (ℤ × ℤ) × Fin 4) :
    truncatedSquareBridge x = match x.2 with
      | 0 => ((x.1.1 + 1, x.1.2), 2) | 1 => ((x.1.1, x.1.2 + 1), 3)
      | 2 => ((x.1.1 - 1, x.1.2), 0) | 3 => ((x.1.1, x.1.2 - 1), 1) := rfl
/-- `PaperLib.SimpleGraph.truncatedSquareBridge` is an involution. -/
@[simp, grind =]
theorem truncatedSquareBridge_involutive (x : (ℤ × ℤ) × Fin 4) :
    truncatedSquareBridge (truncatedSquareBridge x) = x := by
  rcases x with ⟨⟨u, v⟩, k⟩; fin_cases k <;> simp [truncatedSquareBridge]

private lemma truncatedSquareBridge_fst_ne (x : (ℤ × ℤ) × Fin 4) :
    (truncatedSquareBridge x).1 ≠ x.1 := by
  rcases x with ⟨⟨u, v⟩, k⟩; fin_cases k <;> simp [truncatedSquareBridge]

/-- The **truncated square grid** ($4.8.8$) on `(ℤ × ℤ) × Fin 4`, in which each vertex `((u, v), k)`
is adjacent to `((u, v), k + 1)`, `((u, v), k + 3)`, and `truncatedSquareBridge ((u, v), k)`. -/
@[expose] def truncatedSquareGrid : _root_.SimpleGraph ((ℤ × ℤ) × Fin 4) where
  Adj x y := (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ y.2 = x.2 + 3)) ∨ y = truncatedSquareBridge x
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨h1, h2⟩ | rfl
    · have hsym : ∀ a b : Fin 4, (b = a + 1 ∨ b = a + 3) → (a = b + 1 ∨ a = b + 3) := by decide
      exact Or.inl ⟨h1.symm, hsym x.2 y.2 h2⟩
    · exact Or.inr (truncatedSquareBridge_involutive x).symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, h2⟩ | hbr
    · exact (by decide : ∀ a : Fin 4, ¬ (a = a + 1 ∨ a = a + 3)) x.2 h2
    · exact truncatedSquareBridge_fst_ne x (congrArg Prod.fst hbr).symm⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.truncatedSquareGrid`. -/
theorem truncatedSquareGrid_def :
    truncatedSquareGrid =
      { Adj := fun x y ↦
          (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ y.2 = x.2 + 3)) ∨ y = truncatedSquareBridge x
        symm := truncatedSquareGrid.symm, loopless := truncatedSquareGrid.loopless } := rfl
@[simp, grind =]
theorem truncatedSquareGrid_adj {x y : (ℤ × ℤ) × Fin 4} :
    truncatedSquareGrid.Adj x y ↔
      (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ y.2 = x.2 + 3)) ∨ y = truncatedSquareBridge x := Iff.rfl
/-- Decidable adjacency relation on `PaperLib.SimpleGraph.truncatedSquareGrid`. -/
instance instDecidableRelTruncatedSquareGridAdj : DecidableRel truncatedSquareGrid.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ y.2 = x.2 + 3)) ∨ y = truncatedSquareBridge x))

/-- Explicit `3`-element neighbor finset of `x` in `PaperLib.SimpleGraph.truncatedSquareGrid`. -/
@[expose] def truncatedSquareNeighbors (x : (ℤ × ℤ) × Fin 4) : Finset ((ℤ × ℤ) × Fin 4) :=
  {(x.1, x.2 + 1), (x.1, x.2 + 3), truncatedSquareBridge x}
@[simp]
theorem mem_truncatedSquareNeighbors_iff {x y : (ℤ × ℤ) × Fin 4} :
    y ∈ truncatedSquareNeighbors x ↔ truncatedSquareGrid.Adj x y := by
  rcases x with ⟨p, k⟩; rcases y with ⟨q, l⟩
  simp only [truncatedSquareNeighbors, Finset.mem_insert, Finset.mem_singleton,
    truncatedSquareGrid_adj, Prod.mk.injEq]; tauto
/-- Local finiteness of `PaperLib.SimpleGraph.truncatedSquareGrid`. -/
instance instLocallyFiniteTruncatedSquareGrid : LocallyFinite truncatedSquareGrid :=
  fun x ↦ Fintype.ofFinset (truncatedSquareNeighbors x) fun _ ↦ mem_truncatedSquareNeighbors_iff

/-- Lattice translation `(p, k) ↦ (p + t, k)` as an automorphism of
`PaperLib.SimpleGraph.truncatedSquareGrid`. -/
@[expose] def truncatedSquareTranslateIso (t : ℤ × ℤ) :
    truncatedSquareGrid ≃g truncatedSquareGrid where
  toFun x := (x.1 + t, x.2)
  invFun x := (x.1 - t, x.2)
  left_inv x := Prod.ext (add_sub_cancel_right x.1 t) rfl
  right_inv x := Prod.ext (sub_add_cancel x.1 t) rfl
  map_rel_iff' {x y} := by
    rcases t with ⟨t1, t2⟩; rcases x with ⟨⟨u1, v1⟩, k1⟩; rcases y with ⟨⟨u2, v2⟩, k2⟩
    simp only [Equiv.coe_fn_mk, truncatedSquareGrid_adj, add_left_inj]
    refine or_congr Iff.rfl ?_
    fin_cases k1 <;> (dsimp [truncatedSquareBridge]; simp only [Prod.mk.injEq]; omega)
@[simp, grind =]
theorem truncatedSquareTranslateIso_apply (t : ℤ × ℤ) (x : (ℤ × ℤ) × Fin 4) :
    truncatedSquareTranslateIso t x = (x.1 + t, x.2) := rfl

/-- Explicit graph isomorphism identifying `PaperLib.SimpleGraph.truncatedSquareGrid` with
`truncation (intLatticeGraph 2) squareCyclicNeighbors` via `((u, v), k) ↦ (![u, v], k)`. -/
@[expose] def truncatedSquareIsoTruncation :
    truncatedSquareGrid ≃g truncation (intLatticeGraph 2) squareCyclicNeighbors where
  toFun x := (![x.1.1, x.1.2], x.2)
  invFun y := ((y.1 0, y.1 1), y.2)
  left_inv x := Prod.ext (Prod.ext rfl rfl) rfl
  right_inv y := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨u1, v1⟩, k1⟩; rcases y with ⟨⟨u2, v2⟩, k2⟩
    simp only [Equiv.coe_fn_mk, truncation_adj, truncatedSquareGrid_adj]
    have hvec_eq : (![u1, v1] : Fin 2 → ℤ) = ![u2, v2] ↔ (u1, v1) = (u2, v2) :=
      ⟨fun h ↦ Prod.ext (congr_fun h 0) (congr_fun h 1),
        fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩
    have hcyc_eq : (cycleGraph 4).Adj k1 k2 ↔ k2 = k1 + 1 ∨ k2 = k1 + 3 := by
      revert k1 k2; decide
    by_cases hp : (u1, v1) = (u2, v2)
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hbr_false : ¬ ((u1, v1), k2) = truncatedSquareBridge ((u1, v1), k1) := fun hbr ↦
        truncatedSquareBridge_fst_ne ((u1, v1), k1) (congrArg Prod.fst hbr).symm
      simp [hcyc_eq, hbr_false]
    · have hv : (![u1, v1] : Fin 2 → ℤ) ≠ ![u2, v2] := mt hvec_eq.mp hp
      simp only [hp, hv, ne_eq, not_false_eq_true, false_and, false_or, true_and,
        squareCyclicNeighbors_apply_coe]
      have hstep_iff : ∀ (a b c d : ℤ) (s : Fin 4),
          (![a, b] + squareStep s : Fin 2 → ℤ) = ![c, d] ↔
            a + squareStep s 0 = c ∧ b + squareStep s 1 = d := fun a b c d s ↦
        ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩,
          fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
      rw [hstep_iff, hstep_iff]
      fin_cases k1 <;> fin_cases k2 <;>
        simp [squareStep, truncatedSquareBridge, Prod.mk.injEq] <;> omega
@[simp, grind =]
theorem truncatedSquareIsoTruncation_apply (u v : ℤ) (k : Fin 4) :
    truncatedSquareIsoTruncation ((u, v), k) = (![u, v], k) := rfl
@[simp, grind =]
theorem truncatedSquareIsoTruncation_symm_apply (w : Fin 2 → ℤ) (k : Fin 4) :
    truncatedSquareIsoTruncation.symm (w, k) = ((w 0, w 1), k) := rfl

/-- The four diamond offsets `(±√2 / 2, 0)`, `(0, ±√2 / 2)` around each cell center in
`PaperLib.SimpleGraph.truncatedSquareEmbed`. -/
@[expose] noncomputable def truncatedSquareOffset : Fin 4 → ℂ
  | 0 => ⟨Real.sqrt 2 / 2, 0⟩ | 1 => ⟨0, Real.sqrt 2 / 2⟩
  | 2 => ⟨-Real.sqrt 2 / 2, 0⟩ | 3 => ⟨0, -Real.sqrt 2 / 2⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.truncatedSquareOffset`. -/
theorem truncatedSquareOffset_def (k : Fin 4) : truncatedSquareOffset k = match k with
  | 0 => ⟨Real.sqrt 2 / 2, 0⟩ | 1 => ⟨0, Real.sqrt 2 / 2⟩
  | 2 => ⟨-Real.sqrt 2 / 2, 0⟩ | 3 => ⟨0, -Real.sqrt 2 / 2⟩ := rfl

private def truncSquareOffsetZ : Fin 4 → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((0, 1), (0, 0)) | 1 => ((0, 0), (0, 1))
  | 2 => ((0, -1), (0, 0)) | 3 => ((0, 0), (0, -1))
private def truncSquareCellZ (u v : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((2 * u, 2 * u), (2 * v, 2 * v))

private lemma truncSquare_point_eq_evalZSqrt (u v : ℤ) (k : Fin 4) :
    (⟨(1 + Real.sqrt 2) * (u : ℝ), (1 + Real.sqrt 2) * (v : ℝ)⟩ : ℂ) + truncatedSquareOffset k =
      evalZSqrt 2 (truncSquareCellZ u v + truncSquareOffsetZ k) := by
  fin_cases k <;> (apply _root_.Complex.ext <;>
    (simp [truncatedSquareOffset, evalZSqrt, truncSquareCellZ, truncSquareOffsetZ]; ring))

/-- Faithful Euclidean unit-distance placement of `PaperLib.SimpleGraph.truncatedSquareGrid` in
`ℂ`, with period `L = 1 + Real.sqrt 2` and offsets `PaperLib.SimpleGraph.truncatedSquareOffset`. -/
@[expose] noncomputable def truncatedSquareEmbed : ((ℤ × ℤ) × Fin 4) ↪ ℂ where
  toFun x :=
    ⟨(1 + Real.sqrt 2) * (x.1.1 : ℝ), (1 + Real.sqrt 2) * (x.1.2 : ℝ)⟩ +
      truncatedSquareOffset x.2
  inj' x y h := by
    rcases x with ⟨⟨u1, v1⟩, k1⟩; rcases y with ⟨⟨u2, v2⟩, k2⟩; dsimp only at h
    rw [truncSquare_point_eq_evalZSqrt, truncSquare_point_eq_evalZSqrt, ← sub_eq_zero,
      ← evalZSqrt_sub] at h
    have hz := (evalZSqrt_eq_zero_iff (Or.inl rfl)).mp h
    have hre0 := congrArg (Prod.fst ∘ Prod.fst) hz
    have him0 := congrArg (Prod.fst ∘ Prod.snd) hz
    have hu : u1 = u2 := by
      fin_cases k1 <;> fin_cases k2 <;>
        (dsimp [truncSquareCellZ, truncSquareOffsetZ] at hre0; omega)
    have hv : v1 = v2 := by
      fin_cases k1 <;> fin_cases k2 <;>
        (dsimp [truncSquareCellZ, truncSquareOffsetZ] at him0; omega)
    subst hu; subst hv; rw [add_sub_add_left_eq_sub] at hz
    exact Prod.ext rfl ((by decide : ∀ a b : Fin 4,
      truncSquareOffsetZ a - truncSquareOffsetZ b = ((0, 0), (0, 0)) → a = b) k1 k2 hz)
/-- Definitional unfolding of `PaperLib.SimpleGraph.truncatedSquareEmbed`. -/
theorem truncatedSquareEmbed_def (u v : ℤ) (k : Fin 4) :
    truncatedSquareEmbed ((u, v), k) =
      ⟨(1 + Real.sqrt 2) * (u : ℝ), (1 + Real.sqrt 2) * (v : ℝ)⟩ + truncatedSquareOffset k := rfl
@[simp, grind =]
theorem truncatedSquareEmbed_apply (u v : ℤ) (k : Fin 4) :
    truncatedSquareEmbed ((u, v), k) =
      ⟨(1 + Real.sqrt 2) * (u : ℝ), (1 + Real.sqrt 2) * (v : ℝ)⟩ + truncatedSquareOffset k := rfl

private lemma truncSquare_unit_small {du dv : ℤ} (hd2 : ¬ 2 ≤ du ^ 2 + dv ^ 2) (k1 k2 : Fin 4) :
    (((du = 0 ∧ dv = 0) ∧ (k2 = k1 + 1 ∨ k2 = k1 + 3)) ∨
        (if k1 = 0 then du = -1 ∧ dv = 0 ∧ k2 = 2
          else if k1 = 1 then du = 0 ∧ dv = -1 ∧ k2 = 3
          else if k1 = 2 then du = 1 ∧ dv = 0 ∧ k2 = 0
          else du = 0 ∧ dv = 1 ∧ k2 = 1)) ↔
      zSqrtNormPred 2 1
        (truncSquareCellZ du dv + (truncSquareOffsetZ k1 - truncSquareOffsetZ k2)) := by
  have hdu : -1 ≤ du ∧ du ≤ 1 := ⟨by nlinarith [sq_nonneg dv], by nlinarith [sq_nonneg dv]⟩
  have hdv : -1 ≤ dv ∧ dv ≤ 1 := ⟨by nlinarith [sq_nonneg du], by nlinarith [sq_nonneg du]⟩
  have hne : ¬ ((du = 1 ∨ du = -1) ∧ (dv = 1 ∨ dv = -1)) := by
    rintro ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num at hd2
  have hcases : (du = 0 ∧ dv = 0) ∨ (du = -1 ∧ dv = 0) ∨ (du = 1 ∧ dv = 0) ∨
      (du = 0 ∧ dv = -1) ∨ (du = 0 ∧ dv = 1) := by omega
  clear hd2 hdu hdv hne
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (revert k1 k2; decide)

/-- `PaperLib.SimpleGraph.truncatedSquareEmbed` is a faithful Euclidean unit-distance embedding of
`PaperLib.SimpleGraph.truncatedSquareGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_truncatedSquareGrid :
    IsFaithfulUnitDistEmbedding truncatedSquareGrid truncatedSquareEmbed := by
  rw [isFaithfulUnitDistEmbedding_iff_normSq]; rintro ⟨⟨u1, v1⟩, k1⟩ ⟨⟨u2, v2⟩, k2⟩ _
  have hdiff_z : truncatedSquareEmbed ((u1, v1), k1) - truncatedSquareEmbed ((u2, v2), k2) =
      evalZSqrt 2 (truncSquareCellZ (u1 - u2) (v1 - v2) +
        (truncSquareOffsetZ k1 - truncSquareOffsetZ k2)) := by
    rw [truncatedSquareEmbed_apply, truncatedSquareEmbed_apply, truncSquare_point_eq_evalZSqrt,
      truncSquare_point_eq_evalZSqrt, ← evalZSqrt_sub]
    congr 1; ext <;> (dsimp [truncSquareCellZ]; ring)
  rw [hdiff_z, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, normSq_evalZSqrt_eq_iff (Or.inl rfl)]
  by_cases hd2 : 2 ≤ (u1 - u2) ^ 2 + (v1 - v2) ^ 2
  · refine ⟨fun h ↦ False.elim ?_, fun ⟨hsum, _⟩ ↦ ?_⟩
    · rcases truncatedSquareGrid_adj.mp h with ⟨hp, _⟩ | hbr
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; norm_num at hd2
      · fin_cases k1 <;> (rcases hbr with ⟨⟨rfl, rfl⟩, _⟩; ring_nf at hd2; norm_num at hd2)
    · have ho : (truncSquareOffsetZ k1 - truncSquareOffsetZ k2).1.1 = 0 ∧
          (truncSquareOffsetZ k1 - truncSquareOffsetZ k2).2.1 = 0 :=
        (by decide : ∀ a b : Fin 4, (truncSquareOffsetZ a - truncSquareOffsetZ b).1.1 = 0 ∧
          (truncSquareOffsetZ a - truncSquareOffsetZ b).2.1 = 0) k1 k2
      dsimp only [truncSquareCellZ, Prod.fst_add, Prod.snd_add] at hsum
      rw [ho.1, ho.2, add_zero, add_zero] at hsum
      nlinarith [sq_nonneg (2 * (u1 - u2) + (truncSquareOffsetZ k1 - truncSquareOffsetZ k2).1.2),
        sq_nonneg (2 * (v1 - v2) + (truncSquareOffsetZ k1 - truncSquareOffsetZ k2).2.2)]
  · have hadj_eq : truncatedSquareGrid.Adj ((u1, v1), k1) ((u2, v2), k2) ↔
        (((u1 - u2 = 0 ∧ v1 - v2 = 0) ∧ (k2 = k1 + 1 ∨ k2 = k1 + 3)) ∨
          (if k1 = 0 then u1 - u2 = -1 ∧ v1 - v2 = 0 ∧ k2 = 2
            else if k1 = 1 then u1 - u2 = 0 ∧ v1 - v2 = -1 ∧ k2 = 3
            else if k1 = 2 then u1 - u2 = 1 ∧ v1 - v2 = 0 ∧ k2 = 0
            else u1 - u2 = 0 ∧ v1 - v2 = 1 ∧ k2 = 1)) := by
      rw [truncatedSquareGrid_adj]
      refine or_congr (and_congr (by simp only [Prod.mk.injEq]; omega) Iff.rfl) ?_
      fin_cases k1 <;> simp [truncatedSquareBridge, Prod.mk.injEq] <;> omega
    rw [hadj_eq]; exact truncSquare_unit_small hd2 k1 k2

/-- `PaperLib.SimpleGraph.truncatedSquareGrid` is cubic ($3$-regular). -/
theorem isRegularOfDegree_truncatedSquareGrid :
    truncatedSquareGrid.IsRegularOfDegree 3 := fun x ↦
  (truncatedSquareIsoTruncation.degree_eq x).symm.trans
    (isRegularOfDegree_truncation squareCyclicNeighbors (by decide)
      (truncatedSquareIsoTruncation x))
@[simp]
theorem degree_truncatedSquareGrid (x : (ℤ × ℤ) × Fin 4) :
    truncatedSquareGrid.degree x = 3 := isRegularOfDegree_truncatedSquareGrid x
/-- `PaperLib.SimpleGraph.truncatedSquareGrid` is connected. -/
theorem connected_truncatedSquareGrid : truncatedSquareGrid.Connected :=
  (iso_connected_iff truncatedSquareIsoTruncation).mpr
    (Connected.truncation (connected_intLatticeGraph 2) (by decide))
/-- `PaperLib.SimpleGraph.truncatedSquareGrid` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_truncatedSquareGrid : truncatedSquareGrid.CliqueFree 3 :=
  (iso_cliqueFree_iff truncatedSquareIsoTruncation 3).mpr
    (cliqueFree_four_truncation squareCyclicNeighbors)
/-- Every vertex of `PaperLib.SimpleGraph.truncatedSquareGrid` lies on a unique `4`-cycle
subgraph. -/
theorem hasUniqueCycleThrough_truncatedSquareGrid :
    HasUniqueCycleThrough truncatedSquareGrid 4 :=
  (PaperLib.SimpleGraph.Iso.hasUniqueCycleThrough_iff truncatedSquareIsoTruncation 4).mpr
    (hasUniqueCycleThrough_four_truncation squareCyclicNeighbors)
/-- `PaperLib.SimpleGraph.truncatedSquareGrid` is vertex-transitive. -/
theorem isVertexTransitive_truncatedSquareGrid : truncatedSquareGrid.IsVertexTransitive :=
  truncatedSquareIsoTruncation.isVertexTransitive_iff.mpr
    (isVertexTransitive_truncation squareCyclicNeighbors exists_squareAut_truncationAutPerm)
/-- `PaperLib.SimpleGraph.truncatedSquareGrid` is twin-free. -/
theorem isClosedTwinFree_truncatedSquareGrid : truncatedSquareGrid.IsClosedTwinFree :=
  truncatedSquareIsoTruncation.isClosedTwinFree_iff.mpr
    (isClosedTwinFree_truncation squareCyclicNeighbors (by decide))

end TruncatedSquareGrid

/-! ### 4. Truncated Trihexagonal Grid ($4.6.12$,
`PaperLib.SimpleGraph.truncatedTrihexagonalGrid`) -/

section TruncatedTrihexagonalGrid

/-- The three relative neighbor offsets `((da, db), l)` from dodecagon corner `k : Fin 12` in
`PaperLib.SimpleGraph.truncatedTrihexagonalGrid`, meaning `((a, b), k)` is adjacent to
`((a + da, b + db), l)`. -/
@[expose] def truncatedTrihexagonalNeighborOffsets : Fin 12 → Finset ((ℤ × ℤ) × Fin 12)
  | 0 => {((0, 0), 1), ((0, 0), 11), ((1, 0), 5)} | 1 => {((0, 0), 0), ((0, 0), 2), ((0, 1), 8)}
  | 2 => {((0, 0), 1), ((0, 0), 3), ((0, 1), 7)} | 3 => {((-1, 1), 10), ((0, 0), 2), ((0, 0), 4)}
  | 4 => {((-1, 1), 9), ((0, 0), 3), ((0, 0), 5)} | 5 => {((-1, 0), 0), ((0, 0), 4), ((0, 0), 6)}
  | 6 => {((-1, 0), 11), ((0, 0), 5), ((0, 0), 7)} | 7 => {((0, -1), 2), ((0, 0), 6), ((0, 0), 8)}
  | 8 => {((0, -1), 1), ((0, 0), 7), ((0, 0), 9)} | 9 => {((0, 0), 8), ((0, 0), 10), ((1, -1), 4)}
  | 10 => {((0, 0), 9), ((0, 0), 11), ((1, -1), 3)} | 11 => {((0, 0), 0), ((0, 0), 10), ((1, 0), 6)}

private lemma truncatedTrihexagonalNeighborOffsets_symm :
    ∀ k : Fin 12, ∀ o ∈ truncatedTrihexagonalNeighborOffsets k,
      ((-o.1.1, -o.1.2), k) ∈ truncatedTrihexagonalNeighborOffsets o.2 := by decide

private lemma truncatedTrihexagonalNeighborOffsets_irrefl :
    ∀ k : Fin 12, ((0, 0), k) ∉ truncatedTrihexagonalNeighborOffsets k := by decide

/-- The **truncated trihexagonal grid** ($4.6.12$) on `(ℤ × ℤ) × Fin 12`, where each dodecagonal
cell `(a, b) : ℤ × ℤ` carries a `12`-cycle on `Fin 12` joined across unit squares to the six
neighboring dodecagonal cells via `PaperLib.SimpleGraph.truncatedTrihexagonalNeighborOffsets`. -/
@[expose] def truncatedTrihexagonalGrid : _root_.SimpleGraph ((ℤ × ℤ) × Fin 12) where
  Adj u v := ((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) ∈ truncatedTrihexagonalNeighborOffsets u.2
  symm := ⟨fun u v h ↦ by
    have h' := truncatedTrihexagonalNeighborOffsets_symm u.2 ((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) h
    dsimp only at h'
    rwa [show -(v.1.1 - u.1.1) = u.1.1 - v.1.1 by omega,
      show -(v.1.2 - u.1.2) = u.1.2 - v.1.2 by omega] at h'⟩
  loopless := ⟨fun u h ↦ by
    simp only [sub_self] at h; exact truncatedTrihexagonalNeighborOffsets_irrefl u.2 h⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.truncatedTrihexagonalGrid`. -/
theorem truncatedTrihexagonalGrid_def :
    truncatedTrihexagonalGrid =
      { Adj := fun u v ↦
          ((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) ∈ truncatedTrihexagonalNeighborOffsets u.2
        symm := truncatedTrihexagonalGrid.symm
        loopless := truncatedTrihexagonalGrid.loopless } := rfl
@[simp, grind =]
theorem truncatedTrihexagonalGrid_adj {u v : (ℤ × ℤ) × Fin 12} :
    truncatedTrihexagonalGrid.Adj u v ↔
      ((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) ∈ truncatedTrihexagonalNeighborOffsets u.2 := Iff.rfl
/-- Decidable adjacency relation on `PaperLib.SimpleGraph.truncatedTrihexagonalGrid`. -/
instance instDecidableRelTruncatedTrihexagonalGridAdj :
    DecidableRel truncatedTrihexagonalGrid.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2) ∈ truncatedTrihexagonalNeighborOffsets u.2))

/-- Explicit `3`-element neighbor finset of `u` in
`PaperLib.SimpleGraph.truncatedTrihexagonalGrid`. -/
@[expose] def truncatedTrihexagonalNeighbors (u : (ℤ × ℤ) × Fin 12) : Finset ((ℤ × ℤ) × Fin 12) :=
  (truncatedTrihexagonalNeighborOffsets u.2).map
    ⟨fun o ↦ ((u.1.1 + o.1.1, u.1.2 + o.1.2), o.2),
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨by omega, by omega⟩, h.2⟩⟩
@[simp]
theorem mem_truncatedTrihexagonalNeighbors_iff {u v : (ℤ × ℤ) × Fin 12} :
    v ∈ truncatedTrihexagonalNeighbors u ↔ truncatedTrihexagonalGrid.Adj u v := by
  rw [truncatedTrihexagonalNeighbors, Finset.mem_map, truncatedTrihexagonalGrid_adj]
  refine ⟨?_, fun h ↦ ⟨((v.1.1 - u.1.1, v.1.2 - u.1.2), v.2), h, ?_⟩⟩
  · rintro ⟨⟨⟨da, db⟩, l⟩, ho, hEq⟩; rcases v with ⟨⟨a', b'⟩, l'⟩
    change ((u.1.1 + da, u.1.2 + db), l) = ((a', b'), l') at hEq
    rcases Prod.mk.inj hEq with ⟨hp, rfl⟩; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simpa using ho
  · rcases v with ⟨⟨a', b'⟩, l'⟩
    change ((u.1.1 + (a' - u.1.1), u.1.2 + (b' - u.1.2)), l') = ((a', b'), l')
    exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) rfl
/-- Local finiteness of `PaperLib.SimpleGraph.truncatedTrihexagonalGrid`. -/
instance instLocallyFiniteTruncatedTrihexagonalGrid : LocallyFinite truncatedTrihexagonalGrid :=
  fun u ↦ Fintype.ofFinset (truncatedTrihexagonalNeighbors u)
    fun _ ↦ mem_truncatedTrihexagonalNeighbors_iff
/-- Explicit formula for `truncatedTrihexagonalGrid.neighborFinset u`. -/
theorem neighborFinset_truncatedTrihexagonalGrid (u : (ℤ × ℤ) × Fin 12) :
    truncatedTrihexagonalGrid.neighborFinset u = truncatedTrihexagonalNeighbors u := by
  ext v; rw [mem_neighborFinset, mem_truncatedTrihexagonalNeighbors_iff]
@[simp]
theorem degree_truncatedTrihexagonalGrid (u : (ℤ × ℤ) × Fin 12) :
    truncatedTrihexagonalGrid.degree u = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_truncatedTrihexagonalGrid,
    truncatedTrihexagonalNeighbors, Finset.card_map]
  exact (by decide : ∀ k : Fin 12, (truncatedTrihexagonalNeighborOffsets k).card = 3) u.2

/-- Lattice translation `(p, k) ↦ (p + t, k)` as an automorphism of
`PaperLib.SimpleGraph.truncatedTrihexagonalGrid`. -/
@[expose] def truncatedTrihexagonalTranslateIso (t : ℤ × ℤ) :
    truncatedTrihexagonalGrid ≃g truncatedTrihexagonalGrid where
  toFun u := (u.1 + t, u.2)
  invFun u := (u.1 - t, u.2)
  left_inv u := Prod.ext (add_sub_cancel_right u.1 t) rfl
  right_inv u := Prod.ext (sub_add_cancel u.1 t) rfl
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, truncatedTrihexagonalGrid_adj, Prod.fst_add, Prod.snd_add,
      add_sub_add_right_eq_sub, implies_true]
@[simp, grind =]
theorem truncatedTrihexagonalTranslateIso_apply (t : ℤ × ℤ) (u : (ℤ × ℤ) × Fin 12) :
    truncatedTrihexagonalTranslateIso t u = (u.1 + t, u.2) := rfl

/-- Kagome vertex coordinates surrounding hexagon center `(2 * a + 2 * b + 1, 2 * b + 1)` assigned
to dodecagon corner `k : Fin 12` of cell `(a, b)`. -/
@[expose] def truncatedTrihexagonalKagomeCoords (a b : ℤ) : Fin 12 → ℤ × ℤ
  | 0 => (2 * a + 2 * b + 2, 2 * b + 1) | 1 => (2 * a + 2 * b + 2, 2 * b + 2)
  | 2 => (2 * a + 2 * b + 2, 2 * b + 2) | 3 => (2 * a + 2 * b + 1, 2 * b + 2)
  | 4 => (2 * a + 2 * b + 1, 2 * b + 2) | 5 => (2 * a + 2 * b, 2 * b + 1)
  | 6 => (2 * a + 2 * b, 2 * b + 1) | 7 => (2 * a + 2 * b, 2 * b)
  | 8 => (2 * a + 2 * b, 2 * b) | 9 => (2 * a + 2 * b + 1, 2 * b)
  | 10 => (2 * a + 2 * b + 1, 2 * b) | 11 => (2 * a + 2 * b + 2, 2 * b + 1)
/-- Membership of `PaperLib.SimpleGraph.truncatedTrihexagonalKagomeCoords` in the kagome parity
locus. -/
theorem truncatedTrihexagonalKagomeCoords_mem (a b : ℤ) (k : Fin 12) :
    (truncatedTrihexagonalKagomeCoords a b k).1 % 2 = 0 ∨
      (truncatedTrihexagonalKagomeCoords a b k).2 % 2 = 0 := by
  fin_cases k <;> (dsimp [truncatedTrihexagonalKagomeCoords]; omega)
/-- Fiber index in `Fin 4` of each dodecagon corner `k : Fin 12` under
`PaperLib.SimpleGraph.trihexagonalCyclicNeighbors`. -/
@[expose] def truncatedTrihexagonalSlot : Fin 12 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 0
  | 6 => 3 | 7 => 0 | 8 => 3 | 9 => 0 | 10 => 3 | 11 => 2

/-- Vertex equivalence `((ℤ × ℤ) × Fin 12) ≃ (TrihexagonalVertex × Fin 4)` underlying
`PaperLib.SimpleGraph.truncatedTrihexagonalIsoTruncation`. -/
@[expose] def truncatedTrihexagonalEquiv : ((ℤ × ℤ) × Fin 12) ≃ (TrihexagonalVertex × Fin 4) where
  toFun x := (⟨truncatedTrihexagonalKagomeCoords x.1.1 x.1.2 x.2,
    truncatedTrihexagonalKagomeCoords_mem x.1.1 x.1.2 x.2⟩, truncatedTrihexagonalSlot x.2)
  invFun y :=
    let u := y.1.coords.1 / 2; let v := y.1.coords.2 / 2
    if y.1.coords.1 % 2 = 0 then
      if y.1.coords.2 % 2 = 0 then
        match y.2 with
        | 0 => ((u - v, v), 7) | 1 => ((u - v, v - 1), 2)
        | 2 => ((u - v, v - 1), 1) | 3 => ((u - v, v), 8)
      else
        match y.2 with
        | 0 => ((u - v, v), 5) | 1 => ((u - v - 1, v), 0)
        | 2 => ((u - v - 1, v), 11) | 3 => ((u - v, v), 6)
    else
      match y.2 with
      | 0 => ((u - v, v), 9) | 1 => ((u - v + 1, v - 1), 4)
      | 2 => ((u - v + 1, v - 1), 3) | 3 => ((u - v, v), 10)
  left_inv x := by
    rcases x with ⟨⟨a, b⟩, k⟩; fin_cases k <;>
      (dsimp only [truncatedTrihexagonalKagomeCoords, truncatedTrihexagonalSlot];
        split_ifs <;>
          first | omega | exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) rfl)
  right_inv := fun ⟨⟨⟨wx, wy⟩, hw⟩, j⟩ ↦ by
    by_cases hx : wx % 2 = 0
    · by_cases hy : wy % 2 = 0
      · fin_cases j <;>
          (simp only [hx, hy, ↓reduceIte]; exact Prod.ext (TrihexagonalVertex.ext (Prod.ext
            (by dsimp [truncatedTrihexagonalKagomeCoords]; omega)
            (by dsimp [truncatedTrihexagonalKagomeCoords]; omega))) rfl)
      · fin_cases j <;>
          (simp only [hx, hy, ↓reduceIte]; exact Prod.ext (TrihexagonalVertex.ext (Prod.ext
            (by dsimp [truncatedTrihexagonalKagomeCoords]; omega)
            (by dsimp [truncatedTrihexagonalKagomeCoords]; omega))) rfl)
    · have hy : wy % 2 = 0 := hw.resolve_left hx
      fin_cases j <;>
        (simp only [hx, ↓reduceIte]; exact Prod.ext (TrihexagonalVertex.ext (Prod.ext
          (by dsimp [truncatedTrihexagonalKagomeCoords]; omega)
          (by dsimp [truncatedTrihexagonalKagomeCoords]; omega))) rfl)

/-- Each even-sublattice shift `PaperLib.SimpleGraph.trihexagonalShiftIso d` induces the identity
fiber permutation on `Fin 4` under `PaperLib.SimpleGraph.trihexagonalCyclicNeighbors`. -/
@[simp]
theorem truncationAutPerm_trihexagonalShiftIso (d : ℤ × ℤ) (w : TrihexagonalVertex) (a : Fin 4) :
    truncationAutPerm trihexagonalCyclicNeighbors (trihexagonalShiftIso d) w a = a := by
  apply (trihexagonalCyclicNeighbors (trihexagonalShiftIso d w)).injective
  apply Subtype.ext; apply TrihexagonalVertex.ext
  rw [truncationAutPerm_apply, trihexagonalShiftIso_apply_coe,
    trihexagonalCyclicNeighbors_apply_coe, trihexagonalCyclicNeighbors_apply_coe,
    trihexagonalShiftIso_apply_coe]
  have hm : trihexagonalMissingStep (trihexagonalShiftIso d w) = trihexagonalMissingStep w := by
    have h1 : trihexagonalMissingStep (trihexagonalShiftIso d w) =
        if (trihexagonalShiftIso d w).coords.1 % 2 = 0 then
          (if (trihexagonalShiftIso d w).coords.2 % 2 = 0 then 1 else 0) else 2 := rfl
    have h2 : trihexagonalMissingStep w =
        if w.coords.1 % 2 = 0 then (if w.coords.2 % 2 = 0 then 1 else 0) else 2 := rfl
    rw [h1, h2, trihexagonalShiftIso_apply_coe]
    have hx : ((w.coords.1 + 2 * d.1) % 2 = 0) ↔ (w.coords.1 % 2 = 0) := by omega
    have hy : ((w.coords.2 + 2 * d.2) % 2 = 0) ↔ (w.coords.2 % 2 = 0) := by omega
    dsimp only [Prod.fst_add, Prod.snd_add]; simp only [hx, hy]
  rw [hm]; exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- `PaperLib.SimpleGraph.trihexagonalShiftIso d` preserves `cycleGraph 4` on every truncation
fiber. -/
theorem trihexagonalShiftIso_cycleGraph_adj (d : ℤ × ℤ) (w : TrihexagonalVertex) (a b : Fin 4) :
    (cycleGraph 4).Adj
        (truncationAutPerm trihexagonalCyclicNeighbors (trihexagonalShiftIso d) w a)
        (truncationAutPerm trihexagonalCyclicNeighbors (trihexagonalShiftIso d) w b) ↔
      (cycleGraph 4).Adj a b := by simp

private lemma truncatedTrihexagonalEquiv_shift (a b c d : ℤ) (k : Fin 12) :
    truncatedTrihexagonalEquiv ((a + c, b + d), k) =
      truncationIsoOfAut trihexagonalCyclicNeighbors (trihexagonalShiftIso (a + b, b))
        (trihexagonalShiftIso_cycleGraph_adj (a + b, b))
        (truncatedTrihexagonalEquiv ((c, d), k)) := by
  refine Prod.ext (TrihexagonalVertex.ext ?_) ?_
  · change truncatedTrihexagonalKagomeCoords (a + c) (b + d) k =
      truncatedTrihexagonalKagomeCoords c d k + (2 * (a + b), 2 * b)
    fin_cases k <;> exact Prod.ext (by dsimp [truncatedTrihexagonalKagomeCoords]; ring)
      (by dsimp [truncatedTrihexagonalKagomeCoords]; ring)
  · change truncatedTrihexagonalSlot k =
      truncationAutPerm trihexagonalCyclicNeighbors (trihexagonalShiftIso (a + b, b)) _
        (truncatedTrihexagonalSlot k)
    rw [truncationAutPerm_trihexagonalShiftIso]

/-- Forward adjacency preservation of `PaperLib.SimpleGraph.truncatedTrihexagonalEquiv`. -/
theorem truncatedTrihexagonalEquiv_map_adj :
    ∀ ⦃u v : (ℤ × ℤ) × Fin 12⦄, truncatedTrihexagonalGrid.Adj u v →
      (truncation trihexagonalGrid trihexagonalCyclicNeighbors).Adj
        (truncatedTrihexagonalEquiv u) (truncatedTrihexagonalEquiv v) := by
  have horig : ∀ k : Fin 12, ∀ o ∈ truncatedTrihexagonalNeighborOffsets k,
      (truncation trihexagonalGrid trihexagonalCyclicNeighbors).Adj
        (truncatedTrihexagonalEquiv ((0, 0), k)) (truncatedTrihexagonalEquiv o) := by
    simp only [truncation_adj, ne_eq, TrihexagonalVertex.ext_iff,
      trihexagonalCyclicNeighbors_apply_coe]
    decide
  rintro ⟨⟨a, b⟩, k⟩ ⟨⟨a', b'⟩, l⟩ huv
  have hadj0 := horig k ((a' - a, b' - b), l) huv
  have hu_eq : ((a, b), k) = ((a + 0, b + 0), k) :=
    Prod.ext (Prod.ext (add_zero a).symm (add_zero b).symm) rfl
  have hv_eq : ((a', b'), l) = ((a + (a' - a), b + (b' - b)), l) :=
    Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) rfl
  rw [hu_eq, hv_eq, truncatedTrihexagonalEquiv_shift, truncatedTrihexagonalEquiv_shift]
  exact (truncationIsoOfAut trihexagonalCyclicNeighbors (trihexagonalShiftIso (a + b, b))
    (trihexagonalShiftIso_cycleGraph_adj (a + b, b))).map_adj_iff.mpr hadj0

/-- Explicit graph isomorphism `truncatedTrihexagonalGrid ≃g truncation trihexagonalGrid
trihexagonalCyclicNeighbors` grouping the `12`-gon corners around kagome hexagon center
`(2 * a + 2 * b + 1, 2 * b + 1)` into the unit `4`-cycles at its six surrounding kagome vertices. -/
@[expose] def truncatedTrihexagonalIsoTruncation :
    truncatedTrihexagonalGrid ≃g truncation trihexagonalGrid trihexagonalCyclicNeighbors where
  toEquiv := truncatedTrihexagonalEquiv
  map_rel_iff' := adj_iff_of_adj_of_degree truncatedTrihexagonalEquiv
    degree_truncatedTrihexagonalGrid
    (isRegularOfDegree_truncation trihexagonalCyclicNeighbors (by decide))
    truncatedTrihexagonalEquiv_map_adj
@[simp, grind =]
theorem truncatedTrihexagonalIsoTruncation_apply_fst_coe (a b : ℤ) (k : Fin 12) :
    ((truncatedTrihexagonalIsoTruncation ((a, b), k)).1).coords =
      truncatedTrihexagonalKagomeCoords a b k := rfl
@[simp, grind =]
theorem truncatedTrihexagonalIsoTruncation_apply_snd (a b : ℤ) (k : Fin 12) :
    (truncatedTrihexagonalIsoTruncation ((a, b), k)).2 = truncatedTrihexagonalSlot k := rfl

/-- Exact algebraic vertex offsets of the regular unit-side dodecagon in `ℂ`, with
`p = 1 + Real.sqrt 3 / 2`, `q = (1 + Real.sqrt 3) / 2`, and `r = 1 / 2`. -/
@[expose] noncomputable def dodecOffset : Fin 12 → ℂ
  | 0 => ⟨1 + Real.sqrt 3 / 2, 1 / 2⟩ | 1 => ⟨(1 + Real.sqrt 3) / 2, (1 + Real.sqrt 3) / 2⟩
  | 2 => ⟨1 / 2, 1 + Real.sqrt 3 / 2⟩ | 3 => ⟨-(1 / 2), 1 + Real.sqrt 3 / 2⟩
  | 4 => ⟨-((1 + Real.sqrt 3) / 2), (1 + Real.sqrt 3) / 2⟩ | 5 => ⟨-(1 + Real.sqrt 3 / 2), 1 / 2⟩
  | 6 => ⟨-(1 + Real.sqrt 3 / 2), -(1 / 2)⟩
  | 7 => ⟨-((1 + Real.sqrt 3) / 2), -((1 + Real.sqrt 3) / 2)⟩
  | 8 => ⟨-(1 / 2), -(1 + Real.sqrt 3 / 2)⟩ | 9 => ⟨1 / 2, -(1 + Real.sqrt 3 / 2)⟩
  | 10 => ⟨(1 + Real.sqrt 3) / 2, -((1 + Real.sqrt 3) / 2)⟩ | 11 => ⟨1 + Real.sqrt 3 / 2, -(1 / 2)⟩
/-- Definitional unfolding of `PaperLib.SimpleGraph.dodecOffset`. -/
theorem dodecOffset_def (k : Fin 12) : dodecOffset k = match k with
  | 0 => ⟨1 + Real.sqrt 3 / 2, 1 / 2⟩ | 1 => ⟨(1 + Real.sqrt 3) / 2, (1 + Real.sqrt 3) / 2⟩
  | 2 => ⟨1 / 2, 1 + Real.sqrt 3 / 2⟩ | 3 => ⟨-(1 / 2), 1 + Real.sqrt 3 / 2⟩
  | 4 => ⟨-((1 + Real.sqrt 3) / 2), (1 + Real.sqrt 3) / 2⟩ | 5 => ⟨-(1 + Real.sqrt 3 / 2), 1 / 2⟩
  | 6 => ⟨-(1 + Real.sqrt 3 / 2), -(1 / 2)⟩
  | 7 => ⟨-((1 + Real.sqrt 3) / 2), -((1 + Real.sqrt 3) / 2)⟩
  | 8 => ⟨-(1 / 2), -(1 + Real.sqrt 3 / 2)⟩ | 9 => ⟨1 / 2, -(1 + Real.sqrt 3 / 2)⟩
  | 10 => ⟨(1 + Real.sqrt 3) / 2, -((1 + Real.sqrt 3) / 2)⟩
  | 11 => ⟨1 + Real.sqrt 3 / 2, -(1 / 2)⟩ := rfl

private def dodecZ : Fin 12 → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((2, 1), (1, 0)) | 1 => ((1, 1), (1, 1)) | 2 => ((1, 0), (2, 1))
  | 3 => ((-1, 0), (2, 1)) | 4 => ((-1, -1), (1, 1)) | 5 => ((-2, -1), (1, 0))
  | 6 => ((-2, -1), (-1, 0)) | 7 => ((-1, -1), (-1, -1)) | 8 => ((-1, 0), (-2, -1))
  | 9 => ((1, 0), (-2, -1)) | 10 => ((1, 1), (-1, -1)) | 11 => ((2, 1), (-1, 0))
private def truncTrihexCellZ (a b : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((6 * a + 3 * b, 2 * a + b), (3 * b, 3 * b))

private lemma truncTrihex_point_eq_evalZSqrt (a b : ℤ) (k : Fin 12) :
    ((a : ℂ) * (⟨3 + Real.sqrt 3, 0⟩ : ℂ) +
        (b : ℂ) * (⟨(3 + Real.sqrt 3) / 2, (3 + 3 * Real.sqrt 3) / 2⟩ : ℂ) + dodecOffset k) =
      evalZSqrt 3 (truncTrihexCellZ a b + dodecZ k) := by
  fin_cases k <;> (apply _root_.Complex.ext <;>
    (simp [dodecOffset, evalZSqrt, truncTrihexCellZ, dodecZ]; ring))

/-- Faithful Euclidean unit-distance placement of
`PaperLib.SimpleGraph.truncatedTrihexagonalGrid` in `ℂ`, with period basis `e₁ = ⟨3 + √3, 0⟩`,
`e₂ = ⟨(3 + √3) / 2, (3 + 3 * √3) / 2⟩`, and dodecagon offsets `PaperLib.SimpleGraph.dodecOffset`.
-/
@[expose] noncomputable def truncatedTrihexagonalEmbed : ((ℤ × ℤ) × Fin 12) ↪ ℂ where
  toFun x :=
    (x.1.1 : ℂ) * ⟨3 + Real.sqrt 3, 0⟩ +
      (x.1.2 : ℂ) * ⟨(3 + Real.sqrt 3) / 2, (3 + 3 * Real.sqrt 3) / 2⟩ + dodecOffset x.2
  inj' x y h := by
    rcases x with ⟨⟨a1, b1⟩, k1⟩; rcases y with ⟨⟨a2, b2⟩, k2⟩; dsimp only at h
    rw [truncTrihex_point_eq_evalZSqrt, truncTrihex_point_eq_evalZSqrt, ← sub_eq_zero,
      ← evalZSqrt_sub] at h
    have hz := (evalZSqrt_eq_zero_iff (Or.inr rfl)).mp h
    have him1 := congrArg (Prod.snd ∘ Prod.snd) hz
    have hdodec_im := (by decide : ∀ p q : Fin 12,
      -2 ≤ (dodecZ p).2.2 - (dodecZ q).2.2 ∧ (dodecZ p).2.2 - (dodecZ q).2.2 ≤ 2) k1 k2
    have hb : b1 = b2 := by
      change 3 * b1 + (dodecZ k1).2.2 - (3 * b2 + (dodecZ k2).2.2) = 0 at him1; omega
    subst hb
    have hre0 := congrArg (Prod.fst ∘ Prod.fst) hz
    have hdodec_re0 := (by decide : ∀ p q : Fin 12,
      -4 ≤ (dodecZ p).1.1 - (dodecZ q).1.1 ∧ (dodecZ p).1.1 - (dodecZ q).1.1 ≤ 4) k1 k2
    have ha : a1 = a2 := by
      change (6 * a1 + 3 * b1) + (dodecZ k1).1.1 -
        ((6 * a2 + 3 * b1) + (dodecZ k2).1.1) = 0 at hre0; omega
    subst ha; rw [add_sub_add_left_eq_sub] at hz
    exact Prod.ext rfl ((by decide : ∀ p q : Fin 12,
      dodecZ p - dodecZ q = ((0, 0), (0, 0)) → p = q) k1 k2 hz)
/-- Definitional unfolding of `PaperLib.SimpleGraph.truncatedTrihexagonalEmbed`. -/
theorem truncatedTrihexagonalEmbed_def (a b : ℤ) (k : Fin 12) :
    truncatedTrihexagonalEmbed ((a, b), k) =
      (a : ℂ) * ⟨3 + Real.sqrt 3, 0⟩ +
        (b : ℂ) * ⟨(3 + Real.sqrt 3) / 2, (3 + 3 * Real.sqrt 3) / 2⟩ + dodecOffset k := rfl
@[simp, grind =]
theorem truncatedTrihexagonalEmbed_apply (a b : ℤ) (k : Fin 12) :
    truncatedTrihexagonalEmbed ((a, b), k) =
      (a : ℂ) * ⟨3 + Real.sqrt 3, 0⟩ +
        (b : ℂ) * ⟨(3 + Real.sqrt 3) / 2, (3 + 3 * Real.sqrt 3) / 2⟩ + dodecOffset k := rfl

private lemma truncTrihex_unit_small {da db : ℤ} (hd2 : ¬ 2 ≤ da ^ 2 + da * db + db ^ 2)
    (k1 k2 : Fin 12) :
    ((-da, -db), k2) ∈ truncatedTrihexagonalNeighborOffsets k1 ↔
      zSqrtNormPred 3 1 (truncTrihexCellZ da db + (dodecZ k1 - dodecZ k2)) := by
  have hsum : da ^ 2 + db ^ 2 + (da + db) ^ 2 ≤ 2 := by linarith
  have hda : -1 ≤ da ∧ da ≤ 1 := ⟨by nlinarith [sq_nonneg db, sq_nonneg (da + db)],
    by nlinarith [sq_nonneg db, sq_nonneg (da + db)]⟩
  have hdb : -1 ≤ db ∧ db ≤ 1 := ⟨by nlinarith [sq_nonneg da, sq_nonneg (da + db)],
    by nlinarith [sq_nonneg da, sq_nonneg (da + db)]⟩
  have hdab : -1 ≤ da + db ∧ da + db ≤ 1 := ⟨by nlinarith [sq_nonneg da, sq_nonneg db],
    by nlinarith [sq_nonneg da, sq_nonneg db]⟩
  have hcases : (da = 0 ∧ db = 0) ∨ (da = 1 ∧ db = 0) ∨ (da = -1 ∧ db = 0) ∨
      (da = 0 ∧ db = 1) ∨ (da = 0 ∧ db = -1) ∨
      (da = 1 ∧ db = -1) ∨ (da = -1 ∧ db = 1) := by omega
  clear hd2 hsum hda hdb hdab
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (revert k1 k2; decide)

/-- `PaperLib.SimpleGraph.truncatedTrihexagonalEmbed` is a faithful Euclidean unit-distance
embedding of `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` into `ℂ`. -/
theorem isFaithfulUnitDistEmbedding_truncatedTrihexagonalGrid :
    IsFaithfulUnitDistEmbedding truncatedTrihexagonalGrid truncatedTrihexagonalEmbed := by
  rw [isFaithfulUnitDistEmbedding_iff_normSq]; rintro ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩ _
  have hdiff_z :
      truncatedTrihexagonalEmbed ((a1, b1), k1) - truncatedTrihexagonalEmbed ((a2, b2), k2) =
        evalZSqrt 3 (truncTrihexCellZ (a1 - a2) (b1 - b2) + (dodecZ k1 - dodecZ k2)) := by
    rw [truncatedTrihexagonalEmbed_apply, truncatedTrihexagonalEmbed_apply,
      truncTrihex_point_eq_evalZSqrt, truncTrihex_point_eq_evalZSqrt, ← evalZSqrt_sub]
    congr 1; ext <;> (dsimp [truncTrihexCellZ]; ring)
  rw [hdiff_z, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, normSq_evalZSqrt_eq_iff (Or.inr rfl),
    truncatedTrihexagonalGrid_adj]
  by_cases hd2 : 2 ≤ (a1 - a2) ^ 2 + (a1 - a2) * (b1 - b2) + (b1 - b2) ^ 2
  · refine ⟨fun hmem ↦ False.elim ?_, fun ⟨hsum, _⟩ ↦ ?_⟩
    · have ho := (by decide : ∀ k : Fin 12, ∀ o ∈ truncatedTrihexagonalNeighborOffsets k,
          o.1.1 ^ 2 + o.1.1 * o.1.2 + o.1.2 ^ 2 ≤ 1) k1 ((a2 - a1, b2 - b1), k2) hmem
      dsimp only at ho
      rw [show a2 - a1 = -(a1 - a2) by omega, show b2 - b1 = -(b1 - b2) by omega] at ho
      nlinarith
    · set d := dodecZ k1 - dodecZ k2
      have hd_le : d.1.1 ^ 2 + 3 * d.1.2 ^ 2 + d.2.1 ^ 2 + 3 * d.2.2 ^ 2 ≤ 32 :=
        (by decide : ∀ p q : Fin 12,
          let s := dodecZ p - dodecZ q
          s.1.1 ^ 2 + 3 * s.1.2 ^ 2 + s.2.1 ^ 2 + 3 * s.2.2 ^ 2 ≤ 32) k1 k2
      dsimp only [truncTrihexCellZ, Prod.fst_add, Prod.snd_add] at hsum
      push_cast at hsum
      nlinarith [sq_nonneg (6 * (a1 - a2) + 3 * (b1 - b2) + 2 * d.1.1),
        sq_nonneg (2 * (a1 - a2) + (b1 - b2) + 2 * d.1.2),
        sq_nonneg (3 * (b1 - b2) + 2 * d.2.1), sq_nonneg (3 * (b1 - b2) + 2 * d.2.2)]
  · rw [show ((a2 - a1, b2 - b1) : ℤ × ℤ) = (-(a1 - a2), -(b1 - b2)) from
      Prod.ext (by omega) (by omega)]
    exact truncTrihex_unit_small hd2 k1 k2

/-- `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` is cubic ($3$-regular). -/
theorem isRegularOfDegree_truncatedTrihexagonalGrid :
    truncatedTrihexagonalGrid.IsRegularOfDegree 3 := degree_truncatedTrihexagonalGrid
/-- `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` is connected. -/
theorem connected_truncatedTrihexagonalGrid : truncatedTrihexagonalGrid.Connected :=
  (iso_connected_iff truncatedTrihexagonalIsoTruncation).mpr
    (Connected.truncation connected_trihexagonalGrid (by decide))
/-- `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_truncatedTrihexagonalGrid : truncatedTrihexagonalGrid.CliqueFree 3 :=
  (iso_cliqueFree_iff truncatedTrihexagonalIsoTruncation 3).mpr
    (cliqueFree_four_truncation trihexagonalCyclicNeighbors)
/-- Every vertex of `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` lies on a unique `4`-cycle
subgraph. -/
theorem hasUniqueCycleThrough_truncatedTrihexagonalGrid :
    HasUniqueCycleThrough truncatedTrihexagonalGrid 4 :=
  (PaperLib.SimpleGraph.Iso.hasUniqueCycleThrough_iff truncatedTrihexagonalIsoTruncation 4).mpr
    (hasUniqueCycleThrough_four_truncation trihexagonalCyclicNeighbors)
/-- `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` is vertex-transitive. -/
theorem isVertexTransitive_truncatedTrihexagonalGrid :
    truncatedTrihexagonalGrid.IsVertexTransitive :=
  truncatedTrihexagonalIsoTruncation.isVertexTransitive_iff.mpr
    (isVertexTransitive_truncation trihexagonalCyclicNeighbors
      exists_trihexagonalAut_truncationAutPerm)
/-- `PaperLib.SimpleGraph.truncatedTrihexagonalGrid` is twin-free. -/
theorem isClosedTwinFree_truncatedTrihexagonalGrid : truncatedTrihexagonalGrid.IsClosedTwinFree :=
  truncatedTrihexagonalIsoTruncation.isClosedTwinFree_iff.mpr
    (isClosedTwinFree_truncation trihexagonalCyclicNeighbors (by decide))

end TruncatedTrihexagonalGrid

end SimpleGraph

end PaperLib
