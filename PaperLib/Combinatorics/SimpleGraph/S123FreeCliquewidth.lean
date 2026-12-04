module

public import PaperLib.Combinatorics.SimpleGraph.S123FreeCycles
import PaperLib.Combinatorics.SimpleGraph.S123FreeExclusion
import Mathlib.Data.Finset.Max

/-!
# Bounded Twin-Width of $S_{1,2,3}$-Free Colored Bipartite Graphs

This module completes the unconditional proof of the Lozin–Volz (2008) /
Bonnet–Kim–Thomassé–Watrigant (2022) bounded twin-width theorem for $S_{1,2,3}$-free colored
bipartite graphs under standard Lean axioms, establishing the explicit universal bound
`SimpleGraph.HasTwinWidthLe G.toSimpleGraph 3`.

## Main results

* `PaperLib.SimpleGraph.prime_s123_free_hasBipTwwLe_three`: every finite bipartite-prime
  $S_{1,2,3}$-free colored bipartite graph with nonempty parts has pure bipartite twin-width at
  most `3`.
* `PaperLib.SimpleGraph.hasBipTwwLe_three_of_not_hasS123`: every finite $S_{1,2,3}$-free colored
  bipartite graph has pure bipartite twin-width at most `3`.
* `PaperLib.SimpleGraph.lozin_volz_s123_free_bounded_twinWidth_proof`: unconditional proof of the
  bounded twin-width theorem for $S_{1,2,3}$-free colored bipartite graphs (`d = 3`).

## References

* V. V. Lozin, "Bipartite Graphs without a Skew Star", *Discrete Math.* **257**:1 (2002), 83–100,
  `doi:10.1016/S0012-365X(01)00471-X`.
* V. V. Lozin and J. Volz, "The Clique-Width of Bipartite Graphs in Monogenic Classes",
  *Int. J. Found. Comput. Sci.* **19**:2 (2008), 477–494, Theorem 3,
  `doi:10.1142/S0129054108005772`.
* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Theorem 4.2, `doi:10.1145/3486655`.
-/

public section

namespace PaperLib.SimpleGraph

/-! ### 5. Prime Graphs Without $C_{\ge 8}$ Containing $P_7$ → Maximal Induced Path -/

/-- Twin-module theorem on a maximal induced path $P_m$ ($m \ge 7$): if every outside vertex is
empty, complete, or a twin on `(x, y)`, then in a bipartite-prime $S_{1,2,3}$-free graph the path
spans the entire graph, giving `HasBipTwwLe G 3`. -/
private lemma hasBipTwwLe_three_of_maximal_path {X Y : Type*} [Finite X] [Finite Y]
    {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) (hprime : G.IsBipPrime)
    {a b : ℕ} (hm7 : 7 ≤ a + b) {x : Fin a → X} {y : Fin b → Y}
    (hP : IsInducedBipPath G a b x y)
    (houtX : ∀ w : X, (∀ j, ¬G.Adj w (y j)) ∨ (∀ j, G.Adj w (y j)) ∨
      ∃ i : Fin a, ∀ j : Fin b, G.Adj w (y j) ↔ G.Adj (x i) (y j))
    (houtY : ∀ w : Y, (∀ i, ¬G.Adj (x i) w) ∨ (∀ i, G.Adj (x i) w) ∨
      ∃ j : Fin b, ∀ i : Fin a, G.Adj (x i) w ↔ G.Adj (x i) (y j)) :
    HasBipTwwLe G 3 := by
  have ha4 : 4 ≤ a := by rcases hP.1 with h | h <;> omega
  have hb3 : 3 ≤ b := by rcases hP.1 with h | h <;> omega
  -- Extract a `P_7` window starting at `x s` (`s + 4 ≤ a`, `s + 3 ≤ b`)
  have hP7_X : ∀ (s : ℕ) (hs : s + 4 ≤ a) (hsb : s + 3 ≤ b),
      IsInducedP7 G (fun p : Fin 4 ↦ x ⟨s + p.1, by omega⟩)
        (fun q : Fin 3 ↦ y ⟨s + q.1, by omega⟩) := by
    intro s hs hsb p q; rw [hP.2.2.2]; dsimp; omega
  -- Extract a `P_7` window in `G.swap` starting at `y s` (`s + 4 ≤ b`, `s + 4 ≤ a`)
  have hP7_Y : ∀ (s : ℕ) (hs : s + 4 ≤ b) (hsa : s + 4 ≤ a),
      IsInducedP7 G.swap (fun p : Fin 4 ↦ y ⟨s + p.1, by omega⟩)
        (fun q : Fin 3 ↦ x ⟨s + 1 + q.1, by omega⟩) := by
    intro s hs hsa p q
    change G.Adj (x ⟨s + 1 + q.1, by omega⟩) (y ⟨s + p.1, by omega⟩) ↔ _
    rw [hP.2.2.2]; dsimp; omega
  -- Every `i : Fin a` lies in some `X`-`P_7` window `s` (`s ≤ i.1 ≤ s + 3`)
  have hwinX : ∀ i : Fin a, ∃ s : ℕ, s + 4 ≤ a ∧ s + 3 ≤ b ∧ s ≤ i.1 ∧ i.1 ≤ s + 3 := fun i ↦ by
    refine ⟨min i.1 (a - 4), by omega, by rcases hP.1 with h | h <;> omega, by omega, by omega⟩
  -- Every twin of `x i` on `y` is a global twin of `x i`, hence equals `x i`
  have htwinX_eq : ∀ (i : Fin a) (x' : X),
      (∀ j : Fin b, G.Adj x' (y j) ↔ G.Adj (x i) (y j)) → x' = x i := by
    intro i x' hx'
    refine hprime.2.2.1.1 x' (x i) fun w ↦ ?_
    rcases houtY w with hemp | hcomp | ⟨j, hj⟩
    · obtain ⟨s, hsa, hsb, hsi1, hsi2⟩ := hwinX i
      have hi_eq : (⟨s + (i.1 - s), by omega⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
      simpa [hi_eq] using p7_ec_Y_twin_X hfree (hP7_X s hsa hsb) ⟨i.1 - s, by omega⟩
        (fun q ↦ by simpa [hi_eq] using hx' ⟨s + q.1, by omega⟩) (Or.inl fun p ↦ hemp _)
    · obtain ⟨s, hsa, hsb, hsi1, hsi2⟩ := hwinX i
      have hi_eq : (⟨s + (i.1 - s), by omega⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
      simpa [hi_eq] using p7_ec_Y_twin_X hfree (hP7_X s hsa hsb) ⟨i.1 - s, by omega⟩
        (fun q ↦ by simpa [hi_eq] using hx' ⟨s + q.1, by omega⟩) (Or.inr fun p ↦ hcomp _)
    · -- `w` is a twin of `y j` on `x`: compare `i.1` and `j.1`!
      by_cases hnear : j.1 ≤ i.1 + 2 ∧ i.1 ≤ j.1 + 3
      · -- Both `x i` and `y j` lie inside a single `X`-`P_7` window `s`!
        let s := min (min i.1 j.1) (a - 4)
        have hsa : s + 4 ≤ a := by dsimp [s]; omega
        have hsb : s + 3 ≤ b := by rcases hP.1 with h | h <;> dsimp [s] <;> omega
        by_cases hfit : s ≤ i.1 ∧ i.1 ≤ s + 3 ∧ s ≤ j.1 ∧ j.1 ≤ s + 2
        · have hi_eq : (⟨s + (i.1 - s), by omega⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨s + (j.1 - s), by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
          have hres := p7_twin_adj_iff hfree (hP7_X s hsa hsb) ⟨i.1 - s, by omega⟩
            ⟨j.1 - s, by omega⟩ (x' := x') (y' := w)
            (fun q ↦ by simpa [hi_eq] using hx' ⟨s + q.1, by omega⟩)
            (fun p ↦ by simpa [hj_eq] using hj ⟨s + p.1, by omega⟩)
          dsimp at hres; rw [hi_eq, hj_eq] at hres
          exact hres.trans (hj i).symm
        · -- Only possible when `j.1 = a - 1 = b - 1` (`a = b`) and `i.1 ∈ {a-3..a-1}`: use `hP7_Y`!
          have hab_eq : a = b := by rcases hP.1 with h | h <;> dsimp [s] at hfit <;> omega
          let s' := b - 4
          have hs'b : s' + 4 ≤ b := by dsimp [s']; omega
          have hs'a : s' + 4 ≤ a := by dsimp [s']; omega
          have hj_s' : s' ≤ j.1 ∧ j.1 ≤ s' + 3 := by dsimp [s', s] at hfit ⊢; omega
          have hi_s' : s' + 1 ≤ i.1 ∧ i.1 ≤ s' + 3 := by dsimp [s', s] at hfit ⊢; omega
          have hi_eq : (⟨s' + 1 + (i.1 - (s' + 1)), by omega⟩ : Fin a) = i :=
            Fin.ext (by dsimp; omega)
          have hj_eq : (⟨s' + (j.1 - s'), by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
          have hres := p7_twin_adj_iff (not_hasS123_swap hfree) (hP7_Y s' hs'b hs'a)
            ⟨j.1 - s', by omega⟩ ⟨i.1 - (s' + 1), by omega⟩ (x' := w) (y' := x')
            (fun q ↦ by simpa [hj_eq] using hj ⟨s' + 1 + q.1, by omega⟩)
            (fun p ↦ by simpa [hi_eq] using hx' ⟨s' + p.1, by omega⟩)
          dsimp at hres; rw [hi_eq, hj_eq] at hres
          exact hres.trans (hj i).symm
      · by_cases hdR : j.1 = i.1 + 3
        · -- Distance 7 to the right: `x i - y i - ... - x (i+3) - y (i+3)`
          have ha_gt : i.1 + 3 < a := by rcases hP.1 with h | h <;> omega
          have hn : ¬G.Adj (x i) w := by rw [hj i, hP.2.2.2]; omega
          refine iff_of_false ?_ hn
          intro hx'w
          have hx'a (q : Fin b) : G.Adj x' (y q) ↔ i.1 = q.1 ∨ i.1 = q.1 + 1 :=
            (hx' q).trans (hP.2.2.2 i q)
          have hwa (p : Fin a) : G.Adj (x p) w ↔ p.1 = j.1 ∨ p.1 = j.1 + 1 :=
            (hj p).trans (hP.2.2.2 p j)
          exact hfree (hasS123_right (y0 := y ⟨i.1, by omega⟩) (y1 := y ⟨i.1 + 1, by omega⟩)
            (y2 := w)
            (x0 := x i) (x1 := x ⟨i.1 + 1, by omega⟩) (x2 := x') (x3 := x ⟨i.1 + 3, ha_gt⟩)
            ((hP.2.2.2 _ _).mpr (Or.inl rfl)) ((hP.2.2.2 _ _).mpr (by dsimp; omega))
              ((hx'a _).mpr (Or.inl rfl)) (mt (hP.2.2.2 _ _).mp (by dsimp; omega))
            (mt (hP.2.2.2 _ _).mp (by dsimp; omega)) ((hP.2.2.2 _ _).mpr (Or.inl rfl))
              (mt (hx'a _).mp (by dsimp; omega)) (mt (hP.2.2.2 _ _).mp (by dsimp; omega))
            (mt (hwa _).mp (by omega)) (mt (hwa _).mp (by dsimp; omega))
              hx'w ((hwa _).mpr (by dsimp; omega)))
        · by_cases hdL : i.1 = j.1 + 4
          · -- Distance 7 to the left: `y j - x (j+1) - ... - y (j+3) - x (j+4)`
            have hb_gt : j.1 + 3 < b := by rcases hP.1 with h | h <;> omega
            have hn : ¬G.Adj (x i) w := by rw [hj i, hP.2.2.2]; omega
            refine iff_of_false ?_ hn
            intro hx'w
            have hx'a (q : Fin b) : G.Adj x' (y q) ↔ i.1 = q.1 ∨ i.1 = q.1 + 1 :=
              (hx' q).trans (hP.2.2.2 i q)
            have hwa (p : Fin a) : G.Adj (x p) w ↔ p.1 = j.1 ∨ p.1 = j.1 + 1 :=
              (hj p).trans (hP.2.2.2 p j)
            exact hfree (hasS123_right (y0 := y ⟨j.1 + 3, hb_gt⟩) (y1 := y ⟨j.1 + 2, by omega⟩)
              (y2 := w)
              (x0 := x i) (x1 := x ⟨j.1 + 3, by omega⟩) (x2 := x') (x3 := x ⟨j.1 + 1, by omega⟩)
              ((hP.2.2.2 _ _).mpr (by dsimp; omega)) ((hP.2.2.2 _ _).mpr (Or.inl rfl))
                ((hx'a _).mpr (by dsimp; omega)) (mt (hP.2.2.2 _ _).mp (by dsimp; omega))
              (mt (hP.2.2.2 _ _).mp (by dsimp; omega)) ((hP.2.2.2 _ _).mpr (by dsimp; omega))
                (mt (hx'a _).mp (by dsimp; omega)) (mt (hP.2.2.2 _ _).mp (by dsimp; omega))
              (mt (hwa _).mp (by omega)) (mt (hwa _).mp (by dsimp; omega))
                hx'w ((hwa _).mpr (by dsimp; omega)))
          · -- Far apart (`j ≥ i + 4` or `i ≥ j + 5`): pick an `X`-`P_7` avoiding `{x j, x (j+1)}`!
            by_cases hfarR : i.1 + 4 ≤ j.1
            · -- Take `s = min i.1 (j.1 - 4)`: `s + 3 < j.1`, so `w` is empty on `s..s+3`!
              let s := min i.1 (j.1 - 4)
              have hsa : s + 4 ≤ a := by rcases hP.1 with h | h <;> dsimp [s] <;> omega
              have hsb : s + 3 ≤ b := by dsimp [s]; omega
              have hi_eq : (⟨s + (i.1 - s), by omega⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
              have hw_emp : ∀ p : Fin 4, ¬G.Adj (x ⟨s + p.1, by omega⟩) w := fun p ↦ by
                rw [hj, hP.2.2.2]; dsimp [s]; omega
              simpa [hi_eq] using p7_ec_Y_twin_X hfree (hP7_X s hsa hsb) ⟨i.1 - s, by omega⟩
                (fun q ↦ by simpa [hi_eq] using hx' ⟨s + q.1, by omega⟩) (Or.inl hw_emp)
            · -- `j.1 + 5 ≤ i.1`: take `s ≥ j.1 + 2`, so `w` is empty on `s..s+3`!
              let s := min (max (j.1 + 2) (i.1 - 3)) (a - 4)
              have hsa : s + 4 ≤ a := by dsimp [s]; omega
              have hsb : s + 3 ≤ b := by rcases hP.1 with h | h <;> dsimp [s] <;> omega
              have hs_lo : j.1 + 2 ≤ s := by dsimp [s]; omega
              have hi_in : s ≤ i.1 ∧ i.1 ≤ s + 3 := by dsimp [s]; omega
              have hi_eq : (⟨s + (i.1 - s), by omega⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
              have hw_emp : ∀ p : Fin 4, ¬G.Adj (x ⟨s + p.1, by omega⟩) w := fun p ↦ by
                rw [hj, hP.2.2.2]; dsimp; omega
              simpa [hi_eq] using p7_ec_Y_twin_X hfree (hP7_X s hsa hsb) ⟨i.1 - s, by omega⟩
                (fun q ↦ by simpa [hi_eq] using hx' ⟨s + q.1, by omega⟩) (Or.inl hw_emp)
  have htwinY_eq : ∀ (j : Fin b) (y' : Y),
      (∀ i : Fin a, G.Adj (x i) y' ↔ G.Adj (x i) (y j)) → y' = y j := by
    intro j y' hy'
    refine hprime.2.2.1.2 y' (y j) fun w ↦ ?_
    rcases houtX w with hemp | hcomp | ⟨i, hi⟩
    · by_cases hjb : j.1 + 1 < b ∨ a = b + 1
      · let s := min j.1 (a - 4)
        have hsa : s + 4 ≤ a := by dsimp [s]; omega
        have hsb : s + 3 ≤ b := by rcases hP.1 with h | h <;> dsimp [s] <;> omega
        have hj_in : s ≤ j.1 ∧ j.1 ≤ s + 2 := by
          rcases hP.1 with h | h <;> dsimp [s] <;> omega
        have hj_eq : (⟨s + (j.1 - s), by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
        simpa [hj_eq] using p7_ec_X_twin_Y hfree (hP7_X s hsa hsb) ⟨j.1 - s, by omega⟩
          (fun p ↦ by simpa [hj_eq] using hy' ⟨s + p.1, by omega⟩) (Or.inl fun q ↦ hemp _)
      · have hab_eq : a = b := by rcases hP.1 with h | h <;> omega
        let s' := b - 4
        have hs'b : s' + 4 ≤ b := by dsimp [s']; omega
        have hs'a : s' + 4 ≤ a := by dsimp [s']; omega
        have hj_eq : (⟨s' + 3, by omega⟩ : Fin b) = j := Fin.ext (by dsimp [s']; omega)
        simpa [hj_eq] using p7_ec_Y_twin_X (not_hasS123_swap hfree) (hP7_Y s' hs'b hs'a) 3
          (fun q ↦ by simpa [hj_eq] using hy' ⟨s' + 1 + q.1, by omega⟩) (Or.inl fun p ↦ hemp _)
    · by_cases hjb : j.1 + 1 < b ∨ a = b + 1
      · let s := min j.1 (a - 4)
        have hsa : s + 4 ≤ a := by dsimp [s]; omega
        have hsb : s + 3 ≤ b := by rcases hP.1 with h | h <;> dsimp [s] <;> omega
        have hj_in : s ≤ j.1 ∧ j.1 ≤ s + 2 := by
          rcases hP.1 with h | h <;> dsimp [s] <;> omega
        have hj_eq : (⟨s + (j.1 - s), by omega⟩ : Fin b) = j := Fin.ext (by dsimp; omega)
        simpa [hj_eq] using p7_ec_X_twin_Y hfree (hP7_X s hsa hsb) ⟨j.1 - s, by omega⟩
          (fun p ↦ by simpa [hj_eq] using hy' ⟨s + p.1, by omega⟩) (Or.inr fun q ↦ hcomp _)
      · have hab_eq : a = b := by rcases hP.1 with h | h <;> omega
        let s' := b - 4
        have hs'b : s' + 4 ≤ b := by dsimp [s']; omega
        have hs'a : s' + 4 ≤ a := by dsimp [s']; omega
        have hj_eq : (⟨s' + 3, by omega⟩ : Fin b) = j := Fin.ext (by dsimp [s']; omega)
        simpa [hj_eq] using p7_ec_Y_twin_X (not_hasS123_swap hfree) (hP7_Y s' hs'b hs'a) 3
          (fun q ↦ by simpa [hj_eq] using hy' ⟨s' + 1 + q.1, by omega⟩) (Or.inr fun p ↦ hcomp _)
    · rw [htwinX_eq i w hi]; exact hy' i
  have hmod : G.IsBipartiteModule (Set.range x) (Set.range y) := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rcases houtX w with hemp | hcomp | ⟨i, hi⟩
      · exact Or.inr (by rintro _ ⟨j, rfl⟩; exact hemp j)
      · exact Or.inl (by rintro _ ⟨j, rfl⟩; exact hcomp j)
      · exact (hw ⟨i, (htwinX_eq i w hi).symm⟩).elim
    · rcases houtY w with hemp | hcomp | ⟨j, hj⟩
      · exact Or.inr (by rintro _ ⟨i, rfl⟩; exact hemp i)
      · exact Or.inl (by rintro _ ⟨i, rfl⟩; exact hcomp i)
      · exact (hw ⟨j, (htwinY_eq j w hj).symm⟩).elim
  have huniv := eq_univ_of_isBipartiteModule_has2K2 hfree hprime hmod
    (x0 := x ⟨0, by omega⟩) (x1 := x ⟨2, by omega⟩)
    (y0 := y ⟨0, by omega⟩) (y1 := y ⟨2, by omega⟩)
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    ((hP.2.2.2 _ _).mpr (Or.inl rfl)) (mt (hP.2.2.2 _ _).mp (by dsimp; omega))
    (mt (hP.2.2.2 _ _).mp (by dsimp; omega)) ((hP.2.2.2 _ _).mpr (Or.inl rfl))
  have hx_surj : Function.Surjective x := fun u ↦ Set.mem_range.mp (huniv.1 ▸ Set.mem_univ u)
  have hy_surj : Function.Surjective y := fun v ↦ Set.mem_range.mp (huniv.2 ▸ Set.mem_univ v)
  exact hasBipTwwLe_bipPath_three hP.1 (Equiv.ofBijective x ⟨hP.2.1, hx_surj⟩)
    (Equiv.ofBijective y ⟨hP.2.2.1, hy_surj⟩) hP.2.2.2

private lemma bipPath_len_le_card {U V : Type*} [Fintype U] [Fintype V]
    {H : ColoredBipartiteGraph U V} {a b : ℕ} {x : Fin a → U} {y : Fin b → V}
    (hPb : IsInducedBipPath H a b x y) :
    a + b ≤ Fintype.card U + Fintype.card V := by
  have h1 := Fintype.card_le_of_injective x hPb.2.1
  have h2 := Fintype.card_le_of_injective y hPb.2.2.1
  simp only [Fintype.card_fin] at h1 h2; omega

private lemma hasBipTwwLe_three_of_max_path_step {U V : Type*} [Finite U] [Finite V]
    {H : ColoredBipartiteGraph U V} {m : ℕ} (hm7 : 7 ≤ m)
    (hfrH : ¬HasInducedBipartiteSubgraph subdividedClawS123 H) (hprH : H.IsBipPrime)
    (hnoCH : ¬∃ (k : ℕ), 4 ≤ k ∧ ∃ (x : Fin k → U) (y : Fin k → V), IsInducedEvenCycle H k x y)
    (hnoSuccH : ¬∃ (a b : ℕ), a + b = m + 1 ∧
      ((∃ (x : Fin a → U) (y : Fin b → V), IsInducedBipPath H a b x y) ∨
       (∃ (x : Fin a → V) (y : Fin b → U), IsInducedBipPath H.swap a b x y) ∨
       (∃ (x : Fin a → V) (y : Fin b → U), IsInducedBipPath H.bipCompl.swap a b x y)))
    {a b : ℕ} (hab : a + b = m) {x : Fin a → U} {y : Fin b → V}
    (hPb : IsInducedBipPath H a b x y) : HasBipTwwLe H 3 := by
  by_cases hm8 : 8 ≤ m
  · have hcl := path_ge8_outside m hm8 hfrH hab hPb
    refine hasBipTwwLe_three_of_maximal_path hfrH hprH (by omega) hPb (fun w ↦ ?_) (fun w ↦ ?_)
    · rcases hcl.1 w with h | h | h | ⟨heq, hend⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso
        refine hnoSuccH ⟨a + 1, b, by omega, Or.inl ⟨Fin.snoc x w, y,
          IsInducedBipPath.of_four_le (Or.inr (by omega)) (by omega) fun i j ↦ ?_⟩⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [Fin.snoc_last, Fin.val_last]; rw [hend j]; omega
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hPb.2.2.2 i' j
    · rcases hcl.2 w with h | h | h | hend0 | ⟨hsucc, hendL⟩ | ⟨hsucc, hcyc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso
        refine hnoSuccH ⟨b + 1, a, by omega, Or.inr (Or.inl ⟨Fin.cons w y, x,
          IsInducedBipPath.of_four_le (by rcases hPb.1 with h' | h' <;> omega) (by omega)
            fun i j ↦ ?_⟩)⟩
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simp only [Fin.cons_zero, Fin.val_zero]
          change H.Adj (x j) w ↔ _; rw [hend0 j]; omega
        · simp only [Fin.cons_succ, Fin.val_succ]
          change H.Adj (x j) (y i') ↔ _; rw [hPb.2.2.2]; omega
      · exfalso
        refine hnoSuccH ⟨a, b + 1, by omega, Or.inl ⟨x, Fin.snoc y w,
          IsInducedBipPath.of_four_le (Or.inl (by omega)) (by omega) fun i j ↦ ?_⟩⟩
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, Fin.val_last]; rw [hendL i]; omega
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hPb.2.2.2 i j'
      · exfalso
        subst hsucc
        refine hnoCH ⟨b + 1, by omega, x, Fin.snoc y w,
          IsInducedEvenCycle.of_three_le (by omega) fun i j ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, Fin.val_last]
          rw [hcyc i, Nat.mod_self]; omega
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          rw [hPb.2.2.2 i j', Nat.mod_eq_of_lt (by omega)]
  · have ha4 : a = 4 := by rcases hPb.1 with h | h <;> omega
    have hb3 : b = 3 := by omega
    subst ha4; subst hb3
    have hP7' : IsInducedP7 H x y := hPb.2.2.2
    refine hasBipTwwLe_three_of_maximal_path hfrH hprH (by omega) hPb
      (p7_outside_X hfrH hP7')
      (p7_outside_Y hfrH (fun ⟨x', y', hC4⟩ ↦ hnoCH ⟨4, le_rfl, x', y', hC4⟩)
        (fun ⟨x', y', hP8⟩ ↦ hnoSuccH ⟨4, 4, by omega, Or.inl ⟨x', y', hP8⟩⟩)
        (fun ⟨x', y', hP8⟩ ↦ hnoSuccH ⟨4, 4, by omega, Or.inr (Or.inl ⟨x', y', hP8⟩)⟩)
        (fun ⟨x', y', hP8⟩ ↦ hnoSuccH ⟨4, 4, by omega, Or.inr (Or.inr ⟨x', y', hP8⟩)⟩) hP7')

private lemma no_evenCycle_swap {U V : Type*} {H : ColoredBipartiteGraph U V}
    (hC : ¬∃ (k : ℕ), 4 ≤ k ∧ ∃ (x : Fin k → U) (y : Fin k → V), IsInducedEvenCycle H k x y) :
    ¬∃ (k : ℕ), 4 ≤ k ∧ ∃ (x : Fin k → V) (y : Fin k → U),
      IsInducedEvenCycle H.swap k x y := by
  rintro ⟨k, hk4, x, y, hCxy⟩
  refine hC ⟨k, hk4, fun i ↦ y ⟨k - 1 - i.1, by omega⟩, fun j ↦ x ⟨k - 1 - j.1, by omega⟩,
    IsInducedEvenCycle.of_three_le (by omega) fun i j ↦ ?_⟩
  have := hCxy.2.2.2 ⟨k - 1 - j.1, by omega⟩ ⟨k - 1 - i.1, by omega⟩
  change H.Adj (y ⟨k - 1 - i.1, by omega⟩) (x ⟨k - 1 - j.1, by omega⟩) ↔ _ at this
  rw [this]; dsimp
  have hi := i.2; have hj := j.2
  have h1 : (k - 1 - i.1 + 1) % k = if i.1 = 0 then 0 else k - i.1 := by
    split_ifs with h
    · rw [h, show k - 1 - 0 + 1 = k by omega, Nat.mod_self]
    · rw [show k - 1 - i.1 + 1 = k - i.1 by omega, Nat.mod_eq_of_lt (by omega)]
  have h2 : (j.1 + 1) % k = if j.1 + 1 = k then 0 else j.1 + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]; split_ifs <;> omega

/-- Every finite bipartite-prime $S_{1,2,3}$-free colored bipartite graph with nonempty parts has
pure bipartite twin-width at most `3`. -/
theorem prime_s123_free_hasBipTwwLe_three {X Y : Type*} [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) (hprime : G.IsBipPrime) :
    HasBipTwwLe G 3 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  by_cases hC : ∃ (k : ℕ), 4 ≤ k ∧ ∃ (x : Fin k → X) (y : Fin k → Y), IsInducedEvenCycle G k x y
  · obtain ⟨k, hk4, x, y, hCxy⟩ := hC
    exact hasBipTwwLe_three_of_isInducedEvenCycle hfree hprime hk4 hCxy
  · by_cases hCc :
        ∃ (k : ℕ), 4 ≤ k ∧ ∃ (x : Fin k → X) (y : Fin k → Y), IsInducedEvenCycle G.bipCompl k x y
    · obtain ⟨k, hk4, x, y, hCxy⟩ := hCc
      have hbc := hasBipTwwLe_three_of_isInducedEvenCycle (not_hasS123_bipCompl hfree)
        hprime.bipCompl hk4 hCxy
      have hbb : G.bipCompl.bipCompl = G := by ext ⟨u, v⟩; simp
      simpa [hbb] using hbc.bipCompl
    · have hP7 : HasInducedBipartiteSubgraph bipartitePath7 G := by
        by_contra hnoP7
        exact not_isBipPrime_of_p7_free_s123_free hnoP7 hfree hprime
      let hasPath (H : ColoredBipartiteGraph X Y) (m : ℕ) : Prop :=
        ∃ (a b : ℕ), a + b = m ∧
          ((∃ (x : Fin a → X) (y : Fin b → Y), IsInducedBipPath H a b x y) ∨
           (∃ (x : Fin a → Y) (y : Fin b → X), IsInducedBipPath H.swap a b x y))
      let anyPath (m : ℕ) : Prop := hasPath G m ∨ hasPath G.bipCompl m
      have h7 : anyPath 7 := by
        left
        rcases hP7 with hf | hf
        · obtain ⟨f⟩ := hf
          exact ⟨4, 3, rfl, Or.inl ⟨f.mapLeft, f.mapRight,
            IsInducedBipPath.of_four_le (Or.inr rfl) (by decide) fun i j ↦ by
              rw [← f.map_adj_iff]; simp [bipartitePath7_adj_iff]⟩⟩
        · obtain ⟨f⟩ := hf
          exact ⟨4, 3, rfl, Or.inr ⟨f.mapLeft, f.mapRight,
            IsInducedBipPath.of_four_le (Or.inr rfl) (by decide) fun i j ↦ by
              rw [← f.map_adj_iff]; simp [bipartitePath7_adj_iff]⟩⟩
      have hbound : ∀ m, 7 ≤ m → anyPath m → m ≤ Fintype.card X + Fintype.card Y := by
        intro m h7m hm
        rcases hm with ⟨a, b, rfl, ⟨x, y, hPb⟩ | ⟨x, y, hPb⟩⟩ |
            ⟨a, b, rfl, ⟨x, y, hPb⟩ | ⟨x, y, hPb⟩⟩
        · exact bipPath_len_le_card hPb
        · have := bipPath_len_le_card hPb; omega
        · exact bipPath_len_le_card hPb
        · have := bipPath_len_le_card hPb; omega
      let N := Fintype.card X + Fintype.card Y
      let Mset : Finset ℕ := (Finset.Icc 7 N).filter anyPath
      have hM_ne : Mset.Nonempty := ⟨7, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, hbound 7 le_rfl h7⟩, h7⟩⟩
      obtain ⟨m, hm_f, hm_max⟩ := Mset.exists_max_image id hM_ne
      obtain ⟨hm_icc, hm_any⟩ := Finset.mem_filter.mp hm_f
      have hm7 : 7 ≤ m := (Finset.mem_Icc.mp hm_icc).1
      have hno_succ : ¬anyPath (m + 1) := fun hsucc ↦ by
        have hle : m + 1 ≤ N := hbound (m + 1) (by omega) hsucc
        have hmem : m + 1 ∈ Mset := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hsucc⟩
        have := hm_max (m + 1) hmem
        dsimp at this; omega
      have hbb : G.bipCompl.bipCompl = G := by ext ⟨u, v⟩; simp
      have hss : G.swap.swap = G := by ext ⟨u, v⟩; rfl
      have hsb_comm : G.swap.bipCompl = G.bipCompl.swap := by ext ⟨u, v⟩; rfl
      have hnoC_swap := no_evenCycle_swap hC
      have hnoCc_swap := no_evenCycle_swap hCc
      rcases hm_any with ⟨a, b, hab, ⟨x, y, hPb⟩ | ⟨x, y, hPb⟩⟩ |
          ⟨a, b, hab, ⟨x, y, hPb⟩ | ⟨x, y, hPb⟩⟩
      · exact hasBipTwwLe_three_of_max_path_step hm7 hfree hprime hC
          (fun ⟨a', b', h', h'p⟩ ↦ hno_succ (by
            rcases h'p with h1 | h2 | h3
            · exact Or.inl ⟨a', b', h', Or.inl h1⟩
            · exact Or.inl ⟨a', b', h', Or.inr h2⟩
            · exact Or.inr ⟨a', b', h', Or.inr h3⟩)) hab hPb
      · have hres := hasBipTwwLe_three_of_max_path_step hm7 (not_hasS123_swap hfree) hprime.swap
          hnoC_swap (fun ⟨a', b', h', h'p⟩ ↦ hno_succ (by
            rcases h'p with h1 | h2 | h3
            · exact Or.inl ⟨a', b', h', Or.inr h1⟩
            · rw [hss] at h2; exact Or.inl ⟨a', b', h', Or.inl h2⟩
            · rw [hsb_comm, show G.bipCompl.swap.swap = G.bipCompl by ext ⟨u, v⟩; rfl] at h3
              exact Or.inr ⟨a', b', h', Or.inl h3⟩)) hab hPb
        simpa [hss] using hres.swap
      · have hres := hasBipTwwLe_three_of_max_path_step hm7 (not_hasS123_bipCompl hfree)
          hprime.bipCompl hCc (fun ⟨a', b', h', h'p⟩ ↦ hno_succ (by
            rcases h'p with h1 | h2 | h3
            · exact Or.inr ⟨a', b', h', Or.inl h1⟩
            · exact Or.inr ⟨a', b', h', Or.inr h2⟩
            · rw [hbb] at h3; exact Or.inl ⟨a', b', h', Or.inr h3⟩)) hab hPb
        simpa [hbb] using hres.bipCompl
      · have hres := hasBipTwwLe_three_of_max_path_step hm7
          (not_hasS123_swap (not_hasS123_bipCompl hfree)) hprime.bipCompl.swap hnoCc_swap
          (fun ⟨a', b', h', h'p⟩ ↦ hno_succ (by
            rcases h'p with h1 | h2 | h3
            · exact Or.inr ⟨a', b', h', Or.inr h1⟩
            · rw [show G.bipCompl.swap.swap = G.bipCompl by ext ⟨u, v⟩; rfl] at h2
              exact Or.inr ⟨a', b', h', Or.inl h2⟩
            · rw [show G.bipCompl.swap.bipCompl.swap = G by
                ext ⟨u, v⟩; change ¬¬G.Adj u v ↔ G.Adj u v; simp] at h3
              exact Or.inl ⟨a', b', h', Or.inl h3⟩)) hab hPb
        have hback : G.bipCompl.swap.swap.bipCompl = G := by
          ext ⟨u, v⟩; change ¬¬G.Adj u v ↔ G.Adj u v; simp
        simpa [hback] using hres.swap.bipCompl

/-! ### 6. Strong Induction on `|X| + |Y|` and Main Theorem -/

private lemma not_hasS123_induce {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) (A : Set X) (B : Set Y) :
    ¬HasInducedBipartiteSubgraph subdividedClawS123 (G.induce A B) := by
  rintro (hf | hf)
  · obtain ⟨f⟩ := hf
    exact hfree (Or.inl ⟨⟨⟨fun i ↦ (f.mapLeft i).1,
        fun i j h ↦ f.mapLeft.injective (Subtype.ext h)⟩,
      ⟨fun j ↦ (f.mapRight j).1, fun i j h ↦ f.mapRight.injective (Subtype.ext h)⟩,
      fun i j ↦ f.map_adj_iff i j⟩⟩)
  · obtain ⟨f⟩ := hf
    exact hfree (Or.inr ⟨⟨⟨fun i ↦ (f.mapLeft i).1,
        fun i j h ↦ f.mapLeft.injective (Subtype.ext h)⟩,
      ⟨fun j ↦ (f.mapRight j).1, fun i j h ↦ f.mapRight.injective (Subtype.ext h)⟩,
      fun i j ↦ f.map_adj_iff i j⟩⟩)

/-- Same-universe strong induction helper for `hasBipTwwLe_three_of_not_hasS123`. -/
private theorem hasBipTwwLe_three_sameUniv.{u} :
    ∀ (n : ℕ) {U V : Type u} [Fintype U] [Fintype V] (H : ColoredBipartiteGraph U V),
      Fintype.card U + Fintype.card V = n →
      ¬HasInducedBipartiteSubgraph subdividedClawS123 H → HasBipTwwLe H 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U V _ _ H hn hfr
    classical
    rcases isEmpty_or_nonempty U with hU | hUne
    · exact (hasBipTwwLe_of_isEmpty_left H).mono (Nat.zero_le 3)
    · rcases isEmpty_or_nonempty V with hV | hVne
      · exact (hasBipTwwLe_of_isEmpty_right H).mono (Nat.zero_le 3)
      · obtain ⟨u₀⟩ := hUne
        have : Nonempty U := ⟨u₀⟩
        have hsplit_conn : ∀ (K : ColoredBipartiteGraph U V),
            ¬HasInducedBipartiteSubgraph subdividedClawS123 K →
            ¬K.toSimpleGraph.Connected → HasBipTwwLe K 3 := by
          intro K hfrK hnc
          have hex : ∃ w : U ⊕ V, ¬K.toSimpleGraph.Reachable (Sum.inl u₀) w := by
            by_contra hall; push Not at hall
            exact hnc ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩
          obtain ⟨w₀, hw₀⟩ := hex
          let X₁ : Set U := {u | K.toSimpleGraph.Reachable (Sum.inl u₀) (Sum.inl u)}
          let Y₁ : Set V := {v | K.toSimpleGraph.Reachable (Sum.inl u₀) (Sum.inr v)}
          have h1_lt : Fintype.card X₁ + Fintype.card Y₁ < n := by
            have hle1 : Fintype.card X₁ ≤ Fintype.card U := Fintype.card_subtype_le _
            have hle2 : Fintype.card Y₁ ≤ Fintype.card V := Fintype.card_subtype_le _
            rcases w₀ with u | v
            · have hlt1 : Fintype.card X₁ < Fintype.card U :=
                Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
                  (by rintro ⟨⟨z, hz⟩, heq⟩; dsimp at heq; subst heq; exact hw₀ hz)
              omega
            · have hlt2 : Fintype.card Y₁ < Fintype.card V :=
                Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
                  (by rintro ⟨⟨z, hz⟩, heq⟩; dsimp at heq; subst heq; exact hw₀ hz)
              omega
          have h2_lt : Fintype.card (X₁ᶜ : Set U) + Fintype.card (Y₁ᶜ : Set V) < n := by
            have hle2 : Fintype.card (Y₁ᶜ : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
            have hlt1 : Fintype.card (X₁ᶜ : Set U) < Fintype.card U :=
              Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
                (by rintro ⟨⟨z, hz⟩, heq⟩; dsimp at heq; subst heq
                    exact hz (SimpleGraph.Reachable.refl _))
            omega
          have h12 : ∀ u ∈ X₁, ∀ v ∈ Y₁ᶜ, ¬K.Adj u v := fun u hu v hv hadj ↦
            hv (hu.trans (SimpleGraph.Adj.reachable (show K.toSimpleGraph.Adj (Sum.inl u)
              (Sum.inr v) from hadj)))
          have h21 : ∀ u ∈ X₁ᶜ, ∀ v ∈ Y₁, ¬K.Adj u v := fun u hu v hv hadj ↦
            hu (hv.trans (SimpleGraph.Adj.reachable (show K.toSimpleGraph.Adj (Sum.inr v)
              (Sum.inl u) from hadj)))
          exact hasBipTwwLe_of_homogeneous_split (Or.inr h12) (Or.inr h21)
            (ih _ h1_lt (K.induce X₁ Y₁) rfl (not_hasS123_induce hfrK X₁ Y₁))
            (ih _ h2_lt (K.induce X₁ᶜ Y₁ᶜ) rfl (not_hasS123_induce hfrK X₁ᶜ Y₁ᶜ))
        by_cases hconn : H.toSimpleGraph.Connected
        · by_cases hcoconn : H.bipCompl.toSimpleGraph.Connected
          · by_cases htf : H.IsTwinFree
            · by_cases h1j : H.HasBipartiteOneJoin
              · obtain ⟨X₁, Y₁, h1card, h2card, hcomp, hemp⟩ := h1j
                have hXsum : X₁.ncard + X₁ᶜ.ncard = Fintype.card U := by
                  rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
                    Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
                have hYsum : Y₁.ncard + Y₁ᶜ.ncard = Fintype.card V := by
                  rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
                    Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
                have h1_lt : Fintype.card X₁ + Fintype.card Y₁ < n := by
                  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
                    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
                  omega
                have h2_lt : Fintype.card (X₁ᶜ : Set U) + Fintype.card (Y₁ᶜ : Set V) < n := by
                  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
                    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
                  omega
                exact hasBipTwwLe_of_homogeneous_split (Or.inl hcomp) (Or.inr hemp)
                  (ih _ h1_lt (H.induce X₁ Y₁) rfl (not_hasS123_induce hfr X₁ Y₁))
                  (ih _ h2_lt (H.induce X₁ᶜ Y₁ᶜ) rfl (not_hasS123_induce hfr X₁ᶜ Y₁ᶜ))
              · exact prime_s123_free_hasBipTwwLe_three hfr ⟨hconn, hcoconn, htf, h1j⟩
            · by_cases htfL : ∀ x₁ x₂ : U, (∀ y : V, H.Adj x₁ y ↔ H.Adj x₂ y) → x₁ = x₂
              · have htfR : ¬∀ y₁ y₂ : V, (∀ x : U, H.Adj x y₁ ↔ H.Adj x y₂) → y₁ = y₂ :=
                  fun hR ↦ htf ⟨htfL, hR⟩
                push Not at htfR
                obtain ⟨y₁, y₂, htwin, hne⟩ := htfR
                let Y' : Set V := {y | y ≠ y₂}
                have hlt : Fintype.card Y' + Fintype.card (Set.univ : Set U) < n := by
                  have h1 : Fintype.card Y' < Fintype.card V :=
                    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
                      (fun ⟨⟨_, h⟩, heq⟩ ↦ h heq)
                  have h2 : Fintype.card (Set.univ : Set U) = Fintype.card U :=
                    Fintype.card_congr (Equiv.Set.univ U)
                  omega
                have hsub := ih _ hlt (H.swap.induce Y' Set.univ) rfl
                  (not_hasS123_induce (not_hasS123_swap hfr) Y' Set.univ)
                have hsw := hasBipTwwLe_of_twin_left (G := H.swap) hne htwin hsub
                have hss : H.swap.swap = H := by ext ⟨u, v⟩; rfl
                simpa [hss] using hsw.swap
              · push Not at htfL
                obtain ⟨x₁, x₂, htwin, hne⟩ := htfL
                let X' : Set U := {x | x ≠ x₂}
                have hlt : Fintype.card X' + Fintype.card (Set.univ : Set V) < n := by
                  have h1 : Fintype.card X' < Fintype.card U :=
                    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
                      (fun ⟨⟨_, h⟩, heq⟩ ↦ h heq)
                  have h2 : Fintype.card (Set.univ : Set V) = Fintype.card V :=
                    Fintype.card_congr (Equiv.Set.univ V)
                  omega
                exact hasBipTwwLe_of_twin_left hne htwin
                  (ih _ hlt (H.induce X' Set.univ) rfl (not_hasS123_induce hfr X' Set.univ))
          · have hbc := hsplit_conn H.bipCompl (not_hasS123_bipCompl hfr) hcoconn
            have hbb : H.bipCompl.bipCompl = H := by ext ⟨u, v⟩; simp
            simpa [hbb] using hbc.bipCompl
        · exact hsplit_conn H hfr hconn

/-- Every finite $S_{1,2,3}$-free colored bipartite graph has pure bipartite twin-width at most
`3`. -/
theorem hasBipTwwLe_three_of_not_hasS123.{u, v} {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (G : ColoredBipartiteGraph X Y)
    (hfree : ¬HasInducedBipartiteSubgraph subdividedClawS123 G) :
    HasBipTwwLe G 3 := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let G' : ColoredBipartiteGraph (ULift.{v} X) (ULift.{u} Y) :=
    ⟨{p | G.Adj p.1.down p.2.down}⟩
  have hfree' : ¬HasInducedBipartiteSubgraph subdividedClawS123 G' := by
    rintro (hf | hf)
    · obtain ⟨f⟩ := hf
      exact hfree (Or.inl ⟨⟨⟨fun i ↦ (f.mapLeft i).down,
          fun _ _ h ↦ f.mapLeft.injective (ULift.ext h)⟩,
        ⟨fun j ↦ (f.mapRight j).down, fun _ _ h ↦ f.mapRight.injective (ULift.ext h)⟩,
        f.map_adj_iff⟩⟩)
    · obtain ⟨f⟩ := hf
      exact hfree (Or.inr ⟨⟨⟨fun i ↦ (f.mapLeft i).down,
          fun _ _ h ↦ f.mapLeft.injective (ULift.ext h)⟩,
        ⟨fun j ↦ (f.mapRight j).down, fun _ _ h ↦ f.mapRight.injective (ULift.ext h)⟩,
        f.map_adj_iff⟩⟩)
  have hres := hasBipTwwLe_three_sameUniv.{max u v}
    (Fintype.card (ULift.{v} X) + Fintype.card (ULift.{u} Y)) G' rfl hfree'
  exact hres.of_iso_equiv Equiv.ulift Equiv.ulift (fun _ _ ↦ Iff.rfl)

/-- **Lozin–Volz / Bonnet–Kim–Thomassé–Watrigant bounded twin-width of $S_{1,2,3}$-free bipartite
graphs**: every finite `subdividedClawS123`-free colored bipartite graph has twin-width at most
`3`. -/
theorem lozin_volz_s123_free_bounded_twinWidth_proof :
    ∃ d : ℕ, ∀ {X Y : Type*} [Fintype X] [Fintype Y] (G : ColoredBipartiteGraph X Y),
      ¬HasInducedBipartiteSubgraph subdividedClawS123 G →
        _root_.SimpleGraph.HasTwinWidthLe G.toSimpleGraph d :=
  ⟨3, fun G hfree ↦ (hasBipTwwLe_three_of_not_hasS123 G hfree).hasTwinWidthLe⟩

end PaperLib.SimpleGraph
