module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Balanced Four-Colorings of Planar Graphs

Develops strictly half-bounded colorings (`SimpleGraph.Coloring.IsStrictHalfBounded`), balanced
four-colorings (`SimpleGraph.HasBalancedFourColoring`), antitone color-class reindexing
(`SimpleGraph.Coloring.exists_antitone_card_reindex`), base cases under standard Lean axioms and
sharpness counterexamples, and the Kawarabayashi--Yoneda--Yoneda Balanced Four-Color Theorem
for finite planar simple graphs on at least three vertices.

A proper $k$-coloring $c \colon V \to \alpha$ of a finite simple graph $G$ on $n = |V|$ vertices
is *strictly half-bounded* if every color class has size strictly less than $n / 2$, i.e.
$2 \cdot |c^{-1}(i)| < n$ for all $i \in \alpha$. Every finite Wagner-planar simple graph on
$n \ge 3$ vertices admits a balanced $4$-coloring: minimizing $\sum_{i=0}^3 |c^{-1}(i)|^2$ over
proper $4$-colorings (obtained from `PaperLib.FourColor.IsWagnerPlanar.colorable_four`)
precludes any color class $i_0$ of size $\ge n / 2$ via Kempe component swaps and Euler's edge bound
(`SimpleGraph.IsTopologicallyPlanar.ncard_edgeSet_add_four_le_of_cliqueFree`) on an auxiliary
bipartite subgraph.

## Main declarations

* **Balanced coloring API**: `SimpleGraph.Coloring.IsStrictHalfBounded`,
  `SimpleGraph.Coloring.isStrictHalfBounded_def`, `SimpleGraph.Coloring.isStrictHalfBounded_iff`,
  `SimpleGraph.Coloring.isStrictHalfBounded_iff_card_filter`,
  `SimpleGraph.Coloring.isStrictHalfBounded_iff_le_div_two`,
  `SimpleGraph.Coloring.isStrictHalfBounded_iff_le_ceil_sub_two_div_two`,
  `SimpleGraph.Coloring.isStrictHalfBounded_iff_real_lt`,
  `SimpleGraph.Coloring.isStrictHalfBounded_coloringCongr_iff`,
  `SimpleGraph.HasBalancedFourColoring`, `SimpleGraph.hasBalancedFourColoring_def`,
  `SimpleGraph.hasBalancedFourColoring_iff`, `SimpleGraph.Iso.hasBalancedFourColoring_iff`,
  `SimpleGraph.HasBalancedFourColoring.colorable_four`,
  `SimpleGraph.HasBalancedFourColoring.three_le_card`,
  `SimpleGraph.Coloring.exists_antitone_card_reindex`.
* **Base cases and sharpness (standard Lean axioms)**:
  `SimpleGraph.hasBalancedFourColoring_completeGraph_fin3`,
  `SimpleGraph.hasBalancedFourColoring_completeGraph_fin4`,
  `SimpleGraph.Colorable.hasBalancedFourColoring_of_two`,
  `SimpleGraph.IsAcyclic.hasBalancedFourColoring`,
  `SimpleGraph.not_hasBalancedFourColoring_completeGraph_fin2`,
  `SimpleGraph.not_hasBalancedFourColoring_completeGraph_fin5`,
  `SimpleGraph.hasBalancedFourColoring_completeBipartiteGraph_fin3`.
* **Main Balanced Four-Color Theorem and transfers (`@[megatheorem_corollary]`)**:
  `SimpleGraph.IsWagnerPlanar.hasBalancedFourColoring`,
  `SimpleGraph.IsWagnerPlanar.exists_balanced_coloring_four`,
  `SimpleGraph.IsTopologicallyPlanar.hasBalancedFourColoring`,
  `SimpleGraph.IsKuratowskiPlanar.hasBalancedFourColoring`,
  `SimpleGraph.IsStraightLinePlanar.hasBalancedFourColoring`,
  `SimpleGraph.IsMapPlanar.hasBalancedFourColoring`,
  `SimpleGraph.PlanarRotation.hasBalancedFourColoring`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Strict Half-Bounded Colorings and Balanced Four-Colorings -/

section BalancedColoringAPI

variable {V W α β : Type*}

/-- A proper vertex coloring `c : G.Coloring α` on a simple graph `G` is *strictly half-bounded*
if every color class has cardinality strictly less than half the number of vertices:
`2 * {v : V | c v = i}.ncard < Nat.card V` for all `i : α` (forcing `V` to be finite whenever
`α` is nonempty). -/
def Coloring.IsStrictHalfBounded {V : Type*} {G : SimpleGraph V} {α : Type*}
    (c : G.Coloring α) : Prop :=
  ∀ i : α, 2 * {v : V | c v = i}.ncard < Nat.card V

/-- Definitional expansion of `SimpleGraph.Coloring.IsStrictHalfBounded`. -/
theorem Coloring.isStrictHalfBounded_def {V : Type*} {G : SimpleGraph V} {α : Type*}
    (c : G.Coloring α) :
    c.IsStrictHalfBounded = ∀ i : α, 2 * {v : V | c v = i}.ncard < Nat.card V := rfl

@[simp, grind =]
theorem Coloring.isStrictHalfBounded_iff {V : Type*} {G : SimpleGraph V} {α : Type*}
    {c : G.Coloring α} :
    c.IsStrictHalfBounded ↔ ∀ i : α, 2 * {v : V | c v = i}.ncard < Nat.card V := Iff.rfl

/-- On a `Fintype` vertex type with decidable color equality, `c.IsStrictHalfBounded` holds if and
only if every color class `Finset` satisfies `2 * #{v : V | c v = i} < Fintype.card V`. -/
theorem Coloring.isStrictHalfBounded_iff_card_filter [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsStrictHalfBounded ↔ ∀ i : α, 2 * #{v : V | c v = i} < Fintype.card V := by
  have hcard : ∀ i : α, ({v : V | c v = i} : Set V).ncard = #{v : V | c v = i} := fun i ↦ by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  simp only [Coloring.isStrictHalfBounded_iff, hcard, Nat.card_eq_fintype_card]

/-- When `1 ≤ Nat.card V`, strict half-boundedness is equivalent to every color class having
cardinality at most `(Nat.card V - 1) / 2`. -/
theorem Coloring.isStrictHalfBounded_iff_le_div_two {G : SimpleGraph V}
    {c : G.Coloring α} (hV : 1 ≤ Nat.card V) :
    c.IsStrictHalfBounded ↔ ∀ i : α, {v : V | c v = i}.ncard ≤ (Nat.card V - 1) / 2 := by
  simp only [Coloring.isStrictHalfBounded_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma ceil_sub_two_div_two_eq {n : ℕ} (hn : 2 ≤ n) :
    ⌈((n : ℝ) - 2) / 2⌉₊ = (n - 1) / 2 := by
  set k := (n - 1) / 2
  have hlo : 2 * k + 1 ≤ n := by omega
  have hhi : n ≤ 2 * k + 2 := by omega
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hhiR : (n : ℝ) ≤ 2 * (k : ℝ) + 2 := by exact_mod_cast hhi
    linarith
  · by_cases hk0 : k = 0
    · simp [hk0]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hlt : ((k - 1 : ℕ) : ℝ) < ((n : ℝ) - 2) / 2 := by
        have hlo' : 2 * (k - 1) + 2 < n := by omega
        have hloR : 2 * ((k - 1 : ℕ) : ℝ) + 2 < (n : ℝ) := by exact_mod_cast hlo'
        linarith
      have hlt_ceil := Nat.lt_ceil.mpr hlt
      omega

/-- When `2 ≤ Nat.card V`, strict half-boundedness is equivalent to every color class having
cardinality at most `⌈((Nat.card V : ℝ) - 2) / 2⌉₊`. -/
theorem Coloring.isStrictHalfBounded_iff_le_ceil_sub_two_div_two {G : SimpleGraph V}
    {c : G.Coloring α} (hV : 2 ≤ Nat.card V) :
    c.IsStrictHalfBounded ↔
      ∀ i : α, {v : V | c v = i}.ncard ≤ ⌈((Nat.card V : ℝ) - 2) / 2⌉₊ := by
  rw [Coloring.isStrictHalfBounded_iff_le_div_two (by omega), ceil_sub_two_div_two_eq hV]

/-- Strict half-boundedness is equivalent to every color class having cardinality strictly less
than `(Nat.card V : ℝ) / 2` in `ℝ`. -/
theorem Coloring.isStrictHalfBounded_iff_real_lt {G : SimpleGraph V}
    {c : G.Coloring α} :
    c.IsStrictHalfBounded ↔ ∀ i : α, ({v : V | c v = i}.ncard : ℝ) < (Nat.card V : ℝ) / 2 := by
  simp only [Coloring.isStrictHalfBounded_iff]
  refine forall_congr' fun i ↦ ?_
  rw [lt_div_iff₀ (by norm_num), mul_comm]
  norm_cast

/-- Graph isomorphism and color bijection (`SimpleGraph.coloringCongr`) preserve and reflect
`SimpleGraph.Coloring.IsStrictHalfBounded`. -/
theorem Coloring.isStrictHalfBounded_coloringCongr_iff
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (g : α ≃ β) {c : G.Coloring α} :
    (coloringCongr f g c).IsStrictHalfBounded ↔ c.IsStrictHalfBounded := by
  have hcard : Nat.card W = Nat.card V := Nat.card_congr f.symm.toEquiv
  have hfib : ∀ b : β, {w : W | coloringCongr f g c w = b}.ncard =
      {v : V | c v = g.symm b}.ncard := fun b ↦ by
    have heq : {w : W | coloringCongr f g c w = b} = f '' {v : V | c v = g.symm b} := by
      ext w
      constructor
      · intro hw
        refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
        change c (f.symm w) = g.symm b
        have hw' : g (c (f.symm w)) = b := hw
        exact g.injective (by simpa using hw')
      · rintro ⟨v, hv, rfl⟩
        change g (c (f.symm (f v))) = b
        rw [f.symm_apply_apply, hv, g.apply_symm_apply]
    rw [heq, Set.ncard_image_of_injective _ f.injective]
  simp only [Coloring.isStrictHalfBounded_iff, hfib, hcard]
  exact ⟨fun h i ↦ by simpa using h (g i), fun h b ↦ h (g.symm b)⟩

/-- Subgraph monotonicity of `SimpleGraph.Coloring.IsStrictHalfBounded` along `G ≤ H`. -/
theorem Coloring.isStrictHalfBounded_of_le {G H : SimpleGraph V} (hGH : G ≤ H)
    {c : H.Coloring α} (hc : c.IsStrictHalfBounded) :
    (c.comap (Hom.ofLE hGH)).IsStrictHalfBounded := hc

/-- A simple graph `G` *has a balanced four-coloring* (`SimpleGraph.HasBalancedFourColoring`) if
it admits a proper `4`-coloring whose color classes each have cardinality strictly less than
`Nat.card V / 2`. -/
def HasBalancedFourColoring {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : G.Coloring (Fin 4), c.IsStrictHalfBounded

/-- Definitional expansion of `SimpleGraph.HasBalancedFourColoring`. -/
theorem hasBalancedFourColoring_def {V : Type*} (G : SimpleGraph V) :
    G.HasBalancedFourColoring = ∃ c : G.Coloring (Fin 4), c.IsStrictHalfBounded := rfl

@[simp, grind =]
theorem hasBalancedFourColoring_iff {V : Type*} {G : SimpleGraph V} :
    G.HasBalancedFourColoring ↔ ∃ c : G.Coloring (Fin 4), c.IsStrictHalfBounded := Iff.rfl

/-- Every simple graph admitting a balanced `4`-coloring is `4`-colorable. -/
theorem HasBalancedFourColoring.colorable_four {G : SimpleGraph V}
    (h : G.HasBalancedFourColoring) : G.Colorable 4 :=
  let ⟨c, _⟩ := h; ⟨c⟩

/-- Subgraph monotonicity of `SimpleGraph.HasBalancedFourColoring`: if `G ≤ H` and `H` has a
balanced `4`-coloring, then `G` has a balanced `4`-coloring. -/
theorem HasBalancedFourColoring.mono {G H : SimpleGraph V} (hGH : G ≤ H)
    (hH : H.HasBalancedFourColoring) : G.HasBalancedFourColoring :=
  let ⟨c, hc⟩ := hH; ⟨c.comap (Hom.ofLE hGH), Coloring.isStrictHalfBounded_of_le hGH hc⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasBalancedFourColoring`. -/
theorem Iso.hasBalancedFourColoring_iff
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasBalancedFourColoring ↔ H.HasBalancedFourColoring :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨coloringCongr e (.refl _) c,
      (Coloring.isStrictHalfBounded_coloringCongr_iff e (.refl _)).mpr hc⟩,
   fun ⟨c, hc⟩ ↦ ⟨coloringCongr e.symm (.refl _) c,
      (Coloring.isStrictHalfBounded_coloringCongr_iff e.symm (.refl _)).mpr hc⟩⟩

/-- Any simple graph with a balanced `4`-coloring is finite and has at least `3` vertices. -/
theorem HasBalancedFourColoring.three_le_card {G : SimpleGraph V}
    (h : G.HasBalancedFourColoring) : 3 ≤ Nat.card V := by
  obtain ⟨c, hc⟩ := h
  by_contra! hlt
  rcases Nat.eq_zero_or_pos (Nat.card V) with h0 | hpos
  · have hlt0 := hc 0
    omega
  · have _ : Finite V := Nat.finite_of_card_ne_zero hpos.ne'
    obtain ⟨v⟩ := (Nat.card_pos_iff.mp hpos).1
    have hmem : 1 ≤ {w : V | c w = c v}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, rfl⟩
    have hltc := hc (c v)
    omega

/-- Given a proper `4`-coloring `c` of a finite graph `G`, permuting `Fin 4` yields a proper
`4`-coloring `c'` whose color-class cardinalities are antitone
(`#{v | c' v = 0} ≥ #{v | c' v = 1} ≥ #{v | c' v = 2} ≥ #{v | c' v = 3}`) and which preserves
strict half-boundedness. -/
theorem Coloring.exists_antitone_card_reindex [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) :
    ∃ c' : G.Coloring (Fin 4),
      Antitone (fun i : Fin 4 ↦ #{v : V | c' v = i}) ∧
        (c'.IsStrictHalfBounded ↔ c.IsStrictHalfBounded) := by
  let f : Fin 4 → ℕ := fun i ↦ #{v : V | c v = i}
  let σ : Equiv.Perm (Fin 4) := Tuple.sortDesc f
  let c' : G.Coloring (Fin 4) := coloringCongr Iso.refl σ.symm c
  refine ⟨c', ?_, Coloring.isStrictHalfBounded_coloringCongr_iff Iso.refl σ.symm⟩
  have hcard : ∀ i : Fin 4, #{v : V | c' v = i} = f (σ i) := fun i ↦ by
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change σ.symm (c v) = i ↔ c v = σ i
    exact σ.symm_apply_eq
  simp_rw [hcard]
  exact Tuple.antitone_sortDesc f

end BalancedColoringAPI

/-! ### 2. Base Cases and Sharpness Counterexamples (standard Lean axioms) -/

section BaseCasesAndSharpness

variable {V : Type*}

/-- The complete graph $K_3$ on `Fin 3` admits a balanced `4`-coloring. -/
theorem hasBalancedFourColoring_completeGraph_fin3 :
    (completeGraph (Fin 3)).HasBalancedFourColoring := by
  refine ⟨Coloring.mk Fin.castSucc fun {u v} huv h ↦ huv (Fin.castSucc_injective 3 h), ?_⟩
  rw [Coloring.isStrictHalfBounded_iff_card_filter]
  decide

/-- The complete graph $K_4$ on `Fin 4` admits a balanced `4`-coloring. -/
theorem hasBalancedFourColoring_completeGraph_fin4 :
    (completeGraph (Fin 4)).HasBalancedFourColoring := by
  refine ⟨Coloring.mk id fun huv ↦ huv, ?_⟩
  rw [Coloring.isStrictHalfBounded_iff_card_filter]
  decide

private lemma mul_card_mod_filter_le (M k : ℕ) (hk : 0 < k) (r : Fin k) :
    k * #{m : Fin M | m.val % k = r.val} ≤ M + k - 1 := by
  let s : Finset (Fin M) := Finset.univ.filter fun m ↦ m.val % k = r.val
  by_cases hs : s.Nonempty
  · let img : Finset ℕ := s.image fun m ↦ m.val / k
    have hinj : Set.InjOn (fun m : Fin M ↦ m.val / k) (s : Set (Fin M)) := by
      intro a ha b hb hab
      have har : a.val % k = r.val := (Finset.mem_filter.mp ha).2
      have hbr : b.val % k = r.val := (Finset.mem_filter.mp hb).2
      have ha_div := Nat.div_add_mod a.val k
      have hb_div := Nat.div_add_mod b.val k
      have hdiv_eq : a.val / k = b.val / k := hab
      rw [hdiv_eq, har, ← hbr, hb_div] at ha_div
      exact Fin.ext ha_div.symm
    have hcard_img : img.card = s.card := Finset.card_image_of_injOn hinj
    have himg_ne : img.Nonempty := hs.image _
    obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp (Finset.max'_mem img himg_ne)
    have hsub : img ⊆ Finset.range (img.max' himg_ne + 1) :=
      fun q hq ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' img q hq))
    have hcard_img_le : img.card ≤ img.max' himg_ne + 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hcard_le : s.card ≤ m.val / k + 1 := by
      rw [← hcard_img, hm_eq]
      exact hcard_img_le
    have hmr : m.val % k = r.val := (Finset.mem_filter.mp hm).2
    have hm_lt : m.val < M := m.isLt
    have hmul : k * (m.val / k) + r.val = m.val := by
      rw [← hmr]
      exact Nat.div_add_mod m.val k
    have hmul_le : k * (s.card - 1) ≤ k * (m.val / k) := Nat.mul_le_mul_left k (by omega)
    have hM_pos : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) hm_lt
    have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr hs
    have hmul_split : k * s.card = k * (s.card - 1) + k := by
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos, mul_add, mul_one]
    change k * s.card ≤ M + k - 1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    change k * s.card ≤ M + k - 1
    rw [hs, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

private lemma card_filter_mod_le {U : Type*}
    {k : ℕ} (hk : 0 < k) (S : Finset U) :
    ∃ f : S → Fin k, ∀ r : Fin k, k * #{x : S | f x = r} ≤ S.card + k - 1 := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun x ↦ ⟨(e x).val % k, Nat.mod_lt _ hk⟩, fun r ↦ ?_⟩
  have hbij : #{x : S | (⟨(e x).val % k, Nat.mod_lt _ hk⟩ : Fin k) = r} =
      #{m : Fin S.card | m.val % k = r.val} := by
    refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun m hm ↦ ?_)
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, congrArg Fin.val (Finset.mem_filter.mp hx).2⟩
    · refine ⟨e.symm m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩,
        e.apply_symm_apply m⟩
      simpa using (Finset.mem_filter.mp hm).2
  rw [hbij]
  exact mul_card_mod_filter_le S.card k hk r

private lemma card_filter_on_subset {V : Type*} [Fintype V]
    {S : Finset V} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (col : V → β) (f : S → α) (g : α → β) (hg : Function.Injective g)
    (hOn : ∀ (v : V) (hv : v ∈ S), col v = g (f ⟨v, hv⟩))
    (r : α) (hOff : ∀ v : V, v ∉ S → col v ≠ g r) :
    #{v : V | col v = g r} = #{x : S | f x = r} := by
  classical
  refine Finset.card_bij
    (fun v hv ↦ ⟨v, by by_contra hnot; exact hOff v hnot (Finset.mem_filter.mp hv).2⟩)
    (fun v hv ↦ by
      have hvS : v ∈ S := by by_contra hnot; exact hOff v hnot (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg ?_⟩
      rw [← hOn v hvS]
      exact (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hOn x.1 x.2, (Finset.mem_filter.mp hx).2]⟩, Subtype.ext rfl⟩)

private lemma exists_balanced_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2 : G.Colorable 2) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card + B.card = Fintype.card V ∧
      B.card ≤ A.card ∧ ∀ {u v : V}, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  classical
  obtain ⟨c₀⟩ := h2
  let c : G.Coloring (Fin 2) :=
    if #{v : V | c₀ v = 1} ≤ #{v : V | c₀ v = 0} then c₀
    else G.recolorOfEquiv (Equiv.swap 0 1) c₀
  let A : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let B : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    have h0 : c v = 0 := (Finset.mem_filter.mp hvA).2
    have h1 : c v = 1 := (Finset.mem_filter.mp hvB).2
    exact absurd (h0.symm.trans h1) (by decide)
  have hAB_union : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hAB_sum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ]
  have hBA : B.card ≤ A.card := by
    dsimp only [A, B, c]
    split_ifs with hle
    · exact hle
    · have h01 : #{v : V | (G.recolorOfEquiv (Equiv.swap 0 1) c₀) v = 0} =
          #{v : V | c₀ v = 1} := by
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2' : (c₀ v).val = 0 ∨ (c₀ v).val = 1 := by omega
        rcases h2' with hv | hv
        · have hc0 : c₀ v = 0 := Fin.ext hv
          simp [hc0]
        · have hc1 : c₀ v = 1 := Fin.ext hv
          simp [hc1]
      have h10 : #{v : V | (G.recolorOfEquiv (Equiv.swap 0 1) c₀) v = 1} =
          #{v : V | c₀ v = 0} := by
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2' : (c₀ v).val = 0 ∨ (c₀ v).val = 1 := by omega
        rcases h2' with hv | hv
        · have hc0 : c₀ v = 0 := Fin.ext hv
          simp [hc0]
        · have hc1 : c₀ v = 1 := Fin.ext hv
          simp [hc1]
      rw [h01, h10]
      exact le_of_not_ge hle
  have hc_adj : ∀ {u v : V}, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    intro u v huv
    have hne := c.valid huv
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  exact ⟨A, B, hAB_disj, hAB_union, hAB_sum, hBA, hc_adj⟩

/-- Every finite `2`-colorable (bipartite) simple graph on `3 ≤ Nat.card V` vertices admits a
balanced `4`-coloring under standard Lean axioms. -/
theorem Colorable.hasBalancedFourColoring_of_two [Finite V] {G : SimpleGraph V}
    (h2 : G.Colorable 2) (hcard : 3 ≤ Nat.card V) : G.HasBalancedFourColoring := by
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨A, B, hAB_disj, hAB_union, hAB_sum, hBA, hc_adj⟩ := exists_balanced_bipartition h2
  by_cases hB0 : B.card = 0
  · obtain ⟨f, hf⟩ := card_filter_mod_le (k := 4) (by decide) (Finset.univ : Finset V)
    have hB_emp : B = ∅ := Finset.card_eq_zero.mp hB0
    refine ⟨Coloring.mk (fun v ↦ f ⟨v, Finset.mem_univ v⟩) fun {u v} huv ↦ ?_, ?_⟩
    · rcases hc_adj huv with ⟨_, hvB⟩ | ⟨huB, _⟩
      · exact (Finset.notMem_empty v (hB_emp ▸ hvB)).elim
      · exact (Finset.notMem_empty u (hB_emp ▸ huB)).elim
    · rw [Coloring.isStrictHalfBounded_iff_card_filter]
      change ∀ i : Fin 4, 2 * #{v : V | f ⟨v, Finset.mem_univ v⟩ = i} < Fintype.card V
      intro i
      have hfib := card_filter_on_subset (fun v ↦ f ⟨v, Finset.mem_univ v⟩) f id
        Function.injective_id (fun _ _ ↦ rfl) i (fun v hv ↦ absurd (Finset.mem_univ v) hv)
      dsimp only [id_eq] at hfib
      have hle : 4 * #{v : V | f ⟨v, Finset.mem_univ v⟩ = i} ≤ Fintype.card V + 4 - 1 := by
        have hfi := hf i
        rw [Finset.card_univ] at hfi
        rw [hfib]
        exact hfi
      omega
  · by_cases hhalf : 2 * B.card = Fintype.card V
    · obtain ⟨fA, hfA⟩ := card_filter_mod_le (k := 2) (by decide) A
      obtain ⟨fB, hfB⟩ := card_filter_mod_le (k := 2) (by decide) B
      let col : V → Fin 4 := fun v ↦
        if hv : v ∈ A then Fin.castAdd 2 (fA ⟨v, hv⟩)
        else Fin.natAdd 2
          (fB ⟨v, (Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_univ v)).resolve_left hv⟩)
      refine ⟨Coloring.mk col fun {u v} huv ↦ ?_, ?_⟩
      · rcases hc_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · have hvA : v ∉ A := Finset.disjoint_right.mp hAB_disj hvB
          simp only [col, huA, hvA, ↓reduceDIte, ne_eq, Fin.ext_iff, Fin.val_castAdd,
            Fin.val_natAdd]
          omega
        · have huA : u ∉ A := Finset.disjoint_right.mp hAB_disj huB
          simp only [col, huA, hvA, ↓reduceDIte, ne_eq, Fin.ext_iff, Fin.val_castAdd,
            Fin.val_natAdd]
          omega
      · rw [Coloring.isStrictHalfBounded_iff_card_filter]
        change ∀ i : Fin 4, 2 * #{v : V | col v = i} < Fintype.card V
        intro i
        by_cases hi : i.val < 2
        · have hi_eq : i = Fin.castAdd 2 ⟨i.val, hi⟩ := Fin.ext rfl
          have hfib : #{v : V | col v = i} = #{x : A | fA x = ⟨i.val, hi⟩} := by
            conv_lhs => rw [hi_eq]
            exact card_filter_on_subset col fA (Fin.castAdd 2) (Fin.castAdd_injective 2 2)
              (fun v hv ↦ by simp only [col, hv, ↓reduceDIte]) ⟨i.val, hi⟩ fun v hv heq ↦ by
                have heqv := congrArg Fin.val heq
                simp only [col, hv, ↓reduceDIte, Fin.val_natAdd, Fin.val_castAdd] at heqv
                omega
          have hle := hfA ⟨i.val, hi⟩
          rw [← hfib] at hle
          omega
        · have hi2 : i.val - 2 < 2 := by omega
          have hi_eq : i = Fin.natAdd 2 ⟨i.val - 2, hi2⟩ := Fin.ext (by simp; omega)
          have hfib : #{v : V | col v = i} = #{x : B | fB x = ⟨i.val - 2, hi2⟩} := by
            conv_lhs => rw [hi_eq]
            exact card_filter_on_subset col fB (Fin.natAdd 2)
              (fun _ _ h ↦ Fin.ext (by simp only [Fin.ext_iff, Fin.val_natAdd] at h; omega))
              (fun v hv ↦ by
                have hvA : v ∉ A := Finset.disjoint_right.mp hAB_disj hv
                simp only [col, hvA, ↓reduceDIte])
              ⟨i.val - 2, hi2⟩ fun v hv heq ↦ by
                have hvA : v ∈ A :=
                  (Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_univ v)).resolve_right hv
                have heqv := congrArg Fin.val heq
                simp only [col, hvA, ↓reduceDIte, Fin.val_castAdd, Fin.val_natAdd] at heqv
                omega
          have hle := hfB ⟨i.val - 2, hi2⟩
          rw [← hfib] at hle
          omega
    · have hB_pos : 1 ≤ B.card := Nat.pos_of_ne_zero hB0
      have h2B_lt : 2 * B.card < Fintype.card V := by omega
      obtain ⟨fA, hfA⟩ := card_filter_mod_le (k := 3) (by decide) A
      let col : V → Fin 4 := fun v ↦
        if hv : v ∈ A then Fin.castSucc (fA ⟨v, hv⟩) else 3
      refine ⟨Coloring.mk col fun {u v} huv ↦ ?_, ?_⟩
      · rcases hc_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · have hvA : v ∉ A := Finset.disjoint_right.mp hAB_disj hvB
          simp only [col, huA, hvA, ↓reduceDIte]
          exact Fin.ne_of_lt (Fin.castSucc_lt_last _)
        · have huA : u ∉ A := Finset.disjoint_right.mp hAB_disj huB
          simp only [col, huA, hvA, ↓reduceDIte]
          exact (Fin.ne_of_lt (Fin.castSucc_lt_last _)).symm
      · rw [Coloring.isStrictHalfBounded_iff_card_filter]
        change ∀ i : Fin 4, 2 * #{v : V | col v = i} < Fintype.card V
        intro i
        by_cases hi3 : i = 3
        · subst hi3
          have hfib : #{v : V | col v = 3} = B.card := by
            congr 1; ext v
            simp only [col, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h
              by_contra hvB
              have hvA : v ∈ A :=
                (Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_univ v)).resolve_right hvB
              simp only [hvA, ↓reduceDIte] at h
              exact Fin.ne_of_lt (Fin.castSucc_lt_last _) h
            · intro hvB
              simp [Finset.disjoint_right.mp hAB_disj hvB]
          rw [hfib]
          exact h2B_lt
        · have hi_lt : i.val < 3 := by omega
          have hi_eq : i = Fin.castSucc ⟨i.val, hi_lt⟩ := Fin.ext rfl
          have hfib : #{v : V | col v = i} = #{x : A | fA x = ⟨i.val, hi_lt⟩} := by
            conv_lhs => rw [hi_eq]
            exact card_filter_on_subset col fA Fin.castSucc (Fin.castSucc_injective 3)
              (fun v hv ↦ by simp only [col, hv, ↓reduceDIte]) ⟨i.val, hi_lt⟩
              fun v hv heq ↦ by
                have heqv := congrArg Fin.val heq
                simp only [col, hv, ↓reduceDIte, Fin.val_castSucc] at heqv
                omega
          have hle := hfA ⟨i.val, hi_lt⟩
          rw [← hfib] at hle
          omega

/-- Every finite acyclic simple graph (forest) on `3 ≤ Nat.card V` vertices admits a balanced
`4`-coloring under standard Lean axioms. -/
theorem IsAcyclic.hasBalancedFourColoring [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hcard : 3 ≤ Nat.card V) : G.HasBalancedFourColoring :=
  hG.colorable_two.hasBalancedFourColoring_of_two hcard

/-- Sharpness witness for the vertex-count lower bound: $K_2$ on `Fin 2` has no balanced
`4`-coloring. -/
theorem not_hasBalancedFourColoring_completeGraph_fin2 :
    ¬ (completeGraph (Fin 2)).HasBalancedFourColoring := fun h ↦ by
  have hle := h.three_le_card
  rw [Nat.card_fin] at hle
  omega

/-- Sharpness witness for planarity: $K_5$ on `Fin 5` has no balanced `4`-coloring. -/
theorem not_hasBalancedFourColoring_completeGraph_fin5 :
    ¬ (completeGraph (Fin 5)).HasBalancedFourColoring :=
  fun h ↦ PaperLib.FourColor.not_colorable_four_completeGraph_fin5 h.colorable_four

/-- Non-converse witness: the non-planar complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3`
nevertheless admits a balanced `4`-coloring under standard Lean axioms. -/
theorem hasBalancedFourColoring_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).HasBalancedFourColoring :=
  PaperLib.FourColor.colorable_two_completeBipartiteGraph_fin3.hasBalancedFourColoring_of_two
    (by rw [Nat.card_eq_fintype_card]; decide)

end BaseCasesAndSharpness

/-! ### 3. The Balanced Four-Color Theorem and Planarity Transfers -/

section BalancedFourColorTheorem

private def coloringEnergy {V : Type*} [Fintype V] {k : ℕ} (c : V → Fin k) : ℕ :=
  ∑ i : Fin k, #{v : V | c v = i} ^ 2

private lemma sum_fin_split_two {k : ℕ} {i₀ j : Fin k} (hji : j ≠ i₀) (f : Fin k → ℕ) :
    (∑ x : Fin k, f x) = f i₀ + f j + ∑ x ∈ (Finset.univ.erase i₀).erase j, f x := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) f (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
    add_assoc]

private lemma coloringEnergy_update_single_lt {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (c : V → Fin k) {u₀ : V} {i₀ j : Fin k} (hu₀ : c u₀ = i₀)
    (hgap : #{v : V | c v = j} + 2 ≤ #{v : V | c v = i₀}) :
    coloringEnergy (Function.update c u₀ j) < coloringEnergy c := by
  have hne : j ≠ i₀ := by rintro rfl; omega
  let c' := Function.update c u₀ j
  have hfib_i₀ : ({v : V | c' v = i₀} : Finset V) = ({v : V | c v = i₀} : Finset V).erase u₀ := by
    ext v; by_cases hv : v = u₀ <;> simp [c', hv, hne]
  have hfib_j : ({v : V | c' v = j} : Finset V) = insert u₀ ({v : V | c v = j} : Finset V) := by
    ext v; by_cases hv : v = u₀ <;> simp [c', hv]
  have hfib_other : ∀ x : Fin k, x ≠ i₀ → x ≠ j →
      #{v : V | c' v = x} = #{v : V | c v = x} := fun x hxi hxj ↦ by
    congr 1; ext v; by_cases hv : v = u₀ <;> simp [c', hv, hu₀, hxi.symm, hxj.symm]
  have hcard_i₀ : #{v : V | c' v = i₀} = #{v : V | c v = i₀} - 1 := by
    rw [hfib_i₀, Finset.card_erase_of_mem (by simp [hu₀])]
  have hcard_j : #{v : V | c' v = j} = #{v : V | c v = j} + 1 := by
    rw [hfib_j, Finset.card_insert_of_notMem (by simp [hu₀, hne.symm])]
  dsimp only [coloringEnergy]
  rw [sum_fin_split_two hne, sum_fin_split_two hne, hcard_i₀, hcard_j]
  have hsum_eq : (∑ x ∈ (Finset.univ.erase i₀).erase j, #{v : V | c' v = x} ^ 2) =
      ∑ x ∈ (Finset.univ.erase i₀).erase j, #{v : V | c v = x} ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [hfib_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1]
  rw [hsum_eq]
  have h1 : 1 ≤ #{v : V | c v = i₀} := by omega
  have hsq : (#{v : V | c v = i₀} - 1) ^ 2 + (#{v : V | c v = j} + 1) ^ 2 <
      #{v : V | c v = i₀} ^ 2 + #{v : V | c v = j} ^ 2 := by
    zify [h1]; nlinarith
  exact Nat.add_lt_add_right hsq _

private lemma sum_connectedComponent_filter_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.Coloring (Fin 4)) {S : Set V}
    [Fintype (G.induce S).ConnectedComponent]
    (F : (G.induce S).ConnectedComponent → Finset V) {k : Fin 4}
    (hkS : ∀ v : V, c v = k → v ∈ S)
    (hF : ∀ C v, v ∈ F C ↔ c v = k ∧ ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ C.supp) :
    ∑ C : (G.induce S).ConnectedComponent, (F C).card = #{v : V | c v = k} := by
  classical
  let G_S := G.induce S
  have hF_col : ∀ C v, v ∈ F C → c v = k := fun C v hv ↦ ((hF C v).mp hv).1
  have hbij : Fintype.card {v : V // c v = k} =
      Fintype.card (Σ C : G_S.ConnectedComponent, {v : V // v ∈ F C}) := by
    refine Fintype.card_congr
      { toFun := fun v ↦ ⟨G_S.connectedComponentMk ⟨v.1, hkS v.1 v.2⟩,
          ⟨v.1, (hF _ v.1).mpr ⟨v.2, hkS v.1 v.2, rfl⟩⟩⟩
        invFun := fun p ↦ ⟨p.2.1, hF_col p.1 p.2.1 p.2.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun ⟨C, ⟨v, hvF⟩⟩ ↦ by
          obtain ⟨hvk, hvS, hsupp⟩ := (hF C v).mp hvF
          have hC : G_S.connectedComponentMk ⟨v, hkS v hvk⟩ = C :=
            (C.mem_supp_iff ⟨v, hvS⟩).mp hsupp
          exact Sigma.ext hC (by subst hC; rfl) }
  simpa [Fintype.card_sigma, Fintype.card_coe, Fintype.card_subtype] using hbij.symm

private lemma component_swap_imbalance {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (c : G.Coloring (Fin 4))
    (hc_min : ∀ c' : G.Coloring (Fin 4), coloringEnergy c ≤ coloringEnergy c')
    {i₀ j : Fin 4} (hji : j ≠ i₀) (A B : Finset V)
    (hA_col : ∀ v ∈ A, c v = i₀) (hB_col : ∀ v ∈ B, c v = j)
    (h_closed : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ A ∪ B → (c v = i₀ ∨ c v = j) → v ∈ A ∪ B)
    (hAB_lt : B.card < A.card) :
    #{v : V | c v = i₀} + B.card ≤ A.card + #{v : V | c v = j} := by
  classical
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦
    hji.symm ((hA_col v hvA).symm.trans (hB_col v hvB))
  let cSwapFn : V → Fin 4 := fun v ↦ if v ∈ A ∨ v ∈ B then Equiv.swap i₀ j (c v) else c v
  have hcSwap_valid : ∀ {u v : V}, G.Adj u v → cSwapFn u ≠ cSwapFn v := by
    intro u v huv
    by_cases hu : u ∈ A ∨ u ∈ B <;> by_cases hv : v ∈ A ∨ v ∈ B
    · simp only [cSwapFn, hu, hv, ↓reduceIte]
      exact (Equiv.swap i₀ j).injective.ne (c.valid huv)
    · have hv_not : c v ≠ i₀ ∧ c v ≠ j := by
        constructor <;> intro hcv <;> exact hv (Finset.mem_union.mp
          (h_closed huv (Finset.mem_union.mpr hu) (by simp [hcv])))
      have hswap_in : Equiv.swap i₀ j (c u) = i₀ ∨ Equiv.swap i₀ j (c u) = j := by
        rcases hu with huA | huB
        · right; rw [hA_col u huA, Equiv.swap_apply_left]
        · left; rw [hB_col u huB, Equiv.swap_apply_right]
      simp only [cSwapFn, hu, hv, ↓reduceIte]
      rcases hswap_in with h0 | hj'
      · exact fun heq ↦ hv_not.1 (heq.symm.trans h0)
      · exact fun heq ↦ hv_not.2 (heq.symm.trans hj')
    · have hu_not : c u ≠ i₀ ∧ c u ≠ j := by
        constructor <;> intro hcu <;> exact hu (Finset.mem_union.mp
          (h_closed huv.symm (Finset.mem_union.mpr hv) (by simp [hcu])))
      have hswap_in : Equiv.swap i₀ j (c v) = i₀ ∨ Equiv.swap i₀ j (c v) = j := by
        rcases hv with hvA | hvB
        · right; rw [hA_col v hvA, Equiv.swap_apply_left]
        · left; rw [hB_col v hvB, Equiv.swap_apply_right]
      simp only [cSwapFn, hu, hv, ↓reduceIte]
      rcases hswap_in with h0 | hj'
      · exact fun heq ↦ hu_not.1 (heq.trans h0)
      · exact fun heq ↦ hu_not.2 (heq.trans hj')
    · simp only [cSwapFn, hu, hv, ↓reduceIte]
      exact c.valid huv
  let cSwap : G.Coloring (Fin 4) := Coloring.mk cSwapFn hcSwap_valid
  have hfib_other : ∀ k : Fin 4, k ≠ i₀ → k ≠ j →
      #{v : V | cSwap v = k} = #{v : V | c v = k} := fun k hki hkj ↦ by
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change cSwapFn v = k ↔ c v = k
    by_cases hv : v ∈ A ∨ v ∈ B
    · rcases hv with hvA | hvB
      · simp [cSwapFn, hvA, hA_col v hvA, hkj.symm, hki.symm]
      · simp [cSwapFn, hvB, hB_col v hvB, hki.symm, hkj.symm]
    · simp [cSwapFn, hv]
  have hA_sub : A ⊆ Finset.univ.filter fun v ↦ c v = i₀ :=
    fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_col v hv⟩
  have hB_sub : B ⊆ Finset.univ.filter fun v ↦ c v = j :=
    fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_col v hv⟩
  have hfib_i₀_eq : (Finset.univ.filter fun v : V ↦ cSwap v = i₀) =
      ((Finset.univ.filter fun v : V ↦ c v = i₀) \ A) ∪ B := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    change cSwapFn v = i₀ ↔ (c v = i₀ ∧ v ∉ A) ∨ v ∈ B
    by_cases hvA : v ∈ A
    · simp [cSwapFn, hvA, hA_col v hvA, hji, Finset.disjoint_left.mp hAB_disj hvA]
    · by_cases hvB : v ∈ B
      · simp [cSwapFn, hvB, hB_col v hvB]
      · simp [cSwapFn, hvA, hvB]
  have hfib_j_eq : (Finset.univ.filter fun v : V ↦ cSwap v = j) =
      ((Finset.univ.filter fun v : V ↦ c v = j) \ B) ∪ A := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    change cSwapFn v = j ↔ (c v = j ∧ v ∉ B) ∨ v ∈ A
    by_cases hvB : v ∈ B
    · simp [cSwapFn, hvB, hB_col v hvB, hji.symm, Finset.disjoint_right.mp hAB_disj hvB]
    · by_cases hvA : v ∈ A
      · simp [cSwapFn, hvA, hA_col v hvA]
      · simp [cSwapFn, hvA, hvB]
  have hdisj1 : Disjoint ((Finset.univ.filter fun v : V ↦ c v = i₀) \ A) B :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦
      hji.symm (((Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1).1).2).symm.trans (hB_col v hv2))
  have hdisj2 : Disjoint ((Finset.univ.filter fun v : V ↦ c v = j) \ B) A :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦
      hji (((Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1).1).2).symm.trans (hA_col v hv2))
  have hcard_i₀ : #{v : V | cSwap v = i₀} = #{v : V | c v = i₀} - A.card + B.card := by
    rw [hfib_i₀_eq, Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff_of_subset hA_sub]
  have hcard_j : #{v : V | cSwap v = j} = #{v : V | c v = j} - B.card + A.card := by
    rw [hfib_j_eq, Finset.card_union_of_disjoint hdisj2, Finset.card_sdiff_of_subset hB_sub]
  have hE := hc_min cSwap
  dsimp only [coloringEnergy] at hE
  rw [sum_fin_split_two hji, sum_fin_split_two hji, hcard_i₀, hcard_j] at hE
  have hrest : (∑ x ∈ (Finset.univ.erase i₀).erase j, #{v : V | cSwap v = x} ^ 2) =
      ∑ x ∈ (Finset.univ.erase i₀).erase j, #{v : V | c v = x} ^ 2 :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [hfib_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1]
  rw [hrest] at hE
  have hE2 : #{v : V | c v = i₀} ^ 2 + #{v : V | c v = j} ^ 2 ≤
      (#{v : V | c v = i₀} - A.card + B.card) ^ 2 +
        (#{v : V | c v = j} - B.card + A.card) ^ 2 := by
    omega
  have hA_le : A.card ≤ #{v : V | c v = i₀} := Finset.card_le_card hA_sub
  have hB_le : B.card ≤ #{v : V | c v = j} := Finset.card_le_card hB_sub
  zify [hA_le, hB_le] at hE2 ⊢
  nlinarith

private lemma exists_component_imbalance {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (c : G.Coloring (Fin 4))
    (hc_min : ∀ c' : G.Coloring (Fin 4), coloringEnergy c ≤ coloringEnergy c')
    {i₀ j : Fin 4} (hji : j ≠ i₀)
    (hgap : #{v : V | c v = j} + 2 ≤ #{v : V | c v = i₀}) :
    ∃ A B : Finset V,
      (∀ v ∈ A, c v = i₀) ∧
      (∀ v ∈ B, c v = j) ∧
      B.Nonempty ∧
      #{v : V | c v = i₀} + B.card ≤ A.card + #{v : V | c v = j} ∧
      (G.induce ((A ∪ B : Finset V) : Set V)).Connected := by
  classical
  let S : Set V := {v : V | c v = i₀ ∨ c v = j}
  let G_S : SimpleGraph S := G.induce S
  let A_C : G_S.ConnectedComponent → Finset V := fun C ↦
    Finset.univ.filter fun v : V ↦ c v = i₀ ∧ ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ C.supp
  let B_C : G_S.ConnectedComponent → Finset V := fun C ↦
    Finset.univ.filter fun v : V ↦ c v = j ∧ ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ C.supp
  have hsum_A : ∑ C : G_S.ConnectedComponent, (A_C C).card = #{v : V | c v = i₀} :=
    sum_connectedComponent_filter_eq c A_C (fun _ h ↦ Or.inl h)
      (fun C v ↦ by simp only [A_C, Finset.mem_filter, Finset.mem_univ, true_and])
  have hsum_B : ∑ C : G_S.ConnectedComponent, (B_C C).card = #{v : V | c v = j} :=
    sum_connectedComponent_filter_eq c B_C (fun _ h ↦ Or.inr h)
      (fun C v ↦ by simp only [B_C, Finset.mem_filter, Finset.mem_univ, true_and])
  have hcomp_diff : ∃ C : G_S.ConnectedComponent, ((B_C C).card : ℤ) < ((A_C C).card : ℤ) := by
    by_contra! hle
    have hsum_le : ∑ C : G_S.ConnectedComponent, (((A_C C).card : ℤ) - ((B_C C).card : ℤ)) ≤ 0 :=
      Finset.sum_nonpos fun C _ ↦ sub_nonpos.mpr (hle C)
    have hsum_eq : ∑ C : G_S.ConnectedComponent, (((A_C C).card : ℤ) - ((B_C C).card : ℤ)) =
        (#{v : V | c v = i₀} : ℤ) - (#{v : V | c v = j} : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsum_A, hsum_B]
    omega
  obtain ⟨C, hC_lt⟩ := hcomp_diff
  have hA_col : ∀ v ∈ A_C C, c v = i₀ := fun v hv ↦ (Finset.mem_filter.mp hv).2.1
  have hB_col : ∀ v ∈ B_C C, c v = j := fun v hv ↦ (Finset.mem_filter.mp hv).2.1
  have hmem_iff : ∀ v : V, v ∈ ((A_C C ∪ B_C C : Finset V) : Set V) ↔
      ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈ C.supp := fun v ↦ by
    simp only [Finset.mem_coe, Finset.mem_union, A_C, B_C, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hv, hsupp⟩ | ⟨_, hv, hsupp⟩) <;> exact ⟨hv, hsupp⟩
    · rintro ⟨hv, hsupp⟩
      rcases hv with hc0 | hcj
      · exact Or.inl ⟨hc0, Or.inl hc0, hsupp⟩
      · exact Or.inr ⟨hcj, Or.inr hcj, hsupp⟩
  have h_closed : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ A_C C ∪ B_C C →
      (c v = i₀ ∨ c v = j) → v ∈ A_C C ∪ B_C C := fun u v huv hu hvS ↦ by
    obtain ⟨huS, hu_supp⟩ := (hmem_iff u).mp (Finset.mem_coe.mpr hu)
    exact Finset.mem_coe.mp ((hmem_iff v).mpr
      ⟨hvS, C.mem_supp_of_adj_mem_supp hu_supp (show G_S.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from huv)⟩)
  have himb := component_swap_imbalance c hc_min hji (A_C C) (B_C C) hA_col hB_col h_closed
    (by exact_mod_cast hC_lt)
  have hconn : (G.induce ((A_C C ∪ B_C C : Finset V) : Set V)).Connected := by
    let e : C.toSimpleGraph ≃g G.induce ((A_C C ∪ B_C C : Finset V) : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, (hmem_iff x.1.1).mpr ⟨x.1.2, x.2⟩⟩
        invFun := fun y ↦
          ⟨⟨y.1, ((hmem_iff y.1).mp y.2).choose⟩, ((hmem_iff y.1).mp y.2).choose_spec⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mp C.connected_toSimpleGraph
  have hB_ne : (B_C C).Nonempty := by
    by_contra hB_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hB_emp
    have hA2 : 2 ≤ (A_C C).card := by rw [hB_emp, Finset.card_empty] at himb; omega
    obtain ⟨u, hu, v, hv, huv_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (A_C C).card)
    obtain ⟨p⟩ := hconn.preconnected ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ hu)⟩
      ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ hv)⟩
    cases p with
    | nil => exact huv_ne rfl
    | @cons _ w _ hadj _ =>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp w.2) with hwA | hwB
      · exact c.valid hadj ((hA_col u hu).trans (hA_col w.1 hwA).symm)
      · exact Finset.notMem_empty w.1 (hB_emp ▸ hwB)
  exact ⟨A_C C, B_C C, hA_col, hB_col, hB_ne, himb, hconn⟩

private lemma card_edgeSet_bipartite_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (c : G.Coloring (Fin 4)) (i₀ : Fin 4)
    (hsz_i₀ : 2 ≤ #{v : V | c v = i₀})
    (A B : {j : Fin 4 // j ≠ i₀} → Finset V)
    (hA : ∀ j v, v ∈ A j → c v = i₀)
    (hB : ∀ j v, v ∈ B j → c v = j.1)
    (hB_ne : ∀ j, (B j).Nonempty)
    (hconn : ∀ j, (G.induce ((A j ∪ B j : Finset V) : Set V)).Connected) :
    ∑ j : {j : Fin 4 // j ≠ i₀}, ((A j).card + (B j).card) + 1 ≤
      2 * (#{v : V | c v = i₀} + ∑ j : {j : Fin 4 // j ≠ i₀}, (B j).card) := by
  classical
  let J := {j : Fin 4 // j ≠ i₀}
  let F_i₀ : Finset V := Finset.univ.filter fun v ↦ c v = i₀
  let W : Finset V := F_i₀ ∪ Finset.univ.biUnion B
  have hB_disj_i₀ : ∀ j : J, Disjoint F_i₀ (B j) := fun j ↦
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦
      j.2 ((hB j v hv2).symm.trans (Finset.mem_filter.mp hv1).2)
  have hB_disj : Pairwise fun j₁ j₂ : J ↦ Disjoint (B j₁) (B j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦
      hne (Subtype.ext ((hB j₁ v hv1).symm.trans (hB j₂ v hv2)))
  have hW_disj : Disjoint F_i₀ (Finset.univ.biUnion B) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hvB⟩
      exact Finset.disjoint_left.mp (hB_disj_i₀ j) hv1 hvB
  have hW_card : W.card = #{v : V | c v = i₀} + ∑ j : J, (B j).card := by
    rw [Finset.card_union_of_disjoint hW_disj,
      Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hB_disj hne)]
  have hcardJ : Fintype.card J = 3 := by
    simp only [J, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hW_three : 3 ≤ Nat.card W := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hW_card]
    have hsum_B : 3 ≤ ∑ j : J, (B j).card := by
      calc 3 = ∑ _j : J, 1 := by simp [hcardJ]
        _ ≤ ∑ j : J, (B j).card := Finset.sum_le_sum fun j _ ↦ Finset.card_pos.mpr (hB_ne j)
    omega
  let H : SimpleGraph W :=
    { Adj := fun u v ↦ G.Adj u.1 v.1 ∧ ∃ j : J, (u.1 ∈ A j ∧ v.1 ∈ B j) ∨ (v.1 ∈ A j ∧ u.1 ∈ B j)
      symm := ⟨fun _ _ ⟨hadj, j, h⟩ ↦ ⟨hadj.symm, j, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩ }
  have hH_le : H ≤ G.induce (W : Set V) := fun _ _ hadj ↦ hadj.1
  have hH_wag : H.IsWagnerPlanar :=
    hG.of_isMinor ((IsMinor.of_le hH_le).trans (isMinor_induce G (W : Set V)))
  have hH_top : H.IsTopologicallyPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar H).mpr hH_wag
  have hH_col2 : H.Colorable 2 := by
    refine ⟨Coloring.mk (fun w : W ↦ if c w.1 = i₀ then (0 : Fin 2) else 1) ?_⟩
    rintro ⟨u, huW⟩ ⟨v, hvW⟩ ⟨_, j, ⟨huA, hvB⟩ | ⟨hvA, huB⟩⟩
    · have hu0 : c u = i₀ := hA j u huA
      have hv0 : c v ≠ i₀ := fun heq ↦ j.2 ((hB j v hvB).symm.trans heq)
      simp [hu0, hv0]
    · have hv0 : c v = i₀ := hA j v hvA
      have hu0 : c u ≠ i₀ := fun heq ↦ j.2 ((hB j u huB).symm.trans heq)
      simp [hu0, hv0]
  have hH_cf : H.CliqueFree 3 := hH_col2.cliqueFree (by decide)
  have hH_euler := hH_top.ncard_edgeSet_add_four_le_of_cliqueFree hW_three hH_cf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hW_card] at hH_euler
  let G_sub : ∀ j : J, SimpleGraph ((A j ∪ B j : Finset V) : Set V) :=
    fun j ↦ G.induce ((A j ∪ B j : Finset V) : Set V)
  have hι_mem : ∀ (j : J) (x : ((A j ∪ B j : Finset V) : Set V)), x.1 ∈ W := fun j x ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp x.2) with hxA | hxB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA j x.1 hxA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxB⟩)
  let ι : ∀ j : J, ((A j ∪ B j : Finset V) : Set V) → W := fun j x ↦ ⟨x.1, hι_mem j x⟩
  have hι_inj : ∀ j : J, Function.Injective (ι j) :=
    fun _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : W → V) h)
  let E_j : J → Finset (Sym2 W) := fun j ↦ (G_sub j).edgeFinset.image (Sym2.map (ι j))
  have hE_sub : ∀ j : J, E_j j ⊆ H.edgeFinset := by
    intro j e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with | _ x y =>
    have he₀' : s(x, y) ∈ (G_sub j).edgeSet := mem_edgeFinset.mp he₀
    have hadj_G : G.Adj x.1 y.1 := he₀'
    have hxy_AB : (x.1 ∈ A j ∧ y.1 ∈ B j) ∨ (y.1 ∈ A j ∧ x.1 ∈ B j) := by
      have hne : c x.1 ≠ c y.1 := c.valid hadj_G
      rcases Finset.mem_union.mp (Finset.mem_coe.mp x.2) with hxA | hxB <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp y.2) with hyA | hyB
      · exact False.elim (hne ((hA j x.1 hxA).trans (hA j y.1 hyA).symm))
      · exact Or.inl ⟨hxA, hyB⟩
      · exact Or.inr ⟨hyA, hxB⟩
      · exact False.elim (hne ((hB j x.1 hxB).trans (hB j y.1 hyB).symm))
    exact mem_edgeFinset.mpr (show H.Adj (ι j x) (ι j y) from ⟨hadj_G, j, hxy_AB⟩)
  have hE_disj : Pairwise fun j₁ j₂ : J ↦ Disjoint (E_j j₁) (E_j j₂) := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rcases Finset.mem_image.mp he₁ with ⟨e₁, he₁', rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨e₂, he₂', heq⟩
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    have he₁'' : s(x₁, y₁) ∈ (G_sub j₁).edgeSet := mem_edgeFinset.mp he₁'
    have hadj₁ : G.Adj x₁.1 y₁.1 := he₁''
    have hcol_neq : c x₁.1 ≠ c y₁.1 := c.valid hadj₁
    have hmem_j₁ : ∃ z ∈ s(ι j₁ x₁, ι j₁ y₁), c z.1 = j₁.1 := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp x₁.2) with hxA | hxB
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp y₁.2) with hyA | hyB
        · exact False.elim (hcol_neq ((hA j₁ x₁.1 hxA).trans (hA j₁ y₁.1 hyA).symm))
        · exact ⟨ι j₁ y₁, by simp, hB j₁ y₁.1 hyB⟩
      · exact ⟨ι j₁ x₁, by simp, hB j₁ x₁.1 hxB⟩
    obtain ⟨z, hz1, hcz⟩ := hmem_j₁
    rw [Sym2.map_mk, Sym2.map_mk] at heq
    have hz2 : z ∈ s(ι j₂ x₂, ι j₂ y₂) := by rwa [← heq] at hz1
    have hmem2 : z.1 ∈ A j₂ ∪ B j₂ := by
      rcases Sym2.mem_iff.mp hz2 with hzx | hzy
      · rw [hzx]; exact Finset.mem_coe.mp x₂.2
      · rw [hzy]; exact Finset.mem_coe.mp y₂.2
    rcases Finset.mem_union.mp hmem2 with hzA | hzB
    · exact j₁.2 (hcz.symm.trans (hA j₂ z.1 hzA))
    · exact hne (Subtype.ext (hcz.symm.trans (hB j₂ z.1 hzB)))
  have hE_sum_le : ∑ j : J, (G_sub j).edgeSet.ncard ≤ H.edgeSet.ncard := by
    have hcard_eq : ∀ j : J, (E_j j).card = (G_sub j).edgeSet.ncard := fun j ↦ by
      rw [← (G_sub j).coe_edgeFinset, Set.ncard_coe_finset]
      exact Finset.card_image_of_injective _ (Sym2.map.injective (hι_inj j))
    have hbi_sub : Finset.univ.biUnion E_j ⊆ H.edgeFinset :=
      Finset.biUnion_subset.mpr fun j _ ↦ hE_sub j
    calc ∑ j : J, (G_sub j).edgeSet.ncard = ∑ j : J, (E_j j).card := by simp_rw [hcard_eq]
      _ = (Finset.univ.biUnion E_j).card :=
          (Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hE_disj hne).symm
      _ ≤ H.edgeFinset.card := Finset.card_le_card hbi_sub
      _ = H.edgeSet.ncard := by rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  have hcomp_bound : ∀ j : J, (A j).card + (B j).card ≤ (G_sub j).edgeSet.ncard + 1 := by
    intro j
    have hdisjAB : Disjoint (A j) (B j) := Finset.disjoint_left.mpr fun v hvA hvB ↦
      j.2 ((hB j v hvB).symm.trans (hA j v hvA))
    have hcard_AB : Nat.card ((A j ∪ B j : Finset V) : Set V) = (A j).card + (B j).card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisjAB]
    have hconn_bd := (hconn j).card_vert_le_card_edgeSet_add_one
    rw [hcard_AB] at hconn_bd
    exact hconn_bd
  have hsum_AB : ∑ j : J, ((A j).card + (B j).card) ≤ H.edgeSet.ncard + 3 := by
    calc ∑ j : J, ((A j).card + (B j).card)
        ≤ ∑ j : J, ((G_sub j).edgeSet.ncard + 1) := Finset.sum_le_sum fun j _ ↦ hcomp_bound j
      _ = (∑ j : J, (G_sub j).edgeSet.ncard) + 3 := by simp [Finset.sum_add_distrib, hcardJ]
      _ ≤ H.edgeSet.ncard + 3 := Nat.add_le_add_right hE_sum_le 3
  dsimp only [J] at hH_euler hsum_AB
  omega

/-- **Balanced Four-Color Theorem** (Kawarabayashi--Yoneda--Yoneda): every finite Wagner-planar
simple graph on at least three vertices admits a proper `4`-coloring in which every color class has
cardinality strictly less than `Nat.card V / 2`. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.hasBalancedFourColoring {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) (hcard : 3 ≤ Nat.card V) : G.HasBalancedFourColoring := by
  cases nonempty_fintype V
  classical
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨c₀⟩ := PaperLib.FourColor.IsWagnerPlanar.colorable_four hG
  obtain ⟨c, _, hc_min⟩ :=
    Finset.univ.exists_min_image (fun c' : G.Coloring (Fin 4) ↦ coloringEnergy c')
      ⟨c₀, Finset.mem_univ _⟩
  by_cases hbal : c.IsStrictHalfBounded
  · exact ⟨c, hbal⟩
  · exfalso
    rw [Coloring.isStrictHalfBounded_iff_card_filter] at hbal
    push Not at hbal
    obtain ⟨i₀, hi₀⟩ := hbal
    let sz : Fin 4 → ℕ := fun i ↦ #{v : V | c v = i}
    have h_half_i₀ : Fintype.card V ≤ 2 * sz i₀ := hi₀
    have hsz_sum : ∑ i : Fin 4, sz i = Fintype.card V := by
      simpa [sz] using (Finset.card_eq_sum_card_fiberwise
        (f := fun v ↦ c v) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
    have hsz_i₀ : 2 ≤ sz i₀ := by omega
    have hsz_pos : ∀ j : Fin 4, j ≠ i₀ → 1 ≤ sz j := by
      intro j hji
      by_contra! hj0
      have hj_eq : sz j = 0 := by omega
      have hne_i₀ : (Finset.univ.filter fun v : V ↦ c v = i₀).Nonempty :=
        Finset.card_pos.mp (by dsimp [sz] at hsz_i₀; omega)
      obtain ⟨u₀, hu₀_mem⟩ := hne_i₀
      have hu₀ : c u₀ = i₀ := (Finset.mem_filter.mp hu₀_mem).2
      have hno_j : ∀ v : V, c v ≠ j := fun v hv ↦ by
        have hpos : 0 < sz j := Finset.card_pos.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        omega
      let c' : G.Coloring (Fin 4) := Coloring.mk (Function.update c u₀ j) fun {x y} hxy ↦ by
        by_cases hx : x = u₀
        · subst hx; simp only [Function.update_apply, ↓reduceIte, hxy.ne.symm]
          exact fun h ↦ hno_j y h.symm
        · by_cases hy : y = u₀
          · subst hy; simp only [Function.update_apply, hx, ↓reduceIte]
            exact fun h ↦ hno_j x h
          · simp only [Function.update_apply, hx, hy, ↓reduceIte]
            exact c.valid hxy
      have hlt := coloringEnergy_update_single_lt c hu₀
        (by change sz j + 2 ≤ sz i₀; omega)
      have hmin := hc_min c' (Finset.mem_univ c')
      change coloringEnergy c ≤ coloringEnergy (Function.update c u₀ j) at hmin
      omega
    have hsz_gap : ∀ j : Fin 4, j ≠ i₀ → sz j + 2 ≤ sz i₀ := by
      intro j hji
      have hsplit : sz i₀ + (sz j + ∑ k ∈ (Finset.univ.erase i₀).erase j, sz k) =
          Fintype.card V := by
        rw [← hsz_sum, ← Finset.add_sum_erase Finset.univ sz (Finset.mem_univ i₀),
          ← Finset.add_sum_erase (Finset.univ.erase i₀) sz
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
      have hother : 2 ≤ ∑ k ∈ (Finset.univ.erase i₀).erase j, sz k := by
        have hcard_er : ((Finset.univ.erase i₀).erase j).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        calc 2 = ∑ _k ∈ (Finset.univ.erase i₀).erase j, 1 := by simp [hcard_er]
          _ ≤ ∑ k ∈ (Finset.univ.erase i₀).erase j, sz k := Finset.sum_le_sum fun k hk ↦
              hsz_pos k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      omega
    let J := {j : Fin 4 // j ≠ i₀}
    have hcardJ : Fintype.card J = 3 := by
      simp only [J, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    have hex_j : ∀ j : J, ∃ A B : Finset V,
        (∀ v ∈ A, c v = i₀) ∧ (∀ v ∈ B, c v = j.1) ∧ B.Nonempty ∧
          sz i₀ + B.card ≤ A.card + sz j.1 ∧
          (G.induce ((A ∪ B : Finset V) : Set V)).Connected :=
      fun j ↦ exists_component_imbalance c (fun c' ↦ hc_min c' (Finset.mem_univ c')) j.2
        (hsz_gap j.1 j.2)
    let A : J → Finset V := fun j ↦ (hex_j j).choose
    let B : J → Finset V := fun j ↦ (hex_j j).choose_spec.choose
    have hA : ∀ j v, v ∈ A j → c v = i₀ := fun j ↦ (hex_j j).choose_spec.choose_spec.1
    have hB : ∀ j v, v ∈ B j → c v = j.1 := fun j ↦ (hex_j j).choose_spec.choose_spec.2.1
    have hB_ne : ∀ j, (B j).Nonempty := fun j ↦ (hex_j j).choose_spec.choose_spec.2.2.1
    have himb : ∀ j, sz i₀ + (B j).card ≤ (A j).card + sz j.1 :=
      fun j ↦ (hex_j j).choose_spec.choose_spec.2.2.2.1
    have hconn : ∀ j, (G.induce ((A j ∪ B j : Finset V) : Set V)).Connected :=
      fun j ↦ (hex_j j).choose_spec.choose_spec.2.2.2.2
    have hbip := card_edgeSet_bipartite_ge hG c i₀ hsz_i₀ A B hA hB hB_ne hconn
    change ∑ j : J, ((A j).card + (B j).card) + 1 ≤
      2 * (sz i₀ + ∑ j : J, (B j).card) at hbip
    have hsum_imb :
        3 * sz i₀ + 2 * ∑ j : J, (B j).card ≤
          ∑ j : J, ((A j).card + (B j).card) + ∑ j : J, sz j.1 := by
      have hle_j : ∀ j : J, sz i₀ + 2 * (B j).card ≤ ((A j).card + (B j).card) + sz j.1 :=
        fun j ↦ by have := himb j; omega
      calc 3 * sz i₀ + 2 * ∑ j : J, (B j).card
          = ∑ j : J, (sz i₀ + 2 * (B j).card) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum, hcardJ]
        _ ≤ ∑ j : J, (((A j).card + (B j).card) + sz j.1) :=
              Finset.sum_le_sum fun j _ ↦ hle_j j
        _ = ∑ j : J, ((A j).card + (B j).card) + ∑ j : J, sz j.1 := Finset.sum_add_distrib
    have hsum_other : sz i₀ + ∑ j : J, sz j.1 = Fintype.card V := by
      have h1 : (∑ j : J, sz j.1) = ∑ j ∈ Finset.univ.erase i₀, sz j := by
        rw [← Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp)]
      rw [h1, Finset.add_sum_erase Finset.univ sz (Finset.mem_univ i₀)]
      exact hsz_sum
    omega

/-- **Balanced Four-Color Theorem (Sorted Explicit Form)**: every finite Wagner-planar simple
graph `G` on `3 ≤ Fintype.card V` vertices admits a proper `4`-coloring `c : G.Coloring (Fin 4)`
with antitone color-class cardinalities (`#{v | c v = 0} ≥ #{v | c v = 1} ≥ #{v | c v = 2} ≥
#{v | c v = 3}`) whose largest color class satisfies `2 * #{v | c v = 0} < Fintype.card V`,
`#{v | c v = 0} ≤ (Fintype.card V - 1) / 2`,
`#{v | c v = 0} ≤ ⌈((Fintype.card V : ℝ) - 2) / 2⌉₊`, and
`(#{v | c v = 0} : ℝ) < (Fintype.card V : ℝ) / 2`. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.exists_balanced_coloring_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) (hcard : 3 ≤ Fintype.card V) :
    ∃ c : G.Coloring (Fin 4),
      Antitone (fun i : Fin 4 ↦ #{v : V | c v = i}) ∧
        2 * #{v : V | c v = 0} < Fintype.card V ∧
        #{v : V | c v = 0} ≤ (Fintype.card V - 1) / 2 ∧
        #{v : V | c v = 0} ≤ ⌈((Fintype.card V : ℝ) - 2) / 2⌉₊ ∧
        (#{v : V | c v = 0} : ℝ) < (Fintype.card V : ℝ) / 2 := by
  classical
  obtain ⟨c₀, hc₀⟩ := hG.hasBalancedFourColoring (by rwa [Nat.card_eq_fintype_card])
  obtain ⟨c, hant, heqv⟩ := c₀.exists_antitone_card_reindex
  have hc : c.IsStrictHalfBounded := heqv.mpr hc₀
  have h1 := (Coloring.isStrictHalfBounded_iff_card_filter.mp hc) 0
  have h2 := (Coloring.isStrictHalfBounded_iff_le_div_two
    (by rw [Nat.card_eq_fintype_card]; omega)).mp hc 0
  have h3 := (Coloring.isStrictHalfBounded_iff_le_ceil_sub_two_div_two
    (by rw [Nat.card_eq_fintype_card]; omega)).mp hc 0
  have h4 := (Coloring.isStrictHalfBounded_iff_real_lt.mp hc) 0
  have hcard0 : ({v : V | c v = 0} : Set V).ncard = #{v : V | c v = 0} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [hcard0, Nat.card_eq_fintype_card] at h2 h3 h4
  exact ⟨c, hant, h1, h2, h3, h4⟩

/-- Every finite topologically planar simple graph on at least three vertices admits a balanced
`4`-coloring. -/
@[megatheorem_corollary]
theorem IsTopologicallyPlanar.hasBalancedFourColoring {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hcard : 3 ≤ Nat.card V) : G.HasBalancedFourColoring :=
  ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG).hasBalancedFourColoring hcard

/-- Every finite Kuratowski-planar simple graph on at least three vertices admits a balanced
`4`-coloring. -/
@[megatheorem_corollary]
theorem IsKuratowskiPlanar.hasBalancedFourColoring {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsKuratowskiPlanar) (hcard : 3 ≤ Nat.card V) : G.HasBalancedFourColoring :=
  hG.isWagnerPlanar.hasBalancedFourColoring hcard

/-- Every finite straight-line planar simple graph on at least three vertices admits a balanced
`4`-coloring. -/
@[megatheorem_corollary]
theorem IsStraightLinePlanar.hasBalancedFourColoring {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) (hcard : 3 ≤ Nat.card V) : G.HasBalancedFourColoring :=
  hG.isTopologicallyPlanar.hasBalancedFourColoring hcard

/-- Every finite map-planar simple graph on at least three vertices admits a balanced
`4`-coloring. -/
@[megatheorem_corollary]
theorem IsMapPlanar.hasBalancedFourColoring {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsMapPlanar) (hcard : 3 ≤ Nat.card V) : G.HasBalancedFourColoring :=
  hG.isWagnerPlanar.hasBalancedFourColoring hcard

/-- Every finite connected simple graph on at least three vertices admitting a `PlanarRotation`
has a balanced `4`-coloring. -/
@[megatheorem_corollary]
theorem PlanarRotation.hasBalancedFourColoring {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) :
    G.HasBalancedFourColoring := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  exact (P.isWagnerPlanar hconn ⟨⟨(u, v), hadj⟩⟩).hasBalancedFourColoring
    (by rwa [Nat.card_eq_fintype_card])

end BalancedFourColorTheorem

end SimpleGraph
