module

public import PaperLib.Combinatorics.GeneralPosition.LowerNumber
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# General Position and Lower General Position Numbers of Kneser Graphs $K(n, 2)$

This module characterizes shortest-path distances, general position sets, maximal general position
sets, the lower general position number $\mathrm{gp}^{-}(K(n, 2))$, and the general position
number $\mathrm{gp}(K(n, 2))$ for Kneser graphs `kneserGraph V 2` on finite types $V$ with
$|V| \ge 3$:

1. **Canonical general position families (`SimpleGraph.kneserGraphTwoStar`,
   `SimpleGraph.kneserGraphTwoFourSubset`)**:
   star families $\{s \mid x \in s\}$ of cardinality $|V| - 1$ and $4$-subset families
   $\{s \mid s \subseteq F\}$ ($|F| = 4$) of cardinality $6$.
2. **Distances and small-$|V|$ degeneracy**:
   for $|V| = 3$, `kneserGraph V 2 = ⊥`; for $|V| = 4$, every connected component of
   `kneserGraph V 2` has at most $2$ vertices (no path has length $\ge 2$), so every vertex subset
   is a general position set; for $|V| \ge 5$, distinct vertices $s \ne t$ lie at distance $1$ when
   disjoint and $2$ otherwise.
3. **Classification of general position and maximal general position sets (`5 ≤ Fintype.card V`)**:
   a subset $S$ is a general position set of `kneserGraph V 2` iff it is a clique (pairwise
   disjoint $2$-subsets), contained in a star `kneserGraphTwoStar x`, or contained in a $4$-subset
   family `kneserGraphTwoFourSubset F` ($|F| = 4$); maximal general position sets are exactly
   maximum cliques of size $\lfloor |V|/2 \rfloor$ (when $|V| \ge 6$), full stars, and full
   $4$-subset families.
4. **Exact formulas (`3 ≤ Fintype.card V`)**:
   exact piecewise values of `(kneserGraph V 2).lowerGeneralPositionNumber` (Di Stefano et al.,
   *Discuss. Math. Graph Theory* 44, 2024, Thm. 13) and `(kneserGraph V 2).generalPositionNumber`
   (including Ghorbani et al., 2021, for $|V| \ge 7$).
5. **Concrete witnesses**:
   explicit evaluations on `Fin 3`, `Fin 4`, `Fin 5`, `Fin 6`, `Fin 7`, `Fin 8`, and `Fin 12`,
   together with a maximal general position star witness separating $\mathrm{gp}^{-}$ from
   $\mathrm{gp}$ on `kneserGraph (Fin 5) 2`.

## Main declarations

- **Families**: `SimpleGraph.kneserGraphTwoStar`, `SimpleGraph.kneserGraphTwoStar_def`,
  `SimpleGraph.mem_kneserGraphTwoStar`, `SimpleGraph.ncard_kneserGraphTwoStar`,
  `SimpleGraph.kneserGraphTwoFourSubset`, `SimpleGraph.kneserGraphTwoFourSubset_def`,
  `SimpleGraph.mem_kneserGraphTwoFourSubset`, `SimpleGraph.ncard_kneserGraphTwoFourSubset`.
- **Distances & degeneracy**: `SimpleGraph.kneserGraph.reachable_two_iff_eq_or_adj`,
  `SimpleGraph.kneserGraph.isGeneralPositionSet_two_of_card_eq_three`,
  `SimpleGraph.kneserGraph.isGeneralPositionSet_two_of_card_eq_four`,
  `SimpleGraph.kneserGraph.edist_eq_two_of_not_disjoint`,
  `SimpleGraph.kneserGraph.edist_eq_one_or_two`,
  `SimpleGraph.kneserGraph.dist_eq_one_or_two`.
- **Classifications**: `SimpleGraph.kneserGraph.isGeneralPositionSet_two_iff`,
  `SimpleGraph.kneserGraph.isMaximalGeneralPositionSet_two_iff`.
- **Exact formulas**: `SimpleGraph.lowerGeneralPositionNumber_kneserGraph_two`,
  `SimpleGraph.generalPositionNumber_kneserGraph_two`.
- **Witnesses**: `SimpleGraph.lowerGeneralPositionNumber_kneserGraph_fin_three_two`,
  `SimpleGraph.generalPositionNumber_kneserGraph_fin_three_two`,
  `SimpleGraph.lowerGeneralPositionNumber_kneserGraph_fin_four_two`,
  `SimpleGraph.generalPositionNumber_kneserGraph_fin_four_two`,
  `SimpleGraph.lowerGeneralPositionNumber_kneserGraph_fin_five_two`,
  `SimpleGraph.generalPositionNumber_kneserGraph_fin_five_two`,
  `SimpleGraph.isMaximalGeneralPositionSet_kneserGraphTwoStar_fin_five`,
  `SimpleGraph.lowerGeneralPositionNumber_kneserGraph_fin_six_two`,
  `SimpleGraph.generalPositionNumber_kneserGraph_fin_six_two`,
  `SimpleGraph.lowerGeneralPositionNumber_kneserGraph_fin_seven_two`,
  `SimpleGraph.generalPositionNumber_kneserGraph_fin_seven_two`,
  `SimpleGraph.lowerGeneralPositionNumber_kneserGraph_fin_eight_two`,
  `SimpleGraph.generalPositionNumber_kneserGraph_fin_eight_two`,
  `SimpleGraph.lowerGeneralPositionNumber_kneserGraph_fin_twelve_two`,
  `SimpleGraph.generalPositionNumber_kneserGraph_fin_twelve_two`.
-/

public section

open Function

namespace SimpleGraph

/-! ### 1. Star and Four-Subset Families in `kneserGraph V 2` -/

section KneserTwoFamilies

variable {V : Type*}

/-- The star family centered at `x : V` in `kneserGraph V 2`: the set of all `2`-element subsets
of `V` containing `x`. -/
def kneserGraphTwoStar (x : V) : Set {s : Finset V // s.card = 2} :=
  {s | x ∈ s.1}

/-- Definitional expansion of `SimpleGraph.kneserGraphTwoStar`. -/
lemma kneserGraphTwoStar_def (x : V) :
    kneserGraphTwoStar x = {s : {s : Finset V // s.card = 2} | x ∈ s.1} := by
  rfl

/-- Membership characterization for `SimpleGraph.kneserGraphTwoStar`. -/
@[simp, grind =]
theorem mem_kneserGraphTwoStar {x : V} {s : {s : Finset V // s.card = 2}} :
    s ∈ kneserGraphTwoStar x ↔ x ∈ s.1 := by
  rw [kneserGraphTwoStar_def]; rfl

/-- For any finite type `V` and `x : V`, `kneserGraphTwoStar x` has cardinality
`Fintype.card V - 1`. -/
theorem ncard_kneserGraphTwoStar [Fintype V] (x : V) :
    (kneserGraphTwoStar x).ncard = Fintype.card V - 1 := by
  classical
  let e : (kneserGraphTwoStar x : Set {s : Finset V // s.card = 2}) ≃ Finset.univ.erase x :=
    { toFun := fun s ↦
        have hxs : x ∈ s.1.1 := mem_kneserGraphTwoStar.mp s.2
        have hcard : (s.1.1.erase x).card = 1 := by
          rw [Finset.card_erase_of_mem hxs, s.1.2]
        let y := (Finset.card_eq_one.mp hcard).choose
        have hy : s.1.1.erase x = {y} := (Finset.card_eq_one.mp hcard).choose_spec
        ⟨y, Finset.mem_erase.mpr ⟨fun heq ↦ by
          have hmem : y ∈ s.1.1.erase x := hy ▸ Finset.mem_singleton_self y
          exact (Finset.mem_erase.mp hmem).1 heq, Finset.mem_univ y⟩⟩
      invFun := fun y ↦
        have hyx : y.1 ≠ x := (Finset.mem_erase.mp y.2).1
        ⟨⟨{x, y.1}, Finset.card_pair hyx.symm⟩, mem_kneserGraphTwoStar.mpr (by simp)⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hxs : x ∈ s.1.1 := mem_kneserGraphTwoStar.mp s.2
        have hcard : (s.1.1.erase x).card = 1 := by
          rw [Finset.card_erase_of_mem hxs, s.1.2]
        have hy := (Finset.card_eq_one.mp hcard).choose_spec
        change insert x {(Finset.card_eq_one.mp hcard).choose} = s.1.1
        rw [← hy, Finset.insert_erase hxs]
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hyx : y.1 ≠ x := (Finset.mem_erase.mp y.2).1
        have hcard : (({x, y.1} : Finset V).erase x).card = 1 := by
          rw [Finset.card_erase_of_mem (by simp), Finset.card_pair hyx.symm]
        have hy := (Finset.card_eq_one.mp hcard).choose_spec
        have h1 : ({x, y.1} : Finset V).erase x = {y.1} := by
          ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hzx, hz⟩ ↦ hz.resolve_left hzx, fun hz ↦ ⟨hz ▸ hyx, Or.inr hz⟩⟩
        exact Finset.singleton_injective (hy.symm.trans h1) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

/-- The `4`-subset family in `kneserGraph V 2` determined by `F : Finset V`: all `2`-element
subsets of `V` contained in `F`. -/
def kneserGraphTwoFourSubset (F : Finset V) : Set {s : Finset V // s.card = 2} :=
  {s | s.1 ⊆ F}

/-- Definitional expansion of `SimpleGraph.kneserGraphTwoFourSubset`. -/
lemma kneserGraphTwoFourSubset_def (F : Finset V) :
    kneserGraphTwoFourSubset F = {s : {s : Finset V // s.card = 2} | s.1 ⊆ F} := by
  rfl

/-- Membership characterization for `SimpleGraph.kneserGraphTwoFourSubset`. -/
@[simp, grind =]
theorem mem_kneserGraphTwoFourSubset {F : Finset V} {s : {s : Finset V // s.card = 2}} :
    s ∈ kneserGraphTwoFourSubset F ↔ s.1 ⊆ F := by
  rw [kneserGraphTwoFourSubset_def]; rfl

/-- For any `F : Finset V` of cardinality `4`, `kneserGraphTwoFourSubset F` has cardinality `6`. -/
theorem ncard_kneserGraphTwoFourSubset {F : Finset V} (hF : F.card = 4) :
    (kneserGraphTwoFourSubset F).ncard = 6 := by
  classical
  let e : (kneserGraphTwoFourSubset F : Set {s : Finset V // s.card = 2}) ≃ F.powersetCard 2 :=
    { toFun := fun s ↦ ⟨s.1.1, Finset.mem_powersetCard.mpr
        ⟨mem_kneserGraphTwoFourSubset.mp s.2, s.1.2⟩⟩
      invFun := fun u ↦ ⟨⟨u.1, (Finset.mem_powersetCard.mp u.2).2⟩,
        mem_kneserGraphTwoFourSubset.mpr (Finset.mem_powersetCard.mp u.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, hF]
  decide

end KneserTwoFamilies

/-! ### 2. Small-$|V|$ Degeneracy and Distances in `kneserGraph V 2` -/

section KneserTwoDistances

variable {V : Type*}

private lemma kneserGraph_two_path_length_le_one [Fintype V] (h4 : Fintype.card V = 4)
    {u v : {s : Finset V // s.card = 2}} {p : (kneserGraph V 2).Walk u v} (hp : p.IsPath) :
    p.length ≤ 1 := by
  classical
  match p with
  | .nil => simp
  | .cons _ .nil => simp
  | .cons (v := w) hadj₁ (.cons (v := z) hadj₂ r) =>
    exfalso
    have hd₁ : Disjoint u.1 w.1 := (kneserGraph_adj_iff_disjoint (by omega) u w).mp hadj₁
    have hd₂ : Disjoint w.1 z.1 := (kneserGraph_adj_iff_disjoint (by omega) w z).mp hadj₂
    have hu_sub : u.1 ⊆ Finset.univ \ w.1 :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd₁⟩
    have hz_sub : z.1 ⊆ Finset.univ \ w.1 :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd₂.symm⟩
    have hcard_sdiff : (Finset.univ \ w.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h4, w.2]
    have hu_eq : u.1 = Finset.univ \ w.1 :=
      Finset.eq_of_subset_of_card_le hu_sub (by rw [hcard_sdiff, u.2])
    have hz_eq : z.1 = Finset.univ \ w.1 :=
      Finset.eq_of_subset_of_card_le hz_sub (by rw [hcard_sdiff, z.2])
    have huz : u = z := Subtype.ext (hu_eq.trans hz_eq.symm)
    subst huz
    exact hp.start_notMem_tail_support
      (by simp [Walk.support_cons, Walk.start_mem_support r])

/-- When `Fintype.card V = 4`, every connected component of `kneserGraph V 2` has size at most
`2`: two vertices are reachable iff they are equal or adjacent. -/
theorem kneserGraph.reachable_two_iff_eq_or_adj [Fintype V] (h4 : Fintype.card V = 4)
    (s t : {s : Finset V // s.card = 2}) :
    (kneserGraph V 2).Reachable s t ↔ s = t ∨ (kneserGraph V 2).Adj s t := by
  refine ⟨fun hr ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ Reachable.refl s) Adj.reachable⟩
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hlen := kneserGraph_two_path_length_le_one h4 hp
  cases p with
  | nil => exact Or.inl rfl
  | cons hadj q =>
    cases q with
    | nil => exact Or.inr hadj
    | cons _ _ => simp at hlen

/-- When `Fintype.card V = 3`, every vertex subset is a general position set of
`kneserGraph V 2` (since `kneserGraph V 2 = ⊥`). -/
theorem kneserGraph.isGeneralPositionSet_two_of_card_eq_three [Fintype V] (h3 : Fintype.card V = 3)
    (S : Set {s : Finset V // s.card = 2}) :
    (kneserGraph V 2).IsGeneralPositionSet S := by
  have hbot : kneserGraph V 2 = ⊥ := kneserGraph_eq_bot_of_card_lt_two_mul (by omega)
  rw [hbot, isGeneralPositionSet_iff]
  intro u v _ _ p _ _ x hx _
  cases p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; exact Or.inl hx
  | cons hadj _ => exact False.elim ((bot_adj _ _).mp hadj)

/-- When `Fintype.card V = 4`, every vertex subset is a general position set of `kneserGraph V 2`
(since no path has length at least `2`). -/
theorem kneserGraph.isGeneralPositionSet_two_of_card_eq_four [Fintype V] (h4 : Fintype.card V = 4)
    (S : Set {s : Finset V // s.card = 2}) :
    (kneserGraph V 2).IsGeneralPositionSet S := by
  rw [isGeneralPositionSet_iff]
  intro u v _ _ p hp _ x hx _
  have hlen := kneserGraph_two_path_length_le_one h4 hp
  cases p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; exact Or.inl hx
  | cons _ q =>
    cases q with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      exact hx
    | cons _ _ => simp at hlen

private lemma exists_two_subset_disjoint [Fintype V] {U : Finset V}
    (hU : U.card + 2 ≤ Fintype.card V) :
    ∃ s : {s : Finset V // s.card = 2}, Disjoint s.1 U := by
  classical
  have hsdiff : 2 ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hsdiff
  exact ⟨⟨A, hAcard⟩, (Finset.subset_sdiff.mp hAsub).2⟩

/-- When `5 ≤ Fintype.card V`, any two distinct non-disjoint `2`-subsets lie at extended distance
`2` in `kneserGraph V 2`. -/
theorem kneserGraph.edist_eq_two_of_not_disjoint [Fintype V] (h5 : 5 ≤ Fintype.card V)
    {s t : {s : Finset V // s.card = 2}} (hst : s ≠ t) (hnd : ¬ Disjoint s.1 t.1) :
    (kneserGraph V 2).edist s t = 2 := by
  classical
  refine edist_eq_two_iff.mpr ⟨hst, fun hadj ↦ hnd hadj.2, ?_⟩
  have hinter : 1 ≤ (s.1 ∩ t.1).card :=
    Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
  have hunion : (s.1 ∪ t.1).card + 2 ≤ Fintype.card V := by
    have hci := Finset.card_union_add_card_inter s.1 t.1
    rw [s.2, t.2] at hci
    omega
  obtain ⟨w, hw⟩ := exists_two_subset_disjoint hunion
  have hws : Disjoint s.1 w.1 := (Finset.disjoint_union_right.mp hw).1.symm
  have hwt : Disjoint t.1 w.1 := (Finset.disjoint_union_right.mp hw).2.symm
  exact ⟨w, (kneserGraph_adj_iff_disjoint (by omega) s w).mpr hws,
    (kneserGraph_adj_iff_disjoint (by omega) t w).mpr hwt⟩

/-- When `5 ≤ Fintype.card V`, distinct vertices `s ≠ t` in `kneserGraph V 2` have extended
distance `1` if disjoint and `2` otherwise. -/
theorem kneserGraph.edist_eq_one_or_two [Fintype V] [DecidableEq V] (h5 : 5 ≤ Fintype.card V)
    {s t : {s : Finset V // s.card = 2}} (hst : s ≠ t) :
    (kneserGraph V 2).edist s t = if Disjoint s.1 t.1 then 1 else 2 := by
  split_ifs with hdisj
  · exact edist_eq_one_iff_adj.mpr ((kneserGraph_adj_iff_disjoint (by omega) s t).mpr hdisj)
  · exact kneserGraph.edist_eq_two_of_not_disjoint h5 hst hdisj

/-- Natural-number distance version of `SimpleGraph.kneserGraph.edist_eq_one_or_two`. -/
theorem kneserGraph.dist_eq_one_or_two [Fintype V] [DecidableEq V] (h5 : 5 ≤ Fintype.card V)
    {s t : {s : Finset V // s.card = 2}} (hst : s ≠ t) :
    (kneserGraph V 2).dist s t = if Disjoint s.1 t.1 then 1 else 2 := by
  have hed := kneserGraph.edist_eq_one_or_two h5 hst
  rw [dist, hed]
  split_ifs <;> rfl

end KneserTwoDistances

/-! ### 3. Classification of General Position and Maximal General Position Sets -/

section KneserTwoClassification

variable {V : Type*}

private lemma isGeneralPositionSet_pairwise_disjoint {S : Set {s : Finset V // s.card = 2}}
    (hpw : S.Pairwise (Disjoint on Subtype.val)) :
    (kneserGraph V 2).IsGeneralPositionSet S := by
  rw [isGeneralPositionSet_iff]
  intro u v hu hv
  rcases eq_or_ne u v with rfl | huv
  · exact (kneserGraph V 2).isPositionable_self S u
  · exact ((kneserGraph_adj_iff_disjoint (by omega) u v).mpr (hpw hu hv huv)).isPositionable S

private lemma isGeneralPositionSet_kneserGraphTwoStar [Fintype V] (h5 : 5 ≤ Fintype.card V)
    (x : V) : (kneserGraph V 2).IsGeneralPositionSet (kneserGraphTwoStar x) := by
  rw [isGeneralPositionSet_iff]
  intro u v hu hv
  rw [mem_kneserGraphTwoStar] at hu hv
  rcases eq_or_ne u v with rfl | huv
  · exact (kneserGraph V 2).isPositionable_self _ u
  · have hnd : ¬ Disjoint u.1 v.1 := fun hdisj ↦
      Finset.disjoint_left.mp hdisj hu hv
    have hed : (kneserGraph V 2).edist u v = 2 :=
      kneserGraph.edist_eq_two_of_not_disjoint h5 huv hnd
    rw [isPositionable_iff_walk]
    intro p hlen z hzmem hzstar
    rw [mem_kneserGraphTwoStar] at hzstar
    have hlen2 : p.length = 2 := Nat.cast_injective (hlen.trans hed)
    match p with
    | .nil | .cons _ .nil => simp at hlen2
    | .cons hadj₁ (.cons _ .nil) =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hzmem
      rcases hzmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hzstar (Finset.disjoint_left.mp hadj₁.2 hu)
      · exact Or.inr rfl
    | .cons _ (.cons _ (.cons _ _)) => simp at hlen2

private lemma isGeneralPositionSet_kneserGraphTwoFourSubset [Fintype V]
    (h5 : 5 ≤ Fintype.card V) {F : Finset V} (hF : F.card = 4) :
    (kneserGraph V 2).IsGeneralPositionSet (kneserGraphTwoFourSubset F) := by
  classical
  rw [isGeneralPositionSet_iff]
  intro u v hu hv
  rw [mem_kneserGraphTwoFourSubset] at hu hv
  rcases eq_or_ne u v with rfl | huv
  · exact (kneserGraph V 2).isPositionable_self _ u
  · by_cases hdisj : Disjoint u.1 v.1
    · exact ((kneserGraph_adj_iff_disjoint (by omega) u v).mpr hdisj).isPositionable _
    · have hed : (kneserGraph V 2).edist u v = 2 :=
        kneserGraph.edist_eq_two_of_not_disjoint h5 huv hdisj
      rw [isPositionable_iff_walk]
      intro p hlen z hzmem hzF
      rw [mem_kneserGraphTwoFourSubset] at hzF
      have hlen2 : p.length = 2 := Nat.cast_injective (hlen.trans hed)
      match p with
      | .nil | .cons _ .nil => simp at hlen2
      | .cons hadj₁ (.cons hadj₂ .nil) =>
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hzmem
        rcases hzmem with rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso
          have hcard_sdiff : (F \ z.1).card = 2 := by
            rw [Finset.card_sdiff_of_subset hzF, hF, z.2]
          have hu_eq : u.1 = F \ z.1 := Finset.eq_of_subset_of_card_le
            (Finset.subset_sdiff.mpr ⟨hu, hadj₁.2⟩) (by rw [hcard_sdiff, u.2])
          have hv_eq : v.1 = F \ z.1 := Finset.eq_of_subset_of_card_le
            (Finset.subset_sdiff.mpr ⟨hv, hadj₂.2.symm⟩) (by rw [hcard_sdiff, v.2])
          exact huv (Subtype.ext (hu_eq.trans hv_eq.symm))
        · exact Or.inr rfl
      | .cons _ (.cons _ (.cons _ _)) => simp at hlen2

private lemma not_disjoint_of_isGeneralPositionSet [Fintype V] (h5 : 5 ≤ Fintype.card V)
    {S : Set {s : Finset V // s.card = 2}} (hS : (kneserGraph V 2).IsGeneralPositionSet S)
    {a b c : {s : Finset V // s.card = 2}} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hnd : ¬ Disjoint a.1 b.1) :
    ¬ (Disjoint a.1 c.1 ∧ Disjoint b.1 c.1) := by
  rintro ⟨hac, hbc⟩
  have hadj₁ : (kneserGraph V 2).Adj a c := (kneserGraph_adj_iff_disjoint (by omega) a c).mpr hac
  have hadj₂ : (kneserGraph V 2).Adj c b :=
    (kneserGraph_adj_iff_disjoint (by omega) c b).mpr hbc.symm
  let p : (kneserGraph V 2).Walk a b := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
  have hp : p.IsPath := by
    refine (Walk.cons_isPath_iff hadj₁ _).mpr ⟨Walk.IsPath.of_adj hadj₂, ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact hadj₁.ne rfl
    · exact hab rfl
  have hed : (kneserGraph V 2).edist a b = 2 :=
    kneserGraph.edist_eq_two_of_not_disjoint h5 hab hnd
  have hlen : (p.length : ℕ∞) = (kneserGraph V 2).edist a b := by simp [p, hed]
  rcases hS ha hb p hp hlen c (by simp [p]) hc with rfl | rfl
  · exact hadj₁.ne rfl
  · exact hadj₂.ne rfl

private lemma exists_pair_repr_of_mem [DecidableEq V] {s : Finset V} (hs : s.card = 2) {x : V}
    (hx : x ∈ s) : ∃ y : V, y ≠ x ∧ s = {x, y} := by
  have hcard : (s.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hs]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hyx : y ≠ x := by
    intro heq
    have hmem : y ∈ s.erase x := hy ▸ Finset.mem_singleton_self y
    exact (Finset.mem_erase.mp hmem).1 heq
  refine ⟨y, hyx, ?_⟩
  rw [← hy, Finset.insert_erase hx]

private lemma exists_triple_of_ne_of_not_disjoint [DecidableEq V]
    {u v : {s : Finset V // s.card = 2}} (huv : u ≠ v) (hnd : ¬ Disjoint u.1 v.1) :
    ∃ x a b : V, x ≠ a ∧ x ≠ b ∧ a ≠ b ∧ u.1 = {x, a} ∧ v.1 = {x, b} := by
  obtain ⟨x, hx⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hnd
  rw [Finset.mem_inter] at hx
  obtain ⟨a, hax, hua⟩ := exists_pair_repr_of_mem u.2 hx.1
  obtain ⟨b, hbx, hvb⟩ := exists_pair_repr_of_mem v.2 hx.2
  have hab : a ≠ b := fun heq ↦ huv (Subtype.ext (hua.trans (heq ▸ hvb.symm)))
  exact ⟨x, a, b, hax.symm, hbx.symm, hab, hua, hvb⟩

private lemma disjoint_pair_pair_of_ne [DecidableEq V] {p q r s : V}
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    Disjoint ({p, q} : Finset V) {r, s} := by
  refine Finset.disjoint_left.mpr fun t htp htr ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at htp htr
  rcases htp with rfl | rfl <;> rcases htr with rfl | rfl
  · exact hpr rfl
  · exact hps rfl
  · exact hqr rfl
  · exact hqs rfl

private lemma mem_triple_of_not_disjoint_pairs [DecidableEq V] {x a b d y : V}
    (hdx : d ≠ x) (hda : d ≠ a) (hdb : d ≠ b)
    (hnot : ¬ (Disjoint ({x, a} : Finset V) {d, y} ∧ Disjoint ({x, b} : Finset V) {d, y})) :
    y = x ∨ y = a ∨ y = b := by
  by_contra hy
  have hyx : y ≠ x := fun h ↦ hy (Or.inl h)
  have hya : y ≠ a := fun h ↦ hy (Or.inr (Or.inl h))
  have hyb : y ≠ b := fun h ↦ hy (Or.inr (Or.inr h))
  exact hnot ⟨disjoint_pair_pair_of_ne hdx.symm hyx.symm hda.symm hya.symm,
    disjoint_pair_pair_of_ne hdx.symm hyx.symm hdb.symm hyb.symm⟩

private lemma ne_and_not_disjoint_of_mem {u v : {s : Finset V // s.card = 2}} {x y : V}
    (hx : x ∈ u.1) (hxv : x ∈ v.1) (hy : y ∈ u.1) (hyv : y ∉ v.1) :
    u ≠ v ∧ ¬ Disjoint u.1 v.1 :=
  ⟨fun heq ↦ hyv (heq ▸ hy), fun hd ↦ Finset.disjoint_left.mp hd hx hxv⟩

private lemma ne_and_not_disjoint_of_mem_right {u v : {s : Finset V // s.card = 2}} {x y : V}
    (hx : x ∈ u.1) (hxv : x ∈ v.1) (hy : y ∈ v.1) (hyu : y ∉ u.1) :
    u ≠ v ∧ ¬ Disjoint u.1 v.1 :=
  ⟨fun heq ↦ hyu (heq.symm ▸ hy), fun hd ↦ Finset.disjoint_left.mp hd hx hxv⟩

private lemma card_triple_eq_three [DecidableEq V] {x a b : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) : ({x, a, b} : Finset V).card = 3 := by
  have h1 : x ∉ ({a, b} : Finset V) := by simp [hxa, hxb]
  have h2 : a ∉ ({b} : Finset V) := by simp [hab]
  simp [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]

private lemma four_subset_of_triangle_and_leaf [Fintype V] [DecidableEq V]
    (h5 : 5 ≤ Fintype.card V) {S : Set {s : Finset V // s.card = 2}}
    (hS : (kneserGraph V 2).IsGeneralPositionSet S)
    {u v w : {s : Finset V // s.card = 2}} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    {x a b c : V} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu_eq : u.1 = {x, a}) (hv_eq : v.1 = {x, b}) (hw_eq : w.1 = {a, c}) :
    ∃ F : Finset V, F.card = 4 ∧ S ⊆ kneserGraphTwoFourSubset F := by
  let F : Finset V := {x, a, b, c}
  have hFcard : F.card = 4 := by
    have h1 : x ∉ ({a, b, c} : Finset V) := by simp [hxa, hxb, hxc]
    rw [Finset.card_insert_of_notMem h1, card_triple_eq_three hab hac hbc]
  refine ⟨F, hFcard, fun z hz ↦ ?_⟩
  rw [mem_kneserGraphTwoFourSubset]
  by_contra hzF
  obtain ⟨d, hdz, hdF⟩ := Finset.not_subset.mp hzF
  obtain ⟨y, _, hz_eq⟩ := exists_pair_repr_of_mem z.2 hdz
  have hd_vals : d ≠ x ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    simpa [F, Finset.mem_insert, Finset.mem_singleton, not_or] using hdF
  obtain ⟨huv, hnd_uv⟩ := ne_and_not_disjoint_of_mem (x := x) (y := a)
    (by rw [hu_eq]; simp) (by rw [hv_eq]; simp) (by rw [hu_eq]; simp)
    (by rw [hv_eq]; simp [hxa.symm, hab])
  obtain ⟨huw, hnd_uw⟩ := ne_and_not_disjoint_of_mem (x := a) (y := x)
    (by rw [hu_eq]; simp) (by rw [hw_eq]; simp) (by rw [hu_eq]; simp)
    (by rw [hw_eq]; simp [hxa, hxc])
  have hnot_uv := not_disjoint_of_isGeneralPositionSet h5 hS hu hv hz huv hnd_uv
  have hnot_uw := not_disjoint_of_isGeneralPositionSet h5 hS hu hw hz huw hnd_uw
  rw [hu_eq, hv_eq, hz_eq] at hnot_uv
  rw [hu_eq, hw_eq, hz_eq, Finset.pair_comm x a] at hnot_uw
  have hy_uv := mem_triple_of_not_disjoint_pairs hd_vals.1 hd_vals.2.1 hd_vals.2.2.1 hnot_uv
  have hy_uw := mem_triple_of_not_disjoint_pairs hd_vals.2.1 hd_vals.1 hd_vals.2.2.2 hnot_uw
  have hy_xa : y = x ∨ y = a := by
    rcases hy_uv with hyx | hya | hyb
    · exact Or.inl hyx
    · exact Or.inr hya
    · rcases hy_uw with h1 | h2 | h3
      · exact absurd (hyb.symm.trans h1) hab.symm
      · exact absurd (hyb.symm.trans h2) hxb.symm
      · exact absurd (hyb.symm.trans h3) hbc
  rcases hy_xa with hyx | hya
  · rw [hyx] at hz_eq
    obtain ⟨hvz, hnd_vz⟩ := ne_and_not_disjoint_of_mem_right (x := x) (y := d)
      (by rw [hv_eq]; simp) (by rw [hz_eq]; simp) (by rw [hz_eq]; simp)
      (by rw [hv_eq]; simp [hd_vals.1, hd_vals.2.2.1])
    apply not_disjoint_of_isGeneralPositionSet h5 hS hv hz hw hvz hnd_vz
    rw [hv_eq, hz_eq, hw_eq]
    exact ⟨disjoint_pair_pair_of_ne hxa hxc hab.symm hbc,
      disjoint_pair_pair_of_ne hd_vals.2.1 hd_vals.2.2.2 hxa hxc⟩
  · rw [hya] at hz_eq
    obtain ⟨hwz, hnd_wz⟩ := ne_and_not_disjoint_of_mem_right (x := a) (y := d)
      (by rw [hw_eq]; simp) (by rw [hz_eq]; simp) (by rw [hz_eq]; simp)
      (by rw [hw_eq]; simp [hd_vals.2.1, hd_vals.2.2.2])
    apply not_disjoint_of_isGeneralPositionSet h5 hS hw hz hv hwz hnd_wz
    rw [hw_eq, hz_eq, hv_eq]
    exact ⟨disjoint_pair_pair_of_ne hxa.symm hab hxc.symm hbc.symm,
      disjoint_pair_pair_of_ne hd_vals.1 hd_vals.2.2.1 hxa.symm hab⟩

/-- **Classification of general position sets in `kneserGraph V 2`** (`5 ≤ Fintype.card V`):
a subset `S` is a general position set iff it is pairwise disjoint (a clique), contained in a star
`kneserGraphTwoStar x`, or contained in a `4`-subset family `kneserGraphTwoFourSubset F`. -/
theorem kneserGraph.isGeneralPositionSet_two_iff [Fintype V] (h5 : 5 ≤ Fintype.card V)
    {S : Set {s : Finset V // s.card = 2}} :
    (kneserGraph V 2).IsGeneralPositionSet S ↔
      S.Pairwise (Disjoint on Subtype.val) ∨
        (∃ x : V, S ⊆ kneserGraphTwoStar x) ∨
        (∃ F : Finset V, F.card = 4 ∧ S ⊆ kneserGraphTwoFourSubset F) := by
  classical
  constructor
  · intro hS
    by_cases hpw : S.Pairwise (Disjoint on Subtype.val)
    · exact Or.inl hpw
    · right
      by_cases hstar : ∃ x : V, S ⊆ kneserGraphTwoStar x
      · exact Or.inl hstar
      · right
        simp only [Set.Pairwise, Function.onFun] at hpw
        push Not at hpw
        obtain ⟨u, hu, v, hv, huv, hnd⟩ := hpw
        obtain ⟨x, a, b, hxa, hxb, hab, hu_eq, hv_eq⟩ :=
          exists_triple_of_ne_of_not_disjoint huv hnd
        have hnot_star : ¬ S ⊆ kneserGraphTwoStar x := fun h ↦ hstar ⟨x, h⟩
        rw [Set.not_subset] at hnot_star
        obtain ⟨w₀, hw₀, hxw₀⟩ := hnot_star
        rw [mem_kneserGraphTwoStar] at hxw₀
        by_cases hother : ∃ w ∈ S, x ∉ w.1 ∧ w.1 ≠ {a, b}
        · obtain ⟨w, hw, hxw, hw_ne⟩ := hother
          have hnot_uv := not_disjoint_of_isGeneralPositionSet h5 hS hu hv hw huv hnd
          have hab_mem : a ∈ w.1 ∨ b ∈ w.1 := by
            by_contra hnone
            rw [not_or] at hnone
            exact hnot_uv ⟨Finset.disjoint_left.mpr fun t htu htw ↦
              (by rw [hu_eq] at htu; simp only [Finset.mem_insert, Finset.mem_singleton] at htu
                  rcases htu with rfl | rfl <;> [exact hxw htw; exact hnone.1 htw]),
              Finset.disjoint_left.mpr fun t htv htw ↦
              (by rw [hv_eq] at htv; simp only [Finset.mem_insert, Finset.mem_singleton] at htv
                  rcases htv with rfl | rfl <;> [exact hxw htw; exact hnone.2 htw])⟩
          rcases hab_mem with ha_w | hb_w
          · obtain ⟨c, hca, hw_eq⟩ := exists_pair_repr_of_mem w.2 ha_w
            have hxc : x ≠ c := fun heq ↦ hxw (by rw [hw_eq, heq]; simp)
            have hbc : b ≠ c := fun heq ↦ hw_ne (by rw [hw_eq, ← heq, Finset.pair_comm])
            exact four_subset_of_triangle_and_leaf h5 hS hu hv hw
              hxa hxb hxc hab hca.symm hbc hu_eq hv_eq hw_eq
          · obtain ⟨c, hcb, hw_eq⟩ := exists_pair_repr_of_mem w.2 hb_w
            have hxc : x ≠ c := fun heq ↦ hxw (by rw [hw_eq, heq]; simp)
            have hac : a ≠ c := fun heq ↦ hw_ne (by rw [hw_eq, ← heq, Finset.pair_comm])
            exact four_subset_of_triangle_and_leaf h5 hS hv hu hw
              hxb hxa hxc hab.symm hcb.symm hac hv_eq hu_eq hw_eq
        · push Not at hother
          have hw₀_eq : w₀.1 = {a, b} := hother w₀ hw₀ hxw₀
          have hsub_card := card_triple_eq_three hxa hxb hab
          by_cases hall : ∀ z ∈ S, z.1 ⊆ ({x, a, b} : Finset V)
          · have hne_sdiff : (Finset.univ \ ({x, a, b} : Finset V)).Nonempty := by
              rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                Finset.card_univ, hsub_card]
              omega
            obtain ⟨c, hc⟩ := hne_sdiff
            have hc' : c ∉ ({x, a, b} : Finset V) := (Finset.mem_sdiff.mp hc).2
            refine ⟨insert c {x, a, b}, ?_, fun z hz ↦ ?_⟩
            · rw [Finset.card_insert_of_notMem hc', hsub_card]
            · rw [mem_kneserGraphTwoFourSubset]
              exact (hall z hz).trans (Finset.subset_insert _ _)
          · push Not at hall
            obtain ⟨z, hz, hzsub⟩ := hall
            have hxz : x ∈ z.1 := by
              by_contra hxz
              exact hzsub (by rw [hother z hz hxz]; simp [Finset.subset_iff])
            obtain ⟨c, _, hz_eq⟩ := exists_pair_repr_of_mem z.2 hxz
            have hc_not : c ∉ ({x, a, b} : Finset V) := fun hcmem ↦ hzsub fun t ht ↦ by
              rw [hz_eq] at ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · simp
              · exact (Finset.mem_singleton.mp ht') ▸ hcmem
            have hca : c ≠ a := fun h ↦ hc_not (by simp [h])
            have hcb : c ≠ b := fun h ↦ hc_not (by simp [h])
            let F : Finset V := insert c {x, a, b}
            have hFcard : F.card = 4 := by
              rw [Finset.card_insert_of_notMem hc_not, hsub_card]
            refine ⟨F, hFcard, fun t ht ↦ ?_⟩
            rw [mem_kneserGraphTwoFourSubset]
            by_contra htF
            have htsub : ¬ t.1 ⊆ ({x, a, b} : Finset V) :=
              fun h ↦ htF (h.trans (Finset.subset_insert _ _))
            have hxt : x ∈ t.1 := by
              by_contra hxt
              exact htsub (by rw [hother t ht hxt]; simp [Finset.subset_iff])
            obtain ⟨d, _, ht_eq⟩ := exists_pair_repr_of_mem t.2 hxt
            have hdF : d ∉ F := fun hdmem ↦ htF fun q hq ↦ by
              rw [ht_eq] at hq
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · simp [F]
              · exact (Finset.mem_singleton.mp hq') ▸ hdmem
            have hd_vals : d ≠ c ∧ d ≠ x ∧ d ≠ a ∧ d ≠ b := by
              simpa [F, Finset.mem_insert, Finset.mem_singleton, not_or] using hdF
            obtain ⟨hzt, hnd_zt⟩ := ne_and_not_disjoint_of_mem_right (x := x) (y := d)
              (by rw [hz_eq]; simp) (by rw [ht_eq]; simp) (by rw [ht_eq]; simp)
              (by rw [hz_eq]; simp [hd_vals.2.1, hd_vals.1])
            apply not_disjoint_of_isGeneralPositionSet h5 hS hz ht hw₀ hzt hnd_zt
            rw [hz_eq, ht_eq, hw₀_eq]
            exact ⟨disjoint_pair_pair_of_ne hxa hxb hca hcb,
              disjoint_pair_pair_of_ne hxa hxb hd_vals.2.2.1 hd_vals.2.2.2⟩
  · rintro (hpw | ⟨x, hx⟩ | ⟨F, hF, hsub⟩)
    · exact isGeneralPositionSet_pairwise_disjoint hpw
    · exact (isGeneralPositionSet_kneserGraphTwoStar h5 x).subset hx
    · exact (isGeneralPositionSet_kneserGraphTwoFourSubset h5 hF).subset hsub

private lemma ncard_le_half_of_pairwise_disjoint [Fintype V]
    {S : Set {s : Finset V // s.card = 2}} (hpw : S.Pairwise (Disjoint on Subtype.val)) :
    S.ncard ≤ Fintype.card V / 2 := by
  classical
  have hcl : (kneserGraph V 2).IsClique (S.toFinset : Set {s : Finset V // s.card = 2}) := by
    intro u hu v hv huv
    exact (kneserGraph_adj_iff_disjoint (by omega) u v).mpr
      (hpw (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv) huv)
  have hle := hcl.card_le_cliqueNum
  rw [cliqueNum_kneserGraph (by omega : 1 ≤ 2)] at hle
  have hnc : S.ncard = S.toFinset.card := by
    rw [← Set.ncard_coe_finset S.toFinset, Set.coe_toFinset]
  omega

private lemma card_biUnion_of_pairwise_disjoint [DecidableEq V]
    {T : Finset {s : Finset V // s.card = 2}}
    (hpw : (T : Set {s : Finset V // s.card = 2}).Pairwise (Disjoint on Subtype.val)) :
    (T.biUnion Subtype.val).card = 2 * T.card := by
  have hdisj : Set.PairwiseDisjoint (T : Set {s : Finset V // s.card = 2}) Subtype.val :=
    fun u hu v hv huv ↦ hpw hu hv huv
  rw [Finset.card_biUnion hdisj]
  calc ∑ s ∈ T, s.1.card = ∑ _s ∈ T, 2 := Finset.sum_congr rfl fun s _ ↦ s.2
    _ = 2 * T.card := by simp [mul_comm]

/-- **Classification of maximal general position sets in `kneserGraph V 2`**
(`5 ≤ Fintype.card V`): maximal general position sets are exactly maximum cliques of size
`Fintype.card V / 2` (when `6 ≤ Fintype.card V`), full stars `kneserGraphTwoStar x`, and full
`4`-subset families `kneserGraphTwoFourSubset F`. -/
theorem kneserGraph.isMaximalGeneralPositionSet_two_iff [Fintype V] (h5 : 5 ≤ Fintype.card V)
    {S : Set {s : Finset V // s.card = 2}} :
    (kneserGraph V 2).IsMaximalGeneralPositionSet S ↔
      (6 ≤ Fintype.card V ∧ S.Pairwise (Disjoint on Subtype.val) ∧
          S.ncard = Fintype.card V / 2) ∨
        (∃ x : V, S = kneserGraphTwoStar x) ∨
        (∃ F : Finset V, F.card = 4 ∧ S = kneserGraphTwoFourSubset F) := by
  classical
  constructor
  · intro hS
    rcases (kneserGraph.isGeneralPositionSet_two_iff h5).mp hS.isGeneralPositionSet with
      hpw | ⟨x, hx⟩ | ⟨F, hF, hsub⟩
    · have hle : S.ncard ≤ Fintype.card V / 2 := ncard_le_half_of_pairwise_disjoint hpw
      have hnc : S.ncard = S.toFinset.card := by
        rw [← Set.ncard_coe_finset S.toFinset, Set.coe_toFinset]
      have hcard_eq : S.ncard = Fintype.card V / 2 := by
        by_contra hne
        have hlt : S.ncard < Fintype.card V / 2 := lt_of_le_of_ne hle hne
        have hUcard : (S.toFinset.biUnion Subtype.val).card + 2 ≤ Fintype.card V := by
          rw [card_biUnion_of_pairwise_disjoint (by simpa using hpw)]
          omega
        obtain ⟨t, htdisj⟩ := exists_two_subset_disjoint hUcard
        have ht_notMem : t ∉ S := by
          intro htS
          have htsub : t.1 ⊆ S.toFinset.biUnion Subtype.val :=
            Finset.subset_biUnion_of_mem Subtype.val (Set.mem_toFinset.mpr htS)
          have hbot := Finset.disjoint_iff_inter_eq_empty.mp (htdisj.mono_right htsub)
          rw [Finset.inter_self] at hbot
          have htc := t.2
          rw [hbot, Finset.card_empty] at htc
          omega
        have hins_pw : (insert t S).Pairwise (Disjoint on Subtype.val) := by
          intro a ha b hb hab
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact htdisj.mono_right (Finset.subset_biUnion_of_mem Subtype.val
              (Set.mem_toFinset.mpr hb))
          · exact (htdisj.mono_right (Finset.subset_biUnion_of_mem Subtype.val
              (Set.mem_toFinset.mpr ha))).symm
          · exact hpw ha hb hab
        have hins_gp := isGeneralPositionSet_pairwise_disjoint hins_pw
        exact (isMaximalGeneralPositionSet_iff_not_insert.mp hS).2 t ht_notMem hins_gp
      by_cases h6 : 6 ≤ Fintype.card V
      · exact Or.inl ⟨h6, hpw, hcard_eq⟩
      · have h5eq : Fintype.card V = 5 := by omega
        have hnc2 : S.ncard = 2 := by omega
        let F : Finset V := S.toFinset.biUnion Subtype.val
        have hFcard : F.card = 4 := by
          rw [card_biUnion_of_pairwise_disjoint (by simpa using hpw)]
          omega
        have hSsub : S ⊆ kneserGraphTwoFourSubset F := fun s hs ↦
          mem_kneserGraphTwoFourSubset.mpr
            (Finset.subset_biUnion_of_mem Subtype.val (Set.mem_toFinset.mpr hs))
        have heq := (isMaximalGeneralPositionSet_iff.mp hS).2 (kneserGraphTwoFourSubset F)
          (isGeneralPositionSet_kneserGraphTwoFourSubset h5 hFcard) hSsub
        have hnc6 := ncard_kneserGraphTwoFourSubset hFcard
        rw [heq, hnc2] at hnc6
        omega
    · exact Or.inr (Or.inl ⟨x, ((isMaximalGeneralPositionSet_iff.mp hS).2 _
        (isGeneralPositionSet_kneserGraphTwoStar h5 x) hx).symm⟩)
    · exact Or.inr (Or.inr ⟨F, hF, ((isMaximalGeneralPositionSet_iff.mp hS).2 _
        (isGeneralPositionSet_kneserGraphTwoFourSubset h5 hF) hsub).symm⟩)
  · rintro (⟨h6, hpw, hcard⟩ | ⟨x, rfl⟩ | ⟨F, hF, rfl⟩)
    · refine isMaximalGeneralPositionSet_iff_not_insert.mpr
        ⟨isGeneralPositionSet_pairwise_disjoint hpw, fun t ht hins ↦ ?_⟩
      rcases (kneserGraph.isGeneralPositionSet_two_iff h5).mp hins with
        hpw' | ⟨x, hx⟩ | ⟨F, hF, hsub⟩
      · have hle := ncard_le_half_of_pairwise_disjoint hpw'
        rw [Set.ncard_insert_of_notMem ht S.toFinite, hcard] at hle
        omega
      · have hge : 3 ≤ S.ncard := by omega
        have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hge
        obtain ⟨u, hu⟩ := hne
        have hne' : (S \ {u}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          have hle1 : S.ncard ≤ 1 := (Set.ncard_le_ncard hemp).trans (by simp)
          omega
        obtain ⟨v, hv, hvu⟩ := hne'
        have hxu : x ∈ u.1 := mem_kneserGraphTwoStar.mp (hx (Set.mem_insert_of_mem t hu))
        have hxv : x ∈ v.1 := mem_kneserGraphTwoStar.mp (hx (Set.mem_insert_of_mem t hv))
        exact Finset.disjoint_left.mp (hpw hv hu hvu) hxv hxu
      · have hnc : S.ncard = S.toFinset.card := by
          rw [← Set.ncard_coe_finset S.toFinset, Set.coe_toFinset]
        have hle : (S.toFinset.biUnion Subtype.val).card ≤ F.card := by
          refine Finset.card_le_card ?_
          rw [Finset.biUnion_subset]
          intro s hs
          exact mem_kneserGraphTwoFourSubset.mp
            (hsub (Set.mem_insert_of_mem t (Set.mem_toFinset.mp hs)))
        rw [card_biUnion_of_pairwise_disjoint (by simpa using hpw), hF] at hle
        omega
    · refine isMaximalGeneralPositionSet_iff_not_insert.mpr
        ⟨isGeneralPositionSet_kneserGraphTwoStar h5 x, fun t ht hins ↦ ?_⟩
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (n := 2)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega :
          2 ≤ (Finset.univ.erase x).card)
      obtain ⟨y₁, y₂, hy₁₂, hAeq⟩ := Finset.card_eq_two.mp hAcard
      have hy₁x : y₁ ≠ x := (Finset.mem_erase.mp (hAsub (hAeq ▸ by simp))).1
      have hy₂x : y₂ ≠ x := (Finset.mem_erase.mp (hAsub (hAeq ▸ by simp))).1
      let s₁ : {s : Finset V // s.card = 2} := ⟨{x, y₁}, Finset.card_pair hy₁x.symm⟩
      let s₂ : {s : Finset V // s.card = 2} := ⟨{x, y₂}, Finset.card_pair hy₂x.symm⟩
      have hs₁_mem : s₁ ∈ kneserGraphTwoStar x := mem_kneserGraphTwoStar.mpr (by simp [s₁])
      have hs₂_mem : s₂ ∈ kneserGraphTwoStar x := mem_kneserGraphTwoStar.mpr (by simp [s₂])
      have hs₁₂ : s₁ ≠ s₂ := fun heq ↦ by
        have hm : y₁ ∈ s₂.1 := (congrArg Subtype.val heq) ▸ (by simp [s₁])
        exact ((by simpa [s₂] using hm : y₁ = x ∨ y₁ = y₂)).elim hy₁x hy₁₂
      rcases (kneserGraph.isGeneralPositionSet_two_iff h5).mp hins with
        hpw | ⟨y, hy⟩ | ⟨F, hF, hsub⟩
      · have hdj := hpw (Set.mem_insert_of_mem t hs₁_mem) (Set.mem_insert_of_mem t hs₂_mem) hs₁₂
        exact Finset.disjoint_left.mp hdj (by simp [s₁] : x ∈ s₁.1) (by simp [s₂])
      · have hy₁ : y ∈ s₁.1 := mem_kneserGraphTwoStar.mp (hy (Set.mem_insert_of_mem t hs₁_mem))
        have hy₂ : y ∈ s₂.1 := mem_kneserGraphTwoStar.mp (hy (Set.mem_insert_of_mem t hs₂_mem))
        simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
        have hyx : y = x := by
          rcases hy₁ with rfl | rfl
          · rfl
          · rcases hy₂ with rfl | h
            · rfl
            · exact absurd h hy₁₂
        have htx : x ∈ t.1 := hyx ▸ mem_kneserGraphTwoStar.mp (hy (Set.mem_insert t _))
        exact ht (mem_kneserGraphTwoStar.mpr htx)
      · have huniv : Finset.univ ⊆ F := fun v _ ↦ by
          by_cases hvx : v = x
          · subst hvx
            exact mem_kneserGraphTwoFourSubset.mp
              (hsub (Set.mem_insert_of_mem t hs₁_mem)) (by simp [s₁])
          · let sv : {s : Finset V // s.card = 2} := ⟨{x, v}, Finset.card_pair (Ne.symm hvx)⟩
            have hsv : sv ∈ kneserGraphTwoStar x := mem_kneserGraphTwoStar.mpr (by simp [sv])
            exact mem_kneserGraphTwoFourSubset.mp
              (hsub (Set.mem_insert_of_mem t hsv)) (by simp [sv])
        have hle := Finset.card_le_card huniv
        rw [Finset.card_univ, hF] at hle
        omega
    · refine isMaximalGeneralPositionSet_iff_not_insert.mpr
        ⟨isGeneralPositionSet_kneserGraphTwoFourSubset h5 hF, fun t ht hins ↦ ?_⟩
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ F.card)
      obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := Finset.card_eq_three.mp hAcard
      let sab : {s : Finset V // s.card = 2} := ⟨{a, b}, Finset.card_pair hab⟩
      let sac : {s : Finset V // s.card = 2} := ⟨{a, c}, Finset.card_pair hac⟩
      let sbc : {s : Finset V // s.card = 2} := ⟨{b, c}, Finset.card_pair hbc⟩
      have hmem {p q : V} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
          (⟨{p, q}, Finset.card_pair hpq⟩ : {s : Finset V // s.card = 2}) ∈
            kneserGraphTwoFourSubset F := mem_kneserGraphTwoFourSubset.mpr fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        exact hAsub (hz.elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq))
      have hsab : sab ∈ kneserGraphTwoFourSubset F :=
        hmem (hAeq ▸ by simp) (hAeq ▸ by simp) hab
      have hsac : sac ∈ kneserGraphTwoFourSubset F :=
        hmem (hAeq ▸ by simp) (hAeq ▸ by simp) hac
      have hsbc : sbc ∈ kneserGraphTwoFourSubset F :=
        hmem (hAeq ▸ by simp) (hAeq ▸ by simp) hbc
      have hs_ne : sab ≠ sac := fun heq ↦ by
        have hb_mem : b ∈ sac.1 := (congrArg Subtype.val heq) ▸ (by simp [sab])
        simp only [sac, Finset.mem_insert, Finset.mem_singleton] at hb_mem
        exact hb_mem.elim hab.symm hbc
      rcases (kneserGraph.isGeneralPositionSet_two_iff h5).mp hins with
        hpw | ⟨y, hy⟩ | ⟨F', hF', hsub⟩
      · have hdj := hpw (Set.mem_insert_of_mem t hsab) (Set.mem_insert_of_mem t hsac) hs_ne
        exact Finset.disjoint_left.mp hdj (by simp [sab] : a ∈ sab.1) (by simp [sac])
      · have hy₁ : y ∈ sab.1 := mem_kneserGraphTwoStar.mp (hy (Set.mem_insert_of_mem t hsab))
        have hy₂ : y ∈ sac.1 := mem_kneserGraphTwoStar.mp (hy (Set.mem_insert_of_mem t hsac))
        have hy₃ : y ∈ sbc.1 := mem_kneserGraphTwoStar.mp (hy (Set.mem_insert_of_mem t hsbc))
        simp only [sab, sac, sbc, Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂ hy₃
        rcases hy₁ with hya | hyb
        · rcases hy₃ with h | h
          · exact hab (hya.symm.trans h)
          · exact hac (hya.symm.trans h)
        · rcases hy₂ with h | h
          · exact hab (hyb.symm.trans h).symm
          · exact hbc (hyb.symm.trans h)
      · have hFF' : F ⊆ F' := fun v hv ↦ by
          have hpos : (F.erase v).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hv, hF]
            omega
          obtain ⟨w, hw⟩ := hpos
          rw [Finset.mem_erase] at hw
          let svw : {s : Finset V // s.card = 2} := ⟨{v, w}, Finset.card_pair hw.1.symm⟩
          have hsvw : svw ∈ kneserGraphTwoFourSubset F :=
            mem_kneserGraphTwoFourSubset.mpr fun z hz ↦ by
              simp only [svw, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hv
              · exact hw.2
          exact mem_kneserGraphTwoFourSubset.mp
            (hsub (Set.mem_insert_of_mem t hsvw)) (by simp [svw])
        have hFeq : F = F' := Finset.eq_of_subset_of_card_le hFF' (by omega)
        have htF' := mem_kneserGraphTwoFourSubset.mp (hsub (Set.mem_insert t _))
        rw [← hFeq] at htF'
        exact ht (mem_kneserGraphTwoFourSubset.mpr htF')

end KneserTwoClassification

/-! ### 4. Exact General Position and Lower General Position Numbers of $K(n, 2)$ -/

section KneserTwoNumbers

variable {V : Type*}

private lemma lower_and_gp_eq_card_of_forall_gp [Fintype V] {G : SimpleGraph V}
    (hall : ∀ S : Set V, G.IsGeneralPositionSet S) :
    G.lowerGeneralPositionNumber = Fintype.card V ∧
      G.generalPositionNumber = Fintype.card V := by
  have hmax : G.IsMaximalGeneralPositionSet Set.univ :=
    isMaximalGeneralPositionSet_iff.mpr
      ⟨hall Set.univ, fun _ _ hsub ↦ Set.eq_univ_of_univ_subset hsub⟩
  have h1 : G.lowerGeneralPositionNumber = Fintype.card V := by
    refine le_antisymm ?_ ?_
    · simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hmax.lowerGeneralPositionNumber_le
    · obtain ⟨S, hS, hS_eq⟩ := G.exists_isMaximalGeneralPositionSet_ncard_eq
      have heq : S = Set.univ :=
        ((isMaximalGeneralPositionSet_iff.mp hS).2 Set.univ (hall Set.univ)
          (Set.subset_univ S)).symm
      rw [← hS_eq, heq, Set.ncard_univ, Nat.card_eq_fintype_card]
  have h2 : G.generalPositionNumber = Fintype.card V := by
    refine le_antisymm ?_ ?_
    · simpa [Nat.card_eq_fintype_card] using G.generalPositionNumber_le_card
    · simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        (hall Set.univ).ncard_le_generalPositionNumber
  exact ⟨h1, h2⟩

private lemma numbers_kneserGraph_two_of_eq_three [Fintype V] (h3 : Fintype.card V = 3) :
    (kneserGraph V 2).lowerGeneralPositionNumber = 3 ∧
      (kneserGraph V 2).generalPositionNumber = 3 := by
  have h := lower_and_gp_eq_card_of_forall_gp
    (kneserGraph.isGeneralPositionSet_two_of_card_eq_three h3)
  have hc : Fintype.card {s : Finset V // s.card = 2} = 3 := by
    rw [card_finset_card_eq, h3]; decide
  exact ⟨h.1.trans hc, h.2.trans hc⟩

private lemma numbers_kneserGraph_two_of_eq_four [Fintype V] (h4 : Fintype.card V = 4) :
    (kneserGraph V 2).lowerGeneralPositionNumber = 6 ∧
      (kneserGraph V 2).generalPositionNumber = 6 := by
  have h := lower_and_gp_eq_card_of_forall_gp
    (kneserGraph.isGeneralPositionSet_two_of_card_eq_four h4)
  have hc : Fintype.card {s : Finset V // s.card = 2} = 6 := by
    rw [card_finset_card_eq, h4]; decide
  exact ⟨h.1.trans hc, h.2.trans hc⟩

private lemma exists_maximal_clique_kneserGraph_two [Fintype V] (h6 : 6 ≤ Fintype.card V) :
    ∃ S : Set {s : Finset V // s.card = 2},
      (kneserGraph V 2).IsMaximalGeneralPositionSet S ∧ S.ncard = Fintype.card V / 2 := by
  obtain ⟨C, hC⟩ := (kneserGraph V 2).exists_isNClique_cliqueNum
  have hcard : (C : Set {s : Finset V // s.card = 2}).ncard = Fintype.card V / 2 := by
    rw [Set.ncard_coe_finset, hC.card_eq, cliqueNum_kneserGraph (by omega : 1 ≤ 2)]
  have hpw : (C : Set {s : Finset V // s.card = 2}).Pairwise (Disjoint on Subtype.val) :=
    fun u hu v hv huv ↦ (kneserGraph_adj_iff_disjoint (by omega) u v).mp (hC.isClique hu hv huv)
  exact ⟨(C : Set _),
    (kneserGraph.isMaximalGeneralPositionSet_two_iff (by omega)).mpr (Or.inl ⟨h6, hpw, hcard⟩),
    hcard⟩

/-- **Lower general position number of $K(n, 2)$** (Di Stefano et al., 2024, Thm. 13):
for every finite type `V` with `3 ≤ Fintype.card V`,
- `3` when `Fintype.card V = 3`;
- `6` when `Fintype.card V = 4`;
- `4` when `Fintype.card V = 5`;
- `Fintype.card V / 2` when `6 ≤ Fintype.card V ≤ 11`;
- `6` when `12 ≤ Fintype.card V`. -/
theorem lowerGeneralPositionNumber_kneserGraph_two [Fintype V] (h3 : 3 ≤ Fintype.card V) :
    (kneserGraph V 2).lowerGeneralPositionNumber =
      if Fintype.card V = 3 then 3
      else if Fintype.card V = 4 then 6
      else if Fintype.card V = 5 then 4
      else if Fintype.card V ≤ 11 then Fintype.card V / 2
      else 6 := by
  by_cases h3eq : Fintype.card V = 3
  · simp [h3eq, (numbers_kneserGraph_two_of_eq_three h3eq).1]
  · by_cases h4eq : Fintype.card V = 4
    · simp [h4eq, (numbers_kneserGraph_two_of_eq_four h4eq).1]
    · have h5 : 5 ≤ Fintype.card V := by omega
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have hstar_max : (kneserGraph V 2).IsMaximalGeneralPositionSet (kneserGraphTwoStar x₀) :=
        (kneserGraph.isMaximalGeneralPositionSet_two_iff h5).mpr (Or.inr (Or.inl ⟨x₀, rfl⟩))
      obtain ⟨F₀, _, hF₀card⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset V)) (n := 4) (by rw [Finset.card_univ]; omega)
      have hfour_max :
          (kneserGraph V 2).IsMaximalGeneralPositionSet (kneserGraphTwoFourSubset F₀) :=
        (kneserGraph.isMaximalGeneralPositionSet_two_iff h5).mpr
          (Or.inr (Or.inr ⟨F₀, hF₀card, rfl⟩))
      have hle_star : (kneserGraph V 2).lowerGeneralPositionNumber ≤ Fintype.card V - 1 := by
        simpa [ncard_kneserGraphTwoStar x₀] using hstar_max.lowerGeneralPositionNumber_le
      have hle_four : (kneserGraph V 2).lowerGeneralPositionNumber ≤ 6 := by
        simpa [ncard_kneserGraphTwoFourSubset hF₀card] using hfour_max.lowerGeneralPositionNumber_le
      have hle_clique : 6 ≤ Fintype.card V →
          (kneserGraph V 2).lowerGeneralPositionNumber ≤ Fintype.card V / 2 := fun h6 ↦ by
        obtain ⟨C, hCmax, hCcard⟩ := exists_maximal_clique_kneserGraph_two h6
        simpa [hCcard] using hCmax.lowerGeneralPositionNumber_le
      obtain ⟨S, hS, hS_eq⟩ := (kneserGraph V 2).exists_isMaximalGeneralPositionSet_ncard_eq
      rcases (kneserGraph.isMaximalGeneralPositionSet_two_iff h5).mp hS with
        ⟨_, _, hS_card⟩ | ⟨x, rfl⟩ | ⟨F, hF, rfl⟩
      · have hS_low : (kneserGraph V 2).lowerGeneralPositionNumber = Fintype.card V / 2 := by
          rw [← hS_eq, hS_card]
        split_ifs <;> omega
      · rw [ncard_kneserGraphTwoStar x] at hS_eq
        by_cases h5eq : Fintype.card V = 5
        · split_ifs; omega
        · have := hle_clique (by omega); split_ifs <;> omega
      · rw [ncard_kneserGraphTwoFourSubset hF] at hS_eq
        by_cases h5eq : Fintype.card V = 5
        · split_ifs; omega
        · have := hle_clique (by omega); split_ifs <;> omega

/-- **General position number of $K(n, 2)$** (including Ghorbani et al., 2021, for
`7 ≤ Fintype.card V`): for every finite type `V` with `3 ≤ Fintype.card V`,
- `3` when `Fintype.card V = 3`;
- `6` when `4 ≤ Fintype.card V ≤ 6`;
- `Fintype.card V - 1` when `7 ≤ Fintype.card V`. -/
theorem generalPositionNumber_kneserGraph_two [Fintype V] (h3 : 3 ≤ Fintype.card V) :
    (kneserGraph V 2).generalPositionNumber =
      if Fintype.card V = 3 then 3
      else if Fintype.card V ≤ 6 then 6
      else Fintype.card V - 1 := by
  by_cases h3eq : Fintype.card V = 3
  · simp [h3eq, (numbers_kneserGraph_two_of_eq_three h3eq).2]
  · by_cases h4eq : Fintype.card V = 4
    · simp [h4eq, (numbers_kneserGraph_two_of_eq_four h4eq).2]
    · have h5 : 5 ≤ Fintype.card V := by omega
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have hge_star : Fintype.card V - 1 ≤ (kneserGraph V 2).generalPositionNumber := by
        simpa [ncard_kneserGraphTwoStar x₀] using
          (isGeneralPositionSet_kneserGraphTwoStar h5 x₀).ncard_le_generalPositionNumber
      obtain ⟨F₀, _, hF₀card⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset V)) (n := 4) (by rw [Finset.card_univ]; omega)
      have hge_four : 6 ≤ (kneserGraph V 2).generalPositionNumber := by
        simpa [ncard_kneserGraphTwoFourSubset hF₀card] using
          (isGeneralPositionSet_kneserGraphTwoFourSubset h5 hF₀card).ncard_le_generalPositionNumber
      obtain ⟨S, hS, hS_eq⟩ := (kneserGraph V 2).exists_isGeneralPositionSet_ncard_eq
      have hup : S.ncard ≤ max 6 (Fintype.card V - 1) := by
        rcases (kneserGraph.isGeneralPositionSet_two_iff h5).mp hS with
          hpw | ⟨x, hx⟩ | ⟨F, hF, hsub⟩
        · have hle := ncard_le_half_of_pairwise_disjoint hpw; omega
        · have hle := (Set.ncard_le_ncard hx (kneserGraphTwoStar x).toFinite).trans_eq
            (ncard_kneserGraphTwoStar x)
          omega
        · have hle := (Set.ncard_le_ncard hsub (kneserGraphTwoFourSubset F).toFinite).trans_eq
            (ncard_kneserGraphTwoFourSubset hF)
          omega
      rw [hS_eq] at hup
      split_ifs <;> omega

end KneserTwoNumbers

/-! ### 5. Concrete Witnesses -/

section ConcreteWitnesses

/-- Boundary witness (`n = 3`): `(kneserGraph (Fin 3) 2).lowerGeneralPositionNumber = 3`. -/
theorem lowerGeneralPositionNumber_kneserGraph_fin_three_two :
    (kneserGraph (Fin 3) 2).lowerGeneralPositionNumber = 3 := by
  rw [lowerGeneralPositionNumber_kneserGraph_two (by decide)]; decide

/-- Boundary witness (`n = 3`): `(kneserGraph (Fin 3) 2).generalPositionNumber = 3`. -/
theorem generalPositionNumber_kneserGraph_fin_three_two :
    (kneserGraph (Fin 3) 2).generalPositionNumber = 3 := by
  rw [generalPositionNumber_kneserGraph_two (by decide)]; decide

/-- Component-size-$2$ witness (`n = 4`):
`(kneserGraph (Fin 4) 2).lowerGeneralPositionNumber = 6`. -/
theorem lowerGeneralPositionNumber_kneserGraph_fin_four_two :
    (kneserGraph (Fin 4) 2).lowerGeneralPositionNumber = 6 := by
  rw [lowerGeneralPositionNumber_kneserGraph_two (by decide)]; decide

/-- Component-size-$2$ witness (`n = 4`):
`(kneserGraph (Fin 4) 2).generalPositionNumber = 6`. -/
theorem generalPositionNumber_kneserGraph_fin_four_two :
    (kneserGraph (Fin 4) 2).generalPositionNumber = 6 := by
  rw [generalPositionNumber_kneserGraph_two (by decide)]; decide

/-- Petersen graph witness (`n = 5`): `(kneserGraph (Fin 5) 2).lowerGeneralPositionNumber = 4`. -/
theorem lowerGeneralPositionNumber_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).lowerGeneralPositionNumber = 4 := by
  rw [lowerGeneralPositionNumber_kneserGraph_two (by decide)]; decide

/-- Petersen graph witness (`n = 5`): `(kneserGraph (Fin 5) 2).generalPositionNumber = 6`. -/
theorem generalPositionNumber_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).generalPositionNumber = 6 := by
  rw [generalPositionNumber_kneserGraph_two (by decide)]; decide

/-- Maximal general position star witness on the Petersen graph `K(5, 2)`:
`kneserGraphTwoStar (0 : Fin 5)` is maximal of cardinality `4 < 6 = gp(K(5, 2))`. -/
theorem isMaximalGeneralPositionSet_kneserGraphTwoStar_fin_five :
    (kneserGraph (Fin 5) 2).IsMaximalGeneralPositionSet (kneserGraphTwoStar (0 : Fin 5)) ∧
      (kneserGraphTwoStar (0 : Fin 5)).ncard = 4 := by
  refine ⟨(kneserGraph.isMaximalGeneralPositionSet_two_iff (by decide)).mpr
    (Or.inr (Or.inl ⟨0, rfl⟩)), ?_⟩
  rw [ncard_kneserGraphTwoStar]; decide

/-- Transition witness (`n = 6`): `(kneserGraph (Fin 6) 2).lowerGeneralPositionNumber = 3`. -/
theorem lowerGeneralPositionNumber_kneserGraph_fin_six_two :
    (kneserGraph (Fin 6) 2).lowerGeneralPositionNumber = 3 := by
  rw [lowerGeneralPositionNumber_kneserGraph_two (by decide)]; decide

/-- Transition witness (`n = 6`): `(kneserGraph (Fin 6) 2).generalPositionNumber = 6`. -/
theorem generalPositionNumber_kneserGraph_fin_six_two :
    (kneserGraph (Fin 6) 2).generalPositionNumber = 6 := by
  rw [generalPositionNumber_kneserGraph_two (by decide)]; decide

/-- Threshold witness (`n = 7`): `(kneserGraph (Fin 7) 2).lowerGeneralPositionNumber = 3`. -/
theorem lowerGeneralPositionNumber_kneserGraph_fin_seven_two :
    (kneserGraph (Fin 7) 2).lowerGeneralPositionNumber = 3 := by
  rw [lowerGeneralPositionNumber_kneserGraph_two (by decide)]; decide

/-- Threshold witness (`n = 7`): `(kneserGraph (Fin 7) 2).generalPositionNumber = 6`. -/
theorem generalPositionNumber_kneserGraph_fin_seven_two :
    (kneserGraph (Fin 7) 2).generalPositionNumber = 6 := by
  rw [generalPositionNumber_kneserGraph_two (by decide)]; decide

/-- Intermediate regime witness (`n = 8`):
`(kneserGraph (Fin 8) 2).lowerGeneralPositionNumber = 4`. -/
theorem lowerGeneralPositionNumber_kneserGraph_fin_eight_two :
    (kneserGraph (Fin 8) 2).lowerGeneralPositionNumber = 4 := by
  rw [lowerGeneralPositionNumber_kneserGraph_two (by decide)]; decide

/-- Intermediate regime witness (`n = 8`):
`(kneserGraph (Fin 8) 2).generalPositionNumber = 7`. -/
theorem generalPositionNumber_kneserGraph_fin_eight_two :
    (kneserGraph (Fin 8) 2).generalPositionNumber = 7 := by
  rw [generalPositionNumber_kneserGraph_two (by decide)]; decide

/-- Asymptotic regime witness (`n = 12`):
`(kneserGraph (Fin 12) 2).lowerGeneralPositionNumber = 6`. -/
theorem lowerGeneralPositionNumber_kneserGraph_fin_twelve_two :
    (kneserGraph (Fin 12) 2).lowerGeneralPositionNumber = 6 := by
  rw [lowerGeneralPositionNumber_kneserGraph_two (by decide)]; decide

/-- Asymptotic regime witness (`n = 12`):
`(kneserGraph (Fin 12) 2).generalPositionNumber = 11`. -/
theorem generalPositionNumber_kneserGraph_fin_twelve_two :
    (kneserGraph (Fin 12) 2).generalPositionNumber = 11 := by
  rw [generalPositionNumber_kneserGraph_two (by decide)]; decide

end ConcreteWitnesses

end SimpleGraph
