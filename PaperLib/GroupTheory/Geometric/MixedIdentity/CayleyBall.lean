module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.Presentation.Length

/-!
# Marked Cayley Ball Isomorphisms and Short-Word Relator Equivalence

This module develops rooted marked Cayley ball isomorphisms `PaperLib.Group.MarkedBallIso`
between groups equipped with finite generator tuples `S₁ : Fin k → G₁` and `S₂ : Fin k → G₂`,
and proves the exact equivalence between isomorphism of marked Cayley balls of radius $r$ and
agreement of relators of reduced word length at most $2r + 1$, under standard Lean axioms.

To guard against `Group.wordLength`'s totalized default (`0` outside `Subgroup.closure`), the
vertex ball `PaperLib.Group.markedBallSet S r` explicitly requires `g ∈ Subgroup.closure
(Set.range S)` alongside `Group.wordLength (Set.range S) g ≤ r`, which coincides with
`{g | Group.wordLength (Set.range S) g ≤ r}` whenever `S` generates `G` and equals the set of
all `FreeGroup.lift S w` for words $w$ of length $\le r$.

## Main definitions

* `PaperLib.Group.markedBallSet`: closed Cayley vertex ball of radius $r$ with respect to a
  finite tuple of generators.
* `PaperLib.Group.MarkedBallIso`: rooted generator-preserving graph isomorphism of marked Cayley
  balls.

## Main results

* `PaperLib.Group.markedBallSet_def`, `PaperLib.Group.mem_markedBallSet_iff`,
  `PaperLib.Group.one_mem_markedBallSet`, `PaperLib.Group.markedBallSet_mono`,
  `PaperLib.Group.markedBallSet_eq_setOf_wordLength_le_of_closure_eq_top`: basic API for
  `PaperLib.Group.markedBallSet`.
* `PaperLib.Group.markedBallIso_def`, `PaperLib.Group.markedBallIso_iff`,
  `PaperLib.Group.MarkedBallIso.refl`, `PaperLib.Group.MarkedBallIso.symm`,
  `PaperLib.Group.MarkedBallIso.trans`, `PaperLib.Group.MarkedBallIso.mono`: equivalence-relation
  and radius-monotonicity properties of marked Cayley ball isomorphisms.
* `PaperLib.Group.wordLength_range_le_freeGroup_wordLength`,
  `PaperLib.Group.exists_freeGroup_wordLength_le_of_wordLength_le`,
  `PaperLib.Group.mem_markedBallSet_iff_exists_freeGroup`,
  `PaperLib.Group.MarkedBallIso.lift_eq_of_wordLength_le`,
  `PaperLib.Group.MarkedBallIso.lift_eq_one_iff`,
  `PaperLib.Group.MarkedBallIso.lift_eq_one_iff_of_le`,
  `PaperLib.Group.markedBallIso_of_lift_eq_one_iff`,
  `PaperLib.Group.markedBallIso_iff_forall_lift_eq_one_iff`: evaluation of free-group words on
  marked Cayley balls and the $(2r + 1)$-relator equivalence theorem.
* `PaperLib.Group.markedBallIso_zmod_four_int_one`,
  `PaperLib.Group.not_markedBallIso_zmod_two_int_two`: positive and negative witnesses separating
  $(\mathbb{Z}/4\mathbb{Z}, \{1\})$ at radius $1$ and $(\mathbb{Z}/2\mathbb{Z}, \{1\})$ at
  radius $2$ from $(\mathbb{Z}, \{1\})$.

## References

* R. I. Grigorchuk, *Degrees of growth of finitely generated groups, and the theory of invariant
  means*, Math. USSR-Izv. 25 (1985), 259–300, doi:10.1070/im1985v025n02abeh001281.
* C. Champetier and V. Guirardel, *Limit groups as limits of free groups*, Israel J. Math. 146
  (2005), 1–75, doi:10.1007/bf02773526.
* J. Meier, *Groups, Graphs and Trees*, Cambridge University Press, Cambridge, 2008,
  doi:10.1017/cbo9781139167505.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (2001, reprint of 1977 ed.),
  Classics in Mathematics, Springer-Verlag, Berlin, doi:10.1007/978-3-642-61896-3.
-/

public section

namespace PaperLib

namespace Group

open _root_.Group

section MarkedBallIso

/-- The closed Cayley vertex ball
$\{g \in \langle \mathrm{ran}(S) \rangle : |g|_{\mathrm{ran}(S)} \le r\}$ of radius $r$ with
respect to a `Fin k`-indexed family $S : \mathrm{Fin}\,k \to G$. -/
@[expose] def markedBallSet {k : ℕ} {G : Type*} [_root_.Group G] (S : Fin k → G) (r : ℕ) :
    Set G :=
  { g : G | g ∈ Subgroup.closure (Set.range S) ∧ wordLength (Set.range S) g ≤ r }

/-- Definitional unfolding of `PaperLib.Group.markedBallSet`. -/
lemma markedBallSet_def {k : ℕ} {G : Type*} [_root_.Group G] (S : Fin k → G) (r : ℕ) :
    markedBallSet S r =
      { g : G | g ∈ Subgroup.closure (Set.range S) ∧ wordLength (Set.range S) g ≤ r } := rfl

/-- Membership characterization for `PaperLib.Group.markedBallSet`. -/
@[simp, grind =]
lemma mem_markedBallSet_iff {k : ℕ} {G : Type*} [_root_.Group G]
    {S : Fin k → G} {r : ℕ} {g : G} :
    g ∈ markedBallSet S r ↔
      g ∈ Subgroup.closure (Set.range S) ∧ wordLength (Set.range S) g ≤ r := Iff.rfl

/-- The identity element $1 \in G$ lies in every marked Cayley ball
`PaperLib.Group.markedBallSet S r`. -/
lemma one_mem_markedBallSet {k : ℕ} {G : Type*} [_root_.Group G] (S : Fin k → G) (r : ℕ) :
    (1 : G) ∈ markedBallSet S r :=
  ⟨Subgroup.one_mem _, by simp⟩

/-- Monotonicity of `PaperLib.Group.markedBallSet` in the radius. -/
lemma markedBallSet_mono {k : ℕ} {G : Type*} [_root_.Group G] (S : Fin k → G) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : markedBallSet S r₁ ⊆ markedBallSet S r₂ :=
  fun _ hg ↦ ⟨hg.1, hg.2.trans hr⟩

/-- When `Subgroup.closure (Set.range S) = ⊤`, `PaperLib.Group.markedBallSet S r` simplifies to
`{g : G | wordLength (Set.range S) g ≤ r}`. -/
lemma markedBallSet_eq_setOf_wordLength_le_of_closure_eq_top {k : ℕ} {G : Type*} [_root_.Group G]
    {S : Fin k → G} (hS : Subgroup.closure (Set.range S) = ⊤) (r : ℕ) :
    markedBallSet S r = { g : G | wordLength (Set.range S) g ≤ r } := by
  ext g
  simp [hS]

/-- A rooted marked Cayley ball isomorphism of radius $r$ between $(G_1, S_1)$ and $(G_2, S_2)$:
there exists a bijection between `markedBallSet S₁ r` and `markedBallSet S₂ r` sending $1$ to $1$
and preserving all $S$-labeled right-multiplication edges. -/
@[expose] def MarkedBallIso {k : ℕ} {G₁ G₂ : Type*} [_root_.Group G₁] [_root_.Group G₂]
    (S₁ : Fin k → G₁) (S₂ : Fin k → G₂) (r : ℕ) : Prop :=
  ∃ φ : markedBallSet S₁ r ≃ markedBallSet S₂ r,
    (φ ⟨1, one_mem_markedBallSet S₁ r⟩ : G₂) = 1 ∧
    ∀ (u v : markedBallSet S₁ r) (i : Fin k),
      (v : G₁) = (u : G₁) * S₁ i ↔ (φ v : G₂) = (φ u : G₂) * S₂ i

/-- Definitional unfolding of `PaperLib.Group.MarkedBallIso`. -/
lemma markedBallIso_def {k : ℕ} {G₁ G₂ : Type*} [_root_.Group G₁] [_root_.Group G₂]
    (S₁ : Fin k → G₁) (S₂ : Fin k → G₂) (r : ℕ) :
    MarkedBallIso S₁ S₂ r =
      (∃ φ : markedBallSet S₁ r ≃ markedBallSet S₂ r,
        (φ ⟨1, one_mem_markedBallSet S₁ r⟩ : G₂) = 1 ∧
        ∀ (u v : markedBallSet S₁ r) (i : Fin k),
          (v : G₁) = (u : G₁) * S₁ i ↔ (φ v : G₂) = (φ u : G₂) * S₂ i) := rfl

/-- Logical characterization of `PaperLib.Group.MarkedBallIso`. -/
@[grind =]
lemma markedBallIso_iff {k : ℕ} {G₁ G₂ : Type*} [_root_.Group G₁] [_root_.Group G₂]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {r : ℕ} :
    MarkedBallIso S₁ S₂ r ↔
      ∃ φ : markedBallSet S₁ r ≃ markedBallSet S₂ r,
        (φ ⟨1, one_mem_markedBallSet S₁ r⟩ : G₂) = 1 ∧
        ∀ (u v : markedBallSet S₁ r) (i : Fin k),
          (v : G₁) = (u : G₁) * S₁ i ↔ (φ v : G₂) = (φ u : G₂) * S₂ i := Iff.rfl

/-- Reflexivity of `PaperLib.Group.MarkedBallIso`. -/
theorem MarkedBallIso.refl {k : ℕ} {G : Type*} [_root_.Group G] (S : Fin k → G) (r : ℕ) :
    MarkedBallIso S S r :=
  ⟨Equiv.refl _, rfl, fun _ _ _ ↦ Iff.rfl⟩

/-- Symmetry of `PaperLib.Group.MarkedBallIso`. -/
theorem MarkedBallIso.symm {k : ℕ} {G₁ G₂ : Type*} [_root_.Group G₁] [_root_.Group G₂]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {r : ℕ}
    (h : MarkedBallIso S₁ S₂ r) : MarkedBallIso S₂ S₁ r := by
  rcases h with ⟨φ, h1, hedge⟩
  refine ⟨φ.symm, ?_, fun u v i ↦ ?_⟩
  · have hφ1 : φ ⟨1, one_mem_markedBallSet S₁ r⟩ = ⟨1, one_mem_markedBallSet S₂ r⟩ :=
      Subtype.ext h1
    exact congrArg Subtype.val (φ.symm_apply_eq.mpr hφ1.symm)
  · simpa only [Equiv.apply_symm_apply] using (hedge (φ.symm u) (φ.symm v) i).symm

/-- Transitivity of `PaperLib.Group.MarkedBallIso`. -/
theorem MarkedBallIso.trans {k : ℕ} {G₁ G₂ G₃ : Type*}
    [_root_.Group G₁] [_root_.Group G₂] [_root_.Group G₃]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {S₃ : Fin k → G₃} {r : ℕ}
    (h₁ : MarkedBallIso S₁ S₂ r) (h₂ : MarkedBallIso S₂ S₃ r) : MarkedBallIso S₁ S₃ r := by
  rcases h₁ with ⟨φ₁, h1₁, hedge₁⟩
  rcases h₂ with ⟨φ₂, h1₂, hedge₂⟩
  refine ⟨φ₁.trans φ₂, ?_, fun u v i ↦ ?_⟩
  · have hφ1 : φ₁ ⟨1, one_mem_markedBallSet S₁ r⟩ = ⟨1, one_mem_markedBallSet S₂ r⟩ :=
      Subtype.ext h1₁
    simp only [Equiv.trans_apply, hφ1, h1₂]
  · exact (hedge₁ u v i).trans (hedge₂ (φ₁ u) (φ₁ v) i)

end MarkedBallIso

section WordEvaluation

private lemma lift_mem_closure_range {α G : Type*} [_root_.Group G] (S : α → G)
    (w : FreeGroup α) :
    FreeGroup.lift S w ∈ Subgroup.closure (Set.range S) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Subgroup.one_mem _
  | of a => rw [FreeGroup.lift_apply_of]; exact Subgroup.subset_closure ⟨a, rfl⟩
  | inv_of a =>
    rw [map_inv, FreeGroup.lift_apply_of]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨a, rfl⟩)
  | mul _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂

private lemma isWordOver_symmUnit_range_of_list {α G : Type*} [_root_.Group G] (S : α → G) :
    ∀ L : List (α × Bool),
      Monoid.IsWordOver (symmUnit (Set.range S))
        (L.map fun p ↦ cond p.2 (S p.1) (S p.1)⁻¹) (FreeGroup.lift S (FreeGroup.mk L))
  | [] => by simp
  | (i, b) :: L => by
    have ih := isWordOver_symmUnit_range_of_list S L
    have hmk : FreeGroup.mk ((i, b) :: L) = FreeGroup.mk [(i, b)] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk, List.singleton_append]
    rw [List.map_cons, hmk, map_mul]
    cases b
    · change Monoid.IsWordOver (symmUnit (Set.range S)) ((S i)⁻¹ :: _)
        (FreeGroup.lift S (FreeGroup.of i)⁻¹ * FreeGroup.lift S (FreeGroup.mk L))
      rw [map_inv, FreeGroup.lift_apply_of]
      exact ih.cons (inv_mem_symmUnit_of_mem (subset_symmUnit (Set.range S) ⟨i, rfl⟩))
    · change Monoid.IsWordOver (symmUnit (Set.range S)) (S i :: _)
        (FreeGroup.lift S (FreeGroup.of i) * FreeGroup.lift S (FreeGroup.mk L))
      rw [FreeGroup.lift_apply_of]
      exact ih.cons (subset_symmUnit (Set.range S) ⟨i, rfl⟩)

/-- The group word length of `FreeGroup.lift S w` over `Set.range S` is at most the reduced
word length `FreeGroup.wordLength w`. -/
theorem wordLength_range_le_freeGroup_wordLength {α G : Type*} [_root_.Group G]
    (S : α → G) (w : FreeGroup α) :
    wordLength (Set.range S) (FreeGroup.lift S w) ≤ FreeGroup.wordLength w := by
  classical
  have hword := isWordOver_symmUnit_range_of_list S w.toWord
  rw [FreeGroup.mk_toWord] at hword
  calc wordLength (Set.range S) (FreeGroup.lift S w)
      ≤ (w.toWord.map fun p ↦ cond p.2 (S p.1) (S p.1)⁻¹).length :=
        Monoid.setWordLength_le_length hword
    _ = FreeGroup.wordLength w := by rw [List.length_map, FreeGroup.wordLength_def]

/-- Every free-group word $w$ of reduced length at most $r$ evaluates under `FreeGroup.lift S`
into `PaperLib.Group.markedBallSet S r`. -/
lemma lift_mem_markedBallSet_of_wordLength_le {k : ℕ} {G : Type*} [_root_.Group G]
    (S : Fin k → G) {r : ℕ} {w : FreeGroup (Fin k)} (hw : FreeGroup.wordLength w ≤ r) :
    FreeGroup.lift S w ∈ markedBallSet S r :=
  ⟨lift_mem_closure_range S w, (wordLength_range_le_freeGroup_wordLength S w).trans hw⟩

private lemma exists_freeGroup_wordLength_le_of_isWordOver {α G : Type*} [_root_.Group G]
    (S : α → G) :
    ∀ {L : List G}, (∀ a ∈ L, a ∈ symmUnit (Set.range S)) →
      ∃ w : FreeGroup α, FreeGroup.wordLength w ≤ L.length ∧ FreeGroup.lift S w = L.prod
  | [], _ => ⟨1, by simp⟩
  | a :: L, hL => by
    obtain ⟨w, hlen, hprod⟩ := exists_freeGroup_wordLength_le_of_isWordOver S
      (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
    rcases mem_symmUnit_iff.mp (hL a List.mem_cons_self) with ⟨i, rfl⟩ | ⟨i, hi⟩ | rfl
    · refine ⟨FreeGroup.of i * w, ?_, by simp [hprod]⟩
      calc FreeGroup.wordLength (FreeGroup.of i * w)
          ≤ FreeGroup.wordLength (FreeGroup.of i) + FreeGroup.wordLength w :=
            FreeGroup.wordLength_mul_le _ _
        _ ≤ 1 + L.length := by rw [FreeGroup.wordLength_of]; exact Nat.add_le_add_left hlen 1
        _ = (S i :: L).length := by simp [Nat.add_comm]
    · refine ⟨(FreeGroup.of i)⁻¹ * w, ?_, ?_⟩
      · calc FreeGroup.wordLength ((FreeGroup.of i)⁻¹ * w)
            ≤ FreeGroup.wordLength (FreeGroup.of i)⁻¹ + FreeGroup.wordLength w :=
              FreeGroup.wordLength_mul_le _ _
          _ ≤ 1 + L.length := by
            rw [FreeGroup.wordLength_inv, FreeGroup.wordLength_of]
            exact Nat.add_le_add_left hlen 1
          _ = (a :: L).length := by simp [Nat.add_comm]
      · rw [map_mul, map_inv, FreeGroup.lift_apply_of, hprod, List.prod_cons, hi, inv_inv]
    · exact ⟨w, hlen.trans (Nat.le_succ _), by simp [hprod]⟩

/-- Every element $g \in \langle \mathrm{ran}(S) \rangle$ with
`Group.wordLength (Set.range S) g ≤ r` is the image `FreeGroup.lift S w` of a free-group word $w$
with `FreeGroup.wordLength w ≤ r`. -/
theorem exists_freeGroup_wordLength_le_of_wordLength_le {α G : Type*} [_root_.Group G]
    {S : α → G} {r : ℕ} {g : G} (hg : g ∈ Subgroup.closure (Set.range S))
    (hle : wordLength (Set.range S) g ≤ r) :
    ∃ w : FreeGroup α, FreeGroup.wordLength w ≤ r ∧ FreeGroup.lift S w = g := by
  have hg' : g ∈ Submonoid.closure (symmUnit (Set.range S)) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  obtain ⟨L, hL, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg'
  obtain ⟨w, hw_len, hw_prod⟩ := exists_freeGroup_wordLength_le_of_isWordOver S hL.1
  exact ⟨w, hw_len.trans (hlen.trans_le hle), hw_prod.trans hL.2⟩

/-- Membership in `PaperLib.Group.markedBallSet S r` is equivalent to representability by a
free-group word of reduced length at most $r$. -/
theorem mem_markedBallSet_iff_exists_freeGroup {k : ℕ} {G : Type*} [_root_.Group G]
    {S : Fin k → G} {r : ℕ} {g : G} :
    g ∈ markedBallSet S r ↔
      ∃ w : FreeGroup (Fin k), FreeGroup.wordLength w ≤ r ∧ FreeGroup.lift S w = g :=
  ⟨fun ⟨hg, hle⟩ ↦ exists_freeGroup_wordLength_le_of_wordLength_le hg hle,
    fun ⟨_, hw, hval⟩ ↦ hval ▸ lift_mem_markedBallSet_of_wordLength_le S hw⟩

/-- Any witness `φ` to `PaperLib.Group.MarkedBallIso S₁ S₂ r` intertwines `FreeGroup.lift S₁` and
`FreeGroup.lift S₂` on all free-group elements of reduced word length at most $r$. -/
theorem MarkedBallIso.lift_eq_of_wordLength_le {k : ℕ} {G₁ G₂ : Type*}
    [_root_.Group G₁] [_root_.Group G₂]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {r : ℕ}
    (φ : markedBallSet S₁ r ≃ markedBallSet S₂ r)
    (h1 : (φ ⟨1, one_mem_markedBallSet S₁ r⟩ : G₂) = 1)
    (hedge : ∀ (u v : markedBallSet S₁ r) (i : Fin k),
      (v : G₁) = (u : G₁) * S₁ i ↔ (φ v : G₂) = (φ u : G₂) * S₂ i)
    {w : FreeGroup (Fin k)} (hw : FreeGroup.wordLength w ≤ r) :
    (φ ⟨FreeGroup.lift S₁ w, lift_mem_markedBallSet_of_wordLength_le S₁ hw⟩ : G₂) =
      FreeGroup.lift S₂ w := by
  classical
  suffices h : ∀ (n : ℕ) (hnr : n ≤ r) (w₀ : FreeGroup (Fin k))
      (hw₀ : FreeGroup.wordLength w₀ = n),
      (φ ⟨FreeGroup.lift S₁ w₀,
        lift_mem_markedBallSet_of_wordLength_le S₁ (hw₀.trans_le hnr)⟩ : G₂) =
        FreeGroup.lift S₂ w₀ from
    h (FreeGroup.wordLength w) hw w rfl
  intro n hnr
  induction n with
  | zero =>
    intro w₀ hw0
    have hw1 : w₀ = 1 := FreeGroup.wordLength_eq_zero_iff.mp hw0
    subst hw1
    simpa [map_one] using h1
  | succ n ih =>
    intro w₀ hwn
    have hL_len : w₀.toWord.length = n + 1 := by
      rwa [← FreeGroup.wordLength_def w₀]
    have hL_ne : w₀.toWord ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hL_len
      omega
    let L' := w₀.toWord.dropLast
    let last := w₀.toWord.getLast hL_ne
    have hsplit : w₀.toWord = L' ++ [last] := (List.dropLast_append_getLast hL_ne).symm
    have hred_L' : FreeGroup.IsReduced L' :=
      FreeGroup.isReduced_toWord.infix ⟨[], [last], hsplit.symm⟩
    let w' := FreeGroup.mk L'
    have hw'_toWord : w'.toWord = L' := by
      rw [FreeGroup.toWord_mk, hred_L'.reduce_eq]
    have hw'_len : FreeGroup.wordLength w' = n := by
      rw [FreeGroup.wordLength_def, hw'_toWord, List.length_dropLast, hL_len]
      omega
    have hw'_ih := ih (Nat.le_of_succ_le hnr) w' hw'_len
    have hw_eq : w₀ = w' * FreeGroup.mk [last] := by
      rw [← FreeGroup.mk_toWord (x := w₀), hsplit, ← FreeGroup.mul_mk]
    let u : markedBallSet S₁ r :=
      ⟨FreeGroup.lift S₁ w', lift_mem_markedBallSet_of_wordLength_le S₁ (by rw [hw'_len]; omega)⟩
    let v : markedBallSet S₁ r :=
      ⟨FreeGroup.lift S₁ w₀, lift_mem_markedBallSet_of_wordLength_le S₁ (by omega)⟩
    rcases last with ⟨i, b⟩
    cases b
    · have hw_mul : w' = w₀ * FreeGroup.of i := by
        rw [hw_eq, mul_assoc]
        have hinv : FreeGroup.mk [(i, false)] * FreeGroup.of i = 1 := by
          change (FreeGroup.of i)⁻¹ * FreeGroup.of i = 1
          exact inv_mul_cancel _
        rw [hinv, mul_one]
      have huv : (u : G₁) = (v : G₁) * S₁ i := by
        change FreeGroup.lift S₁ w' = FreeGroup.lift S₁ w₀ * S₁ i
        rw [hw_mul, map_mul, FreeGroup.lift_apply_of]
      have hφ_uv : (φ u : G₂) = (φ v : G₂) * S₂ i := (hedge v u i).mp huv
      have hS2 : FreeGroup.lift S₂ w' = FreeGroup.lift S₂ w₀ * S₂ i := by
        rw [hw_mul, map_mul, FreeGroup.lift_apply_of]
      exact mul_right_cancel (b := S₂ i) (hφ_uv.symm.trans (hw'_ih.trans hS2))
    · have hw_mul : w₀ = w' * FreeGroup.of i := hw_eq
      have huv : (v : G₁) = (u : G₁) * S₁ i := by
        change FreeGroup.lift S₁ w₀ = FreeGroup.lift S₁ w' * S₁ i
        rw [hw_mul, map_mul, FreeGroup.lift_apply_of]
      have hφ_uv : (φ v : G₂) = (φ u : G₂) * S₂ i := (hedge u v i).mp huv
      rw [hφ_uv, hw'_ih, hw_mul, map_mul, FreeGroup.lift_apply_of]

private lemma mem_markedBallSet_apply_of_mem {k : ℕ} {G₁ G₂ : Type*}
    [_root_.Group G₁] [_root_.Group G₂]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (φ : markedBallSet S₁ r₂ ≃ markedBallSet S₂ r₂)
    (h1 : (φ ⟨1, one_mem_markedBallSet S₁ r₂⟩ : G₂) = 1)
    (hedge : ∀ (u v : markedBallSet S₁ r₂) (i : Fin k),
      (v : G₁) = (u : G₁) * S₁ i ↔ (φ v : G₂) = (φ u : G₂) * S₂ i)
    (u : markedBallSet S₁ r₁) :
    (φ ⟨u.1, markedBallSet_mono S₁ hr u.2⟩ : G₂) ∈ markedBallSet S₂ r₁ := by
  obtain ⟨w, hw_len, hw_val⟩ := mem_markedBallSet_iff_exists_freeGroup.mp u.2
  have hlift := MarkedBallIso.lift_eq_of_wordLength_le φ h1 hedge (hw_len.trans hr)
  have hsub : (⟨FreeGroup.lift S₁ w, lift_mem_markedBallSet_of_wordLength_le S₁
      (hw_len.trans hr)⟩ : markedBallSet S₁ r₂) = ⟨u.1, markedBallSet_mono S₁ hr u.2⟩ :=
    Subtype.ext hw_val
  rw [hsub] at hlift
  rw [hlift]
  exact lift_mem_markedBallSet_of_wordLength_le S₂ hw_len

/-- Radius monotonicity of `PaperLib.Group.MarkedBallIso`. -/
theorem MarkedBallIso.mono {k : ℕ} {G₁ G₂ : Type*} [_root_.Group G₁] [_root_.Group G₂]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : MarkedBallIso S₁ S₂ r₂) : MarkedBallIso S₁ S₂ r₁ := by
  rcases h with ⟨φ, h1, hedge⟩
  have h1' : (φ.symm ⟨1, one_mem_markedBallSet S₂ r₂⟩ : G₁) = 1 := by
    have hφ1 : φ ⟨1, one_mem_markedBallSet S₁ r₂⟩ = ⟨1, one_mem_markedBallSet S₂ r₂⟩ :=
      Subtype.ext h1
    exact congrArg Subtype.val (φ.symm_apply_eq.mpr hφ1.symm)
  have hedge' : ∀ (a b : markedBallSet S₂ r₂) (i : Fin k),
      (b : G₂) = (a : G₂) * S₂ i ↔ (φ.symm b : G₁) = (φ.symm a : G₁) * S₁ i := fun a b i ↦ by
    simpa only [Equiv.apply_symm_apply] using (hedge (φ.symm a) (φ.symm b) i).symm
  let toFun : markedBallSet S₁ r₁ → markedBallSet S₂ r₁ := fun u ↦
    ⟨(φ ⟨u.1, markedBallSet_mono S₁ hr u.2⟩ : G₂),
      mem_markedBallSet_apply_of_mem hr φ h1 hedge u⟩
  let invFun : markedBallSet S₂ r₁ → markedBallSet S₁ r₁ := fun v ↦
    ⟨(φ.symm ⟨v.1, markedBallSet_mono S₂ hr v.2⟩ : G₁),
      mem_markedBallSet_apply_of_mem hr φ.symm h1' hedge' v⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_, fun u v i ↦ ?_⟩
  · intro u
    apply Subtype.ext
    change (φ.symm ⟨(φ ⟨u.1, markedBallSet_mono S₁ hr u.2⟩ : G₂), _⟩ : G₁) = u.1
    rw [Subtype.coe_eta, φ.symm_apply_apply]
  · intro v
    apply Subtype.ext
    change (φ ⟨(φ.symm ⟨v.1, markedBallSet_mono S₂ hr v.2⟩ : G₁), _⟩ : G₂) = v.1
    rw [Subtype.coe_eta, φ.apply_symm_apply]
  · exact h1
  · exact hedge ⟨u.1, markedBallSet_mono S₁ hr u.2⟩ ⟨v.1, markedBallSet_mono S₁ hr v.2⟩ i

/-- If `PaperLib.Group.MarkedBallIso S₁ S₂ r` holds, then
`FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₂ w = 1` for every free-group word $w$ with
`FreeGroup.wordLength w ≤ 2 * r + 1`. -/
theorem MarkedBallIso.lift_eq_one_iff_of_le {k : ℕ} {G₁ G₂ : Type*}
    [_root_.Group G₁] [_root_.Group G₂]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {r : ℕ}
    (h : MarkedBallIso S₁ S₂ r) {w : FreeGroup (Fin k)}
    (hw : FreeGroup.wordLength w ≤ 2 * r + 1) :
    FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₂ w = 1 := by
  classical
  rcases h with ⟨φ, h1, hedge⟩
  by_cases hwr : FreeGroup.wordLength w ≤ r
  · have hlift := MarkedBallIso.lift_eq_of_wordLength_le φ h1 hedge hwr
    constructor
    · intro hw1
      have hsub : (⟨FreeGroup.lift S₁ w, lift_mem_markedBallSet_of_wordLength_le S₁ hwr⟩ :
          markedBallSet S₁ r) = ⟨1, one_mem_markedBallSet S₁ r⟩ := Subtype.ext hw1
      rw [← hlift, hsub, h1]
    · intro hw2
      have hsub : φ ⟨FreeGroup.lift S₁ w, lift_mem_markedBallSet_of_wordLength_le S₁ hwr⟩ =
          φ ⟨1, one_mem_markedBallSet S₁ r⟩ := Subtype.ext (hlift.trans (hw2.trans h1.symm))
      exact congrArg Subtype.val (φ.injective hsub)
  · have hlt : r < w.toWord.length := by
      rw [← FreeGroup.wordLength_def w]
      omega
    have hlen_le : w.toWord.length ≤ 2 * r + 1 := by
      rwa [← FreeGroup.wordLength_def w]
    let L₁ := w.toWord.take r
    let L₂ := w.toWord.drop (r + 1)
    let p := w.toWord[r]
    have hsplit : w.toWord = L₁ ++ p :: L₂ := by
      simp [L₁, L₂, p]
    have hred₁ : FreeGroup.IsReduced L₁ :=
      FreeGroup.isReduced_toWord.infix ⟨[], p :: L₂, hsplit.symm⟩
    have hred₂ : FreeGroup.IsReduced L₂ :=
      FreeGroup.isReduced_toWord.infix ⟨L₁ ++ [p], [], by
        rw [List.append_nil, List.append_assoc, List.singleton_append, ← hsplit]⟩
    let u := FreeGroup.mk L₁
    let v := (FreeGroup.mk L₂)⁻¹
    have hu_len : FreeGroup.wordLength u ≤ r := by
      rw [FreeGroup.wordLength_def, FreeGroup.toWord_mk, hred₁.reduce_eq, List.length_take]
      exact Nat.min_le_left _ _
    have hv_len : FreeGroup.wordLength v ≤ r := by
      rw [FreeGroup.wordLength_inv, FreeGroup.wordLength_def, FreeGroup.toWord_mk,
        hred₂.reduce_eq, List.length_drop]
      omega
    have hw_eq : w = u * FreeGroup.mk [p] * v⁻¹ := by
      have hv_inv : v⁻¹ = FreeGroup.mk L₂ := inv_inv _
      rw [hv_inv, ← FreeGroup.mk_toWord (x := w), hsplit, mul_assoc, FreeGroup.mul_mk,
        FreeGroup.mul_mk]
      rfl
    have hφu := MarkedBallIso.lift_eq_of_wordLength_le φ h1 hedge hu_len
    have hφv := MarkedBallIso.lift_eq_of_wordLength_le φ h1 hedge hv_len
    let uBall : markedBallSet S₁ r :=
      ⟨FreeGroup.lift S₁ u, lift_mem_markedBallSet_of_wordLength_le S₁ hu_len⟩
    let vBall : markedBallSet S₁ r :=
      ⟨FreeGroup.lift S₁ v, lift_mem_markedBallSet_of_wordLength_le S₁ hv_len⟩
    rcases p with ⟨i, b⟩
    cases b
    · have hS1 : FreeGroup.lift S₁ w = 1 ↔ (uBall : G₁) = (vBall : G₁) * S₁ i := by
        change FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₁ u = FreeGroup.lift S₁ v * S₁ i
        rw [hw_eq, map_mul, map_mul, map_inv]
        have hp : FreeGroup.lift S₁ (FreeGroup.mk [(i, false)]) = (S₁ i)⁻¹ := by
          change FreeGroup.lift S₁ (FreeGroup.of i)⁻¹ = (S₁ i)⁻¹
          rw [map_inv, FreeGroup.lift_apply_of]
        rw [hp, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      have hS2 : FreeGroup.lift S₂ w = 1 ↔ (φ uBall : G₂) = (φ vBall : G₂) * S₂ i := by
        rw [hφu, hφv, hw_eq, map_mul, map_mul, map_inv]
        have hp : FreeGroup.lift S₂ (FreeGroup.mk [(i, false)]) = (S₂ i)⁻¹ := by
          change FreeGroup.lift S₂ (FreeGroup.of i)⁻¹ = (S₂ i)⁻¹
          rw [map_inv, FreeGroup.lift_apply_of]
        rw [hp, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact hS1.trans ((hedge vBall uBall i).trans hS2.symm)
    · have hS1 : FreeGroup.lift S₁ w = 1 ↔ (vBall : G₁) = (uBall : G₁) * S₁ i := by
        change FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₁ v = FreeGroup.lift S₁ u * S₁ i
        rw [hw_eq, map_mul, map_mul, map_inv]
        have hp : FreeGroup.lift S₁ (FreeGroup.mk [(i, true)]) = S₁ i := by
          change FreeGroup.lift S₁ (FreeGroup.of i) = S₁ i
          rw [FreeGroup.lift_apply_of]
        rw [hp, mul_inv_eq_one, eq_comm]
      have hS2 : FreeGroup.lift S₂ w = 1 ↔ (φ vBall : G₂) = (φ uBall : G₂) * S₂ i := by
        rw [hφu, hφv, hw_eq, map_mul, map_mul, map_inv]
        have hp : FreeGroup.lift S₂ (FreeGroup.mk [(i, true)]) = S₂ i := by
          change FreeGroup.lift S₂ (FreeGroup.of i) = S₂ i
          rw [FreeGroup.lift_apply_of]
        rw [hp, mul_inv_eq_one, eq_comm]
      exact hS1.trans ((hedge uBall vBall i).trans hS2.symm)

/-- If `PaperLib.Group.MarkedBallIso S₁ S₂ r` holds, then
`FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₂ w = 1` for every free-group word $w$ with
`FreeGroup.wordLength w ≤ r`. -/
theorem MarkedBallIso.lift_eq_one_iff {k : ℕ} {G₁ G₂ : Type*} [_root_.Group G₁] [_root_.Group G₂]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {r : ℕ}
    (h : MarkedBallIso S₁ S₂ r) {w : FreeGroup (Fin k)} (hw : FreeGroup.wordLength w ≤ r) :
    FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₂ w = 1 :=
  h.lift_eq_one_iff_of_le (by omega)

/-- Converse characterization of `PaperLib.Group.MarkedBallIso`: if
`FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₂ w = 1` holds for all free-group words $w$ of reduced
length at most $2r + 1$, then `PaperLib.Group.MarkedBallIso S₁ S₂ r` holds. -/
theorem markedBallIso_of_lift_eq_one_iff {k : ℕ} {G₁ G₂ : Type*}
    [_root_.Group G₁] [_root_.Group G₂]
    {S₁ : Fin k → G₁} {S₂ : Fin k → G₂} {r : ℕ}
    (hiff : ∀ w : FreeGroup (Fin k), FreeGroup.wordLength w ≤ 2 * r + 1 →
      (FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₂ w = 1)) :
    MarkedBallIso S₁ S₂ r := by
  classical
  have hw₁ : ∀ u : markedBallSet S₁ r,
      ∃ w : FreeGroup (Fin k), FreeGroup.wordLength w ≤ r ∧ FreeGroup.lift S₁ w = u := fun u ↦
    mem_markedBallSet_iff_exists_freeGroup.mp u.2
  have hw₂ : ∀ v : markedBallSet S₂ r,
      ∃ w : FreeGroup (Fin k), FreeGroup.wordLength w ≤ r ∧ FreeGroup.lift S₂ w = v := fun v ↦
    mem_markedBallSet_iff_exists_freeGroup.mp v.2
  let w₁ : markedBallSet S₁ r → FreeGroup (Fin k) := fun u ↦ Classical.choose (hw₁ u)
  let w₂ : markedBallSet S₂ r → FreeGroup (Fin k) := fun v ↦ Classical.choose (hw₂ v)
  have hw₁_len : ∀ u, FreeGroup.wordLength (w₁ u) ≤ r := fun u ↦ (Classical.choose_spec (hw₁ u)).1
  have hw₁_val : ∀ u, FreeGroup.lift S₁ (w₁ u) = u := fun u ↦ (Classical.choose_spec (hw₁ u)).2
  have hw₂_len : ∀ v, FreeGroup.wordLength (w₂ v) ≤ r := fun v ↦ (Classical.choose_spec (hw₂ v)).1
  have hw₂_val : ∀ v, FreeGroup.lift S₂ (w₂ v) = v := fun v ↦ (Classical.choose_spec (hw₂ v)).2
  let toFun : markedBallSet S₁ r → markedBallSet S₂ r := fun u ↦
    ⟨FreeGroup.lift S₂ (w₁ u), lift_mem_markedBallSet_of_wordLength_le S₂ (hw₁_len u)⟩
  let invFun : markedBallSet S₂ r → markedBallSet S₁ r := fun v ↦
    ⟨FreeGroup.lift S₁ (w₂ v), lift_mem_markedBallSet_of_wordLength_le S₁ (hw₂_len v)⟩
  have hleft : ∀ u : markedBallSet S₁ r, invFun (toFun u) = u := fun u ↦ by
    apply Subtype.ext
    have hlen : FreeGroup.wordLength ((w₁ u)⁻¹ * w₂ (toFun u)) ≤ 2 * r + 1 := by
      calc FreeGroup.wordLength ((w₁ u)⁻¹ * w₂ (toFun u))
          ≤ FreeGroup.wordLength (w₁ u)⁻¹ + FreeGroup.wordLength (w₂ (toFun u)) :=
            FreeGroup.wordLength_mul_le _ _
        _ ≤ r + r := by
          rw [FreeGroup.wordLength_inv]
          exact Nat.add_le_add (hw₁_len u) (hw₂_len (toFun u))
        _ ≤ 2 * r + 1 := by omega
    have h2 : FreeGroup.lift S₂ ((w₁ u)⁻¹ * w₂ (toFun u)) = 1 := by
      rw [map_mul, map_inv, hw₂_val (toFun u)]
      change (FreeGroup.lift S₂ (w₁ u))⁻¹ * FreeGroup.lift S₂ (w₁ u) = 1
      simp
    have h1 : FreeGroup.lift S₁ ((w₁ u)⁻¹ * w₂ (toFun u)) = 1 :=
      (hiff _ hlen).mpr h2
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm.trans (hw₁_val u)
  have hright : ∀ v : markedBallSet S₂ r, toFun (invFun v) = v := fun v ↦ by
    apply Subtype.ext
    have hlen : FreeGroup.wordLength ((w₂ v)⁻¹ * w₁ (invFun v)) ≤ 2 * r + 1 := by
      calc FreeGroup.wordLength ((w₂ v)⁻¹ * w₁ (invFun v))
          ≤ FreeGroup.wordLength (w₂ v)⁻¹ + FreeGroup.wordLength (w₁ (invFun v)) :=
            FreeGroup.wordLength_mul_le _ _
        _ ≤ r + r := by
          rw [FreeGroup.wordLength_inv]
          exact Nat.add_le_add (hw₂_len v) (hw₁_len (invFun v))
        _ ≤ 2 * r + 1 := by omega
    have h1 : FreeGroup.lift S₁ ((w₂ v)⁻¹ * w₁ (invFun v)) = 1 := by
      rw [map_mul, map_inv, hw₁_val (invFun v)]
      change (FreeGroup.lift S₁ (w₂ v))⁻¹ * FreeGroup.lift S₁ (w₂ v) = 1
      simp
    have h2 : FreeGroup.lift S₂ ((w₂ v)⁻¹ * w₁ (invFun v)) = 1 :=
      (hiff _ hlen).mp h1
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2.symm.trans (hw₂_val v)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_, fun u v i ↦ ?_⟩
  · have hlen : FreeGroup.wordLength (w₁ ⟨1, one_mem_markedBallSet S₁ r⟩) ≤ 2 * r + 1 :=
      (hw₁_len _).trans (by omega)
    exact (hiff _ hlen).mp (hw₁_val ⟨1, one_mem_markedBallSet S₁ r⟩)
  · have hlen : FreeGroup.wordLength ((w₁ v)⁻¹ * (w₁ u * FreeGroup.of i)) ≤ 2 * r + 1 := by
      calc FreeGroup.wordLength ((w₁ v)⁻¹ * (w₁ u * FreeGroup.of i))
          ≤ FreeGroup.wordLength (w₁ v)⁻¹ +
              FreeGroup.wordLength (w₁ u * FreeGroup.of i) := FreeGroup.wordLength_mul_le _ _
        _ ≤ FreeGroup.wordLength (w₁ v) +
              (FreeGroup.wordLength (w₁ u) + FreeGroup.wordLength (FreeGroup.of i)) := by
            rw [FreeGroup.wordLength_inv]
            exact Nat.add_le_add_left (FreeGroup.wordLength_mul_le _ _) _
        _ ≤ r + (r + 1) := by
          rw [FreeGroup.wordLength_of]
          exact Nat.add_le_add (hw₁_len v) (Nat.add_le_add_right (hw₁_len u) 1)
        _ = 2 * r + 1 := by omega
    have hS1 : (v : G₁) = (u : G₁) * S₁ i ↔
        FreeGroup.lift S₁ ((w₁ v)⁻¹ * (w₁ u * FreeGroup.of i)) = 1 := by
      rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, hw₁_val v, hw₁_val u,
        inv_mul_eq_one]
    have hS2 : (toFun v : G₂) = (toFun u : G₂) * S₂ i ↔
        FreeGroup.lift S₂ ((w₁ v)⁻¹ * (w₁ u * FreeGroup.of i)) = 1 := by
      change FreeGroup.lift S₂ (w₁ v) = FreeGroup.lift S₂ (w₁ u) * S₂ i ↔ _
      rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, inv_mul_eq_one]
    exact hS1.trans ((hiff _ hlen).trans hS2.symm)

/-- Exact characterization of marked Cayley ball isomorphism: `PaperLib.Group.MarkedBallIso S₁ S₂ r`
holds if and only if `S₁` and `S₂` satisfy the same free-group relators of reduced word length
at most $2r + 1$. -/
theorem markedBallIso_iff_forall_lift_eq_one_iff {k : ℕ} {G₁ G₂ : Type*}
    [_root_.Group G₁] [_root_.Group G₂]
    (S₁ : Fin k → G₁) (S₂ : Fin k → G₂) (r : ℕ) :
    MarkedBallIso S₁ S₂ r ↔
      ∀ w : FreeGroup (Fin k), FreeGroup.wordLength w ≤ 2 * r + 1 →
        (FreeGroup.lift S₁ w = 1 ↔ FreeGroup.lift S₂ w = 1) :=
  ⟨fun h _ hw ↦ h.lift_eq_one_iff_of_le hw, markedBallIso_of_lift_eq_one_iff⟩

end WordEvaluation

section Witnesses

private lemma freeGroup_fin_one_eq_zpow (w : FreeGroup (Fin 1)) :
    ∃ n : ℤ, w = FreeGroup.of (0 : Fin 1) ^ n := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of i => exact ⟨1, by rw [Subsingleton.elim i 0, zpow_one]⟩
  | inv_of i => exact ⟨-1, by rw [Subsingleton.elim i 0, zpow_neg_one]⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨n₁, rfl⟩ := ih₁
    obtain ⟨n₂, rfl⟩ := ih₂
    exact ⟨n₁ + n₂, (zpow_add _ n₁ n₂).symm⟩

/-- Positive witness: the radius-$1$ marked Cayley ball of `Multiplicative (ZMod 4)` with
generator `1` is isomorphic to that of `Multiplicative ℤ` with generator `1`. -/
theorem markedBallIso_zmod_four_int_one :
    MarkedBallIso (k := 1) (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 4))
      (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) 1 := by
  refine markedBallIso_of_lift_eq_one_iff ?_
  intro w hw
  obtain ⟨n, rfl⟩ := freeGroup_fin_one_eq_zpow w
  rw [FreeGroup.wordLength_of_zpow] at hw
  have hS1 : FreeGroup.lift (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ZMod 4))
      (FreeGroup.of 0 ^ n) = 1 ↔ ((n : ZMod 4) = 0) := by
    rw [map_zpow, FreeGroup.lift_apply_of]
    change Multiplicative.ofAdd (n • (1 : ZMod 4)) = Multiplicative.ofAdd 0 ↔ _
    rw [Multiplicative.ofAdd.injective.eq_iff, zsmul_one]
  have hS2 : FreeGroup.lift (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ))
      (FreeGroup.of 0 ^ n) = 1 ↔ n = 0 := by
    rw [map_zpow, FreeGroup.lift_apply_of]
    change Multiplicative.ofAdd (n • (1 : ℤ)) = Multiplicative.ofAdd 0 ↔ _
    rw [Multiplicative.ofAdd.injective.eq_iff, smul_eq_mul, mul_one]
  rw [hS1, hS2, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨k, hk⟩ ↦ by omega, fun hn ↦ ⟨0, by omega⟩⟩

/-- Negative witness: the radius-$2$ marked Cayley ball of `Multiplicative (ZMod 2)` with
generator `1` is not isomorphic to that of `Multiplicative ℤ` with generator `1`. -/
theorem not_markedBallIso_zmod_two_int_two :
    ¬ MarkedBallIso (k := 1) (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2))
      (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) 2 := by
  intro h
  have hiff := h.lift_eq_one_iff (w := FreeGroup.of (0 : Fin 1) ^ (2 : ℕ)) (by simp)
  have h1 : FreeGroup.lift (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ZMod 2))
      (FreeGroup.of (0 : Fin 1) ^ (2 : ℕ)) = 1 := by
    rw [map_pow, FreeGroup.lift_apply_of]
    change Multiplicative.ofAdd ((2 : ℕ) • (1 : ZMod 2)) = 1
    rw [nsmul_one, ZMod.natCast_self, ofAdd_zero]
  have h2 : FreeGroup.lift (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ))
      (FreeGroup.of (0 : Fin 1) ^ (2 : ℕ)) = 1 := hiff.mp h1
  rw [map_pow, FreeGroup.lift_apply_of] at h2
  change Multiplicative.ofAdd ((2 : ℕ) • (1 : ℤ)) = Multiplicative.ofAdd 0 at h2
  have hz := Multiplicative.ofAdd.injective h2
  norm_num at hz

end Witnesses

end Group

end PaperLib

end
