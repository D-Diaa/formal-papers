module

public import PaperLib.SetTheory.FineStructureDeterminacy.BorelDeterminacy
public import PaperLib.SetTheory.FineStructureDeterminacy.Wadge
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.SetTheory.Descriptive.PerfectSet

import Mathlib.Topology.Baire.BaireMeasurable
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Borel Determinacy on Pruned Trees, Perfect Set Property, and Wadge Dichotomy

Unconditional formalization (under standard Lean axioms) of:
1. **Gale–Stewart open, closed, and Borel determinacy on arbitrary pruned trees**:
   `Descriptive.IsDeterminedIn`, mutual exclusivity of subtree winning strategies,
   `Descriptive.isDeterminedIn_of_isOpenIn`, `Descriptive.isDeterminedIn_of_isClosedIn`,
   Martin's Borel unraveling `Descriptive.exists_borelUnraveling_of_prunedTree`, and Martin's Borel
   determinacy `Descriptive.borel_determinacy_of_prunedTree` for arbitrary `T : PrunedTree`,
   together with specializations to product-discrete Borel payoffs
   (`Descriptive.borel_determinacy_piDiscrete`), Cantor space `ℕ → Bool`
   (`Descriptive.borel_determinacy_cantor`), and Baire space `ℕ → ℕ`
   (`Descriptive.borel_determinacy_baire`).
2. **Perfect Set Property for Borel sets**: every Borel subset of a Polish space (and in
   particular of Cantor space `ℕ → Bool`) is either countable or contains a topological embedding
   of `ℕ → Bool` (`Descriptive.perfectSetProperty_polish`,
   `Descriptive.perfectSetProperty_cantor`).
3. **Wadge Dichotomy and Martin–Monk well-foundedness**: for any Borel subsets `P, Q` of Cantor
   space `ℕ → Bool`, either `Descriptive.WadgeReducible P Q` or `Descriptive.WadgeReducible Q Pᶜ`
   (`Descriptive.wadge_dichotomy_cantor`), and `Descriptive.LipschitzStrictLT` is well-founded on
   Borel subsets of `ℕ → Bool` (`Descriptive.wellFoundedOn_lipschitzStrictLT_borel_cantor`).
4. **Non-degenerate witnesses** on Cantor space `ℕ → Bool`.
-/

public section

open Cardinal Filter Function MeasureTheory PiNat Set TopologicalSpace Topology

namespace Descriptive

section PrunedTreeDeterminacy

/-- A payoff `P : Set (ℕ → T.Alpha)` is **determined on the pruned tree `T`** if either Player I
has a subtree strategy `σ : StrategyOne T` with `[σ] ⊆ P` or Player II has a subtree strategy
`τ : StrategyTwo T` with `[τ] ⊆ Pᶜ`. -/
@[expose]
def IsDeterminedIn (T : PrunedTree) (P : Set (ℕ → T.Alpha)) : Prop :=
  (∃ σ : StrategyOne T, Tree.body σ.tree ⊆ P) ∨
    (∃ τ : StrategyTwo T, Tree.body τ.tree ⊆ Pᶜ)

/-- Definitional unfolding of `Descriptive.IsDeterminedIn`. -/
lemma isDeterminedIn_def (T : PrunedTree) (P : Set (ℕ → T.Alpha)) :
    IsDeterminedIn T P =
      ((∃ σ : StrategyOne T, Tree.body σ.tree ⊆ P) ∨
        (∃ τ : StrategyTwo T, Tree.body τ.tree ⊆ Pᶜ)) :=
  rfl

/-- Characterization of `Descriptive.IsDeterminedIn`. -/
@[simp, grind =]
lemma isDeterminedIn_iff {T : PrunedTree} {P : Set (ℕ → T.Alpha)} :
    IsDeterminedIn T P ↔
      (∃ σ : StrategyOne T, Tree.body σ.tree ⊆ P) ∨
        (∃ τ : StrategyTwo T, Tree.body τ.tree ⊆ Pᶜ) :=
  Iff.rfl

private noncomputable def jointMove {T : PrunedTree} (σ : StrategyOne T) (τ : StrategyTwo T)
    (u : List T.Alpha) (huσ : u ∈ σ.tree) (huτ : u ∈ τ.tree) : T.Alpha :=
  if he : Even u.length then (σ.even_unique huσ he).choose
  else (τ.odd_unique huτ (Nat.not_even_iff_odd.mp he)).choose

private lemma jointMove_mem_one {T : PrunedTree} (σ : StrategyOne T) (τ : StrategyTwo T)
    (u : List T.Alpha) (huσ : u ∈ σ.tree) (huτ : u ∈ τ.tree) :
    u ++ [jointMove σ τ u huσ huτ] ∈ σ.tree := by
  dsimp only [jointMove]
  split_ifs with he
  · exact (σ.even_unique huσ he).choose_spec.1
  · have hτ := (τ.odd_unique huτ (Nat.not_even_iff_odd.mp he)).choose_spec.1
    exact σ.odd_all huσ (Nat.not_even_iff_odd.mp he) _ (τ.sub hτ)

private lemma jointMove_mem_two {T : PrunedTree} (σ : StrategyOne T) (τ : StrategyTwo T)
    (u : List T.Alpha) (huσ : u ∈ σ.tree) (huτ : u ∈ τ.tree) :
    u ++ [jointMove σ τ u huσ huτ] ∈ τ.tree := by
  dsimp only [jointMove]
  split_ifs with he
  · have hσ := (σ.even_unique huσ he).choose_spec.1
    exact τ.even_all huτ he _ (σ.sub hσ)
  · exact (τ.odd_unique huτ (Nat.not_even_iff_odd.mp he)).choose_spec.1

private noncomputable def jointHist {T : PrunedTree} (σ : StrategyOne T) (τ : StrategyTwo T) :
    ∀ n : ℕ, {u : List T.Alpha // u.length = n ∧ u ∈ σ.tree ∧ u ∈ τ.tree}
  | 0 => ⟨[], rfl, σ.nonempty, τ.nonempty⟩
  | n + 1 =>
    let p := jointHist σ τ n
    ⟨p.1 ++ [jointMove σ τ p.1 p.2.2.1 p.2.2.2], by simp [p.2.1],
      jointMove_mem_one σ τ p.1 p.2.2.1 p.2.2.2,
      jointMove_mem_two σ τ p.1 p.2.2.1 p.2.2.2⟩

private noncomputable def jointPlay {T : PrunedTree} (σ : StrategyOne T) (τ : StrategyTwo T)
    (n : ℕ) : T.Alpha :=
  (jointHist σ τ (n + 1)).1[n]'(by rw [(jointHist σ τ (n + 1)).2.1]; exact Nat.lt_succ_self n)

private lemma seqPrefix_jointPlay {T : PrunedTree} (σ : StrategyOne T) (τ : StrategyTwo T)
    (n : ℕ) : seqPrefix (jointPlay σ τ) n = (jointHist σ τ n).1 := by
  induction n with
  | zero => simp [jointHist]
  | succ n ih =>
    rw [seqPrefix_succ, ih]
    change (jointHist σ τ n).1 ++ [(jointHist σ τ (n + 1)).1[n]'_] = (jointHist σ τ (n + 1)).1
    have hlen : (jointHist σ τ n).1.length = n := (jointHist σ τ n).2.1
    simp [jointHist, hlen]

/-- Any Player I strategy `σ` and Player II strategy `τ` on a pruned tree `T` share at least one
infinite play in `Tree.body σ.tree ∩ Tree.body τ.tree`. -/
theorem exists_mem_body_inter_of_strategies {T : PrunedTree}
    (σ : StrategyOne T) (τ : StrategyTwo T) :
    ∃ x : ℕ → T.Alpha, x ∈ Tree.body σ.tree ∧ x ∈ Tree.body τ.tree := by
  refine ⟨jointPlay σ τ, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [seqPrefix_jointPlay]; exact (jointHist σ τ n).2.2.1
  · rw [seqPrefix_jointPlay]; exact (jointHist σ τ n).2.2.2

/-- **Mutual exclusivity on pruned trees**: Players I and II cannot both have winning subtree
strategies for `P` on `T`. -/
theorem not_both_winning_strategies (T : PrunedTree) (P : Set (ℕ → T.Alpha)) :
    ¬ ((∃ σ : StrategyOne T, Tree.body σ.tree ⊆ P) ∧
        (∃ τ : StrategyTwo T, Tree.body τ.tree ⊆ Pᶜ)) := by
  rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  obtain ⟨x, hxσ, hxτ⟩ := exists_mem_body_inter_of_strategies σ τ
  exact hτ hxτ (hσ hxσ)

/-- **Gale–Stewart Open Determinacy on arbitrary pruned trees**: every tree-open payoff
`IsOpenIn T P` is determined on `T`. -/
theorem isDeterminedIn_of_isOpenIn (T : PrunedTree) {P : Set (ℕ → T.Alpha)}
    (hP : IsOpenIn T P) : IsDeterminedIn T P :=
  isDetermined_of_isOpenIn T hP

/-- **Gale–Stewart Closed Determinacy on arbitrary pruned trees**: every tree-closed payoff
`IsClosedIn T P` is determined on `T`. -/
theorem isDeterminedIn_of_isClosedIn (T : PrunedTree) {P : Set (ℕ → T.Alpha)}
    (hP : IsClosedIn T P) : IsDeterminedIn T P := by
  obtain ⟨T₁, c, hcl⟩ := exists_closedUnraveling T hP 0
  exact c.determinacy (isDetermined_of_isOpenIn T₁ hcl.1)

/-- Every tree-clopen payoff `IsClopenIn T P` is determined on `T`. -/
theorem isDeterminedIn_of_isClopenIn (T : PrunedTree) {P : Set (ℕ → T.Alpha)}
    (hP : IsClopenIn T P) : IsDeterminedIn T P :=
  isDeterminedIn_of_isOpenIn T hP.1

/-- The Borel measurable space on `ℕ → T.Alpha` generated by the tree-open sets `IsOpenIn T`. -/
@[instance_reducible, expose]
def prunedTreeMeasurableSpace (T : PrunedTree) : MeasurableSpace (ℕ → T.Alpha) :=
  MeasurableSpace.generateFrom {U : Set (ℕ → T.Alpha) | IsOpenIn T U}

/-- Definitional unfolding of `Descriptive.prunedTreeMeasurableSpace`. -/
lemma prunedTreeMeasurableSpace_def (T : PrunedTree) :
    prunedTreeMeasurableSpace T =
      MeasurableSpace.generateFrom {U : Set (ℕ → T.Alpha) | IsOpenIn T U} :=
  rfl

/-- A set `P : Set (ℕ → T.Alpha)` is **Borel on the pruned tree `T`** (`IsBorelIn T P`) when it
is measurable with respect to the σ-algebra generated by `IsOpenIn T`. -/
@[expose]
def IsBorelIn (T : PrunedTree) (P : Set (ℕ → T.Alpha)) : Prop :=
  @MeasurableSet (ℕ → T.Alpha) (prunedTreeMeasurableSpace T) P

/-- Definitional unfolding of `Descriptive.IsBorelIn`. -/
lemma isBorelIn_def (T : PrunedTree) (P : Set (ℕ → T.Alpha)) :
    IsBorelIn T P = @MeasurableSet (ℕ → T.Alpha) (prunedTreeMeasurableSpace T) P :=
  rfl

/-- Characterization of `Descriptive.IsBorelIn`. -/
@[simp, grind =]
lemma isBorelIn_iff {T : PrunedTree} {P : Set (ℕ → T.Alpha)} :
    IsBorelIn T P ↔ @MeasurableSet (ℕ → T.Alpha) (prunedTreeMeasurableSpace T) P :=
  Iff.rfl

private lemma seqPrefix_eq_of_le {α : Type*} {x y : ℕ → α} {m n : ℕ} (hmn : m ≤ n)
    (h : seqPrefix x n = seqPrefix y n) : seqPrefix x m = seqPrefix y m := by
  have htake := congrArg (List.take m) h
  simpa [take_seqPrefix, Nat.min_eq_left hmn] using htake

private structure UnravelTreeState (T : PrunedTree) (k : ℕ) : Type 1 where
  tree : PrunedTree
  cov : Covering tree T k

private def HasUnravelingOn (T₀ : PrunedTree) (A : Set (ℕ → T₀.Alpha)) : Prop :=
  ∀ (T : PrunedTree) (f : (ℕ → T.Alpha) → (ℕ → T₀.Alpha)),
    (∀ U, IsOpenIn T₀ U → IsOpenIn T (f ⁻¹' U)) →
    ∀ k : ℕ, ∃ (T₁ : PrunedTree) (c : Covering T₁ T k),
      IsClopenIn T₁ ((fun x ↦ f (c.proj ∘ x)) ⁻¹' A)

private lemma hasUnravelingOn_iUnion (T₀ : PrunedTree) {F : ℕ → Set (ℕ → T₀.Alpha)}
    (hF : ∀ n, HasUnravelingOn T₀ (F n)) :
    HasUnravelingOn T₀ (⋃ n, F n) := by
  intro T f hf k
  have hstep : ∀ (n : ℕ) (st : UnravelTreeState T k),
      ∃ (T' : PrunedTree) (c' : Covering T' st.tree (k + n)),
        IsClopenIn T' ((fun x ↦ f (st.cov.proj ∘ (c'.proj ∘ x))) ⁻¹' F n) := fun n st ↦
    hF n st.tree (fun x ↦ f (st.cov.proj ∘ x))
      (fun U hU ↦ st.cov.preimage_isOpenIn (hf U hU)) (k + n)
  let next (n : ℕ) (st : UnravelTreeState T k) : UnravelTreeState T k :=
    ⟨(hstep n st).choose,
      ((hstep n st).choose_spec.choose.mono (Nat.le_add_right k n)).comp st.cov⟩
  let seq : ℕ → UnravelTreeState T k := fun n ↦ Nat.rec ⟨T, Covering.id T k⟩ next n
  let Tseq : ℕ → PrunedTree := fun n ↦ (seq n).tree
  let C : ∀ n : ℕ, Covering (Tseq (n + 1)) (Tseq n) (k + n) :=
    fun n ↦ (hstep n (seq n)).choose_spec.choose
  have hcl_step (n : ℕ) :
      IsClopenIn (Tseq (n + 1)) ((fun x ↦ f ((seq (n + 1)).cov.proj ∘ x)) ⁻¹' F n) := by
    simpa [seq, next, Tseq, Function.comp_assoc] using (hstep n (seq n)).choose_spec.choose_spec
  have hproj_coh (n : ℕ) (a : InvLimAlpha C) :
      (seq n).cov.proj (invLimProj C n a) = invLimProj C 0 a := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hcomp : (seq (n + 1)).cov.proj (invLimProj C (n + 1) a) =
          (seq n).cov.proj ((C n).proj (invLimProj C (n + 1) a)) := rfl
      rw [hcomp, invLimProj_coh, ih]
  obtain ⟨cInf, hcInf⟩ := exists_invLimCovering C
  have hopen_n (n : ℕ) :
      IsOpenIn (invLimTree C) ((fun x ↦ f (cInf.proj ∘ x)) ⁻¹' F n) := by
    have heq : (fun x : ℕ → InvLimAlpha C ↦ f (cInf.proj ∘ x)) ⁻¹' F n =
        (fun x : ℕ → InvLimAlpha C ↦ invLimProj C (n + 1) ∘ x) ⁻¹'
          ((fun y ↦ f ((seq (n + 1)).cov.proj ∘ y)) ⁻¹' F n) := by
      ext x
      have hfx : cInf.proj ∘ x = (seq (n + 1)).cov.proj ∘ (invLimProj C (n + 1) ∘ x) :=
        funext fun i ↦ by rw [hcInf]; exact (hproj_coh (n + 1) (x i)).symm
      simp [Set.mem_preimage, hfx]
    rw [heq]
    exact invLimProj_preimage_isOpenIn C (n + 1) (hcl_step n).1
  have hopen_u : IsOpenIn (invLimTree C) ((fun x ↦ f (cInf.proj ∘ x)) ⁻¹' ⋃ n, F n) := by
    rw [Set.preimage_iUnion]
    exact isOpenIn_iUnion hopen_n
  obtain ⟨Tfin, d, hcl_fin⟩ :=
    exists_closedUnraveling (invLimTree C) (isClosedIn_compl_iff.mpr hopen_u) k
  refine ⟨Tfin, d.comp cInf, ?_⟩
  exact isClopenIn_compl_iff.mp hcl_fin

/-- **Martin's Borel Unraveling Theorem on arbitrary pruned trees** (Martin 1985; Kechris
Theorem 20.5): every tree-Borel subset `A` of a pruned tree `T₀` admits, for every pruned tree
`T`, tree-continuous map `f : [T] → [T₀]`, and depth `k : ℕ`, a `k`-covering pulling `f ⁻¹' A`
back to a clopen set on `T₁`. -/
theorem exists_borelUnraveling_of_prunedTree (T₀ : PrunedTree) {A : Set (ℕ → T₀.Alpha)}
    (hA : IsBorelIn T₀ A) (T : PrunedTree) (f : (ℕ → T.Alpha) → (ℕ → T₀.Alpha))
    (hf : ∀ U, IsOpenIn T₀ U → IsOpenIn T (f ⁻¹' U)) (k : ℕ) :
    ∃ (T₁ : PrunedTree) (c : Covering T₁ T k),
      IsClopenIn T₁ ((fun x ↦ f (c.proj ∘ x)) ⁻¹' A) := by
  have hunr : HasUnravelingOn T₀ A := by
    refine MeasurableSpace.generateFrom_induction
      {U : Set (ℕ → T₀.Alpha) | IsOpenIn T₀ U}
      (fun s _ ↦ HasUnravelingOn T₀ s)
      (fun U hU _ T' f' hf' k' ↦ ?_)
      (fun T' f' hf' k' ↦ ?_)
      (fun t _ ht T' f' hf' k' ↦ ?_)
      (fun F _ hF ↦ hasUnravelingOn_iUnion T₀ hF) A hA
    · obtain ⟨T₁, c, hcl⟩ :=
        exists_closedUnraveling T' (isClosedIn_compl_iff.mpr (hf' U hU)) k'
      exact ⟨T₁, c, isClopenIn_compl_iff.mp hcl⟩
    · obtain ⟨T₁, c, hcl⟩ :=
        exists_closedUnraveling T'
          (isClosedIn_compl_iff.mpr (hf' ∅ fun _ _ h ↦ False.elim h)) k'
      exact ⟨T₁, c, isClopenIn_compl_iff.mp hcl⟩
    · obtain ⟨T₁, c, hcl⟩ := ht T' f' hf' k'
      exact ⟨T₁, c, isClopenIn_compl_iff.mpr hcl⟩
  exact hunr T f hf k

/-- **Martin's Borel Determinacy Theorem on arbitrary pruned trees** (Martin 1975, 1985; Kechris
Theorem 20.5): for every pruned tree `T` and every tree-Borel subset `P` (`IsBorelIn T P`), the
Gale–Stewart game on `T` with payoff `P` is determined under standard Lean axioms. -/
theorem borel_determinacy_of_prunedTree (T : PrunedTree) {P : Set (ℕ → T.Alpha)}
    (hP : IsBorelIn T P) : IsDeterminedIn T P := by
  obtain ⟨T₁, c, hcl⟩ :=
    exists_borelUnraveling_of_prunedTree T hP T _root_.id (fun _ hU ↦ hU) 0
  exact c.determinacy (isDetermined_of_isOpenIn T₁ hcl.1)

/-- Every open subset of `ℕ → T.Alpha` under the product of discrete topologies on `T.Alpha`
is `IsOpenIn T`. -/
theorem isOpenIn_of_isOpen_piDiscrete (T : PrunedTree) {U : Set (ℕ → T.Alpha)}
    (hU : @IsOpen (ℕ → T.Alpha) (@Pi.topologicalSpace ℕ (fun _ ↦ T.Alpha) (fun _ ↦ ⊥)) U) :
    IsOpenIn T U := by
  let instDisc : TopologicalSpace T.Alpha := ⊥
  intro x _ hxU
  obtain ⟨I, u, hIu, hsub⟩ := isOpen_pi_iff.mp hU x hxU
  refine ⟨I.sup Nat.succ, fun y _ hpref ↦ hsub fun i hi ↦ ?_⟩
  have hin : i < I.sup Nat.succ := Finset.le_sup (f := Nat.succ) hi
  have hyx : y i = x i := by
    have h1 := getElem_seqPrefix y (I.sup Nat.succ) i (by simpa using hin)
    have h2 := getElem_seqPrefix x (I.sup Nat.succ) i (by simpa using hin)
    have h12 : (seqPrefix y (I.sup Nat.succ))[i]'(by simpa using hin) =
        (seqPrefix x (I.sup Nat.succ))[i]'(by simpa using hin) := by
      simp [hpref]
    exact h1.symm.trans (h12.trans h2)
  exact hyx ▸ (hIu i hi).2

/-- Every Borel subset of `ℕ → T.Alpha` under the product of discrete topologies on `T.Alpha`
satisfies `IsBorelIn T`. -/
theorem isBorelIn_of_piDiscreteBorel (T : PrunedTree) {P : Set (ℕ → T.Alpha)}
    (hP : @MeasurableSet (ℕ → T.Alpha)
      (@borel (ℕ → T.Alpha) (@Pi.topologicalSpace ℕ (fun _ ↦ T.Alpha) (fun _ ↦ ⊥))) P) :
    IsBorelIn T P := by
  let instDisc : TopologicalSpace T.Alpha := ⊥
  exact MeasurableSpace.generateFrom_mono
    (fun _ hU ↦ isOpenIn_of_isOpen_piDiscrete T hU) P hP

/-- **Martin's Borel Determinacy for product-discrete Borel payoffs on arbitrary pruned trees**:
every set `P : Set (ℕ → T.Alpha)` that is Borel with respect to the product of discrete topologies
on `T.Alpha` is determined on `T`. -/
theorem borel_determinacy_piDiscrete (T : PrunedTree) {P : Set (ℕ → T.Alpha)}
    (hP : @MeasurableSet (ℕ → T.Alpha)
      (@borel (ℕ → T.Alpha) (@Pi.topologicalSpace ℕ (fun _ ↦ T.Alpha) (fun _ ↦ ⊥))) P) :
    IsDeterminedIn T P :=
  borel_determinacy_of_prunedTree T (isBorelIn_of_piDiscreteBorel T hP)

end PrunedTreeDeterminacy

section CantorAndBaireDeterminacy

/-- The full Cantor tree `⊤ : Descriptive.tree Bool` on `Bool`. -/
abbrev cantorTree : PrunedTree where
  Alpha := Bool
  tree := ⊤
  pruned := Tree.isPruned_top
  nonempty := trivial

/-- Definitional unfolding of `Descriptive.cantorTree`. -/
lemma cantorTree_def :
    cantorTree =
      { Alpha := Bool
        tree := ⊤
        pruned := Tree.isPruned_top
        nonempty := trivial } :=
  rfl

/-- The alphabet of `Descriptive.cantorTree` is `Bool`. -/
@[simp, grind =]
lemma cantorTree_alpha : cantorTree.Alpha = Bool :=
  rfl

/-- The underlying tree of `Descriptive.cantorTree` is `⊤`. -/
@[simp, grind =]
lemma cantorTree_tree : cantorTree.tree = (⊤ : Descriptive.tree Bool) :=
  rfl

/-- Bridge from subtree-strategy determinacy on `cantorTree` to `Descriptive.IsDetermined` on
Cantor space `ℕ → Bool`. -/
theorem isDetermined_of_cantorTree {P : Set (ℕ → Bool)}
    (hdet : IsDeterminedIn cantorTree P) : IsDetermined P := by
  classical
  rcases hdet with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · let f : PlayerOneStrategy Bool := fun s ↦
      if hs : s.1 ∈ σ.tree then (σ.even_unique hs s.2).choose else false
    refine Or.inl ⟨f, fun x hx ↦ hσ fun n ↦ ?_⟩
    induction n with
    | zero => simpa using σ.nonempty
    | succ n ih =>
      rw [seqPrefix_succ]
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · have hfx := hx j
        simp only [f, ih, dite_true] at hfx
        rw [hfx]
        exact (σ.even_unique ih (even_length_seqPrefix_two_mul x j)).choose_spec.1
      · exact σ.odd_all ih (odd_length_seqPrefix_two_mul_add_one x j) (x (2 * j + 1)) trivial
  · let g : PlayerTwoStrategy Bool := fun s ↦
      if hs : s.1 ∈ τ.tree then (τ.odd_unique hs s.2).choose else false
    refine Or.inr ⟨g, fun x hx ↦ hτ fun n ↦ ?_⟩
    induction n with
    | zero => simpa using τ.nonempty
    | succ n ih =>
      rw [seqPrefix_succ]
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · exact τ.even_all ih (even_length_seqPrefix_two_mul x j) (x (2 * j)) trivial
      · have hgx := hx j
        simp only [g, ih, dite_true] at hgx
        rw [hgx]
        exact (τ.odd_unique ih (odd_length_seqPrefix_two_mul_add_one x j)).choose_spec.1

/-- **Martin's Borel Determinacy on Cantor Space `ℕ → Bool`**: every Borel measurable subset of
Cantor space `ℕ → Bool` is determined in the Gale–Stewart game under standard Lean axioms. -/
theorem borel_determinacy_cantor {P : Set (ℕ → Bool)} (hP : MeasurableSet P) :
    IsDetermined P := by
  have hpi : @MeasurableSet (ℕ → Bool)
      (@borel (ℕ → Bool) (@Pi.topologicalSpace ℕ (fun _ ↦ Bool) (fun _ ↦ ⊥))) P := by
    have htop : (@Pi.topologicalSpace ℕ (fun _ ↦ Bool) (fun _ ↦ ⊥)) =
        (inferInstance : TopologicalSpace (ℕ → Bool)) := by
      congr 1
    rw [htop, ← BorelSpace.measurable_eq]
    exact hP
  exact isDetermined_of_cantorTree (borel_determinacy_piDiscrete cantorTree hpi)

/-- **Martin's Borel Determinacy on Baire Space `ℕ → ℕ`**: every Borel measurable subset of Baire
space `ℕ → ℕ` is determined in the Gale–Stewart game under standard Lean axioms. -/
theorem borel_determinacy_baire {P : Set (ℕ → ℕ)} (hP : MeasurableSet P) :
    IsDetermined P :=
  borel_determinacy hP

end CantorAndBaireDeterminacy

section PerfectSetAndWadge

/-- **Perfect Set Property for Borel Sets on Polish Spaces**: every Borel subset `P` of a Polish
space `X` is either countable or admits a topological embedding of Cantor space `ℕ → Bool` into
`P`. -/
theorem perfectSetProperty_polish {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {P : Set X} (hP : MeasurableSet P) :
    P.Countable ∨ ∃ f : (ℕ → Bool) → X, Topology.IsEmbedding f ∧ Set.range f ⊆ P := by
  by_cases hcnt : P.Countable
  · exact Or.inl hcnt
  · obtain ⟨f, hrange, hcont, hinj⟩ :=
      hP.analyticSet.exists_nat_bool_injection_of_not_countable hcnt
    exact Or.inr ⟨f, (hcont.isClosedEmbedding hinj).isEmbedding, hrange⟩

/-- **Perfect Set Property for Borel Sets on Cantor Space `ℕ → Bool`**: every Borel subset `P` of
Cantor space `ℕ → Bool` is either countable or contains a homeomorphic copy (topological
embedding) of `ℕ → Bool`. -/
theorem perfectSetProperty_cantor {P : Set (ℕ → Bool)} (hP : MeasurableSet P) :
    P.Countable ∨
      ∃ f : (ℕ → Bool) → (ℕ → Bool), Topology.IsEmbedding f ∧ Set.range f ⊆ P :=
  perfectSetProperty_polish hP

/-- For Borel subsets `P, Q` of Cantor space `ℕ → Bool`, the Lipschitz/Wadge comparison payoff
`Descriptive.lipschitzPayoff P Q` is Borel measurable. -/
theorem measurableSet_lipschitzPayoff_cantor {P Q : Set (ℕ → Bool)}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    MeasurableSet (lipschitzPayoff P Q) := by
  rw [lipschitzPayoff_eq_symmDiff]
  exact (hP.preimage continuous_evenSubseq.measurable).symmDiff
    (hQ.preimage continuous_oddSubseq.measurable)

/-- **Lipschitz Dichotomy for Borel Sets on Cantor Space `ℕ → Bool`**: for any Borel sets
`P, Q : Set (ℕ → Bool)`, either `Descriptive.LipschitzReducible P Q` or
`Descriptive.LipschitzReducible Q Pᶜ`. -/
theorem lipschitz_dichotomy_cantor {P Q : Set (ℕ → Bool)}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    LipschitzReducible P Q ∨ LipschitzReducible Q Pᶜ :=
  (borel_determinacy_cantor
    (measurableSet_lipschitzPayoff_cantor hP hQ)).lipschitzReducible_or_compl

/-- **Wadge Dichotomy for Borel Sets on Cantor Space `ℕ → Bool`**: for any pair of Borel sets
`P, Q : Set (ℕ → Bool)`, either `Descriptive.WadgeReducible P Q` or
`Descriptive.WadgeReducible Q Pᶜ` (equivalently, there is a continuous `f : (ℕ → Bool) → (ℕ → Bool)`
with `f ⁻¹' Q = P` or `f ⁻¹' Pᶜ = Q`). -/
theorem wadge_dichotomy_cantor {P Q : Set (ℕ → Bool)}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    WadgeReducible P Q ∨ WadgeReducible Q Pᶜ :=
  (borel_determinacy_cantor
    (measurableSet_lipschitzPayoff_cantor hP hQ)).wadgeReducible_or_compl

/-- **Wadge Dichotomy for Borel Sets on Baire Space `ℕ → ℕ`**: for any pair of Borel sets
`P, Q : Set (ℕ → ℕ)`, either `Descriptive.WadgeReducible P Q` or
`Descriptive.WadgeReducible Q Pᶜ`. -/
theorem wadge_dichotomy_baire {P Q : Set (ℕ → ℕ)}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    WadgeReducible P Q ∨ WadgeReducible Q Pᶜ := by
  have hL : MeasurableSet (lipschitzPayoff P Q) := by
    rw [lipschitzPayoff_eq_symmDiff]
    exact (hP.preimage continuous_evenSubseq.measurable).symmDiff
      (hQ.preimage continuous_oddSubseq.measurable)
  exact (borel_determinacy hL).wadgeReducible_or_compl

/-- **Martin–Monk Well-Foundedness for Borel Sets on Cantor Space `ℕ → Bool`**: the strict
Lipschitz reduction order `Descriptive.LipschitzStrictLT` is well-founded on Borel subsets of
Cantor space `ℕ → Bool`. -/
theorem wellFoundedOn_lipschitzStrictLT_borel_cantor :
    {P : Set (ℕ → Bool) | MeasurableSet P}.WellFoundedOn LipschitzStrictLT :=
  wellFoundedOn_lipschitzStrictLT
    (fun _ hU _ hV ↦
      ⟨borel_determinacy_cantor (measurableSet_lipschitzPayoff_cantor hU hV),
       borel_determinacy_cantor (measurableSet_lipschitzPayoff_cantor hU.compl hV)⟩)
    (fun _ hU _ hΦ ↦ (hU.preimage hΦ.measurable).baireMeasurableSet)

end PerfectSetAndWadge

section Witnesses

/-- Non-degenerate Borel game witness on Cantor space `ℕ → Bool`: the Borel set
`P = {x : ℕ → Bool | x 0 = true}` is determined (`Descriptive.IsDetermined P`), with Player I
winning by opening with `true`. -/
theorem cantor_borel_game_witness :
    let P : Set (ℕ → Bool) := {x : ℕ → Bool | x 0 = true}
    MeasurableSet P ∧ IsDetermined P ∧ ∃ σ : PlayerOneStrategy Bool, IsWinningOne P σ := by
  have hP : MeasurableSet {x : ℕ → Bool | x 0 = true} :=
    (measurableSet_singleton true).preimage (continuous_apply 0).measurable
  have hwin : ∃ σ : PlayerOneStrategy Bool, IsWinningOne {x : ℕ → Bool | x 0 = true} σ :=
    ⟨fun _ ↦ true, fun x hx ↦ by simpa using hx 0⟩
  exact ⟨hP, Or.inl hwin, hwin⟩

/-- Non-degenerate Perfect Set Property witness on Cantor space `ℕ → Bool`: the clopen cylinder
`P = {x : ℕ → Bool | x 0 = true}` is Borel, uncountable, and receives a continuous topological
embedding from `ℕ → Bool` (`fun x n ↦ if n = 0 then true else x (n - 1)`). -/
theorem cantor_perfectSet_witness :
    let P : Set (ℕ → Bool) := {x : ℕ → Bool | x 0 = true}
    MeasurableSet P ∧ ¬ P.Countable ∧
      ∃ f : (ℕ → Bool) → (ℕ → Bool), Topology.IsEmbedding f ∧ Set.range f ⊆ P := by
  let P : Set (ℕ → Bool) := {x : ℕ → Bool | x 0 = true}
  have hP : MeasurableSet P :=
    (measurableSet_singleton true).preimage (continuous_apply 0).measurable
  let f : (ℕ → Bool) → (ℕ → Bool) := fun x n ↦ if n = 0 then true else x (n - 1)
  have hf_cont : Continuous f := continuous_pi fun n ↦ by
    rcases n with _ | n
    · exact continuous_const
    · exact continuous_apply n
  have hf_inj : Injective f := fun x y hxy ↦ funext fun n ↦ by
    have h := congrFun hxy (n + 1)
    simpa [f] using h
  have hf_emb : Topology.IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  have hf_rng : Set.range f ⊆ P := by
    rintro _ ⟨x, rfl⟩
    simp [P, f]
  have hunc : ¬ P.Countable := fun hcnt ↦ by
    have huniv : (Set.univ : Set (ℕ → Bool)).Countable :=
      (mapsTo_image f Set.univ).countable_of_injOn hf_inj.injOn
        (hcnt.mono (by simpa using hf_rng))
    have hle : #(ℕ → Bool) ≤ Cardinal.aleph0 := by simpa using huniv.le_aleph0
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
      Cardinal.two_power_aleph0] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  exact ⟨hP, hunc, f, hf_emb, hf_rng⟩

/-- Non-degenerate Wadge comparison witness on Cantor space `ℕ → Bool`: for `P = ∅` and
`Q = {x : ℕ → Bool | x 0 = true}`, `Descriptive.WadgeReducible P Q` holds while
`¬ Descriptive.WadgeReducible Q P`. -/
theorem cantor_wadge_comparison_witness :
    let P : Set (ℕ → Bool) := ∅
    let Q : Set (ℕ → Bool) := {x : ℕ → Bool | x 0 = true}
    WadgeReducible P Q ∧ ¬ WadgeReducible Q P := by
  refine ⟨⟨fun _ _ ↦ false, continuous_const, by ext x; simp⟩, ?_⟩
  rintro ⟨f, _, hpre⟩
  have hmem : (fun _ : ℕ ↦ true) ∈ f ⁻¹' (∅ : Set (ℕ → Bool)) := hpre ▸ by simp
  exact notMem_empty _ hmem

end Witnesses

end Descriptive
