module

public import PaperLib.GroupTheory.TreeInvariant.Topology
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.Topology.Algebra.Group.Generation
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Topological Finite Generation of Iterated Wreath Subgroups

Develops finite-index invariance of topological finite generation
(`TauCeti.IsTopologicallyFinitelyGenerated`) and Bondarenko's criterion for topological finite
generation of iterated wreath subgroups `TreeAut.iteratedWreathSubgroup`, building on
`PaperLib.GroupTheory.TreeInvariant.Topology` and `TauCeti.Topology.Algebra.Group.Generation`.

## Main declarations

- `TauCeti.IsTopologicallyFinitelyGenerated.of_finiteIndex_subgroup`,
  `TauCeti.IsTopologicallyFinitelyGenerated.of_isOpen_finiteIndex`,
  `TauCeti.IsTopologicallyFinitelyGenerated.iff_of_isClosed_finiteIndex`
- `TreeAut.iteratedWreathAbelianizationPiHom`,
  `TreeAut.iteratedWreathAbelianizationPiHom_apply`,
  `TreeAut.continuous_iteratedWreathAbelianizationPiHom`,
  `TreeAut.surjective_iteratedWreathAbelianizationPiHom`,
  `TreeAut.not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_commutator_ne_top`
- `TreeAut.iteratedWreathRayPiHom`,
  `TreeAut.iteratedWreathRayPiHom_apply`,
  `TreeAut.continuous_iteratedWreathRayPiHom`,
  `TreeAut.surjective_iteratedWreathRayPiHom`,
  `TreeAut.not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_fixed`
- `TreeAut.isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_iff`
- `TreeAut.Fin2.not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_top`,
  `TreeAut.Fin3.not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_stabilizer`,
  `TreeAut.Fin5.isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_alternating`

Also proves (in `TreeAut`)
`isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_isPretransitive_of_commutator_eq_top`.
-/

@[expose] public section

open Filter Topology
open scoped commutatorElement

/-! ### 1. Finite-Index Invariance of Topological Finite Generation -/

namespace TauCeti

/-- If a finite-index subgroup `K ≤ G` is topologically finitely generated, then `G` is
topologically finitely generated. -/
theorem IsTopologicallyFinitelyGenerated.of_finiteIndex_subgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) [K.FiniteIndex] (hK : IsTopologicallyFinitelyGenerated K) :
    IsTopologicallyFinitelyGenerated G := by
  obtain ⟨s, hs⟩ := isTopologicallyFinitelyGenerated_iff.mp hK
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let S : Set G := (Subtype.val '' (s : Set K)) ∪ Set.range (fun q : G ⧸ K ↦ q.out)
  have hSfin : S.Finite := (s.finite_toSet.image Subtype.val).union (Set.finite_range _)
  refine hSfin.isTopologicallyFinitelyGenerated (eq_top_iff.mpr fun g _ ↦ ?_)
  set E := (Subgroup.closure S).topologicalClosure
  have hK_le : K ≤ E := by
    intro k hk
    have hk_cl : (⟨k, hk⟩ : K) ∈ (Subgroup.closure (s : Set K)).topologicalClosure :=
      hs ▸ Subgroup.mem_top _
    have hmap : (⟨k, hk⟩ : K).1 ∈
        ((Subgroup.closure (s : Set K)).map K.subtype).topologicalClosure :=
      MonoidHom.map_topologicalClosure_le K.subtype continuous_subtype_val
        (Subgroup.closure (s : Set K)) ⟨⟨k, hk⟩, hk_cl, rfl⟩
    refine Subgroup.topologicalClosure_mono ?_ hmap
    rw [MonoidHom.map_closure]
    exact Subgroup.closure_mono Set.subset_union_left
  let q : G ⧸ K := QuotientGroup.mk g
  have hq_out : q.out ∈ E :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr ⟨q, rfl⟩))
  have hq_coset : q.out⁻¹ * g ∈ E :=
    hK_le (QuotientGroup.eq.mp (Quotient.out_eq q))
  simpa [mul_assoc] using E.mul_mem hq_out hq_coset

/-- An open finite-index subgroup `K ≤ G` of a topologically finitely generated group `G` is
topologically finitely generated. -/
theorem IsTopologicallyFinitelyGenerated.of_isOpen_finiteIndex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsTopologicallyFinitelyGenerated G) (K : Subgroup G)
    (hK : IsOpen (K : Set G)) [K.FiniteIndex] :
    IsTopologicallyFinitelyGenerated K :=
  hG.of_openSubgroup_of_finiteIndex ⟨K, hK⟩

/-- A closed finite-index subgroup `K ≤ G` is topologically finitely generated if and only if `G`
is topologically finitely generated. -/
theorem IsTopologicallyFinitelyGenerated.iff_of_isClosed_finiteIndex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsClosed (K : Set G)) [K.FiniteIndex] :
    IsTopologicallyFinitelyGenerated G ↔ IsTopologicallyFinitelyGenerated K :=
  ⟨fun hG ↦ hG.of_isOpen_finiteIndex K (K.isOpen_of_isClosed_of_finiteIndex hK),
    IsTopologicallyFinitelyGenerated.of_finiteIndex_subgroup K⟩

end TauCeti

namespace TreeAut

/-! ### 2. Negative Criteria for Iterated Wreath Subgroups -/

section TopologicalFiniteGeneration

variable {X : Type*}

private theorem not_isTopologicallyFinitelyGenerated_of_surjective_nat_fun
    {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Monoid Q] [Finite Q] [Nontrivial Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (hG : TauCeti.IsTopologicallyFinitelyGenerated G)
    (Φ : G →* (ℕ → Q)) (hΦ : Continuous Φ) (hΦ_surj : Function.Surjective Φ) : False := by
  classical
  have hfin : Finite {f : G →* Q // IsOpen (f.ker : Set G)} :=
    hG.finite_monoidHom_isOpen_ker Q
  let evalHom : ℕ → {f : G →* Q // IsOpen (f.ker : Set G)} := fun n ↦
    ⟨(Pi.evalMonoidHom (fun _ ↦ Q) n).comp Φ,
      (isOpen_discrete ({1} : Set Q)).preimage ((continuous_apply n).comp hΦ)⟩
  have hinj : Function.Injective evalHom := by
    intro m n hmn
    by_contra hne
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    obtain ⟨g, hg⟩ := hΦ_surj (Function.update 1 m q)
    have hval := DFunLike.congr_fun (congrArg Subtype.val hmn) g
    simp only [evalHom, MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply, hg,
      Function.update_self] at hval
    rw [Function.update_of_ne (Ne.symm hne), Pi.one_apply] at hval
    exact hq hval
  exact not_finite_iff_infinite.mpr (Infinite.of_injective evalHom hinj) hfin

private def truncVectorFirstLevelPerm {n : ℕ} (p : TruncatedTreeAut X (n + 1))
    (v : List.Vector X n) : Equiv.Perm X :=
  (TruncatedTreeAut.castLE (by omega : 1 ≤ (n + 1) - n) (p.restrict v)).firstLevelPerm

private theorem truncVectorFirstLevelPerm_truncHom {n : ℕ} (g : TreeAut X)
    (v : List.Vector X n) :
    truncVectorFirstLevelPerm (TreeAut.truncHom (n + 1) g) v =
      (g.restrict v.1).firstLevelPerm := by
  simp [truncVectorFirstLevelPerm]; rfl

private noncomputable def unitShiftAutomaton (X : Type*)
    (σ : ℕ → Equiv.Perm X) : MealyAutomaton ℕ X where
  output := σ
  step n _ := n + 1

private theorem stepWord_unitShiftAutomaton (σ : ℕ → Equiv.Perm X)
    (k : ℕ) (v : List X) :
    (unitShiftAutomaton X σ).stepWord k v = k + v.length := by
  induction v generalizing k with
  | nil => simp [unitShiftAutomaton]
  | cons x v ih =>
    rw [MealyAutomaton.stepWord_cons]
    change (unitShiftAutomaton X σ).stepWord (k + 1) v = k + (v.length + 1)
    rw [ih]
    omega

private noncomputable def spineShiftAutomaton {X : Type*} (x₀ : X)
    (σ : ℕ → Equiv.Perm X) : MealyAutomaton (Option ℕ) X where
  output
    | some n => σ n
    | none => 1
  step
    | some n => fun x ↦ by classical exact if x = x₀ then some (n + 1) else none
    | none => fun _ ↦ none

private theorem stepWord_spineShiftAutomaton_none {X : Type*} (x₀ : X)
    (σ : ℕ → Equiv.Perm X) (v : List X) :
    (spineShiftAutomaton x₀ σ).stepWord none v = none := by
  induction v with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem stepWord_spineShiftAutomaton_some {X : Type*} [DecidableEq X] (x₀ : X)
    (σ : ℕ → Equiv.Perm X) (k : ℕ) (v : List X) :
    (spineShiftAutomaton x₀ σ).stepWord (some k) v =
      if v = List.replicate v.length x₀ then some (k + v.length) else none := by
  induction v generalizing k with
  | nil => simp [spineShiftAutomaton]
  | cons x v ih =>
    rw [MealyAutomaton.stepWord_cons]
    by_cases hx : x = x₀
    · subst hx
      have hstep : (spineShiftAutomaton x σ).step (some k) x = some (k + 1) := by
        dsimp [spineShiftAutomaton]; split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [hstep, ih (k + 1)]
      simp [List.replicate_succ]
      split_ifs <;> congr 1; omega
    · have hstep : (spineShiftAutomaton x₀ σ).step (some k) x = none := by
        dsimp [spineShiftAutomaton]; split_ifs; rfl
      rw [hstep, stepWord_spineShiftAutomaton_none]
      have hne : x :: v ≠ List.replicate (x :: v).length x₀ := fun h ↦ by
        rw [List.length_cons, List.replicate_succ, List.cons.injEq] at h
        exact hx h.1
      exact (ite_eq_right hne).symm

private def wordEval {G : Type*} [Group G] (s : Set G) : List (s × Bool) → Subgroup.closure s
  | [] => 1
  | (x, true) :: w => ⟨x.1, Subgroup.subset_closure x.2⟩ * wordEval s w
  | (x, false) :: w => (⟨x.1, Subgroup.subset_closure x.2⟩)⁻¹ * wordEval s w

private theorem wordEval_append {G : Type*} [Group G] (s : Set G) (u v : List (s × Bool)) :
    wordEval s (u ++ v) = wordEval s u * wordEval s v := by
  induction u with
  | nil => simp [wordEval]
  | cons hd tl ih => rcases hd with ⟨a, b⟩; cases b <;> simp [wordEval, ih, mul_assoc]

private theorem wordEval_inv_exists {G : Type*} [Group G] (s : Set G) (w : List (s × Bool)) :
    ∃ w', wordEval s w' = (wordEval s w)⁻¹ := by
  induction w with
  | nil => exact ⟨[], by simp [wordEval]⟩
  | cons hd tl ihtl =>
    obtain ⟨w', hw'⟩ := ihtl
    rcases hd with ⟨a, b⟩
    cases b
    · exact ⟨w' ++ [(a, true)], by rw [wordEval_append, hw']; simp [wordEval, mul_inv_rev]⟩
    · exact ⟨w' ++ [(a, false)], by rw [wordEval_append, hw']; simp [wordEval, mul_inv_rev]⟩

private theorem wordEval_surjective {G : Type*} [Group G] (s : Set G) :
    Function.Surjective (wordEval s) := fun ⟨g, hg⟩ ↦ by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[(⟨x, hx⟩, true)], by simp [wordEval]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨wx, hwx⟩ := ihx
    obtain ⟨wy, hwy⟩ := ihy
    exact ⟨wx ++ wy, by rw [wordEval_append, hwx, hwy]; rfl⟩
  | inv x _ ihx =>
    obtain ⟨wx, hwx⟩ := ihx
    obtain ⟨w', hw'⟩ := wordEval_inv_exists s wx
    exact ⟨w', hw'.trans (by rw [hwx]; rfl)⟩

private theorem not_isTopologicallyFinitelyGenerated_of_infinite
    (hinf : Infinite X) {H : Subgroup (Equiv.Perm X)} [Nontrivial H] :
    ¬ TauCeti.IsTopologicallyFinitelyGenerated (iteratedWreathSubgroup X H) := by
  set W := iteratedWreathSubgroup X H
  intro htfg
  obtain ⟨s, hs⟩ := TauCeti.isTopologicallyFinitelyGenerated_iff.mp htfg
  let S2 : Subgroup (TruncatedTreeAut X 2) := ((TreeAut.truncHom 2).comp W.subtype).range
  let φ2 : Subgroup.closure (s : Set W) → S2 :=
    fun w ↦ ⟨TreeAut.truncHom 2 w.1.1, ⟨w.1, rfl⟩⟩
  have hsurj2 : Function.Surjective φ2 := by
    intro ⟨p, g, hp⟩
    have hD : Dense ((Subgroup.closure (s : Set W) : Subgroup W) : Set W) := by
      rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hs, Subgroup.coe_top]
    have hcont : Continuous (fun w : W ↦ TreeAut.truncHom 2 w.1) :=
      (continuous_truncHom 2).comp continuous_subtype_val
    obtain ⟨w, hw_s, hw_open⟩ := hD.exists_mem_open
      ((isOpen_discrete ({TreeAut.truncHom 2 g.1} : Set (TruncatedTreeAut X 2))).preimage hcont)
      ⟨g, rfl⟩
    exact ⟨⟨w, hw_s⟩, Subtype.ext (hw_open.trans hp)⟩
  obtain ⟨h₀, hh₀⟩ := exists_ne (1 : H)
  let embB : Bool → H := fun b ↦ if b then h₀ else 1
  let embN : ℕ ↪ X := Infinite.natEmbedding X
  let mapF : S2 → (ℕ → Bool) := fun p n ↦
    by classical exact decide ((p.1.restrictLetter (embN n)).firstLevelPerm = h₀.1)
  have hsurjF : Function.Surjective mapF := fun φ ↦ by
    classical
    let g : TreeAut X := wreathMk 1 fun x ↦
      if h : x ∈ Set.range embN then wreathMk (embB (φ h.choose)).1 1 else 1
    have hgW : g ∈ W := by
      rw [mem_iteratedWreathSubgroup_iff_wreathMk]
      refine ⟨H.one_mem, fun x ↦ ?_⟩
      split_ifs
      · exact mem_iteratedWreathSubgroup_iff_wreathMk.mpr
          ⟨(embB _).2, fun _ ↦ Subgroup.one_mem _⟩
      · exact Subgroup.one_mem _
    refine ⟨⟨TreeAut.truncHom 2 g, ⟨⟨g, hgW⟩, rfl⟩⟩, funext fun n ↦ ?_⟩
    have hchoose : ∀ h : embN n ∈ Set.range embN, h.choose = n :=
      fun h ↦ embN.injective h.choose_spec
    simp only [mapF, TruncatedTreeAut.truncHom_restrictLetter,
      TruncatedTreeAut.firstLevelPerm_truncHom, g, restrictLetter_wreathMk]
    split_ifs with h
    · cases hφ : φ n
      · simp only [hchoose h, hφ, Bool.false_eq_true, ↓reduceIte, embB, firstLevelPerm_wreathMk,
          decide_eq_false_iff_not]
        exact fun heq ↦ hh₀ (Subtype.ext heq.symm)
      · simp [hφ, firstLevelPerm_wreathMk, embB]
    · exact absurd ⟨n, rfl⟩ h
  have : Countable ↥(s : Set W) := s.finite_toSet.countable.to_subtype
  have hcnt : Countable (List (↥(s : Set W) × Bool)) := inferInstance
  have hcntF : Countable (ℕ → Bool) :=
    ((hsurjF.comp hsurj2).comp (wordEval_surjective (s : Set W))).countable
  obtain ⟨f, hf⟩ := exists_injective_nat (ℕ → Bool)
  classical
  exact Function.cantor_injective (fun U : Set ℕ ↦ f fun n ↦ decide (n ∈ U))
    (hf.comp fun U V h ↦ Set.ext fun n ↦ by simpa using congrFun h n)

/-- Product homomorphism from `iteratedWreathSubgroup X H` onto `ℕ → Abelianization H` obtained by
summing vertex-section abelianizations across each level `n`. -/
noncomputable def iteratedWreathAbelianizationPiHom [Fintype X]
    (H : Subgroup (Equiv.Perm X)) :
    iteratedWreathSubgroup X H →* (ℕ → Group.Abelianization H) :=
  MonoidHom.pi fun n ↦
    { toFun := fun g ↦
        ∏ v : List.Vector X n,
          Group.Abelianization.of (⟨(g.1.restrict v.1).firstLevelPerm, g.2 v.1⟩ : H)
      map_one' := Finset.prod_eq_one fun v _ ↦ by
        have h1 : (⟨((1 : iteratedWreathSubgroup X H).1.restrict v.1).firstLevelPerm,
            (1 : iteratedWreathSubgroup X H).2 v.1⟩ : H) = 1 :=
          Subtype.ext (by simp [one_restrict])
        rw [h1, map_one]
      map_mul' := fun g₁ g₂ ↦ by
        simp only [Subgroup.coe_mul, restrict_mul, firstLevelPerm_mul]
        have hmul : ∀ v : List.Vector X n,
            (⟨(g₁.1.restrict (g₂.1 v.1)).firstLevelPerm * (g₂.1.restrict v.1).firstLevelPerm,
              H.mul_mem (g₁.2 (g₂.1 v.1)) (g₂.2 v.1)⟩ : H) =
              ⟨(g₁.1.restrict (g₂.1 v.1)).firstLevelPerm, g₁.2 (g₂.1 v.1)⟩ *
                ⟨(g₂.1.restrict v.1).firstLevelPerm, g₂.2 v.1⟩ := fun _ ↦ rfl
        simp_rw [hmul, map_mul, Finset.prod_mul_distrib]
        congr 1
        refine Fintype.prod_equiv (levelHom n g₂.1)
          (fun v ↦ Group.Abelianization.of
            (⟨(g₁.1.restrict (g₂.1 v.1)).firstLevelPerm, g₁.2 (g₂.1 v.1)⟩ : H))
          (fun v ↦ Group.Abelianization.of
            (⟨(g₁.1.restrict v.1).firstLevelPerm, g₁.2 v.1⟩ : H))
          (fun v ↦ congrArg Group.Abelianization.of (Subtype.ext rfl)) }

/-- Evaluation of `iteratedWreathAbelianizationPiHom H` at level `n`. -/
@[simp]
theorem iteratedWreathAbelianizationPiHom_apply [Fintype X]
    (H : Subgroup (Equiv.Perm X)) (g : iteratedWreathSubgroup X H) (n : ℕ) :
    iteratedWreathAbelianizationPiHom H g n =
      ∏ v : List.Vector X n,
        Group.Abelianization.of (⟨(g.1.restrict v.1).firstLevelPerm, g.2 v.1⟩ : H) :=
  rfl

/-- `iteratedWreathAbelianizationPiHom H` is continuous for any topology on `Abelianization H`. -/
theorem continuous_iteratedWreathAbelianizationPiHom [Fintype X]
    (H : Subgroup (Equiv.Perm X))
    [TopologicalSpace (Group.Abelianization H)] :
    Continuous (iteratedWreathAbelianizationPiHom H) := by
  classical
  refine continuous_pi fun n ↦ ?_
  let φ : TruncatedTreeAut X (n + 1) → Group.Abelianization H := fun p ↦
    if hp : ∀ v : List.Vector X n, truncVectorFirstLevelPerm p v ∈ H then
      ∏ v : List.Vector X n, Group.Abelianization.of (⟨truncVectorFirstLevelPerm p v, hp v⟩ : H)
    else 1
  have hcomp : (fun g : iteratedWreathSubgroup X H ↦
      iteratedWreathAbelianizationPiHom H g n) =
      φ ∘ TreeAut.truncHom (n + 1) ∘ Subtype.val := by
    ext g
    have hp : ∀ v : List.Vector X n,
        truncVectorFirstLevelPerm (TreeAut.truncHom (n + 1) g.1) v ∈ H := fun v ↦ by
      rw [truncVectorFirstLevelPerm_truncHom]; exact g.2 v.1
    simp only [Function.comp_apply, iteratedWreathAbelianizationPiHom_apply, φ, dite_eq_left hp]
    refine Finset.prod_congr rfl fun v _ ↦ congrArg Group.Abelianization.of (Subtype.ext ?_)
    exact (truncVectorFirstLevelPerm_truncHom g.1 v).symm
  rw [hcomp]
  exact continuous_of_discreteTopology.comp
    ((continuous_truncHom (n + 1)).comp continuous_subtype_val)

/-- When `X` is nonempty, `iteratedWreathAbelianizationPiHom H` is surjective. -/
theorem surjective_iteratedWreathAbelianizationPiHom [Fintype X] [Nonempty X]
    (H : Subgroup (Equiv.Perm X)) :
    Function.Surjective (iteratedWreathAbelianizationPiHom H) := by
  classical
  intro q
  choose h hh using fun n : ℕ ↦ QuotientGroup.mk_surjective (q n)
  let x₀ : X := Classical.arbitrary X
  let M := spineShiftAutomaton x₀ (fun n ↦ (h n).1)
  have hgW : M.toTreeAut (some 0) ∈ iteratedWreathSubgroup X H := by
    intro v
    rw [MealyAutomaton.restrict_toTreeAut, MealyAutomaton.firstLevelPerm_toTreeAut]
    rcases M.stepWord (some 0) v with _ | n
    · exact H.one_mem
    · exact (h n).2
  refine ⟨⟨M.toTreeAut (some 0), hgW⟩, funext fun n ↦ ?_⟩
  let v₀ : List.Vector X n := ⟨List.replicate n x₀, List.length_replicate⟩
  rw [iteratedWreathAbelianizationPiHom_apply,
    Finset.prod_eq_single v₀ (fun v _ hv ↦ ?_) (fun hmem ↦ absurd (Finset.mem_univ v₀) hmem)]
  · have hv₀ : v₀.1 = List.replicate v₀.1.length x₀ := by simp [v₀]
    have hstep : M.stepWord (some 0) v₀.1 = some n := by
      rw [stepWord_spineShiftAutomaton_some, ite_eq_left hv₀, zero_add, v₀.2]
    have hperm : ((M.toTreeAut (some 0)).restrict v₀.1).firstLevelPerm = (h n).1 := by
      rw [MealyAutomaton.restrict_toTreeAut, hstep, MealyAutomaton.firstLevelPerm_toTreeAut]
      rfl
    rw [show (⟨((M.toTreeAut (some 0)).restrict v₀.1).firstLevelPerm, hgW v₀.1⟩ : H) = h n from
      Subtype.ext hperm]
    exact hh n
  · have hne : v.1 ≠ List.replicate v.1.length x₀ := fun heq ↦
      hv (Subtype.ext (heq.trans (by rw [v.2])))
    have hstep : M.stepWord (some 0) v.1 = none := by
      rw [stepWord_spineShiftAutomaton_some, ite_eq_right hne]
    have hperm : ((M.toTreeAut (some 0)).restrict v.1).firstLevelPerm = 1 := by
      rw [MealyAutomaton.restrict_toTreeAut, hstep, MealyAutomaton.firstLevelPerm_toTreeAut]
      rfl
    rw [show (⟨((M.toTreeAut (some 0)).restrict v.1).firstLevelPerm, hgW v.1⟩ : H) = 1 from
      Subtype.ext hperm, map_one]

/-- If `commutator H ≠ ⊤` (so `H` is not perfect), then `iteratedWreathSubgroup X H` is not
topologically finitely generated. -/
theorem not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_commutator_ne_top
    {H : Subgroup (Equiv.Perm X)} (hH : commutator H ≠ ⊤) :
    ¬ TauCeti.IsTopologicallyFinitelyGenerated (iteratedWreathSubgroup X H) := by
  have hntH : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hH (Subsingleton.elim _ _)
  by_cases hfinX : Finite X
  · cases nonempty_fintype X
    have hneX : Nonempty X := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have hsub : Subsingleton H := inferInstance
      exact false_of_nontrivial_of_subsingleton (α := H)
    have hfinH : Finite H := Subtype.finite
    have hfinAb : Finite (Group.Abelianization H) := Quotient.finite _
    have hntAb : Nontrivial (Group.Abelianization H) := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      apply hH
      rw [eq_top_iff]
      intro x _
      have hker : x ∈ (Group.Abelianization.of : H →* Group.Abelianization H).ker := by
        rw [MonoidHom.mem_ker]
        exact Subsingleton.elim _ _
      rwa [Group.Abelianization.ker_of H] at hker
    let instTop : TopologicalSpace (Group.Abelianization H) := ⊥
    have hdisc : DiscreteTopology (Group.Abelianization H) := ⟨rfl⟩
    intro htfg
    exact not_isTopologicallyFinitelyGenerated_of_surjective_nat_fun htfg
      (iteratedWreathAbelianizationPiHom H) (continuous_iteratedWreathAbelianizationPiHom H)
      (surjective_iteratedWreathAbelianizationPiHom H)
  · rw [not_finite_iff_infinite] at hfinX
    exact not_isTopologicallyFinitelyGenerated_of_infinite hfinX

private theorem apply_replicate_eq_of_fixed {H : Subgroup (Equiv.Perm X)}
    (x : X) (hx : ∀ h ∈ H, h x = x) (g : TreeAut X) (hg : g ∈ iteratedWreathSubgroup X H)
    (n : ℕ) : g (List.replicate n x) = List.replicate n x := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, apply_cons, hx g.firstLevelPerm (by simpa using hg []),
      ih (g.restrictLetter x) (isSelfSimilar_iteratedWreathSubgroup H g hg [x])]

/-- Ray projection homomorphism from `iteratedWreathSubgroup X H` onto `ℕ → H` along a fixed
point `x : X` of `H`. -/
def iteratedWreathRayPiHom {H : Subgroup (Equiv.Perm X)} (x : X)
    (hx : ∀ h ∈ H, h x = x) :
    iteratedWreathSubgroup X H →* (ℕ → H) :=
  MonoidHom.pi fun n ↦
    { toFun := fun g ↦ ⟨(g.1.restrict (List.replicate n x)).firstLevelPerm, g.2 _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| by
        change ((g₁.1 * g₂.1).restrict (List.replicate n x)).firstLevelPerm =
          (g₁.1.restrict (List.replicate n x)).firstLevelPerm *
            (g₂.1.restrict (List.replicate n x)).firstLevelPerm
        rw [restrict_mul, apply_replicate_eq_of_fixed x hx g₂.1 g₂.2 n, firstLevelPerm_mul] }

/-- Evaluation of `iteratedWreathRayPiHom x hx` at level `n`. -/
@[simp]
theorem iteratedWreathRayPiHom_apply {H : Subgroup (Equiv.Perm X)} (x : X)
    (hx : ∀ h ∈ H, h x = x) (g : iteratedWreathSubgroup X H) (n : ℕ) :
    (iteratedWreathRayPiHom x hx g n : Equiv.Perm X) =
      (g.1.restrict (List.replicate n x)).firstLevelPerm := rfl

/-- `iteratedWreathRayPiHom x hx` is continuous for any topology on `H`. -/
theorem continuous_iteratedWreathRayPiHom {H : Subgroup (Equiv.Perm X)} (x : X)
    (hx : ∀ h ∈ H, h x = x) [TopologicalSpace H] :
    Continuous (iteratedWreathRayPiHom x hx) := by
  classical
  refine continuous_pi fun n ↦ ?_
  let v₀ : List.Vector X n := ⟨List.replicate n x, List.length_replicate⟩
  let φ : TruncatedTreeAut X (n + 1) → H := fun p ↦
    if hp : truncVectorFirstLevelPerm p v₀ ∈ H then ⟨truncVectorFirstLevelPerm p v₀, hp⟩ else 1
  have hcomp : (fun g : iteratedWreathSubgroup X H ↦ iteratedWreathRayPiHom x hx g n) =
      φ ∘ TreeAut.truncHom (n + 1) ∘ Subtype.val := by
    funext g
    have hp : truncVectorFirstLevelPerm (TreeAut.truncHom (n + 1) g.1) v₀ ∈ H := by
      rw [truncVectorFirstLevelPerm_truncHom]; exact g.2 v₀.1
    dsimp only [Function.comp_apply, φ]
    rw [dite_eq_left hp]
    apply Subtype.ext
    rw [iteratedWreathRayPiHom_apply]
    exact (truncVectorFirstLevelPerm_truncHom g.1 v₀).symm
  rw [hcomp]
  exact continuous_of_discreteTopology.comp
    ((continuous_truncHom (n + 1)).comp continuous_subtype_val)

/-- `iteratedWreathRayPiHom x hx` is surjective for every `x : X` fixed by `H`. -/
theorem surjective_iteratedWreathRayPiHom {H : Subgroup (Equiv.Perm X)} (x : X)
    (hx : ∀ h ∈ H, h x = x) :
    Function.Surjective (iteratedWreathRayPiHom x hx) := by
  intro f
  have : Nonempty X := ⟨x⟩
  let M := unitShiftAutomaton X (fun n ↦ (f n).1)
  have hgW : M.toTreeAut 0 ∈ iteratedWreathSubgroup X H := fun v ↦ by
    rw [MealyAutomaton.restrict_toTreeAut, MealyAutomaton.firstLevelPerm_toTreeAut]
    exact (f _).2
  refine ⟨⟨M.toTreeAut 0, hgW⟩, funext fun n ↦ Subtype.ext ?_⟩
  rw [iteratedWreathRayPiHom_apply, MealyAutomaton.restrict_toTreeAut,
    stepWord_unitShiftAutomaton, zero_add, List.length_replicate,
    MealyAutomaton.firstLevelPerm_toTreeAut]
  rfl

/-- If `H ≤ Equiv.Perm X` is nontrivial and fixes some letter `x : X`, then
`iteratedWreathSubgroup X H` is not topologically finitely generated. -/
theorem not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_fixed
    {H : Subgroup (Equiv.Perm X)} [Nontrivial H] (x : X) (hx : ∀ h ∈ H, h x = x) :
    ¬ TauCeti.IsTopologicallyFinitelyGenerated (iteratedWreathSubgroup X H) := by
  by_cases hfinX : Finite X
  · have hfinH : Finite H := Subtype.finite
    let instTop : TopologicalSpace H := ⊥
    have hdisc : DiscreteTopology H := ⟨rfl⟩
    intro htfg
    exact not_isTopologicallyFinitelyGenerated_of_surjective_nat_fun htfg
      (iteratedWreathRayPiHom x hx) (continuous_iteratedWreathRayPiHom x hx)
      (surjective_iteratedWreathRayPiHom x hx)
  · rw [not_finite_iff_infinite] at hfinX
    exact not_isTopologicallyFinitelyGenerated_of_infinite hfinX

/-! ### 3. Bondarenko's Theorem -/

private noncomputable def branchGenAutomaton {X : Type*} (y z : X) (q : Equiv.Perm X) :
    MealyAutomaton (Option Bool) X where
  output
    | none => 1
    | some true => q
    | some false => 1
  step
    | none => fun x ↦ by
        classical exact if x = y then none else if x = z then some true else some false
    | some _ => fun _ ↦ some false

private theorem branchGenAutomaton_some_false {X : Type*} (y z : X) (q : Equiv.Perm X) :
    (branchGenAutomaton y z q).toTreeAut (some false) = 1 :=
  TreeAut.ext fun w ↦ by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [MealyAutomaton.toTreeAut_cons]
      change x :: (branchGenAutomaton y z q).toTreeAut (some false) w = x :: w
      rw [ih]
      rfl

private theorem branchGenAutomaton_some_true {X : Type*} (y z : X) (q : Equiv.Perm X) :
    (branchGenAutomaton y z q).toTreeAut (some true) = wreathMk q 1 := by
  rw [(branchGenAutomaton y z q).toTreeAut_eq_wreathMk (some true)]
  refine congrArg (wreathMk q) (funext fun _ ↦ branchGenAutomaton_some_false y z q)

private theorem branchGenAutomaton_none {X : Type*} [DecidableEq X]
    (y z : X) (q : Equiv.Perm X) :
    (branchGenAutomaton y z q).toTreeAut none =
      wreathMk 1 (fun x ↦
        if x = y then (branchGenAutomaton y z q).toTreeAut none
        else if x = z then wreathMk q 1 else 1) := by
  nth_rw 1 [(branchGenAutomaton y z q).toTreeAut_eq_wreathMk none]
  refine congrArg (wreathMk 1) (funext fun x ↦ ?_)
  by_cases hxy : x = y
  · have hstep : (branchGenAutomaton y z q).step none x = none := by
      dsimp [branchGenAutomaton]; split_ifs; rfl
    rw [hstep, ite_eq_left hxy]
  · by_cases hxz : x = z
    · have hstep : (branchGenAutomaton y z q).step none x = some true := by
        dsimp [branchGenAutomaton]; split_ifs; rfl
      rw [hstep, ite_eq_right hxy, ite_eq_left hxz, branchGenAutomaton_some_true]
    · have hstep : (branchGenAutomaton y z q).step none x = some false := by
        dsimp [branchGenAutomaton]; split_ifs; rfl
      rw [hstep, ite_eq_right hxy, ite_eq_right hxz, branchGenAutomaton_some_false]

private theorem branchGenAutomaton_mem_iteratedWreathSubgroup
    {H : Subgroup (Equiv.Perm X)} (y z : X) {q : Equiv.Perm X} (hq : q ∈ H) :
    (branchGenAutomaton y z q).toTreeAut none ∈ iteratedWreathSubgroup X H := fun v ↦ by
  rw [MealyAutomaton.restrict_toTreeAut, MealyAutomaton.firstLevelPerm_toTreeAut]
  rcases (branchGenAutomaton y z q).stepWord none v with _ | (_ | _)
  · exact H.one_mem
  · exact H.one_mem
  · exact hq

private theorem rigidLift_singleton_eq_wreathMk {X : Type*} [DecidableEq X]
    (z : X) (h : TreeAut X) :
    rigidLift [z] h = wreathMk 1 (fun x ↦ if x = z then h else 1) := by
  refine TreeAut.ext fun w ↦ ?_
  rcases w with _ | ⟨x, w⟩
  · simp
  · by_cases hx : x = z
    · subst hx
      have h1 : rigidLift [x] h (x :: w) = x :: h w := rigidLift_apply_append [x] h w
      simpa [wreathMk_cons] using h1
    · have hnot : ¬ [z] <+: x :: w := fun hp ↦ hx (List.cons_prefix_cons.mp hp).1.symm
      simp [hx, rigidLift_apply_of_not_prefix hnot]

private theorem firstLevelPerm_rigidLift_singleton (z : X) (h : TreeAut X) :
    (rigidLift [z] h).firstLevelPerm = 1 := by
  classical
  rw [rigidLift_singleton_eq_wreathMk, firstLevelPerm_wreathMk]

private theorem restrictLetter_rigidLift_singleton {X : Type*} [DecidableEq X]
    (z x : X) (h : TreeAut X) :
    (rigidLift [z] h).restrictLetter x = if x = z then h else 1 := by
  rw [rigidLift_singleton_eq_wreathMk, restrictLetter_wreathMk]

private theorem firstLevelPerm_listProd_rigidLift_singleton
    (l : List X) (f : X → TreeAut X) :
    (l.map fun x ↦ rigidLift [x] (f x)).prod.firstLevelPerm = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, firstLevelPerm_mul,
      firstLevelPerm_rigidLift_singleton, ih, one_mul]

private theorem restrictLetter_listProd_rigidLift_singleton [DecidableEq X]
    {l : List X} (hl : l.Nodup) (f : X → TreeAut X) (y : X) :
    (l.map fun x ↦ rigidLift [x] (f x)).prod.restrictLetter y = if y ∈ l then f y else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, restrictLetter_mul,
      firstLevelPerm_listProd_rigidLift_singleton, Equiv.Perm.one_apply,
      restrictLetter_rigidLift_singleton, ih hl.2]
    by_cases hy : y = a
    · subst hy; simp [hl.1]
    · simp [hy]

/-- **Bondarenko's theorem**: over a finite alphabet `X`, if `H ≤ Equiv.Perm X` acts transitively
on `X` and `commutator H = ⊤`, then `iteratedWreathSubgroup X H` is topologically finitely
generated. -/
theorem
    isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_isPretransitive_of_commutator_eq_top
    [Finite X] {H : Subgroup (Equiv.Perm X)} (hH : MulAction.IsPretransitive H X)
    (hcomm : commutator H = ⊤) :
    TauCeti.IsTopologicallyFinitelyGenerated (iteratedWreathSubgroup X H) := by
  classical
  cases nonempty_fintype X
  set W := iteratedWreathSubgroup X H
  by_cases hntH : Nontrivial H
  · obtain ⟨r, hr2⟩ : ∃ r : H, r ^ 2 ≠ 1 := by
      by_contra hsq
      push Not at hsq
      have hcommH : IsMulCommutative H := ⟨⟨fun u v ↦ by
        have huv : (u * v)⁻¹ = u * v := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq (u * v))
        have hu : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq u)
        have hv : v⁻¹ = v := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq v)
        rw [← huv, mul_inv_rev, hu, hv]⟩⟩
      have hbot : commutator H = ⊥ := (commutator_eq_bot_iff H).mpr hcommH
      have hsub : Subsingleton H := ⟨fun u v ↦ by
        have hu : u ∈ (⊥ : Subgroup H) := hbot ▸ hcomm ▸ Subgroup.mem_top u
        have hv : v ∈ (⊥ : Subgroup H) := hbot ▸ hcomm ▸ Subgroup.mem_top v
        rw [Subgroup.mem_bot] at hu hv
        exact hu.trans hv.symm⟩
      exact false_of_nontrivial_of_subsingleton (α := H)
    have hr2_perm : (r ^ 2 : Equiv.Perm X) ≠ 1 := fun h ↦ hr2 (Subtype.ext h)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, r.1 (r.1 x₀) ≠ x₀ := by
      by_contra hall
      push Not at hall
      exact hr2_perm (Equiv.ext hall)
    set x₁ : X := r.1 x₀
    set x₂ : X := r.1 x₁
    have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
      have h1 : r.1 x₀ = x₀ := h.symm
      exact hx₀ (by dsimp [x₂, x₁]; rw [h1, h1])
    have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hx₀₁ (r.1.injective h)
    have hx₀₂ : x₀ ≠ x₂ := hx₀.symm
    let a : H →* W :=
      { toFun := fun q ↦ ⟨wreathMk q.1 1,
          mem_iteratedWreathSubgroup_iff_wreathMk.mpr ⟨q.2, fun _ ↦ Subgroup.one_mem _⟩⟩
        map_one' := Subtype.ext wreathMk_one
        map_mul' := fun p q ↦ Subtype.ext (TreeAut.ext fun w ↦ by cases w <;> simp) }
    let b : H → W := fun q ↦
      ⟨(branchGenAutomaton x₀ x₁ q.1).toTreeAut none,
        branchGenAutomaton_mem_iteratedWreathSubgroup x₀ x₁ q.2⟩
    let c : H → W := fun q ↦
      ⟨(branchGenAutomaton x₂ x₁ q.1).toTreeAut none,
        branchGenAutomaton_mem_iteratedWreathSubgroup x₂ x₁ q.2⟩
    let S : Finset W :=
      (Finset.univ.image a) ∪ (Finset.univ.image b) ∪ (Finset.univ.image c)
    set G₀ : Subgroup (TreeAut X) := (Subgroup.closure (S : Set W)).map W.subtype
    have haG : ∀ q : H, (a q : TreeAut X) ∈ G₀ := fun q ↦
      ⟨a q, Subgroup.subset_closure (by simp [S]), rfl⟩
    have hbG : ∀ q : H, (b q : TreeAut X) ∈ G₀ := fun q ↦
      ⟨b q, Subgroup.subset_closure (by simp [S]), rfl⟩
    have hcG : ∀ q : H, (c q : TreeAut X) ∈ G₀ := fun q ↦
      ⟨c q, Subgroup.subset_closure (by simp [S]), rfl⟩
    have hcomm_bc : ∀ p q : H, ⁅(b p : TreeAut X), (c q : TreeAut X)⁆ =
        rigidLift [x₁] (a ⁅p, q⁆ : TreeAut X) := fun p q ↦ by
      rw [rigidLift_singleton_eq_wreathMk, commutatorElement_def]
      have hbp : (b p : TreeAut X) =
          wreathMk 1 (fun x ↦ if x = x₀ then (b p : TreeAut X)
            else if x = x₁ then (a p : TreeAut X) else 1) :=
        branchGenAutomaton_none x₀ x₁ p.1
      have hcq : (c q : TreeAut X) =
          wreathMk 1 (fun x ↦ if x = x₂ then (c q : TreeAut X)
            else if x = x₁ then (a q : TreeAut X) else 1) :=
        branchGenAutomaton_none x₂ x₁ q.1
      rw [hbp, hcq]
      simp only [wreathMk_inv, inv_one, Equiv.Perm.one_apply, wreathMk_mul, mul_one]
      refine congrArg (wreathMk 1) (funext fun x ↦ ?_)
      by_cases hx1 : x = x₁
      · subst hx1
        simp only [hx₀₁.symm, ↓reduceIte, hx₁₂]
        change (a p : TreeAut X) * (a q : TreeAut X) * (a p : TreeAut X)⁻¹ * (a q : TreeAut X)⁻¹ =
          (a (p * q * p⁻¹ * q⁻¹) : TreeAut X)
        simp [map_mul, map_inv]
      · simp only [hx1, ↓reduceIte]
        by_cases hx0 : x = x₀
        · subst hx0
          simp only [↓reduceIte, hx₀₂, mul_one, mul_inv_cancel]
        · simp [hx0]
    have h_a_x1 : ∀ q : H, rigidLift [x₁] (a q : TreeAut X) ∈ G₀ := by
      let φ : H →* TreeAut X := (rigidLift [x₁]).comp (W.subtype.comp a)
      have hle : commutator H ≤ G₀.comap φ := by
        rw [commutator_def, Subgroup.commutator_le]
        intro p _ q _
        change rigidLift [x₁] (a ⁅p, q⁆ : TreeAut X) ∈ G₀
        rw [← hcomm_bc p q, commutatorElement_def]
        exact G₀.mul_mem (G₀.mul_mem (G₀.mul_mem (hbG p) (hcG q)) (G₀.inv_mem (hbG p)))
          (G₀.inv_mem (hcG q))
      rw [hcomm, top_le_iff] at hle
      intro q
      exact (SetLike.ext_iff.mp hle q).mpr (Subgroup.mem_top q)
    have hconj_a : ∀ (σ : H) (z : X) (h : TreeAut X),
        (a σ : TreeAut X) * rigidLift [z] h * (a σ : TreeAut X)⁻¹ =
          rigidLift [σ.1 z] h := fun σ z h ↦ by
      rw [rigidLift_singleton_eq_wreathMk, rigidLift_singleton_eq_wreathMk]
      change wreathMk σ.1 1 * wreathMk 1 (fun x ↦ if x = z then h else 1) * (wreathMk σ.1 1)⁻¹ = _
      simp only [wreathMk_inv, wreathMk_mul, mul_one, mul_inv_cancel]
      refine congrArg (wreathMk 1) (funext fun x ↦ ?_)
      simp [σ.1.symm_apply_eq]
    have h_a_all : ∀ (z : X) (q : H), rigidLift [z] (a q : TreeAut X) ∈ G₀ := fun z q ↦ by
      obtain ⟨σ, hσ⟩ := hH.exists_smul_eq x₁ z
      have hσ1 : σ.1 x₁ = z := hσ
      rw [← hσ1, ← hconj_a σ x₁ (a q : TreeAut X)]
      exact G₀.mul_mem (G₀.mul_mem (haG σ) (h_a_x1 q)) (G₀.inv_mem (haG σ))
    have h_bc_all : ∀ (u : X) (gfn : H → W), u ≠ x₁ →
        (∀ q : H, (gfn q : TreeAut X) =
          wreathMk 1 (fun x ↦ if x = u then (gfn q : TreeAut X)
            else if x = x₁ then (a q : TreeAut X) else 1)) →
        (∀ q : H, (gfn q : TreeAut X) ∈ G₀) →
        ∀ (z : X) (q : H), rigidLift [z] (gfn q : TreeAut X) ∈ G₀ := by
      intro u gfn hu hgfn_eq hgfnG z q
      have hu_eq : (gfn q : TreeAut X) * (rigidLift [x₁] (a q : TreeAut X))⁻¹ =
          rigidLift [u] (gfn q : TreeAut X) := by
        nth_rw 1 [hgfn_eq q]
        rw [rigidLift_singleton_eq_wreathMk, rigidLift_singleton_eq_wreathMk,
          wreathMk_inv, inv_one, wreathMk_mul, mul_one]
        refine congrArg (wreathMk 1) (funext fun x ↦ ?_)
        split_ifs <;>
          simp only [Equiv.Perm.one_apply, mul_inv_cancel] at * <;>
          first | rfl | contradiction | exact absurd (Eq.trans (Eq.symm ‹_›) ‹_›) hu
      have huG : rigidLift [u] (gfn q : TreeAut X) ∈ G₀ := by
        rw [← hu_eq]
        exact G₀.mul_mem (hgfnG q) (G₀.inv_mem (h_a_x1 q))
      obtain ⟨σ, hσ⟩ := hH.exists_smul_eq u z
      have hσ1 : σ.1 u = z := hσ
      rw [← hσ1, ← hconj_a σ u (gfn q : TreeAut X)]
      exact G₀.mul_mem (G₀.mul_mem (haG σ) huG) (G₀.inv_mem (haG σ))
    have h_b_all : ∀ (z : X) (q : H), rigidLift [z] (b q : TreeAut X) ∈ G₀ :=
      h_bc_all x₀ b hx₀₁ (fun q ↦ branchGenAutomaton_none x₀ x₁ q.1) hbG
    have h_c_all : ∀ (z : X) (q : H), rigidLift [z] (c q : TreeAut X) ∈ G₀ :=
      h_bc_all x₂ c hx₁₂.symm (fun q ↦ branchGenAutomaton_none x₂ x₁ q.1) hcG
    have h_rigid_G₀ : ∀ (z : X) {k : TreeAut X}, k ∈ G₀ → rigidLift [z] k ∈ G₀ := by
      intro z k hk
      have hle : Subgroup.closure (S : Set W) ≤ (G₀.comap (rigidLift [z])).comap W.subtype := by
        rw [Subgroup.closure_le]
        rintro s hsS
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_union, Set.mem_range, S] at hsS
        rcases hsS with (⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨q, rfl⟩
        · exact h_a_all z q
        · exact h_b_all z q
        · exact h_c_all z q
      obtain ⟨w, hw, rfl⟩ := hk
      exact hle hw
    have happrox : ∀ (n : ℕ) (g : W), ∃ h ∈ G₀, TreeAut.truncHom n h = TreeAut.truncHom n g.1 := by
      intro n
      induction n with
      | zero => exact fun _ ↦ ⟨1, G₀.one_mem, Subsingleton.elim _ _⟩
      | succ n ih =>
        intro g
        let σ : H := ⟨g.1.firstLevelPerm, by simpa using g.2 []⟩
        choose hx hxG hx_eq using fun x : X ↦
          ih ⟨g.1.restrictLetter x, isSelfSimilar_iteratedWreathSubgroup H g.1 g.2 [x]⟩
        let l := (Finset.univ : Finset X).toList
        have hl : l.Nodup := Finset.nodup_toList Finset.univ
        let prodH := (l.map fun x ↦ rigidLift [x] (hx x)).prod
        have hf_prod : prodH ∈ G₀ :=
          G₀.list_prod_mem fun z hz ↦ by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
            exact h_rigid_G₀ x (hxG x)
        refine ⟨(a σ : TreeAut X) * prodH, G₀.mul_mem (haG σ) hf_prod, ?_⟩
        apply TruncatedTreeAut.ext_succ
        · rw [TruncatedTreeAut.firstLevelPerm_truncHom, TruncatedTreeAut.firstLevelPerm_truncHom,
            firstLevelPerm_mul, firstLevelPerm_listProd_rigidLift_singleton, mul_one]
          simp [a, σ]
        · intro y
          rw [TruncatedTreeAut.truncHom_restrictLetter, TruncatedTreeAut.truncHom_restrictLetter,
            restrictLetter_mul, firstLevelPerm_listProd_rigidLift_singleton, Equiv.Perm.one_apply,
            restrictLetter_listProd_rigidLift_singleton hl,
            ite_eq_left (Finset.mem_toList.mpr (Finset.mem_univ y))]
          have haσ : (a σ : TreeAut X) = wreathMk σ.1 1 := rfl
          rw [haσ, restrictLetter_wreathMk, Pi.one_apply, one_mul, hx_eq y]
    rw [TauCeti.isTopologicallyFinitelyGenerated_iff]
    refine ⟨S, eq_top_iff.mpr fun g _ ↦ ?_⟩
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff]
    intro U hU hgU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    rw [isInducing_truncPiHom.isOpen_iff] at hV
    obtain ⟨V', hV', rfl⟩ := hV
    rw [isOpen_pi_iff] at hV'
    obtain ⟨I, u, hu_open, hu_sub⟩ := hV' (truncPiHom g.1) hgU
    obtain ⟨h, ⟨w, hw, rfl⟩, hh_eq⟩ := happrox (I.sup id) g
    change TreeAut.truncHom (I.sup id) w.1 = TreeAut.truncHom (I.sup id) g.1 at hh_eq
    refine ⟨w, hu_sub fun n hn ↦ ?_, hw⟩
    have hle : n ≤ I.sup id := Finset.le_sup (f := id) hn
    have hne : TreeAut.truncHom n w.1 = TreeAut.truncHom n g.1 := by
      rw [← TruncatedTreeAut.castLE_truncHom hle w.1, hh_eq, TruncatedTreeAut.castLE_truncHom]
    simpa [hne] using (hu_open n hn).2
  · rw [not_nontrivial_iff_subsingleton] at hntH
    have : Subsingleton W := ⟨fun g₁ g₂ ↦ Subtype.ext <| TreeAut.ext fun v ↦ by
      induction v generalizing g₁ g₂ with
      | nil => simp
      | cons x v ih =>
        have h1 : ∀ g : W, (g : TreeAut X).firstLevelPerm = 1 := fun g ↦ by
          simpa using Subtype.ext_iff.mp
            (Subsingleton.elim (⟨g.1.firstLevelPerm, by simpa using g.2 []⟩ : H) 1)
        rw [apply_cons, apply_cons, h1 g₁, h1 g₂]
        exact congrArg (_ :: ·) (ih
          ⟨g₁.1.restrictLetter x, isSelfSimilar_iteratedWreathSubgroup H g₁.1 g₁.2 [x]⟩
          ⟨g₂.1.restrictLetter x, isSelfSimilar_iteratedWreathSubgroup H g₂.1 g₂.2 [x]⟩)⟩
    exact TauCeti.isTopologicallyFinitelyGenerated_of_fg

/-- **Bondarenko's equivalence**: over a finite alphabet `X`, if `H ≤ Equiv.Perm X` acts
transitively on `X`, then `iteratedWreathSubgroup X H` is topologically finitely generated if and
only if `H` is perfect (`commutator H = ⊤`). -/
theorem isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_iff
    [Finite X] {H : Subgroup (Equiv.Perm X)} (hH : MulAction.IsPretransitive H X) :
    TauCeti.IsTopologicallyFinitelyGenerated (iteratedWreathSubgroup X H) ↔ commutator H = ⊤ :=
  ⟨fun htfg ↦ by_contra fun hcomm ↦
      not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_commutator_ne_top hcomm htfg,
    isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_isPretransitive_of_commutator_eq_top
      hH⟩

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

/-- Negative witness on `Fin 2`: `iteratedWreathSubgroup (Fin 2) ⊤` is not topologically
finitely generated since `Equiv.Perm (Fin 2)` is abelian (`commutator ⊤ = ⊥ ≠ ⊤`). -/
theorem Fin2.not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_top :
    ¬ TauCeti.IsTopologicallyFinitelyGenerated
      (iteratedWreathSubgroup (Fin 2) (⊤ : Subgroup (Equiv.Perm (Fin 2)))) := by
  apply not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_commutator_ne_top
  have hcomm : IsMulCommutative (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
    ⟨⟨fun a b ↦ Subtype.ext <| by
      have ha : a.1 * b.1 = b.1 * a.1 := by
        generalize a.1 = x; generalize b.1 = y; revert x y; decide
      exact ha⟩⟩
  rw [(commutator_eq_bot_iff _).mpr hcomm]
  exact bot_ne_top

/-- Negative witness on `Fin 3`: `iteratedWreathSubgroup (Fin 3) (stabilizer 0)` fixes `0` and is
nontrivial, hence is not topologically finitely generated. -/
theorem Fin3.not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_stabilizer :
    ¬ TauCeti.IsTopologicallyFinitelyGenerated
      (iteratedWreathSubgroup (Fin 3)
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3))) := by
  let H := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
  have hnt : Nontrivial H := ⟨⟨⟨Equiv.swap 1 2, by decide⟩, 1, by decide⟩⟩
  exact not_isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_fixed (0 : Fin 3)
    (fun _ h ↦ h)

/-- Positive witness on `Fin 5`: `iteratedWreathSubgroup (Fin 5) (alternatingGroup (Fin 5))` is
topologically finitely generated since `alternatingGroup (Fin 5)` acts transitively on `Fin 5` and
is perfect. -/
theorem Fin5.isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_alternating :
    TauCeti.IsTopologicallyFinitelyGenerated
      (iteratedWreathSubgroup (Fin 5) (alternatingGroup (Fin 5))) := by
  refine
    isTopologicallyFinitelyGenerated_iteratedWreathSubgroup_of_isPretransitive_of_commutator_eq_top
      ⟨fun x y ↦ ?_⟩ (_root_.commutator_alternatingGroup_eq_top (by simp))
  by_cases hxy : x = y
  · subst hxy; exact ⟨1, one_smul _ x⟩
  · have hlt : ({x, y} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_two).trans_lt (by decide)
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    refine ⟨⟨Equiv.swap z y * Equiv.swap x z, ?_⟩, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hz.2,
        Equiv.Perm.sign_swap (Ne.symm hz.1), Int.units_mul_self]
    · change (Equiv.swap z y * Equiv.swap x z) x = y
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]

end TopologicalFiniteGeneration

end TreeAut
