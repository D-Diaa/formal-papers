module

public import PaperLib.Dynamics.CellularAutomata.NonUniformCellularAutomaton.Basic
public import PaperLib.Dynamics.SymbolicDynamics.AmenableEntropy
public import Mathlib.Data.ZMod.Basic
public import TauCeti.GroupTheory.Amenable.Basic

import PaperLib.Dynamics.CellularAutomata.CurtisHedlundLyndon.MooreMyhillGarden
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Amenable Moore–Myhill, Richardson Reversibility, and Linear Cellular Automata

Develops cellular automata over monoids, amenable groups, and `ℤ^d`, together with group-ring
linear cellular automata and Ito–Osato–Nasu surjectivity characterizations. All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.MooreMyhillFatouBowen.AreAsymptoticOn`: asymptotic equivalence of
  configurations `x, y : G → A` differing at finitely many coordinates.
* `PaperLib.Dynamics.MooreMyhillFatouBowen.IsGroupPreInjective`: pre-injectivity on asymptotic
  pairs over `G`.
* `PaperLib.Dynamics.MooreMyhillFatouBowen.IsGroupCA`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.IsZdCA`: cellular automata over monoids and `ℤ^d`.
* `PaperLib.Dynamics.MooreMyhillFatouBowen.evalGroupRingCA`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.evalZdPolyCA`: linear cellular automata induced by
  elements of `MonoidAlgebra R G` and `AddMonoidAlgebra R (Fin d → ℤ)`.

## Main results

* `PaperLib.Dynamics.MooreMyhillFatouBowen.isGroupCA_iff_continuous_and_mulShift_comm`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.isZdCA_iff_continuous_and_shift_comm`:
  Curtis–Hedlund–Lyndon characterizations over monoids and `ℤ^d`.
* `PaperLib.Dynamics.MooreMyhillFatouBowen.reversibleCA_bijective_inverseIsCellularAut`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.reversibleCA_bijective_twoSidedInverse`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.reversibleCA_zd_bijective_inverseIsCellularAut`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.reversibleCA_zd_bijective_twoSidedInverse`:
  Richardson's reversibility theorem over monoids and `ℤ^d`.
* `PaperLib.Dynamics.MooreMyhillFatouBowen.mooreMyhill_amenable_surjective_iff_preInjective`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.injective_amenableCA_imp_bijective_and_reversible`:
  Ceccherini-Silberstein–Coornaert Moore–Myhill theorem (with Følner-sequence and Følner-set
  versions) and surjunctivity on amenable groups.
* `PaperLib.Dynamics.MooreMyhillFatouBowen.existsUnique_monoidAlgebra_of_linear_isGroupCA`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.injective_evalGroupRingCA_iff_isUnit`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.linearCA_overFinField_surjectiveNilpotent_dich`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.surjective_evalZdPolyCA_zmod_primePow_iff`,
  `PaperLib.Dynamics.MooreMyhillFatouBowen.surjective_evalZdPolyCA_zmod_iff`: group-ring
  representation, unit-injectivity equivalence, finite-field surjectivity/nilpotency dichotomy,
  and the Ito–Osato–Nasu characterization over `ZMod m`.

## References

* E. F. Moore, *Machine models of self-reproduction*, Proc. Sympos. Appl. Math. **14** (1962),
  17–33.
* J. Myhill, *The converse of Moore's Garden-of-Eden theorem*, Proc. Amer. Math. Soc. **14**
  (1963), 685–686.
* G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Math. Systems
  Theory **3** (1969), 320–375.
* D. Richardson, *Tessellations with local transformations*, J. Comput. System Sci. **6** (1972),
  373–388.
* M. Ito, N. Osato, and M. Nasu, *Linear cellular automata over $\mathbb{Z}_m$*, J. Comput.
  System Sci. **27** (1983), 125–140.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer-Verlag, Berlin, 2010.

## Tags

cellular automaton, amenable group, Moore-Myhill theorem, Richardson reversibility,
group-ring linear cellular automaton, Ito-Osato-Nasu theorem
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators Pointwise symmDiff Topology

namespace PaperLib.Dynamics.MooreMyhillFatouBowen

open _root_.SymbolicDynamics.FullShift
open PaperLib.Dynamics

/-! ### 1. Configuration Asymptoticity, Pre-Injectivity, and Cellular Automata -/

section GroupAsymptoticAndCA

/-- Two configurations `x, y : G → A` are asymptotic if they differ on finitely many
coordinates. -/
def AreAsymptoticOn (G A : Type*) (x y : G → A) : Prop := {g : G | x g ≠ y g}.Finite

/-- Characterization of `AreAsymptoticOn`. -/
theorem areAsymptoticOn_iff (G A : Type*) (x y : G → A) :
    AreAsymptoticOn G A x y ↔ {g : G | x g ≠ y g}.Finite := Iff.rfl

/-- Reflexivity of `AreAsymptoticOn`. -/
theorem AreAsymptoticOn.refl {G A : Type*} (x : G → A) : AreAsymptoticOn G A x x := by
  rw [areAsymptoticOn_iff]; simp

/-- Symmetry of `AreAsymptoticOn`. -/
theorem AreAsymptoticOn.symm {G A : Type*} {x y : G → A} (h : AreAsymptoticOn G A x y) :
    AreAsymptoticOn G A y x := by simpa only [areAsymptoticOn_iff, ne_comm] using h

/-- Transitivity of `AreAsymptoticOn`. -/
theorem AreAsymptoticOn.trans {G A : Type*} {x y z : G → A}
    (hxy : AreAsymptoticOn G A x y) (hyz : AreAsymptoticOn G A y z) : AreAsymptoticOn G A x z := by
  rw [areAsymptoticOn_iff] at hxy hyz ⊢; refine (hxy.union hyz).subset fun g hg ↦ ?_
  by_contra hmem; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hmem
  exact hg (hmem.1.trans hmem.2)

/-- Two configurations are asymptotic iff they agree outside some `D : Finset G`. -/
theorem areAsymptoticOn_iff_exists_finset (G A : Type*) (x y : G → A) :
    AreAsymptoticOn G A x y ↔ ∃ D : Finset G, ∀ g ∉ D, x g = y g := by
  rw [areAsymptoticOn_iff]
  exact ⟨fun h ↦ ⟨h.toFinset, fun g hg ↦ not_ne_iff.mp fun hne ↦ hg (h.mem_toFinset.mpr hne)⟩,
    fun ⟨D, hD⟩ ↦ D.finite_toSet.subset fun g hg ↦ not_not.mp fun hgD ↦ hg (hD g hgD)⟩

/-- Over `Fin d → ℤ`, `AreAsymptoticOn` coincides with `PaperLib.Dynamics.AreAsymptotic`. -/
theorem areAsymptoticOn_zd_iff {d : ℕ} {A : Type*} (x y : (Fin d → ℤ) → A) :
    AreAsymptoticOn (Fin d → ℤ) A x y ↔ AreAsymptotic x y := by
  rw [areAsymptoticOn_iff, areAsymptotic_iff]

/-- A map `F : (G → A) → (G → A)` is pre-injective if it is injective on asymptotic pairs. -/
def IsGroupPreInjective (G A : Type*) (F : (G → A) → (G → A)) : Prop :=
  ∀ x y : G → A, AreAsymptoticOn G A x y → F x = F y → x = y

/-- Characterization of `IsGroupPreInjective`. -/
theorem isGroupPreInjective_iff (G A : Type*) (F : (G → A) → (G → A)) :
    IsGroupPreInjective G A F ↔ ∀ x y, AreAsymptoticOn G A x y → F x = F y → x = y := Iff.rfl

/-- Every injective map is pre-injective. -/
theorem IsGroupPreInjective.of_injective {G A : Type*} {F : (G → A) → (G → A)}
    (hF : Function.Injective F) : IsGroupPreInjective G A F := fun _ _ _ h ↦ hF h

/-- Over `Fin d → ℤ`, `IsGroupPreInjective` coincides with
`PaperLib.Dynamics.IsPreInjective`. -/
theorem isGroupPreInjective_zd_iff {d : ℕ} {A : Type*}
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    IsGroupPreInjective (Fin d → ℤ) A F ↔ IsPreInjective F := by
  simp only [isGroupPreInjective_iff, isPreInjective_def, areAsymptoticOn_zd_iff]

/-- `F : (G → A) → (G → A)` is a cellular automaton over a monoid `G` if it is a
`mulSlidingBlockCode`. -/
def IsGroupCA (G A : Type*) [Monoid G] (F : (G → A) → (G → A)) : Prop :=
  ∃ (U : Finset G) (μ : (U → A) → A), F = mulSlidingBlockCode U μ

/-- Characterization of `IsGroupCA`. -/
theorem isGroupCA_iff (G A : Type*) [Monoid G] (F : (G → A) → (G → A)) :
    IsGroupCA G A F ↔ ∃ (U : Finset G) (μ : (U → A) → A), F = mulSlidingBlockCode U μ := Iff.rfl

/-- Every `mulSlidingBlockCode U μ` satisfies `IsGroupCA`. -/
theorem isGroupCA_mulSlidingBlockCode {G A : Type*} [Monoid G]
    (U : Finset G) (μ : (U → A) → A) : IsGroupCA G A (mulSlidingBlockCode U μ) := ⟨U, μ, rfl⟩

/-- Every cellular automaton over a monoid commutes with `mulShift g`. -/
theorem IsGroupCA.mulShift_comm {G A : Type*} [Monoid G] {F : (G → A) → (G → A)}
    (hCA : IsGroupCA G A F) (g : G) (x : G → A) : F (mulShift g x) = mulShift g (F x) := by
  obtain ⟨U, μ, rfl⟩ := hCA; exact mulSlidingBlockCode_mulShift U μ g x

/-- Over a discrete alphabet, every cellular automaton over a monoid is continuous. -/
theorem IsGroupCA.continuous {G A : Type*} [Monoid G] [TopologicalSpace A] [DiscreteTopology A]
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) : Continuous F := by
  obtain ⟨U, μ, rfl⟩ := hCA; exact continuous_mulSlidingBlockCode_of_discrete U μ

/-- **Curtis–Hedlund–Lyndon Theorem on Monoids**. -/
theorem isGroupCA_iff_continuous_and_mulShift_comm {G A : Type*} [Monoid G]
    [Finite A] [TopologicalSpace A] [DiscreteTopology A] (F : (G → A) → (G → A)) :
    IsGroupCA G A F ↔ Continuous F ∧ ∀ (g : G) (x : G → A), F (mulShift g x) = mulShift g (F x) :=
  (continuous_and_mulShift_comm_iff_exists_mulSlidingBlockCode F).symm

/-- A map on `(Fin d → ℤ) → A` is a `ℤ^d` CA if it is an additive sliding-block code. -/
def IsZdCA (d : ℕ) (A : Type*) (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) : Prop :=
  ∃ (U : Finset (Fin d → ℤ)) (μ : (U → A) → A), F = slidingBlockCode U μ

/-- Characterization of `IsZdCA`. -/
theorem isZdCA_iff (d : ℕ) (A : Type*)
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    IsZdCA d A F ↔ ∃ (U : Finset (Fin d → ℤ)) (μ : (U → A) → A), F = slidingBlockCode U μ :=
  Iff.rfl

/-- Every `slidingBlockCode U μ` on `Fin d → ℤ` satisfies `IsZdCA`. -/
theorem isZdCA_slidingBlockCode {d : ℕ} {A : Type*}
    (U : Finset (Fin d → ℤ)) (μ : (U → A) → A) : IsZdCA d A (slidingBlockCode U μ) := ⟨U, μ, rfl⟩

/-- **Curtis–Hedlund–Lyndon Theorem on `ℤ^d`**. -/
theorem isZdCA_iff_continuous_and_shift_comm {d : ℕ} {A : Type*}
    [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) :
    IsZdCA d A F ↔ Continuous F ∧ ∀ (g : Fin d → ℤ) (x : (Fin d → ℤ) → A),
      F (shift g x) = shift g (F x) :=
  (continuous_and_shift_comm_iff_exists_slidingBlockCode F).symm

end GroupAsymptoticAndCA

/-! ### 2. Richardson's Reversibility Theorem -/

section Reversibility

private lemma mulShift_comm_symm_of_bijective {G A : Type*} [Monoid G] {F : (G → A) → (G → A)}
    (heq : ∀ (g : G) (x : G → A), F (mulShift g x) = mulShift g (F x))
    (hbij : Function.Bijective F) (g : G) (y : G → A) :
    (Equiv.ofBijective F hbij).symm (mulShift g y) =
      mulShift g ((Equiv.ofBijective F hbij).symm y) := by
  let e := Equiv.ofBijective F hbij
  have h1 : F (mulShift g (e.symm y)) = mulShift g y := by
    rw [heq g (e.symm y)]; exact congrArg (mulShift g) (Equiv.ofBijective_apply_symm_apply F hbij y)
  exact ((Equiv.ofBijective_symm_apply_apply F hbij (mulShift g (e.symm y))).symm.trans
    (congrArg e.symm h1)).symm

/-- **Richardson's Reversibility Theorem**: the inverse of a bijective cellular automaton over a
monoid and a finite discrete alphabet is a cellular automaton. -/
theorem reversibleCA_bijective_inverseIsCellularAut
    {G A : Type*} [Monoid G] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) (hbij : Function.Bijective F) :
    IsGroupCA G A ((Equiv.ofBijective F hbij).symm : (G → A) → (G → A)) := by
  have : CompactSpace A := Finite.compactSpace; let e := Equiv.ofBijective F hbij
  exact (isGroupCA_iff_continuous_and_mulShift_comm e.symm).mpr
    ⟨(hCA.continuous.homeoOfEquivCompactToT2 (f := e)).continuous_symm,
      mulShift_comm_symm_of_bijective hCA.mulShift_comm hbij⟩

/-- **Richardson's Reversibility Theorem (two-sided inverse form)**. -/
theorem reversibleCA_bijective_twoSidedInverse
    {G A : Type*} [Monoid G] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) (hbij : Function.Bijective F) :
    ∃ (V : Finset G) (ν : (V → A) → A),
      Function.LeftInverse (mulSlidingBlockCode V ν) F ∧
        Function.RightInverse (mulSlidingBlockCode V ν) F := by
  let e := Equiv.ofBijective F hbij
  obtain ⟨V, ν, hV⟩ := reversibleCA_bijective_inverseIsCellularAut hCA hbij
  exact ⟨V, ν, fun x ↦ (congrFun hV (F x)).symm.trans (e.left_inv x),
    fun y ↦ by rw [← congrFun hV y]; exact e.right_inv y⟩

/-- Additive `ℤ^d` Richardson reversibility bridging to `reversible_slidingBlockCode_inv`. -/
theorem reversibleCA_zd_bijective_inverseIsCellularAut
    {d : ℕ} {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hCA : IsZdCA d A F) (hbij : Function.Bijective F) :
    IsZdCA d A ((Equiv.ofBijective F hbij).symm : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) := by
  obtain ⟨U, μ, rfl⟩ := hCA
  exact PaperLib.SymbolicDynamics.FullShift.reversible_slidingBlockCode_inv hbij

/-- Additive `ℤ^d` two-sided inverse Richardson reversibility. -/
theorem reversibleCA_zd_bijective_twoSidedInverse
    {d : ℕ} {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hCA : IsZdCA d A F) (hbij : Function.Bijective F) :
    ∃ (V : Finset (Fin d → ℤ)) (ν : (V → A) → A),
      Function.LeftInverse (slidingBlockCode V ν) F ∧
        Function.RightInverse (slidingBlockCode V ν) F := by
  obtain ⟨U, μ, rfl⟩ := hCA
  exact PaperLib.SymbolicDynamics.FullShift.exists_inv_slidingBlockCode_of_bijective hbij

end Reversibility

/-! ### 3. Ceccherini-Silberstein–Coornaert Moore–Myhill Theorem on Amenable Groups & `ℤ^d` -/

section AmenableMooreMyhill

private def widenRule {G A : Type*} [Monoid G] [DecidableEq G] (U : Finset G)
    (μ : (U → A) → A) : ((insert (1 : G) U : Finset G) → A) → A :=
  fun w ↦ μ fun u ↦ w ⟨u.1, Finset.mem_insert_of_mem u.2⟩

private lemma tendsto_sum_right_symmDiff_zero {G : Type*} [Group G] [DecidableEq G]
    {Fseq : ℕ → Finset G} (hF : IsRightFoelnerSeq Fseq) (E : Finset G) :
    Tendsto (fun n ↦ ∑ e ∈ E, ((((Fseq n).image (· * e)) ∆ Fseq n).card : ℝ) / ((Fseq n).card : ℝ))
      atTop (𝓝 0) := by
  have hFfin := (isRightFoelnerSeq_iff_finset.mp hF).2
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    simp_rw [Finset.sum_insert he]; simpa only [add_zero] using (hFfin e).add ih

private lemma tendsto_interior_card_div_one {G : Type*} [Group G] [DecidableEq G]
    {Fseq : ℕ → Finset G} (hF : IsRightFoelnerSeq Fseq) (E : Finset G) :
    Tendsto (fun n ↦ (((Fseq n).filter fun g ↦ g • E ⊆ Fseq n).card : ℝ) / ((Fseq n).card : ℝ))
      atTop (𝓝 1) := by
  let K : ℕ → Finset G := fun n ↦ (Fseq n).filter fun g ↦ g • E ⊆ Fseq n
  have hsub : ∀ n, Fseq n \ K n ⊆
      E.biUnion fun e ↦ (((Fseq n).image (· * e)) ∆ Fseq n).image (· * e⁻¹) := fun n g hg ↦ by
    rcases Finset.mem_sdiff.mp hg with ⟨hgF, hgK⟩
    obtain ⟨y, hyE, hyF⟩ := Finset.not_subset.mp fun hsub ↦ hgK (Finset.mem_filter.mpr ⟨hgF, hsub⟩)
    rcases Finset.mem_smul_finset.mp hyE with ⟨e, he, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr ⟨g * e,
      Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_image_of_mem _ hgF, hyF⟩),
      by simp only [mul_inv_cancel_right]⟩⟩
  have hlower : ∀ n,
      1 - ∑ e ∈ E, ((((Fseq n).image (· * e)) ∆ Fseq n).card : ℝ) / ((Fseq n).card : ℝ) ≤
        ((K n).card : ℝ) / ((Fseq n).card : ℝ) := fun n ↦ by
    have hpos : (0 : ℝ) < (Fseq n).card := Nat.cast_pos.mpr (hF.nonempty n).card_pos
    have hcard_le : (Fseq n \ K n).card ≤ ∑ e ∈ E, (((Fseq n).image (· * e)) ∆ Fseq n).card :=
      (Finset.card_le_card (hsub n)).trans <| Finset.card_biUnion_le.trans <|
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    have hadd : (K n).card + (Fseq n \ K n).card = (Fseq n).card := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hnat : (Fseq n).card ≤ (K n).card + ∑ e ∈ E, (((Fseq n).image (· * e)) ∆ Fseq n).card := by
      omega
    have hreal : ((Fseq n).card : ℝ) - ∑ e ∈ E, ((((Fseq n).image (· * e)) ∆ Fseq n).card : ℝ) ≤
        ((K n).card : ℝ) := by
      have hcast : ((Fseq n).card : ℝ) ≤ (K n).card +
          ∑ e ∈ E, ((((Fseq n).image (· * e)) ∆ Fseq n).card : ℝ) := by exact_mod_cast hnat
      linarith
    rw [le_div_iff₀ hpos, sub_mul, one_mul, Finset.sum_mul]
    simpa only [Finset.sum_congr rfl fun _ _ ↦ div_mul_cancel₀ _ hpos.ne'] using hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_sum_right_symmDiff_zero hF E))
    tendsto_const_nhds hlower fun n ↦ (div_le_one (Nat.cast_pos.mpr (hF.nonempty n).card_pos)).mpr
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))

private lemma exists_maximal_disjoint_translates {G : Type*} [Group G] [DecidableEq G]
    (K Ω' : Finset G) (hΩ' : Ω'.Nonempty) :
    ∃ T ⊆ K, Set.PairwiseDisjoint (T : Set G) (fun t ↦ t • Ω') ∧
      K.card ≤ T.card * (Ω' * Ω'⁻¹).card := by
  classical
  let cands : Finset (Finset G) :=
    K.powerset.filter fun T ↦ Set.PairwiseDisjoint (T : Set G) (fun t ↦ t • Ω')
  obtain ⟨T, hTcands, hTmax⟩ := Finset.exists_max_image cands Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset K), by simp⟩⟩
  obtain ⟨hTK, hTdisj⟩ := Finset.mem_filter.mp hTcands; rw [Finset.mem_powerset] at hTK
  refine ⟨T, hTK, hTdisj, ?_⟩
  have hcov : K ⊆ T.biUnion fun t ↦ t • (Ω' * Ω'⁻¹) := fun k hk ↦ by
    by_cases hkT : k ∈ T
    · obtain ⟨ω, hω⟩ := hΩ'
      exact Finset.mem_biUnion.mpr ⟨k, hkT, Finset.mem_smul_finset.mpr
        ⟨ω * ω⁻¹, Finset.mul_mem_mul hω (Finset.mem_inv.mpr ⟨ω, hω, rfl⟩), by simp⟩⟩
    · have hnot : ¬ Set.PairwiseDisjoint ((insert k T : Finset G) : Set G) (fun t ↦ t • Ω') := by
        intro hpd
        have hle := hTmax (insert k T) <| Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hk, hTK⟩), hpd⟩
        rw [Finset.card_insert_of_notMem hkT] at hle; omega
      simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.coe_insert, Set.mem_insert_iff,
        Finset.mem_coe, not_forall] at hnot
      have hpair : ∃ t ∈ T, ¬ Disjoint (k • Ω') (t • Ω') := by
        rcases hnot with ⟨a, rfl | haT, b, rfl | hbT, hab⟩
        · exact (hab.1 rfl).elim
        · exact ⟨b, hbT, hab.2⟩
        · exact ⟨a, haT, fun h ↦ hab.2 h.symm⟩
        · exact (hab.2 (hTdisj haT hbT hab.1)).elim
      obtain ⟨t, htT, hndisj⟩ := hpair; obtain ⟨y, hyk, hyt⟩ := Finset.not_disjoint_iff.mp hndisj
      rcases Finset.mem_smul_finset.mp hyk with ⟨ω₁, hω₁, hyk_eq⟩
      rcases Finset.mem_smul_finset.mp hyt with ⟨ω₂, hω₂, hyt_eq⟩
      refine Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_smul_finset.mpr
        ⟨ω₂ * ω₁⁻¹, Finset.mul_mem_mul hω₂ (Finset.mem_inv.mpr ⟨ω₁, hω₁, rfl⟩), ?_⟩⟩
      have hmul : t * ω₂ = k * ω₁ := by simpa only [smul_eq_mul] using hyt_eq.trans hyk_eq.symm
      rw [smul_eq_mul, ← mul_assoc, hmul, mul_inv_cancel_right]
  calc K.card ≤ (T.biUnion fun t ↦ t • (Ω' * Ω'⁻¹)).card := Finset.card_le_card hcov
    _ ≤ ∑ t ∈ T, (t • (Ω' * Ω'⁻¹)).card := Finset.card_biUnion_le
    _ = T.card * (Ω' * Ω'⁻¹).card := by simp [Finset.card_smul_finset]

private lemma subset_mul_inv_mul {G : Type*} [Group G] [DecidableEq G] (Ω U₁ : Finset G)
    (h1U : (1 : G) ∈ U₁) : Ω ⊆ (Ω * U₁⁻¹) * U₁ := fun ω hω ↦ by
  simpa using Finset.mul_mem_mul (by
    simpa using Finset.mul_mem_mul hω (Finset.mem_inv.mpr ⟨1, h1U, inv_one⟩) : ω ∈ Ω * U₁⁻¹) h1U

private lemma swapOneTile_eq {G A : Type*} [Group G] [DecidableEq G]
    (U₁ Ω : Finset G) (μ₁ : (U₁ → A) → A) (h1U : (1 : G) ∈ U₁)
    {x₁ x₂ : G → A} (hagree : ∀ g ∉ Ω, x₁ g = x₂ g)
    (hFeq : mulSlidingBlockCode U₁ μ₁ x₁ = mulSlidingBlockCode U₁ μ₁ x₂)
    {T : Finset G} (hTdisj : Set.PairwiseDisjoint (T : Set G) (fun t ↦ t • ((Ω * U₁⁻¹) * U₁)))
    {t : G} (ht : t ∈ T) (z : G → A) (hz : ∀ ω' ∈ (Ω * U₁⁻¹) * U₁, z (t * ω') = x₂ ω') :
    let z' : G → A := fun g ↦ if g ∈ t • Ω then x₁ (t⁻¹ * g) else z g
    mulSlidingBlockCode U₁ μ₁ z' = mulSlidingBlockCode U₁ μ₁ z ∧
      ∀ s ∈ T, s ≠ t → ∀ ω' ∈ (Ω * U₁⁻¹) * U₁, z' (s * ω') = z (s * ω') := by
  intro z'; let Ω₀ := Ω * U₁⁻¹; have hΩ_sub := subset_mul_inv_mul Ω U₁ h1U
  refine ⟨funext fun g ↦ ?_, fun s hs hst ω' hω' ↦ ?_⟩
  · by_cases hg : g ∈ t • Ω₀
    · rcases Finset.mem_smul_finset.mp hg with ⟨h, hh, rfl⟩
      have hlhs : mulSlidingBlockCode U₁ μ₁ z' (t • h) = mulSlidingBlockCode U₁ μ₁ x₁ h := by
        simp only [mulSlidingBlockCode_apply, smul_eq_mul, mul_assoc]; congr 1; ext u
        by_cases hmem : h * u.1 ∈ Ω
        · have hsm : t * (h * u.1) ∈ t • Ω := Finset.mem_smul_finset.mpr ⟨h * u.1, hmem, rfl⟩
          simp only [z', hsm, ↓reduceIte, inv_mul_cancel_left]
        · have hsm : t * (h * u.1) ∉ t • Ω := fun h' ↦ by
            rcases Finset.mem_smul_finset.mp h' with ⟨ω, hω, hωeq⟩
            exact hmem ((mul_left_cancel hωeq) ▸ hω)
          simp only [z', hsm, ↓reduceIte, hz (h * u.1) (Finset.mul_mem_mul hh u.2)]
          exact (hagree (h * u.1) hmem).symm
      have hrhs : mulSlidingBlockCode U₁ μ₁ z (t • h) = mulSlidingBlockCode U₁ μ₁ x₂ h := by
        simp only [mulSlidingBlockCode_apply, smul_eq_mul, mul_assoc]
        congr 1; ext u; exact hz (h * u.1) (Finset.mul_mem_mul hh u.2)
      rw [hlhs, hrhs, congrFun hFeq h]
    · simp only [mulSlidingBlockCode_apply]; congr 1; ext u
      have hnot : g * u.1 ∉ t • Ω := fun hmem ↦ by
        rcases Finset.mem_smul_finset.mp hmem with ⟨ω, hω, hωeq⟩
        apply hg; refine Finset.mem_smul_finset.mpr
          ⟨ω * u.1⁻¹, Finset.mul_mem_mul hω (Finset.mem_inv.mpr ⟨u.1, u.2, rfl⟩), ?_⟩
        rw [smul_eq_mul, ← mul_assoc, show t * ω = g * u.1 from hωeq, mul_inv_cancel_right]
      simp only [z', hnot, ↓reduceIte]
  · have hnot : s * ω' ∉ t • Ω := fun hmem ↦ by
      rcases Finset.mem_smul_finset.mp hmem with ⟨ω, hω, hωeq⟩
      exact Finset.disjoint_left.mp (hTdisj hs ht hst)
        (Finset.mem_smul_finset.mpr ⟨ω', hω', rfl⟩)
        (Finset.mem_smul_finset.mpr ⟨ω, hΩ_sub hω, hωeq⟩)
    simp only [z', hnot, ↓reduceIte]

private lemma moore_modify_tiles {G A : Type*} [Group G] [DecidableEq G]
    (U₁ Ω : Finset G) (μ₁ : (U₁ → A) → A) (h1U : (1 : G) ∈ U₁)
    {x₁ x₂ : G → A} (hagree : ∀ g ∉ Ω, x₁ g = x₂ g) (hx_ne : x₁ ≠ x₂)
    (hFeq : mulSlidingBlockCode U₁ μ₁ x₁ = mulSlidingBlockCode U₁ μ₁ x₂)
    (T : Finset G) (hTdisj : Set.PairwiseDisjoint (T : Set G) (fun t ↦ t • ((Ω * U₁⁻¹) * U₁)))
    (S : Finset G) (hST : S ⊆ T) (z : G → A) :
    ∃ z' : G → A, mulSlidingBlockCode U₁ μ₁ z' = mulSlidingBlockCode U₁ μ₁ z ∧
      ∀ s ∈ S, ∃ ω' ∈ (Ω * U₁⁻¹) * U₁, z' (s * ω') ≠ x₂ ω' := by
  let Ω' := (Ω * U₁⁻¹) * U₁; have hΩ_sub := subset_mul_inv_mul Ω U₁ h1U
  have hxΩ' : ∃ ω' ∈ Ω', x₁ ω' ≠ x₂ ω' := by
    by_contra hall; push Not at hall; apply hx_ne; ext g
    exact if hg : g ∈ Ω then hall g (hΩ_sub hg) else hagree g hg
  induction S using Finset.induction_on with
  | empty => exact ⟨z, rfl, by simp⟩
  | @insert t S htS ih =>
    have htT : t ∈ T := hST (Finset.mem_insert_self t S)
    obtain ⟨z₁, hz₁_eq, hz₁_avoid⟩ := ih (fun s hs ↦ hST (Finset.mem_insert_of_mem hs))
    by_cases ht_avoid : ∃ ω' ∈ Ω', z₁ (t * ω') ≠ x₂ ω'
    · exact ⟨z₁, hz₁_eq, fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ ht_avoid)
        (hz₁_avoid s)⟩
    · push Not at ht_avoid
      obtain ⟨hFz', hagree_other⟩ := swapOneTile_eq U₁ Ω μ₁ h1U hagree hFeq hTdisj htT z₁ ht_avoid
      let z₂ : G → A := fun g ↦ if g ∈ t • Ω then x₁ (t⁻¹ * g) else z₁ g
      refine ⟨z₂, hFz'.trans hz₁_eq, fun s hs ↦ ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · obtain ⟨ω', hω', hne⟩ := hxΩ'; refine ⟨ω', hω', ?_⟩
        by_cases hsm : s * ω' ∈ s • Ω
        · simp only [z₂, hsm, ↓reduceIte, inv_mul_cancel_left]; exact hne
        · exact absurd (hagree ω' fun hω ↦ hsm (Finset.mem_smul_finset.mpr ⟨ω', hω, rfl⟩)) hne
      · obtain ⟨ω', hω', hne⟩ := hz₁_avoid s hsS
        exact ⟨ω', hω', fun heq ↦ hne ((hagree_other s (hST (Finset.mem_insert_of_mem hsS))
          (fun h ↦ htS (h ▸ hsS)) ω' hω').symm.trans heq)⟩

/-- **Moore's Theorem on Amenable Groups**: along any right Følner sequence, every surjective
group cellular automaton over a finite alphabet is pre-injective. -/
theorem moore_amenable_surjective_imp_preInjective
    {G A : Type*} [Group G] [Finite A] {Fseq : ℕ → Finset G} (hF : IsRightFoelnerSeq Fseq)
    (U : Finset G) (μ : (U → A) → A)
    (hsurj : Function.Surjective (mulSlidingBlockCode U μ)) :
    IsGroupPreInjective G A (mulSlidingBlockCode U μ) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; intro x₁ x₂ hasym hFeq; by_contra hne
  by_cases hcard : Fintype.card A < 2
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hne (funext fun g ↦ Subsingleton.elim (x₁ g) (x₂ g))
  · -- Step 1: Thicken the difference locus `Ω` to `Ω' = Ω * U₁⁻¹ * U₁` and pick a Følner index `n`.
    have hq : 2 ≤ Fintype.card A := by omega
    obtain ⟨a₀⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    let U₁ := insert (1 : G) U; let μ₁ := widenRule U μ
    have hwiden : mulSlidingBlockCode U₁ μ₁ = mulSlidingBlockCode U μ := rfl
    have h1U : (1 : G) ∈ U₁ := Finset.mem_insert_self 1 U; let Ω := hasym.toFinset
    have hagree : ∀ g ∉ Ω, x₁ g = x₂ g :=
      fun g hg ↦ by_contra fun h ↦ hg ((Set.Finite.mem_toFinset hasym).mpr h)
    have hΩne : Ω.Nonempty := by
      obtain ⟨g, hg⟩ : ∃ g, x₁ g ≠ x₂ g := by by_contra h; push Not at h; exact hne (funext h)
      exact ⟨g, (Set.Finite.mem_toFinset hasym).mpr hg⟩
    let Ω' := (Ω * U₁⁻¹) * U₁
    have hΩ'ne : Ω'.Nonempty := let ⟨ω, hω⟩ := hΩne; ⟨ω, subset_mul_inv_mul Ω U₁ h1U hω⟩
    let m := Ω'.card; let M := (Ω' * Ω'⁻¹).card; let q := Fintype.card A
    have hM_pos : 0 < M := let ⟨ω', hω'⟩ := hΩ'ne
      Finset.card_pos.mpr ⟨ω' * ω'⁻¹, Finset.mul_mem_mul hω' (Finset.mem_inv.mpr ⟨ω', hω', rfl⟩)⟩
    have hq_pos : (0 : ℝ) < q := by positivity
    have hqm_gt1 : (1 : ℝ) < (q : ℝ) ^ m := by
      have : 2 ≤ q ^ m := le_trans hq (Nat.le_self_pow hΩ'ne.card_pos.ne' q)
      exact_mod_cast (by omega : 1 < q ^ m)
    let α : ℝ := 1 - 1 / (q : ℝ) ^ m; let c := -Real.log α / Real.log q; let δ := 1 / (2 * (M : ℝ))
    have hα_pos : 0 < α := by have := (div_lt_one (by positivity)).mpr hqm_gt1; linarith
    have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hc_pos : 0 < c :=
      div_pos (neg_pos.mpr (Real.log_neg hα_pos (sub_lt_self 1 (by positivity)))) hlogq_pos
    have hδ_pos : 0 < δ := by positivity
    have hUlim : Tendsto (fun n ↦ ((Fseq n * U₁).card : ℝ) / ((Fseq n).card : ℝ)) atTop (𝓝 1) := by
      simpa only [inv_inv] using hF.tendsto_card_mul_inv_div_one
        (⟨1⁻¹, Finset.mem_inv.mpr ⟨1, h1U, rfl⟩⟩ : (U₁⁻¹ : Finset G).Nonempty)
    obtain ⟨n, hnK, hnU⟩ := ((tendsto_interior_card_div_one hF Ω').eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and (hUlim.eventually
      (gt_mem_nhds (by linarith [mul_pos hδ_pos hc_pos] : (1 : ℝ) < 1 + δ * c / 2))) |>.exists
    -- Step 2: Pack `|T| ≥ δ |F_n|` disjoint `Ω'`-tiles into `F_n` and surject onto `F_n → A`.
    let Kn := (Fseq n).filter fun g ↦ g • Ω' ⊆ Fseq n
    obtain ⟨T, hTK, hTdisj, hKT⟩ := exists_maximal_disjoint_translates Kn Ω' hΩ'ne
    have hFpos : (0 : ℝ) < (Fseq n).card := Nat.cast_pos.mpr (hF.nonempty n).card_pos
    have hT_card_lower : δ * ((Fseq n).card : ℝ) ≤ (T.card : ℝ) := by
      have h1 : ((Fseq n).card : ℝ) / 2 < (Kn.card : ℝ) :=
        (lt_div_iff₀ hFpos).mp hnK |>.trans_eq' (by ring)
      have h2 : (Kn.card : ℝ) ≤ (T.card : ℝ) * (M : ℝ) := by exact_mod_cast hKT
      have : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      dsimp only [δ]; rw [mul_comm, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    let Tused := T.biUnion fun t ↦ t • Ω'
    have hTused_sub : Tused ⊆ Fseq n * U₁ := fun y hy ↦ by
      rcases Finset.mem_biUnion.mp hy with ⟨t, htT, hy_t⟩
      simpa using Finset.mul_mem_mul ((Finset.mem_filter.mp (hTK htT)).2 hy_t) h1U
    let Outside := (Fseq n * U₁) \ Tused; let x₂Pat : Ω' → A := fun ω' ↦ x₂ ω'.1
    let AvoidSpace := (Outside → A) × ((t : T) → {b : Ω' → A // b ≠ x₂Pat})
    let reconstruct : AvoidSpace → (G → A) := fun ⟨outPat, tilePats⟩ g ↦
      if hg : g ∈ Outside then outPat ⟨g, hg⟩
      else if ht : ∃ t : T, g ∈ t.1 • Ω' then
        (tilePats ht.choose).1 ⟨ht.choose.1⁻¹ * g, by
          rcases Finset.mem_smul_finset.mp ht.choose_spec with ⟨ω', hω', heq⟩
          exact (inv_mul_eq_iff_eq_mul.mpr heq.symm) ▸ hω'⟩
      else a₀
    let Ψ : AvoidSpace → (Fseq n → A) := fun p g ↦ mulSlidingBlockCode U₁ μ₁ (reconstruct p) g.1
    have hΨ_surj : Function.Surjective Ψ := fun p ↦ by
      let pExt : G → A := fun g ↦ if hg : g ∈ Fseq n then p ⟨g, hg⟩ else a₀
      obtain ⟨z, hz⟩ := hsurj pExt
      obtain ⟨z', hz'_eq, hz'_avoid⟩ :=
        moore_modify_tiles U₁ Ω μ₁ h1U hagree hne hFeq T hTdisj T Subset.rfl z
      let outPat : Outside → A := fun g ↦ z' g.1
      let tilePats : (t : T) → {b : Ω' → A // b ≠ x₂Pat} := fun t ↦
        ⟨fun ω' ↦ z' (t.1 * ω'.1), fun heq ↦
          let ⟨ω', hω', hne'⟩ := hz'_avoid t.1 t.2; hne' (congrFun heq ⟨ω', hω'⟩)⟩
      refine ⟨(outPat, tilePats), funext fun ⟨g, hg⟩ ↦ ?_⟩
      change mulSlidingBlockCode U₁ μ₁ (reconstruct (outPat, tilePats)) g = p ⟨g, hg⟩
      have hagree_rec : ∀ y ∈ Fseq n * U₁, reconstruct (outPat, tilePats) y = z' y := fun y hy ↦ by
        by_cases hyOut : y ∈ Outside
        · simp only [reconstruct, hyOut, ↓reduceDIte, outPat]
        · rcases Finset.mem_biUnion.mp (by_contra fun hn ↦ hyOut (Finset.mem_sdiff.mpr ⟨hy, hn⟩) :
              y ∈ Tused) with ⟨t₀, ht₀, hyt₀⟩
          have hex : ∃ t : T, y ∈ t.1 • Ω' := ⟨⟨t₀, ht₀⟩, hyt₀⟩
          simp only [reconstruct, hyOut, ↓reduceDIte, hex]
          change z' (hex.choose.1 * (hex.choose.1⁻¹ * y)) = z' y; rw [mul_inv_cancel_left]
      rw [mulSlidingBlockCode_apply_congr μ₁ fun u hu ↦ hagree_rec _ (Finset.mul_mem_mul hg hu),
        hz'_eq, hwiden, hz]
      simp only [pExt, hg, ↓reduceDIte]
    -- Step 3: Take logarithms of the cardinality bound to contradict the Følner growth bound.
    have hcard_le := Fintype.card_le_of_surjective Ψ hΨ_surj
    have hTused_card : Tused.card = T.card * m := by
      rw [Finset.card_biUnion (fun a ha b hb hab ↦ hTdisj ha hb hab)]
      simp [m, Finset.card_smul_finset]
    have hOutside_card : Outside.card + T.card * m = (Fseq n * U₁).card :=
      hTused_card ▸ Finset.card_sdiff_add_card_eq_card hTused_sub
    have hAvoid_card : Fintype.card AvoidSpace = q ^ Outside.card * (q ^ m - 1) ^ T.card := by
      simp only [AvoidSpace, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, q, m]
    rw [show Fintype.card (Fseq n → A) = q ^ (Fseq n).card from by simp [q],
      hAvoid_card] at hcard_le
    have hineq_real : (q : ℝ) ^ (Fseq n).card ≤ (q : ℝ) ^ (Fseq n * U₁).card * α ^ T.card := by
      have h1 : ((q ^ (Fseq n).card : ℕ) : ℝ) ≤
          ((q ^ Outside.card * (q ^ m - 1) ^ T.card : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
      push_cast [Nat.one_le_pow m q (by omega)] at h1
      have hsub : (q : ℝ) ^ m - 1 = (q : ℝ) ^ m * α := by
        simp only [α]; field_simp [pow_ne_zero m hq_pos.ne']
      rwa [hsub, mul_pow, ← pow_mul, mul_comm m T.card, ← mul_assoc, ← pow_add, hOutside_card] at h1
    have hlog_le := Real.log_le_log (pow_pos hq_pos _) hineq_real
    rw [Real.log_pow, Real.log_mul (pow_pos hq_pos _).ne' (pow_pos hα_pos _).ne',
      Real.log_pow, Real.log_pow] at hlog_le
    have hdiv_le : (1 : ℝ) ≤ ((Fseq n * U₁).card : ℝ) / ((Fseq n).card : ℝ) -
        ((T.card : ℝ) / ((Fseq n).card : ℝ)) * c := by
      have hdenom : 0 < ((Fseq n).card : ℝ) * Real.log q := mul_pos hFpos hlogq_pos
      have hdiv := div_le_div_of_nonneg_right hlog_le hdenom.le; rw [div_self hdenom.ne'] at hdiv
      refine hdiv.trans_eq ?_; simp only [c]; field_simp [hFpos.ne', hlogq_pos.ne']; ring
    have hTc : δ * c ≤ ((T.card : ℝ) / ((Fseq n).card : ℝ)) * c :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hFpos).mpr hT_card_lower) hc_pos.le
    linarith [mul_pos hδ_pos hc_pos]

/-- `IsGroupCA` formulation of Moore's theorem along a right Følner sequence. -/
theorem moore_of_isRightFoelnerSeq
    {G A : Type*} [Group G] [Finite A] {Fseq : ℕ → Finset G} (hF : IsRightFoelnerSeq Fseq)
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) (hsurj : Function.Surjective F) :
    IsGroupPreInjective G A F := by
  obtain ⟨U, μ, rfl⟩ := hCA; exact moore_amenable_surjective_imp_preInjective hF U μ hsurj

/-- **Myhill's Theorem on Amenable Groups**: along any right Følner sequence, every pre-injective
group cellular automaton over a finite alphabet is surjective. -/
theorem myhill_amenable_preInjective_imp_surjective
    {G A : Type*} [Group G] [Finite A] {Fseq : ℕ → Finset G} (hF : IsRightFoelnerSeq Fseq)
    (U : Finset G) (μ : (U → A) → A)
    (hpre : IsGroupPreInjective G A (mulSlidingBlockCode U μ)) :
    Function.Surjective (mulSlidingBlockCode U μ) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  by_cases hcard : Fintype.card A < 2
  · by_cases hA : Nonempty A
    · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact fun y ↦ ⟨y, Subsingleton.elim _ _⟩
    · have : IsEmpty A := not_nonempty_iff.mp hA; exact fun y ↦ (IsEmpty.false (y 1)).elim
  · -- Step 1: Assume non-surjectivity so the image subshift `Y < ⊤` has entropy `< log |A|`.
    obtain ⟨a₀⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    let _ : TopologicalSpace A := ⊥; have _ : DiscreteTopology A := ⟨rfl⟩
    let U₁ := insert (1 : G) U; let μ₁ := widenRule U μ
    have hwiden : mulSlidingBlockCode U₁ μ₁ = mulSlidingBlockCode U μ := rfl
    by_contra hnot_surj
    let Φ : (⊤ : MulSubshift A G) → (G → A) := fun x ↦ mulSlidingBlockCode U₁ μ₁ x.1
    let Y : MulSubshift A G := (⊤ : MulSubshift A G).imageOfMorphism Φ
      ((continuous_mulSlidingBlockCode_of_discrete U₁ μ₁).comp continuous_subtype_val)
      (isMulShiftEquivariant_mulSlidingBlockCode ⊤ U₁ μ₁)
    have hYne : (Y : Set (G → A)).Nonempty :=
      ⟨Φ ⟨fun _ ↦ a₀, trivial⟩, ⟨⟨fun _ ↦ a₀, trivial⟩, rfl⟩⟩
    have hYlt : Y < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hnot_surj fun y ↦ by
      have hy : y ∈ (Y : Set (G → A)) := by rw [htop]; trivial
      rcases hy with ⟨x, hx⟩; exact ⟨x.1, by simpa only [Φ, hwiden] using hx⟩
    have hEnt_lt : Y.topEntropy < Real.log (Nat.card A) := by
      have h := MulSubshift.isEntropyMinimal_top (A := A) (G := G) Y hYne hYlt
      rwa [MulSubshift.topEntropy_top] at h
    -- Step 2: Use pre-injectivity on interior blocks `K_n` to bound `Y.topEntropy ≥ log |A|`.
    have hEnt_ge : Real.log (Nat.card A) ≤ Y.topEntropy := by
      let K : ℕ → Finset G := fun n ↦ (Fseq n).filter fun k ↦ k • U₁⁻¹ ⊆ Fseq n
      have hK_le : ∀ n, ((K n).card : ℝ) / ((Fseq n).card : ℝ) * Real.log (Nat.card A) ≤
            Real.log (Nat.card (admissibleBlocks (Y : Set (G → A)) (Fseq n))) /
              ((Fseq n).card : ℝ) := fun n ↦ by
        let extK : (K n → A) → (G → A) := fun p g ↦ if hg : g ∈ K n then p ⟨g, hg⟩ else a₀
        let ψ : (K n → A) → admissibleBlocks (Y : Set (G → A)) (Fseq n) := fun p ↦
          ⟨fun g ↦ mulSlidingBlockCode U₁ μ₁ (extK p) g.1,
            ⟨mulSlidingBlockCode U₁ μ₁ (extK p), ⟨⟨extK p, trivial⟩, rfl⟩, rfl⟩⟩
        have hψ_inj : Function.Injective ψ := fun p₁ p₂ hp ↦ by
          have hFeq : mulSlidingBlockCode U μ (extK p₁) = mulSlidingBlockCode U μ (extK p₂) := by
            rw [← hwiden]; ext g
            by_cases hg : g ∈ Fseq n
            · exact congrFun (congrArg Subtype.val hp) ⟨g, hg⟩
            · refine mulSlidingBlockCode_apply_congr μ₁ fun u hu ↦ ?_
              have hnotK : g * u ∉ K n := fun hmem ↦ hg ((Finset.mem_filter.mp hmem).2
                (Finset.mem_smul_finset.mpr ⟨u⁻¹, Finset.mem_inv.mpr ⟨u, hu, rfl⟩, by simp⟩))
              simp only [extK, hnotK, ↓reduceDIte]
          have hext := hpre (extK p₁) (extK p₂) ((areAsymptoticOn_iff_exists_finset G A _ _).mpr
            ⟨K n, fun g hg ↦ by simp [extK, hg]⟩) hFeq
          ext ⟨g, hg⟩; simpa only [extK, hg, ↓reduceDIte] using congrFun hext g
        have hcard_le : (Nat.card A) ^ (K n).card ≤
            Nat.card (admissibleBlocks (Y : Set (G → A)) (Fseq n)) := by
          let _ : Finite (admissibleBlocks (Y : Set (G → A)) (Fseq n)) :=
            Set.Finite.to_subtype (Set.toFinite _)
          let _ : Fintype (admissibleBlocks (Y : Set (G → A)) (Fseq n)) := Fintype.ofFinite _
          rw [← Fintype.card_coe (K n), ← Nat.card_eq_fintype_card (α := ↥(K n)), ← Nat.card_fun,
            Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective ψ hψ_inj
        have hKpos : 0 < (Nat.card A) ^ (K n).card :=
          pow_pos (by rw [Nat.card_eq_fintype_card]; omega) _
        have hlog := Real.log_le_log (Nat.cast_pos.mpr hKpos) (Nat.cast_le.mpr hcard_le)
        rw [Nat.cast_pow, Real.log_pow] at hlog
        have hFpos : (0 : ℝ) < (Fseq n).card := Nat.cast_pos.mpr (hF.nonempty n).card_pos
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hlog hFpos.le
      exact le_of_tendsto_of_tendsto (by simpa only [one_mul] using
        (tendsto_interior_card_div_one hF U₁⁻¹).mul_const (Real.log (Nat.card A)))
        (Y.tendsto_topEntropy_of_isRightFoelnerSeq hF) (Eventually.of_forall hK_le)
    linarith

/-- `IsGroupCA` formulation of Myhill's theorem along a right Følner sequence. -/
theorem myhill_of_isRightFoelnerSeq
    {G A : Type*} [Group G] [Finite A] {Fseq : ℕ → Finset G} (hF : IsRightFoelnerSeq Fseq)
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) (hpre : IsGroupPreInjective G A F) :
    Function.Surjective F := by
  obtain ⟨U, μ, rfl⟩ := hCA; exact myhill_amenable_preInjective_imp_surjective hF U μ hpre

/-- **Ceccherini-Silberstein–Coornaert Moore–Myhill Theorem (Følner sequence form)**. -/
theorem mooreMyhill_of_isRightFoelnerSeq_surjective_iff_preInjective
    {G A : Type*} [Group G] [Finite A] {Fseq : ℕ → Finset G} (hF : IsRightFoelnerSeq Fseq)
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) :
    Function.Surjective F ↔ IsGroupPreInjective G A F :=
  ⟨moore_of_isRightFoelnerSeq hF hCA, myhill_of_isRightFoelnerSeq hF hCA⟩

/-- **Ceccherini-Silberstein–Coornaert Moore–Myhill Theorem (countable amenable group form)**. -/
theorem mooreMyhill_amenable_surjective_iff_preInjective
    {G A : Type*} [Group G] [Countable G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] [TauCeti.Amenable G] [Finite A]
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) :
    Function.Surjective F ↔ IsGroupPreInjective G A F := by
  obtain ⟨Fseq, hFseq⟩ :=
    hasFoelnerSets_iff_exists_isRightFoelnerSeq.mp (TauCeti.amenable_iff_hasFoelnerSets.mp ‹_›)
  exact mooreMyhill_of_isRightFoelnerSeq_surjective_iff_preInjective hFseq hCA

/-- **Garden-of-Eden Theorem for `TauCeti.HasFoelnerSets`** on countable groups. -/
theorem mooreMyhill_hasFoelnerSets_surjective_iff_preInjective
    {G A : Type*} [Group G] [Countable G] (hG : TauCeti.HasFoelnerSets G) [Finite A]
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) :
    Function.Surjective F ↔ IsGroupPreInjective G A F := by
  obtain ⟨Fseq, hFseq⟩ := hasFoelnerSets_iff_exists_isRightFoelnerSeq.mp hG
  exact mooreMyhill_of_isRightFoelnerSeq_surjective_iff_preInjective hFseq hCA

/-- **Surjunctivity and Reversibility on Countable Amenable Groups**. -/
theorem injective_amenableCA_imp_bijective_and_reversible
    {G A : Type*} [Group G] [Countable G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] [TauCeti.Amenable G] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {F : (G → A) → (G → A)} (hCA : IsGroupCA G A F) (hinj : Function.Injective F) :
    Function.Bijective F ∧
      ∃ (V : Finset G) (ν : (V → A) → A),
        Function.LeftInverse (mulSlidingBlockCode V ν) F ∧
          Function.RightInverse (mulSlidingBlockCode V ν) F := by
  have hbij : Function.Bijective F :=
    ⟨hinj, (mooreMyhill_amenable_surjective_iff_preInjective hCA).mpr
      (IsGroupPreInjective.of_injective hinj)⟩
  exact ⟨hbij, reversibleCA_bijective_twoSidedInverse hCA hbij⟩

/-- **Moore–Myhill Theorem on `ℤ^d` (continuous shift-commuting form)**. -/
theorem mooreMyhill_zdSurjective_iff_preInjective
    {d : ℕ} {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A))
    (hcont : Continuous F)
    (hshift : ∀ (g : Fin d → ℤ) (x : (Fin d → ℤ) → A), F (shift g x) = shift g (F x)) :
    Function.Surjective F ↔ IsPreInjective F := by
  obtain ⟨U, μ, rfl⟩ := (isZdCA_iff_continuous_and_shift_comm F).mpr ⟨hcont, hshift⟩
  exact PaperLib.Dynamics.mooreMyhill_surjective_iff_preInjective U μ

/-- **Moore–Myhill Theorem on `ℤ^d` (`IsZdCA` form)**. -/
theorem mooreMyhill_isZdCA_surjective_iff_preInjective
    {d : ℕ} {A : Type*} [Finite A] {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hCA : IsZdCA d A F) : Function.Surjective F ↔ IsPreInjective F := by
  obtain ⟨U, μ, rfl⟩ := hCA
  exact PaperLib.Dynamics.mooreMyhill_surjective_iff_preInjective U μ

end AmenableMooreMyhill

/-! ### 4. Linear / Group-Ring Cellular Automata (`P ∈ R[G]`) and Ito–Osato–Nasu Theory -/

section GroupRingCA

/-- The linear cellular automaton induced by `P : MonoidAlgebra R G`. -/
def evalGroupRingCA {R G : Type*} [Semiring R] [Group G] (P : MonoidAlgebra R G) :
    (G → R) → (G → R) := fun x g ↦ P.coeff.sum fun s r ↦ r * x (g * s)

/-- Pointwise evaluation of `evalGroupRingCA`. -/
theorem evalGroupRingCA_apply {R G : Type*} [Semiring R] [Group G]
    (P : MonoidAlgebra R G) (x : G → R) (g : G) :
    evalGroupRingCA P x g = P.coeff.sum fun s r ↦ r * x (g * s) := by
  unfold evalGroupRingCA; rfl

/-- Evaluating `0 : MonoidAlgebra R G` gives the zero map. -/
@[simp] theorem evalGroupRingCA_zero {R G : Type*} [Semiring R] [Group G] :
    evalGroupRingCA (0 : MonoidAlgebra R G) = 0 := by ext x g; simp [evalGroupRingCA_apply]

/-- Evaluating `1 : MonoidAlgebra R G` gives `id`. -/
@[simp] theorem evalGroupRingCA_one {R G : Type*} [Semiring R] [Group G] :
    evalGroupRingCA (1 : MonoidAlgebra R G) = id := by
  ext x g; simp [evalGroupRingCA_apply, MonoidAlgebra.one_def, Finsupp.sum_single_index]

/-- Evaluating a monomial `MonoidAlgebra.single s r`. -/
theorem evalGroupRingCA_single {R G : Type*} [Semiring R] [Group G] (s : G) (r : R)
    (x : G → R) (g : G) : evalGroupRingCA (MonoidAlgebra.single s r) x g = r * x (g * s) := by
  simp [evalGroupRingCA_apply, Finsupp.sum_single_index]

/-- Additivity of `evalGroupRingCA` in the group-ring element. -/
theorem evalGroupRingCA_add {R G : Type*} [Semiring R] [Group G] (P Q : MonoidAlgebra R G) :
    evalGroupRingCA (P + Q) = evalGroupRingCA P + evalGroupRingCA Q := by
  ext x g; simp only [evalGroupRingCA_apply, MonoidAlgebra.coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Left scalar compatibility for `evalGroupRingCA`. -/
theorem evalGroupRingCA_smul {R G : Type*} [Semiring R] [Group G] (c : R) (P : MonoidAlgebra R G) :
    evalGroupRingCA (c • P) = fun x g ↦ c * evalGroupRingCA P x g := by
  ext x g; simp only [evalGroupRingCA_apply, MonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, Finsupp.mul_sum]

/-- `evalGroupRingCA` turns group-ring multiplication into function composition. -/
theorem evalGroupRingCA_mul {R G : Type*} [Semiring R] [Group G] (P Q : MonoidAlgebra R G) :
    evalGroupRingCA (P * Q) = evalGroupRingCA P ∘ evalGroupRingCA Q := by
  induction P using MonoidAlgebra.induction_linear with
  | zero => ext x g; simp
  | add P₁ P₂ ih₁ ih₂ => rw [add_mul, evalGroupRingCA_add, evalGroupRingCA_add, ih₁, ih₂]; rfl
  | single s r =>
    induction Q using MonoidAlgebra.induction_linear with
    | zero => ext x g; simp [evalGroupRingCA_apply]
    | add Q₁ Q₂ ih₁ ih₂ =>
      ext x g; have h1 := congrFun (congrFun ih₁ x) g; have h2 := congrFun (congrFun ih₂ x) g
      simp only [Function.comp_apply, evalGroupRingCA_single] at h1 h2 ⊢
      simp only [mul_add, evalGroupRingCA_add, Pi.add_apply, h1, h2]
    | single t u =>
      ext x g
      simp [evalGroupRingCA_apply, MonoidAlgebra.single_mul_single, mul_assoc]

/-- Iterating `evalGroupRingCA P` corresponds to taking powers of `P`. -/
@[simp] theorem evalGroupRingCA_pow {R G : Type*} [Semiring R] [Group G]
    (P : MonoidAlgebra R G) (k : ℕ) : (evalGroupRingCA P)^[k] = evalGroupRingCA (P ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ', ih, pow_succ', evalGroupRingCA_mul]

/-- `evalGroupRingCA P` is additive on configurations. -/
theorem evalGroupRingCA_map_add {R G : Type*} [Semiring R] [Group G]
    (P : MonoidAlgebra R G) (x y : G → R) :
    evalGroupRingCA P (x + y) = evalGroupRingCA P x + evalGroupRingCA P y := by
  ext g; simp only [evalGroupRingCA_apply, Pi.add_apply, mul_add, Finsupp.sum_add]

/-- `evalGroupRingCA P` is `R`-homogeneous when `R` is commutative. -/
theorem evalGroupRingCA_map_smul {R G : Type*} [CommSemiring R] [Group G]
    (P : MonoidAlgebra R G) (c : R) (x : G → R) :
    evalGroupRingCA P (c • x) = c • evalGroupRingCA P x := by
  ext g; simp only [evalGroupRingCA_apply, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by ring

/-- The map `P ↦ evalGroupRingCA P` is injective. -/
theorem evalGroupRingCA_injective {R G : Type*} [Semiring R] [Group G] :
    Function.Injective (evalGroupRingCA (R := R) (G := G)) := by
  classical
  intro P Q hPQ; let δ : G → R := fun g ↦ if g = 1 then 1 else 0; ext s
  have eval_δ : ∀ T : MonoidAlgebra R G, evalGroupRingCA T δ s⁻¹ = T.coeff s := fun T ↦ by
    simp only [evalGroupRingCA_apply, δ]; rw [Finsupp.sum_eq_single s]
    · simp
    · intro u _ hus; simp [show s⁻¹ * u ≠ 1 from fun h ↦ hus (inv_mul_eq_one.mp h).symm]
    · simp
  rw [← eval_δ P, ← eval_δ Q, hPQ]

/-- Injectivity equivalence for `evalGroupRingCA`. -/
@[simp] theorem evalGroupRingCA_inj {R G : Type*} [Semiring R] [Group G]
    {P Q : MonoidAlgebra R G} : evalGroupRingCA P = evalGroupRingCA Q ↔ P = Q :=
  evalGroupRingCA_injective.eq_iff

/-- `evalGroupRingCA P = 0` iff `P = 0`. -/
@[simp] theorem evalGroupRingCA_eq_zero_iff {R G : Type*} [Semiring R] [Group G]
    (P : MonoidAlgebra R G) : evalGroupRingCA P = 0 ↔ P = 0 := by
  rw [← evalGroupRingCA_zero (R := R) (G := G), evalGroupRingCA_inj]

/-- Every `evalGroupRingCA P` is a group cellular automaton. -/
theorem isGroupCA_evalGroupRingCA {R G : Type*} [Semiring R] [Group G]
    (P : MonoidAlgebra R G) : IsGroupCA G R (evalGroupRingCA P) := by
  refine ⟨P.coeff.support, fun w ↦ ∑ s : P.coeff.support, P.coeff s.1 * w s, funext fun x ↦ ?_⟩
  ext g; simp only [evalGroupRingCA_apply, mulSlidingBlockCode_apply, Finsupp.sum]
  exact (Finset.sum_coe_sort P.coeff.support fun s ↦ P.coeff s * x (g * s)).symm

/-- Every `R`-linear continuous shift-commuting map on `G → R` arises from a unique
`P : MonoidAlgebra R G` when `R` is a finite discrete commutative semiring. -/
theorem existsUnique_monoidAlgebra_of_linear_isGroupCA
    {R G : Type*} [CommSemiring R] [Group G] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
    (T : (G → R) → (G → R)) (hadd : ∀ x y : G → R, T (x + y) = T x + T y)
    (hsmul : ∀ (c : R) (x : G → R), T (c • x) = c • T x) (hcont : Continuous T)
    (hshift : ∀ (g : G) (x : G → R), T (mulShift g x) = mulShift g (T x)) :
    ∃! P : MonoidAlgebra R G, T = evalGroupRingCA P := by
  classical
  obtain ⟨U, ν, hU⟩ := (isGroupCA_iff_continuous_and_mulShift_comm T).mpr ⟨hcont, hshift⟩
  let basisCfg : G → G → R := fun u h ↦ if h = u then 1 else 0
  let P : MonoidAlgebra R G := ∑ u ∈ U, MonoidAlgebra.single u (T (basisCfg u) 1)
  have hP : T = evalGroupRingCA P := by
    ext x g
    have hlocal : T (mulShift g x) 1 = T (∑ v ∈ U, x (g * v) • basisCfg v) 1 := by
      simp only [hU]; refine mulSlidingBlockCode_apply_congr ν fun u hu ↦ ?_
      rw [mulShift_apply, one_mul, Finset.sum_apply, Finset.sum_eq_single u]
      · simp [basisCfg]
      · intro v _ hvu; simp [basisCfg, hvu.symm]
      · exact fun hu' ↦ (hu' hu).elim
    let φT : (G → R) →+ (G → R) := ⟨⟨T, by simpa using hsmul 0 0⟩, hadd⟩
    let φE : MonoidAlgebra R G →+ ((G → R) → G → R) :=
      ⟨⟨evalGroupRingCA, evalGroupRingCA_zero⟩, evalGroupRingCA_add⟩
    have hTsum : T (∑ v ∈ U, x (g * v) • basisCfg v) 1 =
        (∑ v ∈ U, T (x (g * v) • basisCfg v)) 1 :=
      congrFun (map_sum φT (fun v ↦ x (g * v) • basisCfg v) U) 1
    have hPsum : evalGroupRingCA P x g = ∑ u ∈ U, T (basisCfg u) 1 * x (g * u) := by
      change φE (∑ u ∈ U, MonoidAlgebra.single u (T (basisCfg u) 1)) x g = _
      simp only [map_sum, Finset.sum_apply, φE, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        evalGroupRingCA_single]
    have hgx : T x g = T (mulShift g x) 1 := by
      simpa [mulShift_apply] using (congrFun (hshift g x) 1).symm
    rw [hgx, hlocal, hTsum, Finset.sum_apply, hPsum]; simp only [hsmul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  exact ⟨P, hP, fun Q hQ ↦ evalGroupRingCA_injective (hQ.symm.trans hP)⟩

/-- **Injectivity ↔ Unit in `R[G]`** for finite commutative rings and countable amenable groups. -/
theorem injective_evalGroupRingCA_iff_isUnit
    {R G : Type*} [CommRing R] [Finite R] [Group G] [Countable G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [TauCeti.Amenable G]
    (P : MonoidAlgebra R G) : Function.Injective (evalGroupRingCA P) ↔ IsUnit P := by
  constructor
  · intro hinj; let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
    obtain ⟨hbij, _⟩ :=
      injective_amenableCA_imp_bijective_and_reversible (isGroupCA_evalGroupRingCA P) hinj
    let e := Equiv.ofBijective (evalGroupRingCA P) hbij
    have hinv : ∀ z, evalGroupRingCA P (e.symm z) = z := e.apply_symm_apply
    have he_add : ∀ x y : G → R, e.symm (x + y) = e.symm x + e.symm y := fun x y ↦ e.injective <| by
      change evalGroupRingCA P _ = evalGroupRingCA P _
      rw [evalGroupRingCA_map_add, hinv, hinv, hinv]
    have he_smul : ∀ (c : R) (x : G → R), e.symm (c • x) = c • e.symm x := fun c x ↦
      e.injective <| by
        change evalGroupRingCA P _ = evalGroupRingCA P _; rw [evalGroupRingCA_map_smul, hinv, hinv]
    have hinv_CA := reversibleCA_bijective_inverseIsCellularAut (isGroupCA_evalGroupRingCA P) hbij
    obtain ⟨Q, hQ, -⟩ := existsUnique_monoidAlgebra_of_linear_isGroupCA (e.symm : (G → R) → (G → R))
      he_add he_smul hinv_CA.continuous hinv_CA.mulShift_comm
    have hPQ : P * Q = 1 := evalGroupRingCA_injective <| by
      rw [evalGroupRingCA_mul, evalGroupRingCA_one, ← hQ]; ext y g; exact congrFun (e.right_inv y) g
    have hQP : Q * P = 1 := evalGroupRingCA_injective <| by
      rw [evalGroupRingCA_mul, evalGroupRingCA_one, ← hQ]; ext x g; exact congrFun (e.left_inv x) g
    exact ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  · rintro ⟨u, rfl⟩ x y hxy
    have h : (evalGroupRingCA u.inv ∘ evalGroupRingCA (u : MonoidAlgebra R G)) x =
        (evalGroupRingCA u.inv ∘ evalGroupRingCA (u : MonoidAlgebra R G)) y :=
      congrArg (evalGroupRingCA u.inv) hxy
    rwa [← evalGroupRingCA_mul, u.inv_val, evalGroupRingCA_one] at h

/-! ### 5. Additive `ℤ^d` Linear Cellular Automata, Finite-Field Dichotomy, and Ito–Osato–Nasu -/

/-- The linear cellular automaton on `(Fin d → ℤ) → R` induced by
`P : AddMonoidAlgebra R (Fin d → ℤ)`. -/
def evalZdPolyCA {R : Type*} {d : ℕ} [Semiring R] (P : AddMonoidAlgebra R (Fin d → ℤ)) :
    ((Fin d → ℤ) → R) → ((Fin d → ℤ) → R) := fun x v ↦ P.coeff.sum fun s r ↦ r * x (v + s)

/-- Pointwise evaluation of `evalZdPolyCA`. -/
theorem evalZdPolyCA_apply {R : Type*} {d : ℕ} [Semiring R]
    (P : AddMonoidAlgebra R (Fin d → ℤ)) (x : (Fin d → ℤ) → R) (v : Fin d → ℤ) :
    evalZdPolyCA P x v = P.coeff.sum fun s r ↦ r * x (v + s) := by
  unfold evalZdPolyCA; rfl

private lemma evalZdPolyCA_eq_evalGroupRingCA_comp {R : Type*} {d : ℕ} [Semiring R]
    (P : AddMonoidAlgebra R (Fin d → ℤ)) (x : (Fin d → ℤ) → R) (v : Fin d → ℤ) :
    evalZdPolyCA P x v =
      evalGroupRingCA (AddMonoidAlgebra.toMultiplicative R (Fin d → ℤ) P)
        (fun g ↦ x g.toAdd) (Multiplicative.ofAdd v) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalZdPolyCA_apply]
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [evalZdPolyCA_apply, AddMonoidAlgebra.coeff_add, map_add, evalGroupRingCA_apply,
      MonoidAlgebra.coeff_add] at ih₁ ih₂ ⊢
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), ih₁, ih₂]
  | single s r =>
    simp [evalZdPolyCA_apply, evalGroupRingCA_apply,
      AddMonoidAlgebra.toMultiplicative_single, Finsupp.sum_single_index]

/-- Evaluating `0 : AddMonoidAlgebra R (Fin d → ℤ)` gives `0`. -/
@[simp] theorem evalZdPolyCA_zero {R : Type*} {d : ℕ} [Semiring R] :
    evalZdPolyCA (0 : AddMonoidAlgebra R (Fin d → ℤ)) = 0 := by ext x v; simp [evalZdPolyCA_apply]

/-- Evaluating `1 : AddMonoidAlgebra R (Fin d → ℤ)` gives `id`. -/
@[simp] theorem evalZdPolyCA_one {R : Type*} {d : ℕ} [Semiring R] :
    evalZdPolyCA (1 : AddMonoidAlgebra R (Fin d → ℤ)) = id := by
  ext x v; simp [evalZdPolyCA_apply, AddMonoidAlgebra.one_def, Finsupp.sum_single_index]

/-- Evaluating a single monomial `AddMonoidAlgebra.single s r`. -/
theorem evalZdPolyCA_single {R : Type*} {d : ℕ} [Semiring R]
    (s : Fin d → ℤ) (r : R) (x : (Fin d → ℤ) → R) (v : Fin d → ℤ) :
    evalZdPolyCA (AddMonoidAlgebra.single s r) x v = r * x (v + s) := by
  simp [evalZdPolyCA_apply, Finsupp.sum_single_index]

/-- Additivity of `evalZdPolyCA` in `P`. -/
theorem evalZdPolyCA_add {R : Type*} {d : ℕ} [Semiring R] (P Q : AddMonoidAlgebra R (Fin d → ℤ)) :
    evalZdPolyCA (P + Q) = evalZdPolyCA P + evalZdPolyCA Q := by
  ext x v; simp only [evalZdPolyCA_apply, AddMonoidAlgebra.coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Multiplication in `AddMonoidAlgebra R (Fin d → ℤ)` corresponds to composition. -/
theorem evalZdPolyCA_mul {R : Type*} {d : ℕ} [Semiring R] (P Q : AddMonoidAlgebra R (Fin d → ℤ)) :
    evalZdPolyCA (P * Q) = evalZdPolyCA P ∘ evalZdPolyCA Q := by
  ext x v; simp only [Function.comp_apply, evalZdPolyCA_eq_evalGroupRingCA_comp, map_mul,
    evalGroupRingCA_mul]; rfl

/-- Iterating `evalZdPolyCA P` corresponds to taking powers of `P`. -/
@[simp] theorem evalZdPolyCA_pow {R : Type*} {d : ℕ} [Semiring R]
    (P : AddMonoidAlgebra R (Fin d → ℤ)) (k : ℕ) : (evalZdPolyCA P)^[k] = evalZdPolyCA (P ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ', ih, pow_succ', evalZdPolyCA_mul]

/-- `evalZdPolyCA P` is additive on configurations. -/
theorem evalZdPolyCA_map_add {R : Type*} {d : ℕ} [Semiring R]
    (P : AddMonoidAlgebra R (Fin d → ℤ)) (x y : (Fin d → ℤ) → R) :
    evalZdPolyCA P (x + y) = evalZdPolyCA P x + evalZdPolyCA P y := by
  ext v; simp only [evalZdPolyCA_apply, Pi.add_apply, mul_add, Finsupp.sum_add]

/-- `evalZdPolyCA P` is `R`-homogeneous when `R` is commutative. -/
theorem evalZdPolyCA_map_smul {R : Type*} {d : ℕ} [CommSemiring R]
    (P : AddMonoidAlgebra R (Fin d → ℤ)) (c : R) (x : (Fin d → ℤ) → R) :
    evalZdPolyCA P (c • x) = c • evalZdPolyCA P x := by
  ext v; simp only [evalZdPolyCA_apply, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by ring

/-- `P ↦ evalZdPolyCA P` is injective. -/
theorem evalZdPolyCA_injective {R : Type*} {d : ℕ} [Semiring R] :
    Function.Injective (evalZdPolyCA (R := R) (d := d)) := by
  intro P Q hPQ; apply (AddMonoidAlgebra.toMultiplicative R (Fin d → ℤ)).injective
  apply evalGroupRingCA_injective; ext x g
  exact (evalZdPolyCA_eq_evalGroupRingCA_comp P _ _).symm.trans <|
    (congrFun (congrFun hPQ (fun v ↦ x (Multiplicative.ofAdd v))) g.toAdd).trans
      (evalZdPolyCA_eq_evalGroupRingCA_comp Q _ _)

/-- Injectivity equivalence for `evalZdPolyCA`. -/
@[simp] theorem evalZdPolyCA_inj {R : Type*} {d : ℕ} [Semiring R]
    {P Q : AddMonoidAlgebra R (Fin d → ℤ)} : evalZdPolyCA P = evalZdPolyCA Q ↔ P = Q :=
  evalZdPolyCA_injective.eq_iff

/-- `evalZdPolyCA P = 0` iff `P = 0`. -/
@[simp] theorem evalZdPolyCA_eq_zero_iff {R : Type*} {d : ℕ} [Semiring R]
    (P : AddMonoidAlgebra R (Fin d → ℤ)) : evalZdPolyCA P = 0 ↔ P = 0 := by
  rw [← evalZdPolyCA_zero (R := R) (d := d), evalZdPolyCA_inj]

/-- Every `evalZdPolyCA P` satisfies `IsZdCA`. -/
theorem isZdCA_evalZdPolyCA {R : Type*} {d : ℕ} [Semiring R]
    (P : AddMonoidAlgebra R (Fin d → ℤ)) : IsZdCA d R (evalZdPolyCA P) := by
  refine ⟨P.coeff.support, fun w ↦ ∑ s : P.coeff.support, P.coeff s.1 * w s, funext fun x ↦ ?_⟩
  ext v; simp only [evalZdPolyCA_apply, slidingBlockCode_apply, Finsupp.sum]
  exact (Finset.sum_coe_sort P.coeff.support fun s ↦ P.coeff s * x (v + s)).symm

/-- Injectivity of `evalZdPolyCA P` over a finite commutative ring holds iff `IsUnit P`. -/
theorem injective_evalZdPolyCA_iff_isUnit
    {R : Type*} {d : ℕ} [CommRing R] [Finite R] (P : AddMonoidAlgebra R (Fin d → ℤ)) :
    Function.Injective (evalZdPolyCA P) ↔ IsUnit P := by
  let _ : TopologicalSpace (Multiplicative (Fin d → ℤ)) := ⊥
  have _ : DiscreteTopology (Multiplicative (Fin d → ℤ)) := ⟨rfl⟩
  have _ : TauCeti.Amenable (Multiplicative (Fin d → ℤ)) := TauCeti.Amenable.of_commGroup
  have _ : Countable (Multiplicative (Fin d → ℤ)) :=
    Multiplicative.toAdd.countable_iff.mpr inferInstance
  let iso := AddMonoidAlgebra.toMultiplicative R (Fin d → ℤ)
  let eCfg : ((Fin d → ℤ) → R) ≃ (Multiplicative (Fin d → ℤ) → R) :=
    ⟨fun x g ↦ x g.toAdd, fun x v ↦ x (Multiplicative.ofAdd v), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hconj : ∀ x : (Fin d → ℤ) → R, eCfg (evalZdPolyCA P x) = evalGroupRingCA (iso P) (eCfg x) :=
    fun x ↦ by ext g; exact evalZdPolyCA_eq_evalGroupRingCA_comp P x g.toAdd
  have hinj : Function.Injective (evalZdPolyCA P) ↔ Function.Injective (evalGroupRingCA (iso P)) :=
    ⟨fun h x y hxy ↦ eCfg.symm.injective (h (eCfg.injective (by rw [hconj, hconj]; exact hxy))),
     fun h x y hxy ↦ eCfg.injective (h (by rw [← hconj, ← hconj, hxy]))⟩
  rw [hinj, injective_evalGroupRingCA_iff_isUnit (iso P)]
  exact ⟨fun h ↦ by simpa using h.map iso.symm.toRingHom, fun h ↦ h.map iso.toRingHom⟩

/-- Over a finite commutative semiring `R`, every `R`-linear continuous shift-commuting CA on
`Fin d → ℤ` arises from a unique `P : AddMonoidAlgebra R (Fin d → ℤ)`. -/
theorem existsUnique_addMonoidAlgebra_of_linear_isZdCA
    {R : Type*} {d : ℕ} [CommSemiring R] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
    (T : ((Fin d → ℤ) → R) → ((Fin d → ℤ) → R))
    (hadd : ∀ x y : (Fin d → ℤ) → R, T (x + y) = T x + T y)
    (hsmul : ∀ (c : R) (x : (Fin d → ℤ) → R), T (c • x) = c • T x) (hcont : Continuous T)
    (hshift : ∀ (g : Fin d → ℤ) (x : (Fin d → ℤ) → R), T (shift g x) = shift g (T x)) :
    ∃! P : AddMonoidAlgebra R (Fin d → ℤ), T = evalZdPolyCA P := by
  let iso := AddMonoidAlgebra.toMultiplicative R (Fin d → ℤ)
  let toM : ((Fin d → ℤ) → R) → (Multiplicative (Fin d → ℤ) → R) := fun x g ↦ x g.toAdd
  let ofM : (Multiplicative (Fin d → ℤ) → R) → ((Fin d → ℤ) → R) :=
    fun x v ↦ x (Multiplicative.ofAdd v)
  let T' := fun x ↦ toM (T (ofM x))
  have hT'cont : Continuous T' := continuous_pi fun g ↦ (continuous_apply g.toAdd).comp <|
    hcont.comp <| continuous_pi fun v ↦ continuous_apply (Multiplicative.ofAdd v)
  obtain ⟨P', hP', huniq⟩ := existsUnique_monoidAlgebra_of_linear_isGroupCA T'
    (fun x y ↦ by ext g; exact congrFun (hadd (ofM x) (ofM y)) g.toAdd)
    (fun c x ↦ by ext g; exact congrFun (hsmul c (ofM x)) g.toAdd) hT'cont
    (fun g x ↦ by ext h; exact congrFun (hshift g.toAdd (ofM x)) h.toAdd)
  refine ⟨iso.symm P', ?_, fun Q hQ ↦ ?_⟩
  · ext x v; have h1 := congrFun (congrFun hP' (toM x)) (Multiplicative.ofAdd v)
    have h2 : evalGroupRingCA (iso (iso.symm P')) (toM x) (Multiplicative.ofAdd v) =
        evalZdPolyCA (iso.symm P') x v := (evalZdPolyCA_eq_evalGroupRingCA_comp _ x v).symm
    rw [iso.apply_symm_apply] at h2; exact h1.trans h2
  · have hQ' : T' = evalGroupRingCA (iso Q) := funext fun x ↦ funext fun g ↦
      (congrFun (congrFun hQ (ofM x)) g.toAdd).trans (evalZdPolyCA_eq_evalGroupRingCA_comp Q _ _)
    exact (iso.symm_apply_eq.mpr (huniq (iso Q) hQ').symm).symm

/-- For any field `K` and `d : ℕ`, `AddMonoidAlgebra K (Fin d → ℤ)` is an integral domain. -/
theorem isDomain_addMonoidAlgebra_zd (K : Type*) [Field K] (d : ℕ) :
    IsDomain (AddMonoidAlgebra K (Fin d → ℤ)) := inferInstance

/-- Over a finite field `K`, `evalZdPolyCA P` is surjective iff `P ≠ 0`. -/
theorem surjective_evalZdPolyCA_overFinField_iff
    {K : Type*} {d : ℕ} [Field K] [Finite K] (P : AddMonoidAlgebra K (Fin d → ℤ)) :
    Function.Surjective (evalZdPolyCA P) ↔ P ≠ 0 := by
  constructor
  · intro hsurj h0; subst h0; obtain ⟨x, hx⟩ := hsurj (fun _ ↦ 1)
    exact (zero_ne_one (α := K)) (by simpa using congrFun hx 0)
  · intro hP; rw [mooreMyhill_isZdCA_surjective_iff_preInjective (isZdCA_evalZdPolyCA P)]
    intro x y hasym hFxy; by_contra hxy; let z : (Fin d → ℤ) → K := x - y
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hxy
    have hz_supp : {u : Fin d → ℤ | z (-u) ≠ 0}.Finite := by
      have hz0 : {v : Fin d → ℤ | z v ≠ 0}.Finite := hasym.subset fun v hv ↦ sub_ne_zero.mp hv
      exact (hz0.image Neg.neg).subset fun u hu ↦ ⟨-u, hu, neg_neg u⟩
    let Q := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset hz_supp.toFinset (fun u ↦ z (-u))
      fun u hu ↦ (Set.Finite.mem_toFinset hz_supp).mpr hu)
    have hQ_coeff : ∀ u : Fin d → ℤ, Q.coeff u = z (-u) :=
      fun u ↦ by simp [Q, Finsupp.onFinset_apply]
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
      obtain ⟨v, hv⟩ : ∃ v, z v ≠ 0 := by by_contra h; push Not at h; exact hz_ne (funext h)
      have := congrArg (fun T : AddMonoidAlgebra K (Fin d → ℤ) ↦ T.coeff (-v)) hQ0
      rw [hQ_coeff, neg_neg, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this; exact hv this
    have hPQ : P * Q = 0 := by
      ext w; rw [AddMonoidAlgebra.coeff_mul_apply_left, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply]
      have hFz : evalZdPolyCA P z (-w) = 0 := by
        have hsub : evalZdPolyCA P z = evalZdPolyCA P x - evalZdPolyCA P y := by
          ext v; simp only [z, Pi.sub_apply, evalZdPolyCA_apply, mul_sub, Finsupp.sum_sub]
        rw [hsub, hFxy, sub_self, Pi.zero_apply]
      rw [← hFz, evalZdPolyCA_apply]
      exact Finsupp.sum_congr fun s _ ↦ by rw [hQ_coeff, show -(-s + w) = -w + s by abel]
    have : IsDomain (AddMonoidAlgebra K (Fin d → ℤ)) := isDomain_addMonoidAlgebra_zd K d
    exact (mul_eq_zero.mp hPQ).elim hP hQ_ne

/-- Over a field `K`, `evalZdPolyCA P` is nilpotent (`∃ k > 0, T^[k] = 0`) iff `P = 0`. -/
theorem nilpotent_evalZdPolyCA_overFinField_iff
    {K : Type*} {d : ℕ} [Field K] (P : AddMonoidAlgebra K (Fin d → ℤ)) :
    (∃ k : ℕ, 0 < k ∧ (evalZdPolyCA P)^[k] = 0) ↔ P = 0 := by
  refine ⟨fun ⟨k, _, hTk⟩ ↦ ?_, fun h ↦ ⟨1, Nat.one_pos, by simp [h]⟩⟩
  rw [evalZdPolyCA_pow, evalZdPolyCA_eq_zero_iff] at hTk
  have : IsDomain (AddMonoidAlgebra K (Fin d → ℤ)) := isDomain_addMonoidAlgebra_zd K d
  exact IsNilpotent.eq_zero ⟨k, hTk⟩

/-- **Finite-Field Linear CA Dichotomy (representation + surjectivity vs. nilpotency)**. -/
theorem linearCA_overFinField_surjectiveNilpotent_dich
    {K : Type*} {d : ℕ} [Field K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
    (T : ((Fin d → ℤ) → K) → ((Fin d → ℤ) → K))
    (hadd : ∀ x y : (Fin d → ℤ) → K, T (x + y) = T x + T y)
    (hsmul : ∀ (c : K) (x : (Fin d → ℤ) → K), T (c • x) = c • T x) (hcont : Continuous T)
    (hshift : ∀ (g : Fin d → ℤ) (x : (Fin d → ℤ) → K), T (shift g x) = shift g (T x)) :
    (∃! P : AddMonoidAlgebra K (Fin d → ℤ), T = evalZdPolyCA P ∧
      (Function.Surjective T ↔ P ≠ 0) ∧ ((∃ k : ℕ, 0 < k ∧ T^[k] = 0) ↔ P = 0)) ∧
      Xor (Function.Surjective T) (∃ k : ℕ, 0 < k ∧ T^[k] = 0) ∧
      (Function.Surjective T ↔ ¬ (∃ k : ℕ, 0 < k ∧ T^[k] = 0)) := by
  classical
  obtain ⟨P, rfl, huniq⟩ := existsUnique_addMonoidAlgebra_of_linear_isZdCA T hadd hsmul hcont hshift
  have hS := surjective_evalZdPolyCA_overFinField_iff P
  have hN := nilpotent_evalZdPolyCA_overFinField_iff P
  have hXor : Xor (Function.Surjective (evalZdPolyCA P)) (∃ k : ℕ, 0 < k ∧
    (evalZdPolyCA P)^[k] = 0) :=
    if h : P = 0 then Or.inr ⟨hN.mpr h, fun hs ↦ (hS.mp hs) h⟩
    else Or.inl ⟨hS.mpr h, fun hn ↦ h (hN.mp hn)⟩
  exact ⟨⟨P, ⟨rfl, hS, hN⟩, fun Q ⟨hQ, _, _⟩ ↦ huniq Q hQ⟩, hXor, hS.trans hN.not.symm⟩

/-- Bundled `LinearMap` version of `linearCA_overFinField_surjectiveNilpotent_dich`. -/
theorem linearCA_overFinField_linearMap_surjectiveNilpotent_dich
    {K : Type*} {d : ℕ} [Field K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
    (T : ((Fin d → ℤ) → K) →ₗ[K] ((Fin d → ℤ) → K)) (hcont : Continuous T)
    (hshift : ∀ (g : Fin d → ℤ) (x : (Fin d → ℤ) → K), T (shift g x) = shift g (T x)) :
    Xor (Function.Surjective T) (∃ k : ℕ, 0 < k ∧ (⇑T)^[k] = 0) ∧
      (Function.Surjective T ↔ ¬ (∃ k : ℕ, 0 < k ∧ (⇑T)^[k] = 0)) :=
  (linearCA_overFinField_surjectiveNilpotent_dich T T.map_add T.map_smul hcont hshift).2

private lemma evalZdPolyCA_mapRingHom {R S : Type*} {d : ℕ} [Semiring R] [Semiring S]
    (φ : R →+* S) (P : AddMonoidAlgebra R (Fin d → ℤ)) (x : (Fin d → ℤ) → R) (v : Fin d → ℤ) :
    φ (evalZdPolyCA P x v) =
      evalZdPolyCA (AddMonoidAlgebra.mapRingHom (Fin d → ℤ) φ P) (φ ∘ x) v := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [evalZdPolyCA_add, Pi.add_apply, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  | single s r => simp [evalZdPolyCA_apply, AddMonoidAlgebra.mapRingHom_single]

private lemma surjective_evalZdPolyCA_mapRingHom_of_surjective
    {R S : Type*} {d : ℕ} [Semiring R] [Semiring S] (φ : R →+* S) (hφ : Function.Surjective φ)
    {P : AddMonoidAlgebra R (Fin d → ℤ)} (hsurj : Function.Surjective (evalZdPolyCA P)) :
    Function.Surjective (evalZdPolyCA (AddMonoidAlgebra.mapRingHom (Fin d → ℤ) φ P)) := by
  intro y'; choose lift hlift using hφ; obtain ⟨x, hx⟩ := hsurj (fun v ↦ lift (y' v))
  exact ⟨φ ∘ x, funext fun v ↦ by rw [← evalZdPolyCA_mapRingHom φ P x v, hx, hlift (y' v)]⟩

private lemma exists_mul_prime_of_castHom_eq_zero {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (z : ZMod (p ^ r)) (hz : ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p) z = 0) :
    (p : ZMod (p ^ r)) * ((z.val / p : ℕ) : ZMod (p ^ r)) = z := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hdvd : p ∣ z.val :=
    (ZMod.natCast_eq_zero_iff z.val p).mp (by simpa [ZMod.castHom_apply] using hz)
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

private lemma smul_pow_addMonoidAlgebra {R M : Type*} [CommRing R] [AddMonoid M]
    (c : R) (Q : AddMonoidAlgebra R M) (k : ℕ) : (c • Q) ^ k = c ^ k • Q ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, ← pow_succ, ← pow_succ]

private lemma zmod_primePow_nilpotent_of_cast_eq_zero {p r d : ℕ} (hp : p.Prime) (hr : 0 < r)
    (P : AddMonoidAlgebra (ZMod (p ^ r)) (Fin d → ℤ))
    (h0 : AddMonoidAlgebra.mapRingHom (Fin d → ℤ)
      (ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)) P = 0) : IsNilpotent P := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let Q := AddMonoidAlgebra.ofCoeff
    (P.coeff.mapRange (fun z ↦ ((z.val / p : ℕ) : ZMod (p ^ r))) (by simp))
  have hPQ : P = (p : ZMod (p ^ r)) • Q := by
    ext s; have hs0 := congrArg (fun T : AddMonoidAlgebra (ZMod p) (Fin d → ℤ) ↦ T.coeff s) h0
    simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hs0
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Q,
      Finsupp.mapRange_apply]
    exact (exists_mul_prime_of_castHom_eq_zero hp hr (P.coeff s) hs0).symm
  exact ⟨r, by rw [hPQ, smul_pow_addMonoidAlgebra, show (p : ZMod (p ^ r)) ^ r = 0 from by
    rw [← Nat.cast_pow, ZMod.natCast_self], zero_smul]⟩

private lemma zmod_primePow_surjective_of_cast_surjective {p r d : ℕ} (hp : p.Prime) (hr : 0 < r)
    (P : AddMonoidAlgebra (ZMod (p ^ r)) (Fin d → ℤ))
    (hbar_surj : Function.Surjective (evalZdPolyCA (AddMonoidAlgebra.mapRingHom (Fin d → ℤ)
      (ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)) P))) :
    Function.Surjective (evalZdPolyCA P) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p); intro y
  have hstep : ∀ k : ℕ, ∃ (x_k e_k : (Fin d → ℤ) → ZMod (p ^ r)),
      y - evalZdPolyCA P x_k = ((p : ZMod (p ^ r)) ^ k) • e_k := fun k ↦ by
    induction k with
    | zero => exact ⟨0, y, by ext v; simp [evalZdPolyCA_apply]⟩
    | succ k ih =>
      obtain ⟨x_k, e_k, hke⟩ := ih; obtain ⟨δbar, hδbar⟩ := hbar_surj (π ∘ e_k)
      let δ : (Fin d → ℤ) → ZMod (p ^ r) := fun v ↦ ((δbar v).val : ZMod (p ^ r))
      have hπδ : π ∘ δ = δbar := funext fun v ↦ by simp [δ]
      let s : (Fin d → ℤ) → ZMod (p ^ r) :=
        fun v ↦ (((e_k v - evalZdPolyCA P δ v).val / p : ℕ) : ZMod (p ^ r))
      have hs : ∀ v, (p : ZMod (p ^ r)) * s v = e_k v - evalZdPolyCA P δ v := fun v ↦
        exists_mul_prime_of_castHom_eq_zero hp hr _ <| by
          rw [map_sub, evalZdPolyCA_mapRingHom π P δ v, hπδ]
          have hv := congrFun hδbar v; simp only [Function.comp_apply] at hv; rw [hv, sub_self]
      refine ⟨x_k + ((p : ZMod (p ^ r)) ^ k) • δ, s, funext fun v ↦ ?_⟩
      have hv1 := congrFun hke v
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalZdPolyCA_map_add,
        evalZdPolyCA_map_smul] at hv1 ⊢
      rw [sub_add_eq_sub_sub, hv1, ← mul_sub, ← hs v, ← mul_assoc, ← pow_succ]
  obtain ⟨x_r, _, hxr⟩ := hstep r
  rw [show (p : ZMod (p ^ r)) ^ r = 0 from by rw [← Nat.cast_pow, ZMod.natCast_self], zero_smul]
    at hxr
  exact ⟨x_r, (sub_eq_zero.mp hxr).symm⟩

/-- **Ito–Osato–Nasu Theorem over `ZMod (p ^ r)`**. -/
theorem surjective_evalZdPolyCA_zmod_primePow_iff
    {p r d : ℕ} [Fact p.Prime] (hr : 0 < r) (P : AddMonoidAlgebra (ZMod (p ^ r)) (Fin d → ℤ)) :
    Function.Surjective (evalZdPolyCA P) ↔ ¬ IsNilpotent P := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hsurj ⟨k, hk⟩; have hiter := hsurj.iterate k
    rw [evalZdPolyCA_pow, hk, evalZdPolyCA_zero] at hiter
    obtain ⟨x, hx⟩ := hiter (fun _ ↦ 1); have : Fact (1 < p ^ r) := ⟨one_lt_pow₀ hp.one_lt hr.ne'⟩
    exact (zero_ne_one (α := ZMod (p ^ r))) (by simpa using congrFun hx 0)
  · exact fun hnn ↦ zmod_primePow_surjective_of_cast_surjective hp hr P
      ((surjective_evalZdPolyCA_overFinField_iff _).mpr fun h0 ↦
        hnn (zmod_primePow_nilpotent_of_cast_eq_zero hp hr P h0))

private lemma zmod_castHom_natCast_val {m p : ℕ} [NeZero m] (hpm : p ∣ m) (z : ZMod m) :
    ZMod.castHom hpm (ZMod p) z = ((z.val : ℕ) : ZMod p) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]

private lemma castHom_coeff_eq_zero_iff_dvd {m p d : ℕ} [NeZero m] (hpm : p ∣ m)
    (P : AddMonoidAlgebra (ZMod m) (Fin d → ℤ)) (g : Fin d → ℤ) :
    (AddMonoidAlgebra.mapRingHom (Fin d → ℤ) (ZMod.castHom hpm (ZMod p)) P).coeff g = 0 ↔
      (p : ℤ) ∣ ((P.coeff g).val : ℤ) := by
  rw [AddMonoidAlgebra.coeff_mapRingHom, zmod_castHom_natCast_val, ZMod.natCast_eq_zero_iff]
  exact Int.natCast_dvd_natCast.symm

private def zmodCrtEquiv {m a b : ℕ} (hab : a * b = m) (hcop : a.Coprime b) :
    ZMod m ≃+* ZMod a × ZMod b := by subst hab; exact ZMod.chineseRemainder hcop

private lemma zmodCrtEquiv_fst {m a b : ℕ} [NeZero m] (hab : a * b = m) (hcop : a.Coprime b)
    (ham : a ∣ m) (z : ZMod m) : (zmodCrtEquiv hab hcop z).1 = ZMod.castHom ham (ZMod a) z := by
  subst hab; rw [← ZMod.natCast_zmod_val z]; simp only [zmodCrtEquiv, map_natCast, Prod.fst_natCast]

private lemma zmodCrtEquiv_snd {m a b : ℕ} [NeZero m] (hab : a * b = m) (hcop : a.Coprime b)
    (hbm : b ∣ m) (z : ZMod m) : (zmodCrtEquiv hab hcop z).2 = ZMod.castHom hbm (ZMod b) z := by
  subst hab; rw [← ZMod.natCast_zmod_val z]; simp only [zmodCrtEquiv, map_natCast, Prod.snd_natCast]

/-- **Ito–Osato–Nasu Theorem over `ZMod m`**. -/
theorem surjective_evalZdPolyCA_zmod_iff
    {m d : ℕ} [NeZero m] (P : AddMonoidAlgebra (ZMod m) (Fin d → ℤ)) :
    Function.Surjective (evalZdPolyCA P) ↔
      ∀ p : ℕ, p.Prime → p ∣ m → ∃ g : Fin d → ℤ, ¬ ((p : ℤ) ∣ ((P.coeff g).val : ℤ)) := by
  constructor
  · -- Step 1: Forward direction reduces modulo each prime divisor `p ∣ m` to the field case.
    intro hsurj p hp hpm; have : Fact p.Prime := ⟨hp⟩
    have hPbar_ne := (surjective_evalZdPolyCA_overFinField_iff _).mp
      (surjective_evalZdPolyCA_mapRingHom_of_surjective _ (ZMod.castHom_surjective hpm) hsurj)
    obtain ⟨g, hg⟩ : ∃ g, (AddMonoidAlgebra.mapRingHom (Fin d → ℤ)
        (ZMod.castHom hpm (ZMod p)) P).coeff g ≠ 0 := by
      by_contra h; push Not at h; exact hPbar_ne (by ext g; exact h g)
    exact ⟨g, fun hdvd ↦ hg ((castHom_coeff_eq_zero_iff_dvd hpm P g).mpr hdvd)⟩
  · -- Step 2: Converse splits `m = p ^ r * b` into prime-power and coprime parts by induction.
    have hm0 : m ≠ 0 := NeZero.ne m; revert P hm0
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro P hm0 hcond; rcases eq_or_ne m 1 with rfl | hm1
      · exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
      · have : NeZero m := ⟨hm0⟩; let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1; have : Fact p.Prime := ⟨hp⟩
        have hpm : p ∣ m := Nat.minFac_dvd m; let r := m.factorization p
        have hr_pos : 0 < r := hp.factorization_pos_of_dvd hm0 hpm
        let a := p ^ r; let b := ordCompl[p] m
        have hab : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
        have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt hr_pos.ne'
        have hb_pos : 0 < b := Nat.ordCompl_pos p hm0; have : NeZero b := ⟨hb_pos.ne'⟩
        have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm0).pow_left r
        have ham : a ∣ m := Nat.ordProj_dvd m p; have hbm : b ∣ m := Nat.ordCompl_dvd m p
        let πa := ZMod.castHom ham (ZMod a); let πb := ZMod.castHom hbm (ZMod b)
        let Pa := AddMonoidAlgebra.mapRingHom (Fin d → ℤ) πa P
        let Pb := AddMonoidAlgebra.mapRingHom (Fin d → ℤ) πb P
        have ha_surj : Function.Surjective (evalZdPolyCA Pa) := by
          rw [surjective_evalZdPolyCA_zmod_primePow_iff hr_pos]; intro hnil
          let πpa := ZMod.castHom (dvd_pow_self p hr_pos.ne') (ZMod p)
          obtain ⟨g, hg⟩ := hcond p hp hpm
          have hcg : (AddMonoidAlgebra.mapRingHom (Fin d → ℤ) πpa Pa).coeff g = 0 := by
            simpa only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
              congrArg (fun T : AddMonoidAlgebra (ZMod p) (Fin d → ℤ) ↦ T.coeff g)
                (hnil.map (AddMonoidAlgebra.mapRingHom (Fin d → ℤ) πpa)).eq_zero
          rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_mapRingHom] at hcg
          change (πpa.comp πa) (P.coeff g) = 0 at hcg
          rw [ZMod.castHom_comp (dvd_pow_self p hr_pos.ne') ham] at hcg
          exact hg ((castHom_coeff_eq_zero_iff_dvd hpm P g).mp
            (by rwa [AddMonoidAlgebra.coeff_mapRingHom]))
        have hb_surj : Function.Surjective (evalZdPolyCA Pb) := by
          refine ih b (by nlinarith) Pb hb_pos.ne' fun q hq hqb ↦ ?_
          obtain ⟨g, hg⟩ := hcond q hq (dvd_trans hqb hbm); refine ⟨g, fun hdvd ↦ hg ?_⟩
          rw [← castHom_coeff_eq_zero_iff_dvd (dvd_trans hqb hbm) P g,
            AddMonoidAlgebra.coeff_mapRingHom, ← ZMod.castHom_comp hqb hbm]
          change (ZMod.castHom hqb (ZMod q)) (Pb.coeff g) = 0
          rw [← AddMonoidAlgebra.coeff_mapRingHom]
          exact (castHom_coeff_eq_zero_iff_dvd hqb Pb g).mpr hdvd
        -- Step 3: Lift preimages modulo `a` and `b` via the Chinese remainder isomorphism.
        intro y; obtain ⟨xa, hxa⟩ := ha_surj (πa ∘ y); obtain ⟨xb, hxb⟩ := hb_surj (πb ∘ y)
        let crt := zmodCrtEquiv hab hcop; let x : (Fin d → ℤ) → ZMod m :=
          fun v ↦ crt.symm (xa v, xb v)
        refine ⟨x, funext fun v ↦ crt.injective ?_⟩
        have hπax : πa ∘ x = xa := funext fun w ↦ (zmodCrtEquiv_fst hab hcop ham _).symm.trans
          (congrArg Prod.fst (crt.apply_symm_apply (xa w, xb w)))
        have hπbx : πb ∘ x = xb := funext fun w ↦ (zmodCrtEquiv_snd hab hcop hbm _).symm.trans
          (congrArg Prod.snd (crt.apply_symm_apply (xa w, xb w)))
        ext
        · rw [zmodCrtEquiv_fst hab hcop ham, zmodCrtEquiv_fst hab hcop ham,
            evalZdPolyCA_mapRingHom πa P x v, hπax, congrFun hxa v, Function.comp_apply]
        · rw [zmodCrtEquiv_snd hab hcop hbm, zmodCrtEquiv_snd hab hcop hbm,
            evalZdPolyCA_mapRingHom πb P x v, hπbx, congrFun hxb v, Function.comp_apply]

/-! ### 6. Non-Vacuity and Sharpness Examples -/

section Examples

private def xorParityPolyCA : AddMonoidAlgebra (ZMod 2) (Fin 1 → ℤ) :=
  AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single (fun _ ↦ 1) 1

private lemma evalZdPolyCA_xorParityPolyCA_apply (x : (Fin 1 → ℤ) → ZMod 2) (v : Fin 1 → ℤ) :
    evalZdPolyCA xorParityPolyCA x v = x v + x (v + fun _ ↦ 1) := by
  simp only [xorParityPolyCA, evalZdPolyCA_add, Pi.add_apply, evalZdPolyCA_single, one_mul,
    add_zero]

-- Non-vacuity and sharpness: 1D parity CA over `ZMod 2` is surjective and pre-injective,
-- yet neither injective nor induced by a unit.
example :
    Function.Surjective (evalZdPolyCA xorParityPolyCA) ∧
      IsPreInjective (evalZdPolyCA xorParityPolyCA) ∧
      ¬ Function.Injective (evalZdPolyCA xorParityPolyCA) ∧ ¬ IsUnit xorParityPolyCA := by
  have hne : xorParityPolyCA ≠ 0 := fun h0 ↦ by
    have h01 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 0; simp at this
    have hc := congrArg (fun T : AddMonoidAlgebra (ZMod 2) (Fin 1 → ℤ) ↦ T.coeff 0) h0
    rw [xorParityPolyCA, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, add_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc; exact one_ne_zero hc
  have hsurj := (surjective_evalZdPolyCA_overFinField_iff xorParityPolyCA).mpr hne
  have hnot_inj : ¬ Function.Injective (evalZdPolyCA xorParityPolyCA) := fun hinj ↦ by
    have heq : evalZdPolyCA xorParityPolyCA (fun _ ↦ 0) =
        evalZdPolyCA xorParityPolyCA (fun _ ↦ 1) := by
      ext v; rw [evalZdPolyCA_xorParityPolyCA_apply, evalZdPolyCA_xorParityPolyCA_apply]; decide
    exact (zero_ne_one (α := ZMod 2)) (congrFun (hinj heq) 0)
  exact ⟨hsurj, (mooreMyhill_isZdCA_surjective_iff_preInjective
    (isZdCA_evalZdPolyCA xorParityPolyCA)).mp hsurj, hnot_inj,
    (injective_evalZdPolyCA_iff_isUnit xorParityPolyCA).not.mp hnot_inj⟩

private def twoIdPolyCA : AddMonoidAlgebra (ZMod 4) (Fin 1 → ℤ) :=
  AddMonoidAlgebra.single 0 (2 : ZMod 4)

-- Non-vacuity over `ZMod 4`: `2 * id` is nonzero and nilpotent, hence not surjective.
example :
    twoIdPolyCA ≠ 0 ∧ IsNilpotent twoIdPolyCA ∧ (evalZdPolyCA twoIdPolyCA)^[2] = 0 ∧
      ¬ Function.Surjective (evalZdPolyCA twoIdPolyCA) := by
  have hne : twoIdPolyCA ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun T : AddMonoidAlgebra (ZMod 4) (Fin 1 → ℤ) ↦ T.coeff 0) h0
    rw [twoIdPolyCA, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
    exact absurd hc (by decide)
  have hsq : twoIdPolyCA ^ 2 = 0 := by
    rw [twoIdPolyCA, pow_two, AddMonoidAlgebra.single_mul_single, add_zero,
      show (2 : ZMod 4) * 2 = 0 from by decide, AddMonoidAlgebra.single_zero]
  exact ⟨hne, ⟨2, hsq⟩, by rw [evalZdPolyCA_pow, hsq, evalZdPolyCA_zero],
    (surjective_evalZdPolyCA_zmod_primePow_iff (p := 2) (r := 2) (by omega)
      twoIdPolyCA).not.mpr (not_not.mpr ⟨2, hsq⟩)⟩

private def shiftMonomialPolyCA (d : ℕ) (g₀ : Fin d → ℤ) :
    AddMonoidAlgebra (ZMod 4) (Fin d → ℤ) :=
  AddMonoidAlgebra.single g₀ 1

-- Non-vacuity: every shift monomial `1 * X^{g₀}` over `ZMod 4` is a unit with bijective action.
example (d : ℕ) (g₀ : Fin d → ℤ) :
    IsUnit (shiftMonomialPolyCA d g₀) ∧
      Function.Bijective (evalZdPolyCA (shiftMonomialPolyCA d g₀)) := by
  have hu : IsUnit (shiftMonomialPolyCA d g₀) := by
    refine ⟨⟨shiftMonomialPolyCA d g₀, AddMonoidAlgebra.single (-g₀) 1, ?_, ?_⟩, rfl⟩ <;>
      simp [shiftMonomialPolyCA, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def]
  have hinj := (injective_evalZdPolyCA_iff_isUnit (shiftMonomialPolyCA d g₀)).mpr hu
  exact ⟨hu, hinj, (mooreMyhill_isZdCA_surjective_iff_preInjective
    (isZdCA_evalZdPolyCA (shiftMonomialPolyCA d g₀))).mpr
    (IsPreInjective.of_injective hinj)⟩

-- Non-vacuity: the zero CA over `ZMod 2` is neither surjective nor pre-injective.
example :
    ¬ Function.Surjective (evalZdPolyCA (0 : AddMonoidAlgebra (ZMod 2) (Fin 1 → ℤ))) ∧
      ¬ IsPreInjective (evalZdPolyCA (0 : AddMonoidAlgebra (ZMod 2) (Fin 1 → ℤ))) := by
  have hns : ¬ Function.Surjective (evalZdPolyCA (0 : AddMonoidAlgebra (ZMod 2) (Fin 1 → ℤ))) :=
    fun hs ↦ let ⟨_, hx⟩ := hs (fun _ ↦ 1)
    (zero_ne_one (α := ZMod 2)) (by simpa using congrFun hx 0)
  exact ⟨hns, by rwa [← mooreMyhill_isZdCA_surjective_iff_preInjective (isZdCA_evalZdPolyCA _)]⟩

private def zmodSixCoprimePolyCA : AddMonoidAlgebra (ZMod 6) (Fin 1 → ℤ) :=
  AddMonoidAlgebra.single 0 2 + AddMonoidAlgebra.single (fun _ ↦ 1) 3

-- Sharpness over composite modulus `6`: `2 + 3 * X` is surjective despite zero-divisor coeffs.
example :
    Function.Surjective (evalZdPolyCA zmodSixCoprimePolyCA) ∧
      ¬ Function.Surjective
        (evalZdPolyCA (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (2 : ZMod 6))) := by
  refine ⟨(surjective_evalZdPolyCA_zmod_iff zmodSixCoprimePolyCA).mpr fun p hp hpm ↦ ?_, ?_⟩
  · have h01 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 0; simp at this
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hpm
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 5 ∨ p = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ 1, by
        rw [show zmodSixCoprimePolyCA.coeff (fun _ ↦ 1) = 3 from by
          simp [zmodSixCoprimePolyCA, h01.symm]]; decide⟩
    · exact ⟨0, by
        rw [show zmodSixCoprimePolyCA.coeff 0 = 2 from by simp [zmodSixCoprimePolyCA, h01]]
        decide⟩
    all_goals exact absurd (And.intro hp hpm) (by decide)
  · rw [surjective_evalZdPolyCA_zmod_iff]; push Not; refine ⟨2, by decide, by decide, fun g ↦ ?_⟩
    by_cases hg : g = 0
    · subst hg; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; decide
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg, ZMod.val_zero,
        Nat.cast_zero, dvd_zero]

end Examples

end GroupRingCA

end PaperLib.Dynamics.MooreMyhillFatouBowen
