module

public import PaperLib.GroupTheory.Profinite.LevaiPyber
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Group.ULift
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Topology.Separation.Connected
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Odd-Exponent Profinite Word Measures and Solvable Reduction for Lévai–Pyber

This module connects the odd-exponent case of the Lévai–Pyber conjecture to finite solvable
groups via the profinite word-measure theorem of Larsen and Shalev:

1. **Unconditional base cases and non-virtually-pro-solvable witnesses** (under standard Lean
   axioms):
   - Every finite totally disconnected topological group (in particular, any finite profinite
     group) is virtually pro-solvable (`ProfiniteGrp.isVirtuallyProSolvable_of_finite`).
   - At exponent `n = 1`, positive Haar probability of `Monoid.powSolSet 1 G = {1}` forces `G`
     to be finite and hence virtually pro-solvable
     (`ProfiniteGrp.isVirtuallyProSolvable_of_haarProb_powSolSet_one_pos`).
   - Any countable product `ℕ → F` of a discrete non-solvable group `F` fails to be virtually
     pro-solvable (`ProfiniteGrp.not_isVirtuallyProSolvable_pi_of_not_isSolvable`), instantiated
     on `ℕ → ULift (alternatingGroup (Fin 5))`
     (`ProfiniteGrp.not_isVirtuallyProSolvable_pi_alternating_fin_five`).
   - Two hypothesis-sharpness counterexamples on `ℕ → ULift (alternatingGroup (Fin 5))`
     showing that neither oddness (`n = 60`, `haarProb = 1`) nor positive Haar probability
     (`n = 3`, `haarProb = 0`) can be omitted
     (`ProfiniteGrp.exists_even_haarProb_powSolSet_pos_not_isVirtuallyProSolvable`,
     `ProfiniteGrp.exists_odd_not_isVirtuallyProSolvable`).
2. **Larsen–Shalev odd-power profinite word-measure `megatheorem`**:
   `ProfiniteGrp.isVirtuallyProSolvable_of_haarProb_powSolSet_pos` states that for odd `n`,
   any profinite group `G` with `0 < TauCeti.haarProb G (Monoid.powSolSet n G)` is virtually
   pro-solvable (M. Larsen and A. Shalev, *Math. Ann.* 371 (2018), Theorem 1.10).
3. **Odd-exponent solvable-reduction equivalences (`@[megatheorem_corollary]`)**:
   for every odd `n`, `Group.SolvableSplittingRatioSupLtOne n` is equivalent to
   `Group.LevaiPyberConjecture n`, `Group.AllSplittingRatioSupLtOne n`, and
   `Group.TwistedLevaiPyberConjecture n`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

universe u

/-! ### 1. Unconditional Base Cases and Hypothesis-Sharpness Counterexamples -/

namespace ProfiniteGrp

section BaseCasesAndWitnesses

/-- Every finite totally disconnected topological group is discrete and hence virtually
pro-solvable (in particular, every finite profinite group is virtually pro-solvable). -/
theorem isVirtuallyProSolvable_of_finite {G : Type u} [Group G] [TopologicalSpace G]
    [TotallyDisconnectedSpace G] [Finite G] :
    IsVirtuallyProSolvable.{u} G := by
  have : T1Space G := TotallyDisconnectedSpace.t1Space
  have : DiscreteTopology G := discreteTopology_iff_isOpen_singleton.mpr fun a ↦ by
    simpa only [compl_compl] using (Set.toFinite ({a}ᶜ : Set G)).isClosed.isOpen_compl
  exact isVirtuallyProSolvable_of_discreteTopology G

/-- Unconditional `n = 1` base case: if `Monoid.powSolSet 1 G = {1}` has positive normalized Haar
probability in a profinite group `G`, then `G` is finite and hence virtually pro-solvable. -/
theorem isVirtuallyProSolvable_of_haarProb_powSolSet_one_pos {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (hpos : 0 < TauCeti.haarProb G (Monoid.powSolSet 1 G)) :
    IsVirtuallyProSolvable.{u} G := by
  have : T1Space G := TotallyDisconnectedSpace.t1Space
  rw [Monoid.powSolSet_one] at hpos
  have hfin : Finite G := by
    by_contra hinf
    have : Infinite G := not_finite_iff_infinite.mp hinf
    let r : ℝ := (TauCeti.haarProb G).real {(1 : G)}
    have hr_pos : 0 < r := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / r)
    have hk_gt : 1 < (k : ℝ) * r := (div_lt_iff₀ hr_pos).mp hk
    let f : Fin k → G := fun i ↦ Infinite.natEmbedding G i
    have hf_inj : Function.Injective f :=
      (Infinite.natEmbedding G).injective.comp Fin.val_injective
    have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin k)), MeasurableSet ({f i} : Set G) :=
      fun _ _ ↦ isClosed_singleton.measurableSet
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
        (fun i ↦ ({f i} : Set G)) :=
      fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr (hf_inj.ne hij)
    have hterm : ∀ i : Fin k, (TauCeti.haarProb G).real ({f i} : Set G) = r := fun i ↦ by
      have himg : (fun x : G ↦ f i * x) '' {(1 : G)} = {f i} := by simp
      rw [← himg, haarProb_real_mul_left]
    have hsum_le : ∑ i : Fin k, (TauCeti.haarProb G).real ({f i} : Set G) ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj hmeas fun _ _ ↦ measure_ne_top _ _]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)
    have hsum_eq : ∑ i : Fin k, (TauCeti.haarProb G).real ({f i} : Set G) = (k : ℝ) * r := by
      simp [hterm]
    linarith
  exact isVirtuallyProSolvable_of_finite

private lemma alternatingGroup_fin_five_not_isSolvable :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hcomm := IsSimpleGroup.comm_iff_isSolvable.mpr hsolv
  let a : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide⟩
  let b : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 2 3 * Equiv.swap 3 4, by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide⟩
  have hab := congrArg (fun g : alternatingGroup (Fin 5) ↦ (g : Equiv.Perm (Fin 5)) 1) (hcomm a b)
  revert hab
  decide

/-- If `F` is a discrete non-solvable group, then the countable product `ℕ → F` is not
virtually pro-solvable. -/
theorem not_isVirtuallyProSolvable_pi_of_not_isSolvable (F : Type u) [Group F]
    [TopologicalSpace F] [DiscreteTopology F] (hF : ¬ Group.IsSolvable F) :
    ¬ IsVirtuallyProSolvable.{u} (ℕ → F) := by
  intro hvs
  obtain ⟨U, hU⟩ := (isVirtuallyProSolvable_iff _).mp hvs
  obtain ⟨s, t, ht, hsub⟩ := isOpen_pi_iff.mp U.isOpen 1 U.one_mem
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
  let π : ↥U.toSubgroup →* F :=
    (Pi.evalMonoidHom (fun _ : ℕ ↦ F) k).comp U.toSubgroup.subtype
  have hπ_cont : Continuous π := (continuous_apply k).comp continuous_subtype_val
  have hπ_surj : Function.Surjective π := fun y ↦ by
    let f : ℕ → F := Pi.mulSingle k y
    have hfU : f ∈ U := hsub fun i hi ↦ by
      have hne : i ≠ k := fun heq ↦ hk (heq ▸ hi)
      simpa [f, Pi.mulSingle_eq_of_ne hne] using (ht i hi).2
    exact ⟨⟨f, hfU⟩, Pi.mulSingle_eq_same (M := fun _ : ℕ ↦ F) k y⟩
  have hF_pro : TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{u} F :=
    hU.of_surjective π hπ_cont hπ_surj
  let botON : OpenNormalSubgroup F := ⟨⟨⊥, isOpen_discrete _⟩, Subgroup.normal_bot⟩
  have hmem : TauCeti.finiteGroupClassSolvable.{u}.MemFinite (F ⧸ botON.toSubgroup) :=
    (TauCeti.isProC_iff.mp hF_pro) botON
  have _ : Group.IsSolvable (F ⧸ (⊥ : Subgroup F)) :=
    ((TauCeti.finiteGroupClassSolvable_memFinite_iff _).mp hmem).2
  exact hF (Group.isSolvable_of_surjective
    (f := QuotientGroup.quotientBot.toMonoidHom) QuotientGroup.quotientBot.surjective)

/-- The countable product `ℕ → ULift (alternatingGroup (Fin 5))` (with the discrete factor
topology) is a profinite group that is not virtually pro-solvable. -/
theorem not_isVirtuallyProSolvable_pi_alternating_fin_five
    (τ : TopologicalSpace (ULift.{u} (alternatingGroup (Fin 5))))
    [DiscreteTopology (ULift.{u} (alternatingGroup (Fin 5)))] :
    ¬ IsVirtuallyProSolvable.{u} (ℕ → ULift.{u} (alternatingGroup (Fin 5))) := by
  refine not_isVirtuallyProSolvable_pi_of_not_isSolvable _ fun hsolv ↦ ?_
  exact alternatingGroup_fin_five_not_isSolvable
    (Group.isSolvable_of_surjective
      (f := (MulEquiv.ulift (α := alternatingGroup (Fin 5))).toMonoidHom)
      (MulEquiv.ulift (α := alternatingGroup (Fin 5))).surjective)

/-- **Hypothesis-sharpness counterexample (dropping `Odd n`)**: at the even exponent `n = 60`,
the profinite group `G = ℕ → ULift (alternatingGroup (Fin 5))` satisfies `x ^ 60 = 1`
everywhere (so `haarProb G (powSolSet 60 G) = 1 > 0`), yet `G` is not virtually pro-solvable. -/
theorem exists_even_haarProb_powSolSet_pos_not_isVirtuallyProSolvable :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : TotallyDisconnectedSpace G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (n : ℕ),
      Even n ∧ ¬ Odd n ∧ 0 < TauCeti.haarProb G (Monoid.powSolSet n G) ∧
        ¬ IsVirtuallyProSolvable.{u} G := by
  let F : Type u := ULift.{u} (alternatingGroup (Fin 5))
  let _ : TopologicalSpace F := ⊥
  have _ : DiscreteTopology F := ⟨rfl⟩
  let _ : MeasurableSpace (ℕ → F) := borel (ℕ → F)
  have _ : BorelSpace (ℕ → F) := ⟨rfl⟩
  refine ⟨ℕ → F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 60, ⟨30, rfl⟩, Nat.not_odd_iff_even.mpr ⟨30, rfl⟩, ?_,
    not_isVirtuallyProSolvable_pi_alternating_fin_five ⊥⟩
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have huniv : Monoid.powSolSet 60 (ℕ → F) = Set.univ := by
    ext g
    simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
    funext k
    apply ULift.down_injective
    change (g k).down ^ 60 = 1
    rw [← hcard]
    exact pow_card_eq_one'
  rw [huniv, measure_univ]
  exact zero_lt_one

/-- **Hypothesis-sharpness counterexample (dropping Haar positivity)**: at the odd exponent
`n = 3`, the profinite group `G = ℕ → ULift (alternatingGroup (Fin 5))` has
`haarProb G (powSolSet 3 G) = 0` and is not virtually pro-solvable. -/
theorem exists_odd_not_isVirtuallyProSolvable :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : TotallyDisconnectedSpace G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (n : ℕ),
      Odd n ∧ TauCeti.haarProb G (Monoid.powSolSet n G) = 0 ∧
        ¬ IsVirtuallyProSolvable.{u} G := by
  let F : Type u := ULift.{u} (alternatingGroup (Fin 5))
  let _ : TopologicalSpace F := ⊥
  have _ : DiscreteTopology F := ⟨rfl⟩
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let _ : MeasurableSpace (ℕ → F) := borel (ℕ → F)
  have _ : BorelSpace (ℕ → F) := ⟨rfl⟩
  refine ⟨ℕ → F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 3, ⟨1, rfl⟩, ?_,
    not_isVirtuallyProSolvable_pi_alternating_fin_five ⊥⟩
  have hpi : Monoid.powSolSet 3 (ℕ → F) = Set.univ.pi fun _ : ℕ ↦ Monoid.powSolSet 3 F :=
    Monoid.powSolSet_pi (fun _ : ℕ ↦ F) 3
  let x₀ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide⟩
  have hx₀_ne : (ULift.up x₀ : F) ∉ Monoid.powSolSet 3 F := by
    rw [Monoid.mem_powSolSet_iff]
    intro hpow
    have h0 := congrArg (fun z : F ↦ (z.down : Equiv.Perm (Fin 5)) 0) hpow
    revert h0
    decide
  have hlt_one : (TauCeti.haarProb F).real (Monoid.powSolSet 3 F) < 1 := by
    have hss : Monoid.powSolSet 3 F ⊂ Set.univ :=
      ssubset_univ_iff.mpr fun huniv ↦ hx₀_ne (huniv ▸ Set.mem_univ _)
    have hnc_lt : (Monoid.powSolSet 3 F).ncard < Nat.card F := by
      simpa only [Set.ncard_univ] using Set.ncard_lt_ncard hss (Set.toFinite _)
    rw [TauCeti.haarProb_real_apply]
    exact (div_lt_one (Nat.cast_pos.mpr Nat.card_pos)).mpr (Nat.cast_lt.mpr hnc_lt)
  have htend_meas := MeasureTheory.haarProb_pi_univ_real_tendsto (F := fun _ : ℕ ↦ F)
    (fun _ ↦ Monoid.powSolSet 3 F)
  have htend_pow : Tendsto
      (fun m : ℕ ↦ ∏ _k ∈ Finset.range m, (TauCeti.haarProb F).real (Monoid.powSolSet 3 F))
      atTop (𝓝 0) := by
    simpa only [Finset.prod_const, Finset.card_range] using
      tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hlt_one
  have hreal_zero : (TauCeti.haarProb (ℕ → F)).real (Monoid.powSolSet 3 (ℕ → F)) = 0 := by
    rw [hpi]
    exact tendsto_nhds_unique htend_meas htend_pow
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal_zero

end BaseCasesAndWitnesses

/-! ### 2. Larsen–Shalev Odd-Power Profinite Word-Measure `megatheorem` -/

section LarsenShalevPillar

/-- **Larsen–Shalev odd-power profinite word-measure theorem**:
M. Larsen and A. Shalev, "Words, Hausdorff dimension and randomly free groups",
*Mathematische Annalen* 371 (2018), no. 3-4, 1409–1427, Theorem 1.10 (specialized to the
odd-exponent word `x ^ n`, using the Feit–Thompson theorem that every nonabelian finite simple
group has even order and hence an element of order `2`).

If `G` is a profinite group and `n` is odd with `0 < TauCeti.haarProb G (Monoid.powSolSet n G)`,
then `G` is virtually pro-solvable. -/
megatheorem isVirtuallyProSolvable_of_haarProb_powSolSet_pos
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {n : ℕ} (hn : Odd n) (hpos : 0 < TauCeti.haarProb G (Monoid.powSolSet n G)) :
    IsVirtuallyProSolvable.{u} G

end LarsenShalevPillar

end ProfiniteGrp

/-! ### 3. Odd-Exponent Solvable-Reduction Equivalences for Lévai–Pyber -/

namespace Group

section OddExponentEquivalences

/-- **Solvable reduction for Lévai–Pyber at odd exponents** (`SR_S(n) → LP(n)`): for odd `n`,
the solvable class splitting ratio bound `SolvableSplittingRatioSupLtOne n` implies the full
Lévai–Pyber conjecture `LevaiPyberConjecture n`. -/
@[megatheorem_corollary]
theorem solvableSplittingRatioSupLtOne_implies_levaiPyber {n : ℕ} (hn : Odd n) :
    SolvableSplittingRatioSupLtOne.{u} n → LevaiPyberConjecture.{u} n := by
  intro hs
  rw [levaiPyberConjecture_iff]
  intro G _ _ _ _ _ _ _ hpos
  exact levaiPyber_of_isVirtuallyProSolvable_of_solvableSplittingRatioSupLtOne
    (ProfiniteGrp.isVirtuallyProSolvable_of_haarProb_powSolSet_pos hn hpos) hs hpos

/-- For every odd `n`, `Group.SolvableSplittingRatioSupLtOne n` is equivalent to
`Group.LevaiPyberConjecture n`. -/
@[megatheorem_corollary]
theorem solvableSplittingRatioSupLtOne_iff_levaiPyber {n : ℕ} (hn : Odd n) :
    SolvableSplittingRatioSupLtOne.{u} n ↔ LevaiPyberConjecture.{u} n := by
  refine ⟨solvableSplittingRatioSupLtOne_implies_levaiPyber hn, fun hLP ↦ ?_⟩
  rw [solvableSplittingRatioSupLtOne_iff]
  exact (classSplittingRatioSup_solvable_le_all n).trans_lt
    (levaiPyber_implies_splittingRatioSupLtOne n hLP)

/-- For every odd `n`, `Group.SolvableSplittingRatioSupLtOne n` is equivalent to
`Group.AllSplittingRatioSupLtOne n`. -/
@[megatheorem_corollary]
theorem solvableSplittingRatioSupLtOne_iff_allSplittingRatioSupLtOne {n : ℕ} (hn : Odd n) :
    SolvableSplittingRatioSupLtOne.{u} n ↔ AllSplittingRatioSupLtOne.{u} n :=
  (solvableSplittingRatioSupLtOne_iff_levaiPyber.{u} hn).trans
    (levaiPyber_iff_allSplittingRatioSupLtOne.{u} n)

/-- For every odd `n`, `Group.SolvableSplittingRatioSupLtOne n` is equivalent to
`Group.TwistedLevaiPyberConjecture n`. -/
@[megatheorem_corollary]
theorem solvableSplittingRatioSupLtOne_iff_twistedLevaiPyber {n : ℕ} (hn : Odd n) :
    SolvableSplittingRatioSupLtOne.{u} n ↔ TwistedLevaiPyberConjecture.{u} n :=
  (solvableSplittingRatioSupLtOne_iff_levaiPyber.{u} hn).trans
    (twistedLevaiPyber_iff_levaiPyber.{u} n).symm

end OddExponentEquivalences

end Group
