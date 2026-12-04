module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.IntervalExchangeBase

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.KeaneCriterion
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyVeechErgodicity

/-!
# Masur–Veech Interval Exchange Unique Ergodicity Theorem and Corollaries

This pillar leaf module proves the canonical Masur–Veech Interval Exchange Unique Ergodicity
Theorem (Masur 1982, *Ann. of Math.* 115, 169–200; Veech 1982, *Ann. of Math.* 115, 201–242) on
the open positive length cone `Dynamics.ietPositiveCone` via Keane's minimality criterion
(`KeaneCriterion`) and Kerckhoff's simplicial Rauzy–Veech balanced-return argument
(`RauzyVeechErgodicity`), and derives its standard consequences:

1. **Canonical theorem (`Dynamics.masurVeech_intervalExchange`)**: for every $n \ge 2$ and
   every irreducible permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$,
   `Dynamics.MasurVeechIntervalExchangeFor σ` holds—Lebesgue almost every positive length vector
   yields a uniquely ergodic and minimal `Dynamics.ietEquiv`, and `Dynamics.ietGenericLocus σ` is
   Baire residual in `Dynamics.ietPositiveCone n`.
2. **Under standard Lean axioms, irreducibility witnesses**:
   `Dynamics.isIrreducibleIETPerm_revPerm` and
   `Dynamics.isIrreducibleIETPerm_swap_zero_two_fin_three`.
3. **Cohesive Masur–Veech corollaries (`Dynamics.masurVeech_intervalExchange_corollaries`)**:
   - exact characterization `MasurVeechIntervalExchangeFor σ ↔ 2 ≤ n ∧ IsIrreducibleIETPerm σ`
     across all $n \in \mathbb{N}$;
   - simultaneous universal generic locus `Dynamics.ietUniversalGenericLocus n` having full Lebesgue
     measure and being Baire residual, dense, and nonempty in `Dynamics.ietPositiveCone n`;
   - almost-everywhere Lebesgue proportionality, unique invariant probability measure, ergodicity,
     and pointwise Birkhoff equidistribution for every Banach-space-valued integrable observable;
   - concrete Masur–Veech witnesses for the order-reversing involution `Fin.revPerm` ($n \ge 2$)
     and the irreducible three-interval swap `Equiv.swap (0 : Fin 3) 2`.

Foundations (under standard Lean axioms), projection API on
`Dynamics.MasurVeechIntervalExchangeFor`,
inverse-permutation duality, sharp necessity counterexamples, and the unconditional `Fin 2`
classification live in `PaperLib.Dynamics.HomogeneousTeichmullerRigidity.IntervalExchangeBase`.

## Main declarations

- `Dynamics.masurVeech_intervalExchange`: Masur–Veech generic unique ergodicity and minimality
  theorem for every irreducible permutation on `Fin n` ($n \ge 2$).
- `Dynamics.isIrreducibleIETPerm_revPerm`, `Dynamics.isIrreducibleIETPerm_swap_zero_two_fin_three`:
  unmarked (under standard Lean axioms) irreducibility witnesses.
- `Dynamics.masurVeech_intervalExchange_corollaries`: exact `iff` characterization, universal
  multi-permutation genericity, almost-everywhere Lebesgue/Birkhoff rigidity, and concrete
  `Fin.revPerm` / `Fin 3` witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### 1. Canonical Masur–Veech Interval Exchange Theorem -/

section CanonicalTheorem

/-- **Masur–Veech Interval Exchange Unique Ergodicity Theorem** (Masur 1982, *Interval exchange
transformations and measured foliations*, Ann. of Math. 115, 169–200; Veech 1982, *Gauss measures
for transformations on the space of interval exchange maps*, Ann. of Math. 115, 201–242). For every
integer $n \ge 2$ and every irreducible permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$,
`MasurVeechIntervalExchangeFor σ` holds: Lebesgue almost every positive length vector yields a
uniquely ergodic and topologically minimal interval exchange transformation, and
`ietGenericLocus σ` is Baire residual in `ietPositiveCone n`. -/
theorem masurVeech_intervalExchange {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : IsIrreducibleIETPerm σ) : MasurVeechIntervalExchangeFor σ := by
  rw [masurVeechIntervalExchangeFor_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_isUniquelyErgodicIET_of_isIrreducibleIETPerm hn hirr,
      ae_isMinimalIET_of_isIrreducibleIETPerm hn hirr] with l hue hmin hl
    exact ⟨hue hl, hmin hl⟩
  · have heq : ietGenericLocus σ =
        {l : ietPositiveCone n | IsUniquelyErgodicIET σ l.1 l.2} ∩
          {l : ietPositiveCone n | IsMinimalIET σ l.1 l.2} := by
      ext l
      simp only [mem_ietGenericLocus_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact inter_mem (uniquelyErgodic_mem_residual_of_isIrreducibleIETPerm hn hirr)
      (minimal_mem_residual_of_isIrreducibleIETPerm hn hirr)

end CanonicalTheorem

/-! ### 2. standard Lean axioms Irreducibility Witnesses -/

section StandardAxiomsIrreducibilityWitnesses

/-- Under standard Lean axioms, irreducibility of the order-reversing involution `Fin.revPerm` on
`Fin n` for every
$n \in \mathbb{N}$. -/
theorem isIrreducibleIETPerm_revPerm (n : ℕ) :
    IsIrreducibleIETPerm (Fin.revPerm (n := n)) := by
  rw [isIrreducibleIETPerm_iff]
  intro k hk0 hkn
  refine ⟨⟨0, by omega⟩, hk0, ?_⟩
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

/-- Under standard Lean axioms, irreducibility of the order-reversing transposition `Equiv.swap (0
: Fin 3) 2` on
`Fin 3` (contrasting with the reducible transposition `Equiv.swap (1 : Fin 3) 2`). -/
theorem isIrreducibleIETPerm_swap_zero_two_fin_three :
    IsIrreducibleIETPerm (Equiv.swap (0 : Fin 3) 2) := by
  rw [isIrreducibleIETPerm_iff]
  intro k hk0 hk3
  refine ⟨0, hk0, ?_⟩
  have h0 : (Equiv.swap (0 : Fin 3) 2 0 : ℕ) = 2 := by decide
  omega

end StandardAxiomsIrreducibilityWitnesses

/-! ### 3. Exact Characterization, Universal Genericity, Birkhoff Equidistribution, and Witnesses -/

section MasurVeechCorollaries

/-- **Cohesive Masur–Veech Interval Exchange Corollaries**:
1. **Exact characterization** across all $n \in \mathbb{N}$:
   `MasurVeechIntervalExchangeFor σ ↔ 2 ≤ n ∧ IsIrreducibleIETPerm σ`.
2. **Simultaneous universal generic locus**: for every $n \ge 2$, `ietUniversalGenericLocus n`
   has full Lebesgue measure, full restricted measure on `ietPositiveCone n`, and is Baire
   residual, dense, and nonempty in `ietPositiveCone n`.
3. **Almost-everywhere Lebesgue rigidity, ergodicity, and Birkhoff equidistribution**: for every
   $n \ge 2$, irreducible $\sigma$, Banach space `E`, and Lebesgue almost every positive length
   vector $l$, every finite invariant Borel measure on `ietInterval l` is proportional to
   `ietSubtypeNormalizedVolume l`, every invariant Borel probability measure equals it,
   `ietEquiv σ l hl` is ergodic, and Birkhoff averages of every integrable `g : ietInterval l → E`
   converge a.e. to its normalized Lebesgue integral.
4. **Concrete witnesses**: for every $n \ge 2$, `Fin.revPerm` and `Equiv.swap (0 : Fin 3) 2`
   satisfy `MasurVeechIntervalExchangeFor`, witnessing existence of a Masur–Veech permutation on
   `Fin n`. -/
theorem masurVeech_intervalExchange_corollaries :
    (∀ {n : ℕ} (σ : Equiv.Perm (Fin n)),
      MasurVeechIntervalExchangeFor σ ↔ 2 ≤ n ∧ IsIrreducibleIETPerm σ) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      (∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l,
        (⟨l, hl⟩ : ietPositiveCone n) ∈ ietUniversalGenericLocus n) ∧
      (∀ᵐ l : Fin n → ℝ ∂(volume.restrict (ietPositiveCone n)),
        ∃ hl : IsPosLengthVec l, (⟨l, hl⟩ : ietPositiveCone n) ∈ ietUniversalGenericLocus n) ∧
      ietUniversalGenericLocus n ∈ residual (ietPositiveCone n) ∧
      Dense (ietUniversalGenericLocus n) ∧
      (ietUniversalGenericLocus n).Nonempty) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ {σ : Equiv.Perm (Fin n)}, IsIrreducibleIETPerm σ →
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        ∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l,
          (∀ (μ : Measure (ietInterval l)) [IsFiniteMeasure μ],
            MeasurePreserving (ietEquiv σ l hl) μ μ →
              ∃ c : ℝ≥0∞, μ = c • ietSubtypeNormalizedVolume l) ∧
          (∀ (μ : Measure (ietInterval l)) [IsProbabilityMeasure μ],
            MeasurePreserving (ietEquiv σ l hl) μ μ →
              μ = ietSubtypeNormalizedVolume l) ∧
          Ergodic (ietEquiv σ l hl) (ietSubtypeNormalizedVolume l) ∧
          ∀ (g : ietInterval l → E), Integrable g (ietSubtypeNormalizedVolume l) →
            ∀ᵐ x ∂(ietSubtypeNormalizedVolume l),
              Tendsto (fun m ↦ birkhoffAverage ℝ (ietEquiv σ l hl) g m x) atTop
                (𝓝 (∫ y, g y ∂(ietSubtypeNormalizedVolume l)))) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      MasurVeechIntervalExchangeFor (Fin.revPerm (n := n)) ∧
      ∃ σ : Equiv.Perm (Fin n), MasurVeechIntervalExchangeFor σ) ∧
    MasurVeechIntervalExchangeFor (Equiv.swap (0 : Fin 3) 2) := by
  refine ⟨fun σ ↦ ⟨fun h ↦ ⟨h.two_le, h.isIrreducibleIETPerm⟩,
      fun ⟨hn, hirr⟩ ↦ masurVeech_intervalExchange hn hirr⟩,
    fun {n} hn ↦ ?_, fun {n} hn {σ} hirr E _ _ _ ↦ ?_, fun {n} hn ↦ ?_,
    masurVeech_intervalExchange (by decide) isIrreducibleIETPerm_swap_zero_two_fin_three⟩
  · have hae : ∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l,
        (⟨l, hl⟩ : ietPositiveCone n) ∈ ietUniversalGenericLocus n := by
      have hall : ∀ σ : Equiv.Perm (Fin n), ∀ᵐ l : Fin n → ℝ ∂volume,
          IsIrreducibleIETPerm σ → ∀ hl : IsPosLengthVec l,
            IsUniquelyErgodicIET σ l hl ∧ IsMinimalIET σ l hl := fun σ ↦ by
        by_cases hirr : IsIrreducibleIETPerm σ
        · filter_upwards [(masurVeechIntervalExchangeFor_iff.mp
            (masurVeech_intervalExchange hn hirr)).1] with l hl _ hpos
          exact hl hpos
        · exact Eventually.of_forall fun _ h ↦ False.elim (hirr h)
      filter_upwards [ae_linearIndependent_rat_volume n, ae_all_iff.mpr hall] with l hli hperm hl
      exact mem_ietUniversalGenericLocus_iff.mpr ⟨hli, fun σ hirr ↦
        mem_ietGenericLocus_iff.mpr (hperm σ hirr hl)⟩
    have hae_rest : ∀ᵐ l : Fin n → ℝ ∂(volume.restrict (ietPositiveCone n)),
        ∃ hl : IsPosLengthVec l, (⟨l, hl⟩ : ietPositiveCone n) ∈ ietUniversalGenericLocus n := by
      rw [ae_restrict_iff' (isOpen_ietPositiveCone n).measurableSet]
      filter_upwards [hae] with l hl hmem
      exact ⟨mem_ietPositiveCone_iff.mp hmem, hl (mem_ietPositiveCone_iff.mp hmem)⟩
    have hres : ietUniversalGenericLocus n ∈ residual (ietPositiveCone n) := by
      have heq : ietUniversalGenericLocus n =
          {l : ietPositiveCone n | LinearIndependent ℚ l.1} ∩
            ⋂ σ : Equiv.Perm (Fin n),
              {l : ietPositiveCone n | IsIrreducibleIETPerm σ → l ∈ ietGenericLocus σ} := by
        rw [ietUniversalGenericLocus_def]
        ext l
        simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [heq]
      refine inter_mem (linearIndependent_rat_mem_residual_ietPositiveCone n)
        (iInter_mem.mpr fun σ ↦ ?_)
      by_cases hirr : IsIrreducibleIETPerm σ
      · exact mem_of_superset (masurVeech_intervalExchange hn hirr).ietGenericLocus_mem_residual
          fun _ hl _ ↦ hl
      · exact mem_of_superset univ_mem fun _ _ h ↦ False.elim (hirr h)
    have hdense : Dense (ietUniversalGenericLocus n) := by
      have : BaireSpace (ietPositiveCone n) := baireSpace_ietPositiveCone n
      exact dense_of_mem_residual hres
    have hne : (ietUniversalGenericLocus n).Nonempty := by
      have : Nonempty (ietPositiveCone n) := (nonempty_ietPositiveCone n).to_subtype
      exact hdense.nonempty
    exact ⟨hae, hae_rest, hres, hdense, hne⟩
  · have : NeZero n := ⟨by omega⟩
    filter_upwards [(masurVeech_intervalExchange hn hirr).ae_isUniquelyErgodicIET] with l hl hpos
    have hue := hl hpos
    exact ⟨fun μ _ hmp ↦ hue.eq_smul_ietSubtypeNormalizedVolume hmp,
      fun μ _ hmp ↦ hue.eq_ietSubtypeNormalizedVolume hmp,
      ergodic_ietProbMeasure_of_isUniquelyErgodicIET hue,
      fun g hg ↦ ae_tendsto_birkhoffAverage_of_isUniquelyErgodicIET hue hg⟩
  · exact ⟨masurVeech_intervalExchange hn (isIrreducibleIETPerm_revPerm n),
      ⟨Fin.revPerm, masurVeech_intervalExchange hn (isIrreducibleIETPerm_revPerm n)⟩⟩

end MasurVeechCorollaries

end Dynamics
