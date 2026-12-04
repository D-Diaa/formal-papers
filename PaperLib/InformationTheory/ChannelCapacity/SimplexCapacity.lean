module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import PaperLib.InformationTheory.ChannelCapacity.Converse
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Simplex Set Channel Capacity, Information Radius, and Carathéodory Reduction

Channel capacity $C(A)$ of a subset $A \subseteq \mathrm{PMF}\,Y$ of output distributions on a
finite alphabet $Y$, its entropy-difference variational formula, metric characterizations of
$C(A) = 0$ (singleton/empty sets via strict concavity of Shannon entropy) and $C(A) = \log_2 |Y|$
(all Dirac masses in the closure $\overline{A}$, or in $A$ when $A$ is compact), the minimax
Kullback–Leibler information radius $R(A) = \inf_q \sup_{p \in A} D(p \Vert q)$ and diameter
$\mathrm{diam}_{\mathrm{KL}}(A)$ with the Kemperman–Topsøe equality
$\mathrm{ofReal}(\log 2 \cdot C(A)) = R(A)$, and Carathéodory support reduction showing that any
nonempty compact $A \subseteq \mathrm{PMF}\,Y$ has a nonempty finite subset $T \subseteq A$ with
$|T| \le |Y|$ and $C(T) = C(A)$.

## Main declarations

- `InformationTheory.instTopologicalSpacePMF`, `InformationTheory.instMetricSpacePMF`,
  `InformationTheory.instCompactSpacePMF`: pointwise / $\ell_1$ metric and compact topology on
  `PMF Y` (scoped in `scoped[InformationTheory.PMFTopology]`).
- `InformationTheory.simplexSetCapacity`, `InformationTheory.simplexSetCapacity_def`,
  `InformationTheory.bddAbove_simplexSetCapacity`,
  `InformationTheory.channelMutualInfo_le_simplexSetCapacity`,
  `InformationTheory.simplexSetCapacity_empty`, `InformationTheory.simplexSetCapacity_nonneg`,
  `InformationTheory.simplexSetCapacity_le_logb_card`, `InformationTheory.simplexSetCapacity_mono`,
  `InformationTheory.simplexSetCapacity_eq_infoCapacity`,
  `InformationTheory.simplexSetCapacity_eq_sSup_entropy_sub`.
- `InformationTheory.simplexSetCapacity_eq_zero_iff`,
  `InformationTheory.simplexSetCapacity_closure`,
  `InformationTheory.simplexSetCapacity_eq_logb_card_iff_closure`,
  `InformationTheory.simplexSetCapacity_eq_logb_card_iff_of_isCompact`.
- `InformationTheory.simplexInfoRadius`, `InformationTheory.simplexInfoRadius_def`,
  `InformationTheory.simplexInfoDiameter`, `InformationTheory.simplexInfoDiameter_def`,
  `InformationTheory.ofReal_mul_simplexSetCapacity_le_simplexInfoRadius`,
  `InformationTheory.simplexInfoRadius_le_simplexInfoDiameter`,
  `InformationTheory.ofReal_mul_simplexSetCapacity_eq_simplexInfoRadius`.
- `InformationTheory.exists_finset_subset_card_le_simplexSetCapacity_eq`,
  `InformationTheory.exists_finset_subset_card_le_image_simplexSetCapacity_eq`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Pointwise topology and $\ell_1$ metric on finite-alphabet PMFs -/

section PMFTopology

/-- Pointwise convergence topology on `PMF Y` induced by coordinate evaluation
`p ↦ (fun y ↦ p y)`, scoped under `InformationTheory.PMFTopology`. -/
@[instance_reducible]
def instTopologicalSpacePMF (Y : Type*) : TopologicalSpace (PMF Y) :=
  TopologicalSpace.induced (fun (p : PMF Y) (y : Y) ↦ p y) inferInstance

scoped[InformationTheory.PMFTopology] attribute [instance] instTopologicalSpacePMF

open scoped InformationTheory.PMFTopology

private lemma continuous_pmf_iff {X Y : Type*} [TopologicalSpace X] {f : X → PMF Y} :
    Continuous f ↔ ∀ y : Y, Continuous fun x ↦ f x y :=
  continuous_induced_rng.trans continuous_pi_iff

private lemma continuous_pmf_apply {Y : Type*} (y : Y) : Continuous fun p : PMF Y ↦ p y :=
  (continuous_pmf_iff.mp continuous_id) y

private lemma continuous_toReal_pmf_apply {Y : Type*} (y : Y) :
    Continuous fun p : PMF Y ↦ (p y).toReal := continuous_iff_continuousAt.mpr fun p ↦
  ContinuousAt.comp (f := fun q : PMF Y ↦ q y) (ENNReal.continuousAt_toReal (p.apply_ne_top y))
    (continuous_pmf_apply y).continuousAt

lemma isOpen_iff_pmfL1Dist {Y : Type*} [Fintype Y] (s : Set (PMF Y)) :
    IsOpen s ↔ ∀ p ∈ s, ∃ ε > 0, ∀ q : PMF Y, pmfL1Dist p q < ε → q ∈ s := by
  refine ⟨fun hs p hp ↦ ?_, fun h ↦ ?_⟩
  · let Δ : Set (Y → ℝ) := {w : Y → ℝ | (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1}
    let ofSimplex : Δ → PMF Y := fun w ↦
      PMF.ofFintype (fun y ↦ ENNReal.ofReal (w.1 y)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ w.2.1 y, w.2.2, ENNReal.ofReal_one])
    have hof_cont : Continuous ofSimplex := continuous_pmf_iff.mpr fun y ↦ by
      have hcoord : (fun w : Δ ↦ ofSimplex w y) = fun w : Δ ↦ ENNReal.ofReal (w.1 y) := rfl
      rw [hcoord]
      exact ENNReal.continuous_ofReal.comp ((continuous_apply y).comp continuous_subtype_val)
    let toSimplex : PMF Y → Δ := fun q ↦
      ⟨fun y ↦ (q y).toReal, fun _ ↦ ENNReal.toReal_nonneg, q.sum_toReal_eq_one⟩
    have hinv : ∀ q : PMF Y, ofSimplex (toSimplex q) = q := fun q ↦ by
      ext y; change ENNReal.ofReal (q y).toReal = q y
      exact ENNReal.ofReal_toReal (q.apply_ne_top y)
    have hopen : IsOpen (ofSimplex ⁻¹' s) := hs.preimage hof_cont
    have hmem : toSimplex p ∈ ofSimplex ⁻¹' s := by rw [Set.mem_preimage, hinv p]; exact hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (toSimplex p) hmem
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    have hdist : dist (toSimplex q) (toSimplex p) ≤ pmfL1Dist p q := by
      change dist (fun y ↦ (q y).toReal) (fun y ↦ (p y).toReal) ≤ pmfL1Dist p q
      rw [dist_pi_le_iff (pmfL1Dist_nonneg p q)]
      intro y
      rw [Real.dist_eq, abs_sub_comm, pmfL1Dist_def]
      exact Finset.single_le_sum (fun z _ ↦ abs_nonneg ((p z).toReal - (q z).toReal))
        (Finset.mem_univ y)
    have hq' := hball (hdist.trans_lt hq : toSimplex q ∈ Metric.ball (toSimplex p) ε)
    rwa [Set.mem_preimage, hinv q] at hq'
  · have hunion : s = ⋃ (p : PMF Y) (_ : p ∈ s),
        {q : PMF Y | pmfL1Dist p q < Classical.choose (h p ‹_›)} := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hq ↦ ⟨q, hq, ?_⟩, fun ⟨p, hp, hlt⟩ ↦ (Classical.choose_spec (h p hp)).2 q hlt⟩
      rw [pmfL1Dist_self]
      exact (Classical.choose_spec (h q hq)).1
    rw [hunion]
    refine isOpen_iUnion fun p ↦ isOpen_iUnion fun hp ↦ ?_
    have hcont : Continuous fun q : PMF Y ↦ pmfL1Dist p q := by
      simp_rw [pmfL1Dist_def]
      exact continuous_finsetSum Finset.univ fun y _ ↦
        (continuous_const.sub (continuous_toReal_pmf_apply y)).abs
    exact isOpen_Iio.preimage hcont

/-- Metric space structure on `PMF Y` for a finite alphabet `Y` given by the $\ell_1$ distance
`pmfL1Dist`, scoped under `InformationTheory.PMFTopology`, whose underlying topology coincides
definitionally with `instTopologicalSpacePMF`. -/
@[instance_reducible]
def instMetricSpacePMF (Y : Type*) [Fintype Y] : MetricSpace (PMF Y) :=
  MetricSpace.ofDistTopology pmfL1Dist pmfL1Dist_self pmfL1Dist_comm pmfL1Dist_triangle
    isOpen_iff_pmfL1Dist fun _ _ h ↦ pmfL1Dist_eq_zero_iff.mp h

scoped[InformationTheory.PMFTopology] attribute [instance] instMetricSpacePMF

/-- Distance on `PMF Y` under `InformationTheory.PMFTopology` equals `pmfL1Dist`. -/
lemma dist_pmf_eq {Y : Type*} [Fintype Y] (p q : PMF Y) : dist p q = pmfL1Dist p q := rfl

scoped[InformationTheory.PMFTopology] attribute [simp, grind =] dist_pmf_eq

/-- On a finite alphabet `Y`, `PMF Y` is a compact metric space, scoped under
`InformationTheory.PMFTopology`. -/
theorem instCompactSpacePMF (Y : Type*) [Finite Y] : CompactSpace (PMF Y) where
  isCompact_univ := by
    have _ : Fintype Y := Fintype.ofFinite Y
    let Δ : Set (Y → ℝ) := {w : Y → ℝ | (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1}
    have hΔ_eq : Δ = (⋂ y : Y, {w : Y → ℝ | 0 ≤ w y}) ∩ {w : Y → ℝ | ∑ y, w y = 1} := by
      ext w; simp [Δ]
    have hΔ_closed : IsClosed Δ := by
      rw [hΔ_eq]
      exact (isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_apply y)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    have hΔ_sub : Δ ⊆ Set.Icc (0 : Y → ℝ) 1 := fun w ⟨hw0, hw1⟩ ↦
      ⟨hw0, fun y ↦ (Finset.single_le_sum (fun y' _ ↦ hw0 y') (Finset.mem_univ y)).trans_eq hw1⟩
    have _ : CompactSpace Δ := isCompact_iff_compactSpace.mp
      (isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub)
    let ofSimplex : Δ → PMF Y := fun w ↦
      PMF.ofFintype (fun y ↦ ENNReal.ofReal (w.1 y)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ w.2.1 y, w.2.2, ENNReal.ofReal_one])
    have hof_cont : Continuous ofSimplex := continuous_pmf_iff.mpr fun y ↦ by
      have hcoord : (fun w : Δ ↦ ofSimplex w y) = fun w : Δ ↦ ENNReal.ofReal (w.1 y) := rfl
      rw [hcoord]
      exact ENNReal.continuous_ofReal.comp ((continuous_apply y).comp continuous_subtype_val)
    have hrange : Set.range ofSimplex = Set.univ := Set.eq_univ_iff_forall.mpr fun q ↦ by
      refine ⟨⟨fun y ↦ (q y).toReal, fun _ ↦ ENNReal.toReal_nonneg, q.sum_toReal_eq_one⟩, ?_⟩
      ext y; change ENNReal.ofReal (q y).toReal = q y
      exact ENNReal.ofReal_toReal (q.apply_ne_top y)
    rw [← hrange, ← Set.image_univ]
    exact isCompact_univ.image hof_cont

scoped[InformationTheory.PMFTopology] attribute [instance] instCompactSpacePMF

private lemma continuous_pmfShannonEntropyReal {Y : Type*} [Fintype Y] :
    Continuous (pmfShannonEntropyReal : PMF Y → ℝ) := by
  have h : (pmfShannonEntropyReal : PMF Y → ℝ) =
      fun p ↦ ∑ y : Y, Real.negMulLog (p y).toReal := funext pmfShannonEntropyReal_def
  rw [h]
  exact continuous_finsetSum Finset.univ fun y _ ↦
    Real.continuous_negMulLog.comp (continuous_toReal_pmf_apply y)

end PMFTopology

open scoped InformationTheory.PMFTopology

/-! ### Simplex set capacity and basic properties -/

section SimplexSetCapacity

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Channel capacity
$C(A) = \sup \{I(p, W) : n \in \mathbb{N},\, p \in \mathrm{PMF}(\mathrm{Fin}\,n),\,
W : \mathrm{Fin}\,n \to A\}$ of a subset $A \subseteq \mathrm{PMF}\,Y$ of output distributions on a
finite alphabet `Y`. -/
def simplexSetCapacity {Y : Type*} [Fintype Y] (A : Set (PMF Y)) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (p : PMF (Fin n)) (W : Fin n → PMF Y),
    (∀ i, W i ∈ A) ∧ r = channelMutualInfo p W}

/-- Definitional unfolding of `simplexSetCapacity`. -/
lemma simplexSetCapacity_def {Y : Type*} [Fintype Y] (A : Set (PMF Y)) :
    simplexSetCapacity A =
      sSup {r : ℝ | ∃ (n : ℕ) (p : PMF (Fin n)) (W : Fin n → PMF Y),
        (∀ i, W i ∈ A) ∧ r = channelMutualInfo p W} := rfl

/-- The set of achievable mutual informations for channels taking values in `A` is bounded above by
`Real.logb 2 (Fintype.card Y)`. -/
theorem bddAbove_simplexSetCapacity {Y : Type*} [Fintype Y] (A : Set (PMF Y)) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (p : PMF (Fin n)) (W : Fin n → PMF Y),
      (∀ i, W i ∈ A) ∧ r = channelMutualInfo p W} := by
  refine ⟨Real.logb 2 (Fintype.card Y), ?_⟩
  rintro r ⟨n, p, W, _, rfl⟩
  obtain ⟨i, _⟩ := p.support_nonempty
  obtain ⟨y, _⟩ := (W i).support_nonempty
  have _ : Nonempty Y := ⟨y⟩
  exact channelMutualInfo_le_logb_card_right p W

/-- Every finite channel `W : Fin n → PMF Y` taking values in `A` and input distribution
`p : PMF (Fin n)` satisfies `channelMutualInfo p W ≤ simplexSetCapacity A`. -/
theorem channelMutualInfo_le_simplexSetCapacity {Y : Type*} [Fintype Y] {A : Set (PMF Y)}
    {n : ℕ} (p : PMF (Fin n)) (W : Fin n → PMF Y) (hW : ∀ i, W i ∈ A) :
    channelMutualInfo p W ≤ simplexSetCapacity A :=
  le_csSup (bddAbove_simplexSetCapacity A) ⟨n, p, W, hW, rfl⟩

/-- The simplex set capacity of the empty set is `0`. -/
@[simp, grind =]
theorem simplexSetCapacity_empty {Y : Type*} [Fintype Y] :
    simplexSetCapacity (∅ : Set (PMF Y)) = 0 := by
  rw [simplexSetCapacity_def]
  have hempty : {r : ℝ | ∃ (n : ℕ) (p : PMF (Fin n)) (W : Fin n → PMF Y),
      (∀ i, W i ∈ (∅ : Set (PMF Y))) ∧ r = channelMutualInfo p W} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r ⟨n, p, W, hW, _⟩ ↦ ?_
    obtain ⟨i, _⟩ := p.support_nonempty
    exact hW i
  rw [hempty, Real.sSup_empty]

private lemma simplexSetCapacity_set_nonempty {Y : Type*} [Fintype Y] {A : Set (PMF Y)}
    (hA : A.Nonempty) :
    {r : ℝ | ∃ (n : ℕ) (p : PMF (Fin n)) (W : Fin n → PMF Y),
      (∀ i, W i ∈ A) ∧ r = channelMutualInfo p W}.Nonempty := by
  obtain ⟨q₀, hq₀⟩ := hA
  exact ⟨0, 1, PMF.pure 0, fun _ ↦ q₀, fun _ ↦ hq₀, (channelMutualInfo_pure 0 _).symm⟩

/-- Simplex set capacity is always nonnegative: `0 ≤ simplexSetCapacity A`. -/
theorem simplexSetCapacity_nonneg {Y : Type*} [Fintype Y] (A : Set (PMF Y)) :
    0 ≤ simplexSetCapacity A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · rw [simplexSetCapacity_empty]
  · exact (channelMutualInfo_pure (0 : Fin 1) (fun _ ↦ q₀)).symm.trans_le
      (channelMutualInfo_le_simplexSetCapacity (PMF.pure 0) (fun _ ↦ q₀) fun _ ↦ hq₀)

/-- On a nonempty finite output alphabet `Y`, `simplexSetCapacity A ≤ Real.logb 2 (Fintype.card Y)`.
-/
theorem simplexSetCapacity_le_logb_card {Y : Type*} [Fintype Y] [Nonempty Y] (A : Set (PMF Y)) :
    simplexSetCapacity A ≤ Real.logb 2 (Fintype.card Y) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [simplexSetCapacity_empty]
    exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr Fintype.card_pos)
  · rw [simplexSetCapacity_def]
    exact csSup_le (simplexSetCapacity_set_nonempty hA)
      fun _ ⟨n, p, W, _, hr⟩ ↦ hr ▸ channelMutualInfo_le_logb_card_right p W

/-- Monotonicity of `simplexSetCapacity`: if `A ⊆ B`, then
`simplexSetCapacity A ≤ simplexSetCapacity B`. -/
theorem simplexSetCapacity_mono {Y : Type*} [Fintype Y] {A B : Set (PMF Y)} (hAB : A ⊆ B) :
    simplexSetCapacity A ≤ simplexSetCapacity B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [simplexSetCapacity_empty]
    exact simplexSetCapacity_nonneg B
  · rw [simplexSetCapacity_def]
    exact csSup_le (simplexSetCapacity_set_nonempty hA) fun _ ⟨n, p, W, hW, hr⟩ ↦
      hr ▸ channelMutualInfo_le_simplexSetCapacity p W fun i ↦ hAB (hW i)

/-- For any discrete channel `W : DiscreteChannel X Y` on finite alphabets,
`simplexSetCapacity (Set.range W) = infoCapacity W`. -/
theorem simplexSetCapacity_range {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    simplexSetCapacity (Set.range W) = infoCapacity W := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have hrange : Set.range W = ∅ := Set.range_eq_empty W
    have hpr : (Set.range fun p : PMF X ↦ channelMutualInfo p W) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨p, _⟩ ↦ ?_
      obtain ⟨x, _⟩ := p.support_nonempty
      exact hX.false x
    rw [hrange, simplexSetCapacity_empty, infoCapacity_def, hpr, Real.sSup_empty]
  · refine le_antisymm ?_ ?_
    · rw [simplexSetCapacity_def]
      refine csSup_le (simplexSetCapacity_set_nonempty (Set.range_nonempty W)) ?_
      rintro r ⟨n, p, W', hW', rfl⟩
      choose f hf using hW'
      have hcomp : W' = W ∘ f := funext fun i ↦ (hf i).symm
      rw [hcomp, channelMutualInfo_comp_left]
      exact channelMutualInfo_le_infoCapacity (p.map f) W
    · rw [infoCapacity_def]
      refine csSup_le ⟨channelMutualInfo (PMF.uniformFintype X) W, ⟨PMF.uniformFintype X, rfl⟩⟩ ?_
      rintro r ⟨p, rfl⟩
      let e := Fintype.equivFin X
      have hcomp : W = (W ∘ e.symm) ∘ e := by
        ext x y
        simp
      conv_lhs => rw [hcomp]
      dsimp only
      rw [channelMutualInfo_comp_left]
      exact channelMutualInfo_le_simplexSetCapacity (p.map e) (W ∘ e.symm)
        fun i ↦ Set.mem_range_self (e.symm i)

/-- When `A : Set (PMF Y)` is finite (`[Fintype A]`), `simplexSetCapacity A` equals the channel
capacity `infoCapacity (Subtype.val : ↥A → PMF Y)` of the canonical inclusion channel. -/
theorem simplexSetCapacity_eq_infoCapacity {Y : Type*} [Fintype Y] (A : Set (PMF Y)) [Fintype A] :
    simplexSetCapacity A = infoCapacity (Subtype.val : ↥A → PMF Y) := by
  rw [← simplexSetCapacity_range (Subtype.val : ↥A → PMF Y), Subtype.range_val]

/-- Entropy-difference supremum representation of `simplexSetCapacity A`. -/
theorem simplexSetCapacity_eq_sSup_entropy_sub {Y : Type*} [Fintype Y] (A : Set (PMF Y)) :
    simplexSetCapacity A =
      sSup {r : ℝ | ∃ (n : ℕ) (p : PMF (Fin n)) (W : Fin n → PMF Y),
        (∀ i, W i ∈ A) ∧
          r = (pmfShannonEntropyReal (channelOutputPMF p W) -
            ∑ i, (p i).toReal * pmfShannonEntropyReal (W i)) / Real.log 2} := by
  simp_rw [simplexSetCapacity_def, channelMutualInfo_def]

end SimplexSetCapacity

/-! ### Carathéodory support reduction and closure invariance -/

section CaratheodoryReduction

/-- Closure invariance of `simplexSetCapacity`: under the pointwise convergence topology on
`PMF Y`, `simplexSetCapacity (closure A) = simplexSetCapacity A`. -/
@[simp, grind =]
theorem simplexSetCapacity_closure {Y : Type*} [Fintype Y] (A : Set (PMF Y)) :
    simplexSetCapacity (closure A) = simplexSetCapacity A := by
  refine le_antisymm ?_ (simplexSetCapacity_mono subset_closure)
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [closure_empty]
  · rw [simplexSetCapacity_def]
    refine csSup_le (simplexSetCapacity_set_nonempty (hA.mono subset_closure)) ?_
    rintro r ⟨n, p, W, hW, rfl⟩
    let Φ : (Fin n → PMF Y) → ℝ := fun V ↦ channelMutualInfo p V
    have hΦ_cont : Continuous Φ := by
      have hout : ∀ y : Y, Continuous fun V : Fin n → PMF Y ↦
          (channelOutputPMF p V y).toReal := fun y ↦ by
        simp_rw [toReal_channelOutputPMF_apply]
        exact continuous_finsetSum Finset.univ fun x _ ↦
          continuous_const.mul ((continuous_toReal_pmf_apply y).comp (continuous_apply x))
      have hΦ_eq : Φ = fun V : Fin n → PMF Y ↦
          ((∑ y : Y, Real.negMulLog (channelOutputPMF p V y).toReal) -
            ∑ i : Fin n, (p i).toReal * pmfShannonEntropyReal (V i)) / Real.log 2 := by
        ext V
        simp [Φ, channelMutualInfo_def, pmfShannonEntropyReal_def]
      rw [hΦ_eq]
      have h1 : Continuous fun V : Fin n → PMF Y ↦
          ∑ y : Y, Real.negMulLog (channelOutputPMF p V y).toReal :=
        continuous_finsetSum Finset.univ fun y _ ↦ Real.continuous_negMulLog.comp (hout y)
      have h2 : Continuous fun V : Fin n → PMF Y ↦
          ∑ i : Fin n, (p i).toReal * pmfShannonEntropyReal (V i) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul (continuous_pmfShannonEntropyReal.comp (continuous_apply i))
      exact (h1.sub h2).div_const _
    have hclosed : IsClosed (Φ ⁻¹' Set.Iic (simplexSetCapacity A)) := isClosed_Iic.preimage hΦ_cont
    have hsub : Set.pi Set.univ (fun _ : Fin n ↦ A) ⊆ Φ ⁻¹' Set.Iic (simplexSetCapacity A) :=
      fun V hV ↦ channelMutualInfo_le_simplexSetCapacity p V fun i ↦ hV i (Set.mem_univ i)
    have hclos_sub : closure (Set.pi Set.univ (fun _ : Fin n ↦ A)) ⊆
        Φ ⁻¹' Set.Iic (simplexSetCapacity A) :=
      hclosed.closure_subset_iff.mpr hsub
    rw [closure_pi_set] at hclos_sub
    exact hclos_sub fun i _ ↦ hW i

private lemma sum_eq_add_sum_subtype_ne {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (i₀ : ι) (g : ι → M) :
    ∑ i : ι, g i = g i₀ + ∑ j : {j : ι // j ≠ i₀}, g j.1 := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀),
    ← Finset.sum_coe_sort (Finset.univ.erase i₀)]
  congr 1
  let esub : ↥(Finset.univ.erase i₀) ≃ {j : ι // j ≠ i₀} :=
    { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact esub.sum_comp (fun j ↦ g j.1)

private lemma card_le_of_affineIndependent_hyperplane {Y ι : Type*} [Fintype Y] [Nonempty Y]
    [Fintype ι] {f : ι → (Y → ℝ) × ℝ} (hf_ind : AffineIndependent ℝ f)
    (hf_sum : ∀ i, ∑ y : Y, (f i).1 y = 1)
    (hno_perturb : ¬ ∃ α : ι → ℝ, ∑ i, α i = 0 ∧
      ∑ i, α i • f i = ((0 : Y → ℝ), (-1 : ℝ))) :
    Fintype.card ι ≤ Fintype.card Y := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Fintype.card_eq_zero]
  have _ : Nonempty ι := hι
  obtain ⟨i₀⟩ := hι
  let L : ((Y → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ∑ y : Y, z.1 y
      map_add' := fun z₁ z₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by simp [Finset.mul_sum] }
  let V : Submodule ℝ ((Y → ℝ) × ℝ) := LinearMap.ker L
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let e₀ : (Y → ℝ) × ℝ := (Pi.single y₀ 1, 0)
  have he₀ : L e₀ = 1 := by simp [L, e₀]
  have hL_range : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨r • e₀, ?_⟩
    rw [map_smul, he₀, smul_eq_mul, mul_one]
  have hfinrank_V : Module.finrank ℝ V = Fintype.card Y := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hL_range, finrank_top, Module.finrank_self, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hrk
    change 1 + Module.finrank ℝ V = Fintype.card Y + 1 at hrk
    omega
  let v : {i : ι // i ≠ i₀} → V := fun i ↦
    ⟨f i.1 - f i₀, by
      change L (f i.1 - f i₀) = 0
      rw [map_sub]
      change (∑ y : Y, (f i.1).1 y) - (∑ y : Y, (f i₀).1 y) = 0
      rw [hf_sum i.1, hf_sum i₀, sub_self]⟩
  have hv_li : LinearIndependent ℝ v :=
    LinearIndependent.of_comp V.subtype
      ((affineIndependent_iff_linearIndependent_vsub ℝ f i₀).mp hf_ind)
  have hcard_sub : Fintype.card {i : ι // i ≠ i₀} ≤ Fintype.card Y :=
    hv_li.fintype_card_le_finrank.trans_eq hfinrank_V
  have hcard_eq_succ : Fintype.card {i : ι // i ≠ i₀} + 1 = Fintype.card ι := by
    rw [Fintype.card_subtype_compl (fun i : ι ↦ i = i₀), Fintype.card_subtype_eq i₀,
      Nat.sub_add_cancel Fintype.card_pos]
  by_contra! hgt
  have hcard_eq : Fintype.card {i : ι // i ≠ i₀} = Module.finrank ℝ V := by
    rw [hfinrank_V]
    omega
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv_li.span_eq_top_of_card_eq_finrank' hcard_eq
  let d : (Y → ℝ) × ℝ := (0, -1)
  have hd_mem : d ∈ V := by simp [V, L, d]
  have hd_span : (⟨d, hd_mem⟩ : V) ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hd_span
  have hc_val : ∑ i : {i : ι // i ≠ i₀}, c i • (f i.1 - f i₀) = d := by
    have hsub := congrArg Subtype.val hc
    simpa [v] using hsub
  let α : ι → ℝ := fun i ↦ if hi : i = i₀ then -∑ j : {j : ι // j ≠ i₀}, c j else c ⟨i, hi⟩
  have hα0 : α i₀ = -∑ j : {j : ι // j ≠ i₀}, c j := by simp [α]
  have hα_ne : ∀ j : {j : ι // j ≠ i₀}, α j.1 = c j := fun j ↦ by simp [α, j.2]
  have hα_sum : ∑ i : ι, α i = 0 := by
    rw [sum_eq_add_sum_subtype_ne i₀ α, hα0]
    simp [hα_ne]
  have hα_f : ∑ i : ι, α i • f i = d := by
    rw [sum_eq_add_sum_subtype_ne i₀ (fun i ↦ α i • f i), hα0]
    have hrest : (∑ j : {j : ι // j ≠ i₀}, α j.1 • f j.1) =
        ∑ j : {j : ι // j ≠ i₀}, c j • f j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hα_ne j]
    rw [hrest, neg_smul, Finset.sum_smul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    simpa only [smul_sub] using hc_val
  exact hno_perturb ⟨α, hα_sum, hα_f⟩

private lemma channelMutualInfo_of_pos_convex_comb {Y ι : Type*} [Fintype Y] [Fintype ι]
    (q : ι → PMF Y) (w : ι → ℝ) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    let n : ℕ := Fintype.card ι
    let e := Fintype.equivFin ι
    let p : PMF (Fin n) := PMF.ofFintype (fun k ↦ ENNReal.ofReal (w (e.symm k))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hw_pos _).le, Equiv.sum_comp e.symm w,
        hw_sum, ENNReal.ofReal_one])
    let z : (Y → ℝ) × ℝ := ∑ i : ι, w i • (fun y ↦ (q i y).toReal, pmfShannonEntropyReal (q i))
    channelMutualInfo p (fun k ↦ q (e.symm k)) =
      ((∑ y : Y, Real.negMulLog (z.1 y)) - z.2) / Real.log 2 := by
  intro n e p z
  have hp_toReal : ∀ k : Fin n, (p k).toReal = w (e.symm k) := fun k ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_pos _).le]
  have hout_eq : ∀ y : Y, (channelOutputPMF p (fun k ↦ q (e.symm k)) y).toReal = z.1 y :=
    fun y ↦ by
      rw [toReal_channelOutputPMF_apply]
      simp_rw [hp_toReal]
      rw [e.symm.sum_comp (fun i ↦ w i * (q i y).toReal)]
      simp [z, Prod.fst_sum, Finset.sum_apply]
  have hcond_eq :
      (∑ k : Fin n, (p k).toReal * pmfShannonEntropyReal (q (e.symm k))) = z.2 := by
    simp_rw [hp_toReal]
    rw [e.symm.sum_comp (fun i ↦ w i * pmfShannonEntropyReal (q i))]
    simp [z, Prod.snd_sum]
  rw [channelMutualInfo_def, pmfShannonEntropyReal_def]
  simp_rw [hout_eq, hcond_eq]

/-- **Carathéodory support reduction theorem**: for any nonempty compact subset
`A : Set (PMF Y)` on a nonempty finite output alphabet `Y`, there exists a nonempty finite subset
`T : Finset (PMF Y)` with `(T : Set (PMF Y)) ⊆ A`, `T.card ≤ Fintype.card Y`, and
`simplexSetCapacity (T : Set (PMF Y)) = simplexSetCapacity A`. -/
theorem exists_finset_subset_card_le_simplexSetCapacity_eq {Y : Type*} [Fintype Y] [Nonempty Y]
    {A : Set (PMF Y)} (hA_comp : IsCompact A) (hA_ne : A.Nonempty) :
    ∃ T : Finset (PMF Y), (T : Set (PMF Y)) ⊆ A ∧ T.Nonempty ∧
      T.card ≤ Fintype.card Y ∧ simplexSetCapacity (T : Set (PMF Y)) = simplexSetCapacity A := by
  classical
  let ψ : PMF Y → (Y → ℝ) × ℝ := fun q ↦ (fun y ↦ (q y).toReal, pmfShannonEntropyReal q)
  have hψ_cont : Continuous ψ := by
    refine Continuous.prodMk (continuous_pi fun y ↦ continuous_toReal_pmf_apply y)
      continuous_pmfShannonEntropyReal
  let S : Set ((Y → ℝ) × ℝ) := ψ '' A
  have hS_comp : IsCompact S := hA_comp.image hψ_cont
  have hS_ne : S.Nonempty := hA_ne.image ψ
  let K : Set ((Y → ℝ) × ℝ) := convexHull ℝ S
  have hK_comp : IsCompact K := hS_comp.convexHull
  have hK_ne : K.Nonempty := hS_ne.convexHull
  let Φ : (Y → ℝ) × ℝ → ℝ := fun z ↦ ((∑ y : Y, Real.negMulLog (z.1 y)) - z.2) / Real.log 2
  have hΦ_cont : Continuous Φ := by
    dsimp [Φ]
    fun_prop
  have hΦ_ψ : ∀ q : PMF Y, Φ (ψ q) = 0 := fun q ↦ by
    simp [Φ, ψ, pmfShannonEntropyReal_def]
  obtain ⟨z_star, hz_star_mem, hz_star_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne hΦ_cont.continuousOn
  have hz_star_le : Φ z_star ≤ simplexSetCapacity A := by
    obtain ⟨ι, _, f, w, hf_range, _, hw_pos, hw_sum, hw_z⟩ :=
      eq_pos_convex_span_of_mem_convexHull hz_star_mem
    have hq_ex : ∀ i : ι, ∃ q ∈ A, ψ q = f i := fun i ↦ hf_range (Set.mem_range_self i)
    choose q hqA hqf using hq_ex
    have hz_eq : (∑ i : ι, w i • ψ (q i)) = z_star := by
      simp_rw [hqf]
      exact hw_z
    have hmi := channelMutualInfo_of_pos_convex_comb q w hw_pos hw_sum
    dsimp only at hmi
    rw [hz_eq] at hmi
    change _ = Φ z_star at hmi
    exact hmi ▸ channelMutualInfo_le_simplexSetCapacity _ _ fun k ↦ hqA _
  have hcap_le_z_star : simplexSetCapacity A ≤ Φ z_star := by
    rw [simplexSetCapacity_def]
    refine csSup_le (simplexSetCapacity_set_nonempty hA_ne) ?_
    rintro r ⟨n, p, W, hW, rfl⟩
    let z : (Y → ℝ) × ℝ := ∑ i : Fin n, (p i).toReal • ψ (W i)
    have hz_mem : z ∈ K := (convex_convexHull ℝ S).sum_mem
      (fun _ _ ↦ ENNReal.toReal_nonneg) p.sum_toReal_eq_one
      fun i _ ↦ subset_convexHull ℝ S ⟨W i, hW i, rfl⟩
    have hz_eq : Φ z = channelMutualInfo p W := by
      have hz1 : ∀ y : Y, z.1 y = (channelOutputPMF p W y).toReal := fun y ↦ by
        rw [toReal_channelOutputPMF_apply]
        simp [z, ψ, Prod.fst_sum, Finset.sum_apply]
      have hz2 : z.2 = ∑ i : Fin n, (p i).toReal * pmfShannonEntropyReal (W i) := by
        simp [z, ψ, Prod.snd_sum]
      rw [channelMutualInfo_def, pmfShannonEntropyReal_def, ← hz2]
      simp_rw [← hz1]
      rfl
    exact hz_eq ▸ hz_star_max hz_mem
  have hcap_eq : Φ z_star = simplexSetCapacity A := le_antisymm hz_star_le hcap_le_z_star
  obtain ⟨ι, _, f, w, hf_range, hf_ind, hw_pos, hw_sum, hw_z⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz_star_mem
  have hf_sum : ∀ i : ι, ∑ y : Y, (f i).1 y = 1 := fun i ↦ by
    obtain ⟨q, _, hq⟩ := hf_range (Set.mem_range_self i)
    rw [← hq]
    exact q.sum_toReal_eq_one
  have hno_perturb : ¬ ∃ α : ι → ℝ, ∑ i, α i = 0 ∧
      ∑ i, α i • f i = ((0 : Y → ℝ), (-1 : ℝ)) := by
    rintro ⟨α, hα_sum, hα_f⟩
    have hι_ne : Nonempty ι := by
      by_contra! h
      simp at hw_sum
    let M : ℝ := 1 + ∑ i : ι, |α i|
    have hM_pos : 0 < M := by positivity
    let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
    have hw_min_pos : 0 < w_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw_pos i
    let t : ℝ := w_min / M
    have ht_pos : 0 < t := div_pos hw_min_pos hM_pos
    let w' : ι → ℝ := fun i ↦ w i + t * α i
    have hw'_nn : ∀ i : ι, 0 ≤ w' i := fun i ↦ by
      have hα_le : |α i| ≤ M := by
        have h1 : |α i| ≤ ∑ j : ι, |α j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (α j)) (Finset.mem_univ i)
        linarith
      have hta : t * |α i| ≤ w_min := by
        calc t * |α i|
            = w_min * (|α i| / M) := by dsimp [t]; ring
          _ ≤ w_min * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hM_pos).mpr hα_le) hw_min_pos.le
          _ = w_min := mul_one w_min
      have hw_le : w_min ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
      have hneg : -|α i| ≤ α i := neg_abs_le (α i)
      dsimp [w']
      nlinarith
    have hw'_sum : ∑ i : ι, w' i = 1 := by
      simp_rw [w', Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hα_sum, mul_zero, add_zero]
    let z' : (Y → ℝ) × ℝ := ∑ i : ι, w' i • f i
    have hz'_mem : z' ∈ K := (convex_convexHull ℝ S).sum_mem
      (fun i _ ↦ hw'_nn i) hw'_sum fun i _ ↦ subset_convexHull ℝ S (hf_range (Set.mem_range_self i))
    have hz'_eq : z' = (z_star.1, z_star.2 - t) := by
      have hsum : z' = (∑ i : ι, w i • f i) + t • ∑ i : ι, α i • f i := by
        dsimp only [z', w']
        simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [hsum, hw_z, hα_f]
      ext <;> simp [sub_eq_add_neg]
    have hΦ_gt : Φ z_star < Φ z' := by
      rw [hz'_eq]
      dsimp [Φ]
      exact div_lt_div_of_pos_right (sub_lt_sub_left (sub_lt_self z_star.2 ht_pos) _) log_two_pos
    exact hΦ_gt.not_ge (hz_star_max hz'_mem)
  have hcard_le : Fintype.card ι ≤ Fintype.card Y :=
    card_le_of_affineIndependent_hyperplane hf_ind hf_sum hno_perturb
  have hq_ex : ∀ i : ι, ∃ q ∈ A, ψ q = f i := fun i ↦ hf_range (Set.mem_range_self i)
  choose q hqA hqf using hq_ex
  let T : Finset (PMF Y) := Finset.univ.image q
  have hT_sub : (T : Set (PMF Y)) ⊆ A := by
    intro r hr
    rw [Finset.mem_coe, Finset.mem_image] at hr
    obtain ⟨i, _, rfl⟩ := hr
    exact hqA i
  have hι_ne : Nonempty ι := by
    by_contra! h
    simp at hw_sum
  have hT_ne : T.Nonempty := Finset.univ_nonempty.image q
  have hT_card : T.card ≤ Fintype.card Y := Finset.card_image_le.trans (by simpa using hcard_le)
  refine ⟨T, hT_sub, hT_ne, hT_card, le_antisymm (simplexSetCapacity_mono hT_sub) ?_⟩
  have hz_eq : (∑ i : ι, w i • ψ (q i)) = z_star := by
    simp_rw [hqf]
    exact hw_z
  have hmi := channelMutualInfo_of_pos_convex_comb q w hw_pos hw_sum
  dsimp only at hmi
  rw [hz_eq] at hmi
  change _ = Φ z_star at hmi
  rw [hcap_eq] at hmi
  exact hmi ▸ channelMutualInfo_le_simplexSetCapacity _ _ fun k ↦
    Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ _))

/-- Continuous-image corollary of Carathéodory support reduction: for any continuous map
`f : M → PMF Y` from a topological space `M` into `PMF Y` (`[Fintype Y] [Nonempty Y]`) and any
nonempty compact subset `R : Set M`, there exists a nonempty finite subset `T : Finset (PMF Y)`
with `(T : Set (PMF Y)) ⊆ f '' R`, `T.card ≤ Fintype.card Y`, and
`simplexSetCapacity (T : Set (PMF Y)) = simplexSetCapacity (f '' R)`. -/
theorem exists_finset_subset_card_le_image_simplexSetCapacity_eq {M Y : Type*}
    [TopologicalSpace M] [Fintype Y] [Nonempty Y] {f : M → PMF Y} (hf : Continuous f)
    {R : Set M} (hR_comp : IsCompact R) (hR_ne : R.Nonempty) :
    ∃ T : Finset (PMF Y), (T : Set (PMF Y)) ⊆ f '' R ∧ T.Nonempty ∧
      T.card ≤ Fintype.card Y ∧ simplexSetCapacity (T : Set (PMF Y)) = simplexSetCapacity (f '' R)
    :=
  exists_finset_subset_card_le_simplexSetCapacity_eq (hR_comp.image hf) (hR_ne.image f)

end CaratheodoryReduction

/-! ### Metric characterizations of zero and full simplex set capacity -/

section MetricProperties

/-- `simplexSetCapacity A = 0` if and only if `A` is a subsingleton (empty or a singleton). -/
theorem simplexSetCapacity_eq_zero_iff {Y : Type*} [Fintype Y] (A : Set (PMF Y)) :
    simplexSetCapacity A = 0 ↔ A.Subsingleton := by
  refine ⟨fun h0 q₁ hq₁ q₂ hq₂ ↦ ?_, fun hA ↦ ?_⟩
  · let W : Fin 2 → PMF Y := ![q₁, q₂]
    have hW : ∀ i : Fin 2, W i ∈ A := fun i ↦ by fin_cases i <;> assumption
    let p : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
    have hle : channelMutualInfo p W ≤ 0 := h0 ▸ channelMutualInfo_le_simplexSetCapacity p W hW
    have hmi0 : channelMutualInfo p W = 0 := le_antisymm hle (channelMutualInfo_nonneg p W)
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by
      ext
      norm_num
    have hout : channelOutputPMF p W = q₁.mix hhalf q₂ := by
      ext y
      rw [channelOutputPMF_apply_fintype, Fin.sum_univ_two, PMF.mix_apply]
      simp [p, W]
    have hcond : (∑ i : Fin 2, (p i).toReal * pmfShannonEntropyReal (W i)) =
        (2⁻¹ : ℝ) * pmfShannonEntropyReal q₁ + (2⁻¹ : ℝ) * pmfShannonEntropyReal q₂ := by
      rw [Fin.sum_univ_two]
      simp [p, W]
    rw [channelMutualInfo_def, hout, hcond, div_eq_zero_iff] at hmi0
    have hnum : pmfShannonEntropyReal (q₁.mix hhalf q₂) -
        ((2⁻¹ : ℝ) * pmfShannonEntropyReal q₁ + (2⁻¹ : ℝ) * pmfShannonEntropyReal q₂) = 0 :=
      hmi0.resolve_right log_two_pos.ne'
    exact (add_mul_pmfShannonEntropyReal_eq_mix_iff (by norm_num) (by norm_num) hhalf q₁ q₂).mp
      (sub_eq_zero.mp hnum).symm
  · refine le_antisymm ?_ (simplexSetCapacity_nonneg A)
    rcases A.eq_empty_or_nonempty with rfl | hA_ne
    · rw [simplexSetCapacity_empty]
    · rw [simplexSetCapacity_def]
      refine csSup_le (simplexSetCapacity_set_nonempty hA_ne) ?_
      rintro r ⟨n, p, W, hW, rfl⟩
      obtain ⟨i₀, _⟩ := p.support_nonempty
      have hconst : W = (fun _ : Unit ↦ W i₀) ∘ (fun _ : Fin n ↦ ()) := by
        ext i y
        rw [Function.comp_apply, hA (hW i) (hW i₀)]
      rw [hconst, channelMutualInfo_comp_left, channelMutualInfo_eq_zero_of_subsingleton_left]

/-- For a nonempty subset `A : Set (PMF Y)` on a nonempty finite output alphabet `Y`,
`simplexSetCapacity A = Real.logb 2 (Fintype.card Y)` if and only if every Dirac point mass
`PMF.pure y` lies in `closure A`. (The nonemptiness hypothesis `hA` rules out Lean's totalized
`sSup ∅ = 0` coinciding with `Real.logb 2 1 = 0` when `Fintype.card Y = 1`.) -/
theorem simplexSetCapacity_eq_logb_card_iff_closure {Y : Type*} [Fintype Y] [Nonempty Y]
    {A : Set (PMF Y)} (hA : A.Nonempty) :
    simplexSetCapacity A = Real.logb 2 (Fintype.card Y) ↔ ∀ y : Y, PMF.pure y ∈ closure A := by
  classical
  refine ⟨fun hcap y ↦ ?_, fun hpure ↦ ?_⟩
  · let K : Set (PMF Y) := closure A
    have hK_comp : IsCompact K := isClosed_closure.isCompact
    have hK_ne : K.Nonempty := hA.mono subset_closure
    obtain ⟨T, hTK, hT_ne, _, hT_cap⟩ :=
      exists_finset_subset_card_le_simplexSetCapacity_eq hK_comp hK_ne
    have _ : Nonempty ↥(T : Set (PMF Y)) := hT_ne.to_subtype
    obtain ⟨p₀, hp₀⟩ := optimalInputSet_nonempty (Subtype.val : ↥(T : Set (PMF Y)) → PMF Y)
    rw [mem_optimalInputSet_iff, ← simplexSetCapacity_eq_infoCapacity (T : Set (PMF Y)),
      hT_cap, simplexSetCapacity_closure, hcap] at hp₀
    let n : ℕ := Fintype.card ↥(T : Set (PMF Y))
    let e := Fintype.equivFin ↥(T : Set (PMF Y))
    let u : PMF (Fin n) := p₀.map e
    let W : Fin n → PMF Y := fun i ↦ (e.symm i).1
    have hW_mem : ∀ i : Fin n, W i ∈ K := fun i ↦ hTK (e.symm i).2
    have hsub_eq : (Subtype.val : ↥(T : Set (PMF Y)) → PMF Y) = W ∘ e := by
      ext a z
      simp [W]
    have hu_mi : channelMutualInfo u W = Real.logb 2 (Fintype.card Y) := by
      rw [← hp₀, hsub_eq, channelMutualInfo_comp_left]
    have hdiff : pmfShannonEntropyReal (channelOutputPMF u W) -
        ∑ i : Fin n, (u i).toReal * pmfShannonEntropyReal (W i) =
        Real.log (Fintype.card Y) := by
      rw [channelMutualInfo_def, Real.logb] at hu_mi
      exact (div_left_inj₀ log_two_pos.ne').mp hu_mi
    have hout_le : pmfShannonEntropyReal (channelOutputPMF u W) ≤ Real.log (Fintype.card Y) :=
      pmfShannonEntropyReal_le_log_card (channelOutputPMF u W)
    have hcond_nn : 0 ≤ ∑ i : Fin n, (u i).toReal * pmfShannonEntropyReal (W i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)
    have hout_eq : pmfShannonEntropyReal (channelOutputPMF u W) = Real.log (Fintype.card Y) := by
      linarith
    have hcond_eq : (∑ i : Fin n, (u i).toReal * pmfShannonEntropyReal (W i)) = 0 := by
      linarith
    have hout_unif : channelOutputPMF u W = PMF.uniformFintype Y :=
      (pmfShannonEntropyReal_eq_log_card_iff (channelOutputPMF u W)).mp hout_eq
    have hy_pos : 0 < (channelOutputPMF u W y).toReal := by
      rw [hout_unif, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [toReal_channelOutputPMF_apply] at hy_pos
    have hex_i : ∃ i ∈ Finset.univ, 0 < (u i).toReal * (W i y).toReal := by
      by_contra! hle
      have hsum_le : (∑ i : Fin n, (u i).toReal * (W i y).toReal) ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ hle i hi
      linarith
    obtain ⟨i, _, hi_pos⟩ := hex_i
    have hui_pos : 0 < (u i).toReal := by
      by_contra! hle
      have hui0 : (u i).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      simp [hui0] at hi_pos
    have hWiy_pos : 0 < (W i y).toReal := by
      by_contra! hle
      have hWiy0 : (W i y).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      simp [hWiy0] at hi_pos
    have hterm0 : (u i).toReal * pmfShannonEntropyReal (W i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)).mp hcond_eq
        i (Finset.mem_univ i)
    have hWi_ent0 : pmfShannonEntropyReal (W i) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hui_pos.ne'
    obtain ⟨y', hy'⟩ := (pmfShannonEntropyReal_eq_zero_iff (W i)).mp hWi_ent0
    have hy_eq : y = y' := by
      by_contra hne
      have hzero : (W i y).toReal = 0 := by
        rw [hy', PMF.pure_apply_of_ne y' y hne, ENNReal.toReal_zero]
      linarith
    rw [hy_eq, ← hy']
    exact hW_mem i
  · refine le_antisymm (simplexSetCapacity_le_logb_card A) ?_
    rw [← simplexSetCapacity_closure]
    let n : ℕ := Fintype.card Y
    let e := Fintype.equivFin Y
    let W : Fin n → PMF Y := fun i ↦ PMF.pure (e.symm i)
    let p : PMF (Fin n) := PMF.uniformFintype (Fin n)
    have hW : ∀ i : Fin n, W i ∈ closure A := fun i ↦ hpure (e.symm i)
    have hout : channelOutputPMF p W = PMF.uniformFintype Y := by
      ext y
      rw [channelOutputPMF_apply_fintype, Finset.sum_eq_single (e y)]
      · simp [p, W, n]
      · intro i _ hi
        have hne : y ≠ e.symm i := fun h ↦ hi (by simp [h])
        simp [W, PMF.pure_apply_of_ne (e.symm i) y hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hcond : (∑ i : Fin n, (p i).toReal * pmfShannonEntropyReal (W i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [W]
    have hmi : channelMutualInfo p W = Real.logb 2 (Fintype.card Y) := by
      rw [channelMutualInfo_def, hout, hcond, sub_zero,
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Y)).mpr rfl, Real.logb]
    exact hmi ▸ channelMutualInfo_le_simplexSetCapacity p W hW

/-- For a nonempty compact subset `A : Set (PMF Y)` on a nonempty finite output alphabet `Y`,
`simplexSetCapacity A = Real.logb 2 (Fintype.card Y)` if and only if every Dirac point mass
`PMF.pure y` belongs to `A`. -/
theorem simplexSetCapacity_eq_logb_card_iff_of_isCompact {Y : Type*} [Fintype Y] [Nonempty Y]
    {A : Set (PMF Y)} (hA_comp : IsCompact A) (hA : A.Nonempty) :
    simplexSetCapacity A = Real.logb 2 (Fintype.card Y) ↔ ∀ y : Y, PMF.pure y ∈ A := by
  rw [simplexSetCapacity_eq_logb_card_iff_closure hA, hA_comp.isClosed.closure_eq]

/-- Nontrivial-alphabet version of `simplexSetCapacity_eq_logb_card_iff_closure` without a
nonemptiness assumption on `A` (since `0 < Real.logb 2 (Fintype.card Y)` when `Nontrivial Y`). -/
theorem simplexSetCapacity_eq_logb_card_iff_closure_of_nontrivial {Y : Type*} [Fintype Y]
    [Nontrivial Y] (A : Set (PMF Y)) :
    simplexSetCapacity A = Real.logb 2 (Fintype.card Y) ↔ ∀ y : Y, PMF.pure y ∈ closure A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [simplexSetCapacity_empty, closure_empty]
    have hcard : (1 : ℝ) < Fintype.card Y := Nat.one_lt_cast.mpr Fintype.one_lt_card
    have hpos : 0 < Real.logb 2 (Fintype.card Y) := Real.logb_pos (by norm_num) hcard
    obtain ⟨y⟩ := ‹Nontrivial Y›.to_nonempty
    refine ⟨fun h ↦ False.elim (hpos.ne h), fun h ↦ False.elim (h y)⟩
  · exact simplexSetCapacity_eq_logb_card_iff_closure hA

/-- Nontrivial-alphabet compact version of `simplexSetCapacity_eq_logb_card_iff_of_isCompact`
without a nonemptiness assumption on `A`. -/
theorem simplexSetCapacity_eq_logb_card_iff_of_isCompact_of_nontrivial {Y : Type*} [Fintype Y]
    [Nontrivial Y] {A : Set (PMF Y)} (hA_comp : IsCompact A) :
    simplexSetCapacity A = Real.logb 2 (Fintype.card Y) ↔ ∀ y : Y, PMF.pure y ∈ A := by
  rw [simplexSetCapacity_eq_logb_card_iff_closure_of_nontrivial A, hA_comp.isClosed.closure_eq]

end MetricProperties

/-! ### Information radius, information diameter, and Topsøe minimax equality -/

section InfoRadiusAndDiameter

private lemma discreteKL_sum_nonneg {Y : Type*} [Fintype Y] {u v : Y → ℝ} (hu : ∀ y, 0 ≤ u y)
    (hv : ∀ y, 0 ≤ v y) (hu1 : ∑ y, u y = 1) (hv1 : ∑ y, v y = 1)
    (hsupp : ∀ y, v y = 0 → u y = 0) :
    0 ≤ ∑ y : Y, u y * Real.log (u y / v y) := by
  have hterm : ∀ y : Y, u y - v y ≤ u y * Real.log (u y / v y) := fun y ↦ by
    by_cases huy : u y = 0
    · simp [huy, hv y]
    · have hu_pos : 0 < u y := lt_of_le_of_ne (hu y) (Ne.symm huy)
      have hvy : v y ≠ 0 := mt (hsupp y) huy
      have hv_pos : 0 < v y := lt_of_le_of_ne (hv y) (Ne.symm hvy)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
      rw [show Real.log (v y / u y) = -Real.log (u y / v y) by rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
      have hdiv : u y * (v y / u y - 1) = v y - u y := by field_simp [hu_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hterm y
  rw [Finset.sum_sub_distrib, hu1, hv1, sub_self] at hsum
  exact hsum

private lemma mul_channelMutualInfo_mix_eq {Y α : Type*} [Fintype Y] [Fintype α]
    (p₁ p₀ : PMF α) (W : DiscreteChannel α Y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ht_nn : (Real.toNNReal (1 - t)) + (Real.toNNReal t) = 1) :
    Real.log 2 * channelMutualInfo (p₁.mix ht_nn p₀) W =
      (1 - t) * (Real.log 2 * channelMutualInfo p₁ W) +
      t * (Real.log 2 * channelMutualInfo p₀ W) +
      (1 - t) * (∑ y : Y, (channelOutputPMF p₁ W y).toReal *
        Real.log ((channelOutputPMF p₁ W y).toReal /
          (channelOutputPMF (p₁.mix ht_nn p₀) W y).toReal)) +
      t * (∑ y : Y, (channelOutputPMF p₀ W y).toReal *
        Real.log ((channelOutputPMF p₀ W y).toReal /
          (channelOutputPMF (p₁.mix ht_nn p₀) W y).toReal)) := by
  let q₁ := channelOutputPMF p₁ W
  let q₀ := channelOutputPMF p₀ W
  let qt := channelOutputPMF (p₁.mix ht_nn p₀) W
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hqt_eq : ∀ y : Y, (qt y).toReal = (1 - t) * (q₁ y).toReal + t * (q₀ y).toReal := fun y ↦ by
    change (channelOutputPMF (p₁.mix ht_nn p₀) W y).toReal = _
    rw [channelOutputPMF_mix_left, PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (q₁.apply_ne_top y))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (q₀.apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      Real.coe_toNNReal _ h1t_pos.le, Real.coe_toNNReal _ ht0.le]
  have hout_id : pmfShannonEntropyReal qt =
      (1 - t) * pmfShannonEntropyReal q₁ + t * pmfShannonEntropyReal q₀ +
      (1 - t) * (∑ y : Y, (q₁ y).toReal * Real.log ((q₁ y).toReal / (qt y).toReal)) +
      t * (∑ y : Y, (q₀ y).toReal * Real.log ((q₀ y).toReal / (qt y).toReal)) := by
    simp_rw [pmfShannonEntropyReal_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hq₁ : q₁ y = 0 <;> by_cases hq₀ : q₀ y = 0
    · have hqt0 : (qt y).toReal = 0 := by simp [hqt_eq y, hq₁, hq₀]
      simp [hq₁, hq₀, hqt0]
    · have hq₀_pos : 0 < (q₀ y).toReal := ENNReal.toReal_pos hq₀ (q₀.apply_ne_top y)
      have hqt_pos : 0 < (qt y).toReal := by
        rw [hqt_eq y, hq₁, ENNReal.toReal_zero, mul_zero, zero_add]
        exact mul_pos ht0 hq₀_pos
      have hlog : Real.log ((q₀ y).toReal / (qt y).toReal) =
          Real.log (q₀ y).toReal - Real.log (qt y).toReal :=
        Real.log_div hq₀_pos.ne' hqt_pos.ne'
      have hqt_val : (qt y).toReal = t * (q₀ y).toReal := by simp [hqt_eq y, hq₁]
      rw [hlog, hqt_val]
      simp [hq₁, Real.negMulLog]
      ring
    · have hq₁_pos : 0 < (q₁ y).toReal := ENNReal.toReal_pos hq₁ (q₁.apply_ne_top y)
      have hqt_pos : 0 < (qt y).toReal := by
        rw [hqt_eq y, hq₀, ENNReal.toReal_zero, mul_zero, add_zero]
        exact mul_pos h1t_pos hq₁_pos
      have hlog : Real.log ((q₁ y).toReal / (qt y).toReal) =
          Real.log (q₁ y).toReal - Real.log (qt y).toReal :=
        Real.log_div hq₁_pos.ne' hqt_pos.ne'
      have hqt_val : (qt y).toReal = (1 - t) * (q₁ y).toReal := by simp [hqt_eq y, hq₀]
      rw [hlog, hqt_val]
      simp [hq₀, Real.negMulLog]
      ring
    · have hq₁_pos : 0 < (q₁ y).toReal := ENNReal.toReal_pos hq₁ (q₁.apply_ne_top y)
      have hq₀_pos : 0 < (q₀ y).toReal := ENNReal.toReal_pos hq₀ (q₀.apply_ne_top y)
      have hqt_pos : 0 < (qt y).toReal := by rw [hqt_eq y]; positivity
      have hlog₁ : Real.log ((q₁ y).toReal / (qt y).toReal) =
          Real.log (q₁ y).toReal - Real.log (qt y).toReal :=
        Real.log_div hq₁_pos.ne' hqt_pos.ne'
      have hlog₀ : Real.log ((q₀ y).toReal / (qt y).toReal) =
          Real.log (q₀ y).toReal - Real.log (qt y).toReal :=
        Real.log_div hq₀_pos.ne' hqt_pos.ne'
      simp only [Real.negMulLog, hlog₁, hlog₀]
      rw [hqt_eq y]
      ring
  have hcond_id : (∑ x : α, ((p₁.mix ht_nn p₀) x).toReal * pmfShannonEntropyReal (W x)) =
      (1 - t) * (∑ x : α, (p₁ x).toReal * pmfShannonEntropyReal (W x)) +
      t * (∑ x : α, (p₀ x).toReal * pmfShannonEntropyReal (W x)) := by
    have hterm : ∀ x : α, ((p₁.mix ht_nn p₀) x).toReal * pmfShannonEntropyReal (W x) =
        (1 - t) * ((p₁ x).toReal * pmfShannonEntropyReal (W x)) +
        t * ((p₀ x).toReal * pmfShannonEntropyReal (W x)) := fun x ↦ by
      rw [PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top x))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₀.apply_ne_top x)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        Real.coe_toNNReal _ h1t_pos.le, Real.coe_toNNReal _ ht0.le]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [channelMutualInfo_def, mul_div_cancel₀ _ log_two_pos.ne',
    channelMutualInfo_def, mul_div_cancel₀ _ log_two_pos.ne',
    channelMutualInfo_def, mul_div_cancel₀ _ log_two_pos.ne']
  change pmfShannonEntropyReal qt -
      (∑ x : α, ((p₁.mix ht_nn p₀) x).toReal * pmfShannonEntropyReal (W x)) =
    (1 - t) * (pmfShannonEntropyReal q₁ -
      ∑ x : α, (p₁ x).toReal * pmfShannonEntropyReal (W x)) +
    t * (pmfShannonEntropyReal q₀ -
      ∑ x : α, (p₀ x).toReal * pmfShannonEntropyReal (W x)) +
    (1 - t) * (∑ y : Y, (q₁ y).toReal * Real.log ((q₁ y).toReal / (qt y).toReal)) +
    t * (∑ y : Y, (q₀ y).toReal * Real.log ((q₀ y).toReal / (qt y).toReal))
  rw [hout_id, hcond_id]
  ring

variable {Y : Type*} [MeasurableSpace Y]

/-- Kullback–Leibler information radius
$R(A) = \inf_{q \in \mathrm{PMF}\,Y} \sup_{p \in A} D(p \Vert q) \in [0, \infty]$ of a subset
`A : Set (PMF Y)`. -/
def simplexInfoRadius (A : Set (PMF Y)) : ℝ≥0∞ :=
  ⨅ q : PMF Y, ⨆ p : ↥A, klDiv p.1.toMeasure q.toMeasure

/-- Definitional unfolding of `simplexInfoRadius`. -/
lemma simplexInfoRadius_def (A : Set (PMF Y)) :
    simplexInfoRadius A = ⨅ q : PMF Y, ⨆ p : ↥A, klDiv p.1.toMeasure q.toMeasure := rfl

/-- Kullback–Leibler information diameter
$\mathrm{diam}_{\mathrm{KL}}(A) = \sup_{p, p' \in A} D(p \Vert p') \in [0, \infty]$ of a subset
`A : Set (PMF Y)`. -/
def simplexInfoDiameter (A : Set (PMF Y)) : ℝ≥0∞ :=
  ⨆ p : ↥A, ⨆ p' : ↥A, klDiv p.1.toMeasure p'.1.toMeasure

/-- Definitional unfolding of `simplexInfoDiameter`. -/
lemma simplexInfoDiameter_def (A : Set (PMF Y)) :
    simplexInfoDiameter A = ⨆ p : ↥A, ⨆ p' : ↥A, klDiv p.1.toMeasure p'.1.toMeasure := rfl

private lemma support_subset_of_klDiv_ne_top [MeasurableSingletonClass Y] {r q : PMF Y}
    (hkl : klDiv r.toMeasure q.toMeasure ≠ ⊤) : r.support ⊆ q.support := by
  intro y hyr
  by_contra hyq
  have hnot_ac : ¬ r.toMeasure ≪ q.toMeasure := by
    intro hac
    have hq0 : q.toMeasure {y} = 0 := by
      rw [q.toMeasure_apply_singleton y (measurableSet_singleton y),
        (q.apply_eq_zero_iff y).mpr hyq]
    have hr0 := hac hq0
    rw [r.toMeasure_apply_singleton y (measurableSet_singleton y)] at hr0
    exact hyr hr0
  exact hkl (klDiv_of_not_ac hnot_ac)

private lemma klDiv_pmf_eq_ofReal_sum_of_support_subset [Fintype Y] [MeasurableSingletonClass Y]
    {r q : PMF Y} (hsub : r.support ⊆ q.support) :
    klDiv r.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ y : Y, (r y).toReal * Real.log ((r y).toReal / (q y).toReal)) := by
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv r q
  rw [pmfCrossEntropy_fintype hsub, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
  have hkl_ne_top : klDiv r.toMeasure q.toMeasure ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hce
    exact absurd hce ENNReal.ofReal_ne_top
  have hce_nn : 0 ≤ ∑ y : Y, -(r y).toReal * Real.log (q y).toReal := by
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hry : r y = 0
    · simp [hry]
    · have hqy : q y ≠ 0 := hsub ((r.mem_support_iff y).2 hry)
      have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
      have hq_le1 : (q y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y)
      nlinarith [ENNReal.toReal_nonneg (a := r y), Real.log_nonpos hq_pos.le hq_le1]
  have htoReal := congrArg ENNReal.toReal hce
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hkl_ne_top, ENNReal.toReal_ofReal hce_nn,
    ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg r)] at htoReal
  have hsum_eq : (∑ y : Y, (r y).toReal * Real.log ((r y).toReal / (q y).toReal)) =
      (∑ y : Y, -(r y).toReal * Real.log (q y).toReal) - pmfShannonEntropyReal r := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hry : r y = 0
    · simp [hry]
    · have hqy : q y ≠ 0 := hsub ((r.mem_support_iff y).2 hry)
      have hr_pos : 0 < (r y).toReal := ENNReal.toReal_pos hry (r.apply_ne_top y)
      have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hqy (q.apply_ne_top y)
      rw [Real.log_div hr_pos.ne' hq_pos.ne', Real.negMulLog]
      ring
  rw [hsum_eq, htoReal, add_sub_cancel_left, ENNReal.ofReal_toReal hkl_ne_top]

private lemma real_mul_channelMutualInfo_le_of_forall_klDiv_le [Fintype Y]
    [MeasurableSingletonClass Y] {n : ℕ} (p : PMF (Fin n)) (W : Fin n → PMF Y) (q : PMF Y)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hkl : ∀ i : Fin n, klDiv (W i).toMeasure q.toMeasure ≤ ENNReal.ofReal c) :
    Real.log 2 * channelMutualInfo p W ≤ c := by
  have hsub : ∀ i : Fin n, (W i).support ⊆ q.support := fun i ↦
    support_subset_of_klDiv_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl i))
  have hout_sub : (channelOutputPMF p W).support ⊆ q.support := by
    intro y hy
    by_contra hyq
    have hWi0 : ∀ i : Fin n, W i y = 0 := fun i ↦
      (W i).apply_eq_zero_iff y |>.mpr fun hyi ↦ hyq (hsub i hyi)
    have hout0 : channelOutputPMF p W y = 0 := by
      rw [channelOutputPMF_apply_fintype]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hWi0 i]
    exact hy hout0
  have hterm_le : ∀ i : Fin n,
      (∑ y : Y, (W i y).toReal * Real.log ((W i y).toReal / (q y).toReal)) ≤ c := fun i ↦ by
    have hle := hkl i
    rw [klDiv_pmf_eq_ofReal_sum_of_support_subset (hsub i)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hc0).mp hle
  have hweighted :
      (∑ i : Fin n, (p i).toReal *
        ∑ y : Y, (W i y).toReal * Real.log ((W i y).toReal / (q y).toReal)) ≤ c := by
    calc ∑ i : Fin n, (p i).toReal *
          ∑ y : Y, (W i y).toReal * Real.log ((W i y).toReal / (q y).toReal)
        ≤ ∑ i : Fin n, (p i).toReal * c :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm_le i) ENNReal.toReal_nonneg
      _ = c := by rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  have hid :
      (∑ i : Fin n, (p i).toReal *
        ∑ y : Y, (W i y).toReal * Real.log ((W i y).toReal / (q y).toReal)) =
      Real.log 2 * channelMutualInfo p W +
        ∑ y : Y, (channelOutputPMF p W y).toReal *
          Real.log ((channelOutputPMF p W y).toReal / (q y).toReal) := by
    have hmi_sum : Real.log 2 * channelMutualInfo p W =
        ∑ i : Fin n, ∑ y : Y,
          (p i).toReal * (W i y).toReal *
            Real.log ((W i y).toReal / (channelOutputPMF p W y).toReal) := by
      rw [channelMutualInfo_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Real.logb]
      field_simp [log_two_pos.ne']
    rw [hmi_sum]
    simp_rw [Finset.mul_sum]
    have hswap : (∑ y : Y, (channelOutputPMF p W y).toReal *
          Real.log ((channelOutputPMF p W y).toReal / (q y).toReal)) =
        ∑ i : Fin n, ∑ y : Y, (p i).toReal * (W i y).toReal *
          Real.log ((channelOutputPMF p W y).toReal / (q y).toReal) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, toReal_channelOutputPMF_apply]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    by_cases hWiy : W i y = 0
    · simp [hWiy]
    have hy_out : channelOutputPMF p W y ≠ 0 := by
      rw [channelOutputPMF_apply_fintype]
      intro h0
      have hle : p i * W i y ≤ ∑ j : Fin n, p j * W j y :=
        Finset.single_le_sum (f := fun j : Fin n ↦ p j * W j y) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)
      have hmul : p i * W i y = 0 := le_antisymm (hle.trans_eq h0) zero_le
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact hpi h1
      · exact hWiy h2
    have hy_q : q y ≠ 0 := hout_sub ((channelOutputPMF p W).mem_support_iff y |>.2 hy_out)
    have hW_pos : 0 < (W i y).toReal := ENNReal.toReal_pos hWiy ((W i).apply_ne_top y)
    have hout_pos : 0 < (channelOutputPMF p W y).toReal :=
      ENNReal.toReal_pos hy_out ((channelOutputPMF p W).apply_ne_top y)
    have hq_pos : 0 < (q y).toReal := ENNReal.toReal_pos hy_q (q.apply_ne_top y)
    rw [← mul_assoc ((p i).toReal), ← mul_add,
      ← Real.log_mul (div_pos hW_pos hout_pos).ne' (div_pos hout_pos hq_pos).ne',
      div_mul_div_cancel₀ hout_pos.ne']
  have hkl_out_nn : 0 ≤ ∑ y : Y, (channelOutputPMF p W y).toReal *
      Real.log ((channelOutputPMF p W y).toReal / (q y).toReal) :=
    discreteKL_sum_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (channelOutputPMF p W).sum_toReal_eq_one q.sum_toReal_eq_one fun y hy ↦ by
        have hq0 : q y = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hy).resolve_right (q.apply_ne_top y)
        have hout0 : channelOutputPMF p W y = 0 :=
          (channelOutputPMF p W).apply_eq_zero_iff y |>.mpr fun hmem ↦
            (q.mem_support_iff y).mp (hout_sub hmem) hq0
        simp [hout0]
  linarith

/-- Minimax weak duality:
`ENNReal.ofReal (Real.log 2 * simplexSetCapacity A) ≤ simplexInfoRadius A`. -/
theorem ofReal_mul_simplexSetCapacity_le_simplexInfoRadius [Fintype Y]
    [MeasurableSingletonClass Y] (A : Set (PMF Y)) :
    ENNReal.ofReal (Real.log 2 * simplexSetCapacity A) ≤ simplexInfoRadius A := by
  rw [simplexInfoRadius_def]
  refine le_iInf fun q ↦ ?_
  by_cases htop : (⨆ p : ↥A, klDiv p.1.toMeasure q.toMeasure) = ⊤
  · rw [htop]
    exact le_top
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [simplexSetCapacity_empty]
  · obtain ⟨c_nn, hc_eq⟩ := WithTop.ne_top_iff_exists.mp htop
    have hc_eq' : (c_nn : ℝ≥0∞) = ⨆ p : ↥A, klDiv p.1.toMeasure q.toMeasure := hc_eq
    have hc_le : ∀ p : ↥A, klDiv p.1.toMeasure q.toMeasure ≤ ENNReal.ofReal (c_nn : ℝ) := fun p ↦ by
      rw [ENNReal.ofReal_coe_nnreal, hc_eq']
      exact le_iSup (fun p' : ↥A ↦ klDiv p'.1.toMeasure q.toMeasure) p
    have hcap_le : Real.log 2 * simplexSetCapacity A ≤ (c_nn : ℝ) := by
      rw [← le_div_iff₀' log_two_pos, simplexSetCapacity_def]
      refine csSup_le (simplexSetCapacity_set_nonempty hA) ?_
      rintro _ ⟨n, p, W, hW, rfl⟩
      rw [le_div_iff₀' log_two_pos]
      exact real_mul_channelMutualInfo_le_of_forall_klDiv_le p W q c_nn.2
        fun i ↦ hc_le ⟨W i, hW i⟩
    calc ENNReal.ofReal (Real.log 2 * simplexSetCapacity A)
        ≤ ENNReal.ofReal (c_nn : ℝ) := ENNReal.ofReal_le_ofReal hcap_le
      _ = ⨆ p : ↥A, klDiv p.1.toMeasure q.toMeasure := by
        rw [ENNReal.ofReal_coe_nnreal, hc_eq']

/-- Information radius is bounded above by information diameter for any nonempty `A : Set (PMF Y)`.
-/
theorem simplexInfoRadius_le_simplexInfoDiameter_of_nonempty {A : Set (PMF Y)} (hA : A.Nonempty) :
    simplexInfoRadius A ≤ simplexInfoDiameter A := by
  obtain ⟨p₀, hp₀⟩ := hA
  rw [simplexInfoRadius_def, simplexInfoDiameter_def]
  refine iInf_le_of_le p₀ ?_
  exact iSup_le fun p ↦ le_iSup₂_of_le p ⟨p₀, hp₀⟩ le_rfl

/-- Information radius is bounded above by information diameter:
`simplexInfoRadius A ≤ simplexInfoDiameter A`. -/
theorem simplexInfoRadius_le_simplexInfoDiameter [Nonempty Y] (A : Set (PMF Y)) :
    simplexInfoRadius A ≤ simplexInfoDiameter A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hne : Nonempty (PMF Y) := ⟨PMF.pure (Classical.arbitrary Y)⟩
    rw [simplexInfoRadius_def, simplexInfoDiameter_def]
    simp
  · exact simplexInfoRadius_le_simplexInfoDiameter_of_nonempty hA

private lemma klDiv_row_le_of_isMax_channelMutualInfo [Fintype Y] [MeasurableSingletonClass Y]
    {α : Type*} [Fintype α] (p_star : PMF α) (W : DiscreteChannel α Y)
    (hmax : ∀ p : PMF α, channelMutualInfo p W ≤ channelMutualInfo p_star W) (x₀ : α) :
    klDiv (W x₀).toMeasure (channelOutputPMF p_star W).toMeasure ≤
      ENNReal.ofReal (Real.log 2 * channelMutualInfo p_star W) := by
  classical
  let q_star : PMF Y := channelOutputPMF p_star W
  let p₀ : PMF α := PMF.pure x₀
  let C : ℝ := Real.log 2 * channelMutualInfo p_star W
  have hC_nn : 0 ≤ C := mul_nonneg log_two_pos.le (channelMutualInfo_nonneg p_star W)
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_lt : ∀ n : ℕ, t n < 1 := fun n ↦ by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_lt_one_of_one_lt₀ hn
  have hbound_n : ∀ n : ℕ,
      (∑ y : Y, (W x₀ y).toReal *
        Real.log ((W x₀ y).toReal / ((1 - t n) * (q_star y).toReal + t n * (W x₀ y).toReal))) ≤ C :=
    fun n ↦ by
      have ht0 := ht_pos n
      have ht1 := ht_lt n
      have h1t_nn : 0 ≤ 1 - t n := sub_nonneg.mpr ht1.le
      have hmix_sum : Real.toNNReal (1 - t n) + Real.toNNReal (t n) = 1 := by
        ext
        simp [Real.coe_toNNReal _ h1t_nn, Real.coe_toNNReal _ ht0.le]
      let pt := p_star.mix hmix_sum p₀
      let qt := channelOutputPMF pt W
      have hqt_eq : ∀ y : Y,
          (qt y).toReal = (1 - t n) * (q_star y).toReal + t n * (W x₀ y).toReal :=
        fun y ↦ by
          change (channelOutputPMF (p_star.mix hmix_sum p₀) W y).toReal = _
          rw [channelOutputPMF_mix_left, PMF.mix_apply,
            ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (q_star.apply_ne_top y))
              (ENNReal.mul_ne_top ENNReal.coe_ne_top ((channelOutputPMF p₀ W).apply_ne_top y)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
            Real.coe_toNNReal _ h1t_nn, Real.coe_toNNReal _ ht0.le, channelOutputPMF_pure]
      have hid := mul_channelMutualInfo_mix_eq p_star p₀ W ht0 ht1 hmix_sum
      have hp₀_mi : channelMutualInfo p₀ W = 0 := channelMutualInfo_pure x₀ W
      have hpt_le : Real.log 2 * channelMutualInfo pt W ≤ C :=
        mul_le_mul_of_nonneg_left (hmax pt) log_two_pos.le
      have hsupp₁ : ∀ y : Y, qt y = 0 → q_star y = 0 := fun y hy ↦ by
        have h0 : (qt y).toReal = 0 := by simp [hy]
        rw [hqt_eq y] at h0
        have h1 : (1 - t n) * (q_star y).toReal = 0 := by
          nlinarith [ENNReal.toReal_nonneg (a := q_star y), ENNReal.toReal_nonneg (a := W x₀ y)]
        have hq0 : (q_star y).toReal = 0 := (mul_eq_zero.mp h1).resolve_left (sub_pos.mpr ht1).ne'
        exact ((ENNReal.toReal_eq_zero_iff _).mp hq0).resolve_right (q_star.apply_ne_top y)
      have hkl₁ : 0 ≤ ∑ y : Y, (q_star y).toReal * Real.log ((q_star y).toReal / (qt y).toReal) :=
        discreteKL_sum_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
          q_star.sum_toReal_eq_one qt.sum_toReal_eq_one fun y hy ↦ by
            have hy0 : qt y = 0 :=
              ((ENNReal.toReal_eq_zero_iff _).mp hy).resolve_right (qt.apply_ne_top y)
            simp [hsupp₁ y hy0]
      have ht_mul_le : t n * (∑ y : Y, (W x₀ y).toReal *
          Real.log ((W x₀ y).toReal / (qt y).toReal)) ≤ t n * C := by
        change Real.log 2 * channelMutualInfo pt W ≤ C at hpt_le
        rw [hid, hp₀_mi] at hpt_le
        simp only [p₀, mul_zero, add_zero, channelOutputPMF_pure] at hpt_le
        have h1t_kl : 0 ≤ (1 - t n) *
            ∑ y : Y, (q_star y).toReal * Real.log ((q_star y).toReal / (qt y).toReal) :=
          mul_nonneg h1t_nn hkl₁
        change (1 - t n) * C +
          (1 - t n) * (∑ y : Y, (q_star y).toReal *
            Real.log ((q_star y).toReal / (qt y).toReal)) +
          t n * (∑ y : Y, (W x₀ y).toReal *
            Real.log ((W x₀ y).toReal / (qt y).toReal)) ≤ C at hpt_le
        have hC_split : (1 - t n) * C + t n * C = C := by ring
        linarith
      have hdiv_le := (mul_le_mul_iff_right₀ ht0).mp ht_mul_le
      refine hdiv_le.trans_eq' (Finset.sum_congr rfl fun y _ ↦ ?_)
      rw [hqt_eq y]
  have hsupp : (W x₀).support ⊆ q_star.support := by
    intro y hyW
    by_contra hyq
    have hq0 : (q_star y).toReal = 0 := by
      have : q_star y = 0 := (q_star.apply_eq_zero_iff y).mpr hyq
      simp [this]
    have hW_pos : 0 < (W x₀ y).toReal := ENNReal.toReal_pos hyW ((W x₀).apply_ne_top y)
    have hterm_ge : ∀ (z : Y) (n : ℕ),
        -(1 : ℝ) ≤ (W x₀ z).toReal *
          Real.log ((W x₀ z).toReal / ((1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal)) := by
      intro z n
      by_cases hzW : W x₀ z = 0
      · simp [hzW]
      · have hzW_pos : 0 < (W x₀ z).toReal := ENNReal.toReal_pos hzW ((W x₀).apply_ne_top z)
        have hden_pos : 0 < (1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal := by
          have := ht_pos n; have := sub_pos.mpr (ht_lt n)
          have := ENNReal.toReal_nonneg (a := q_star z); positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hden_pos hzW_pos)
        rw [show Real.log (((1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal) /
            (W x₀ z).toReal) = -Real.log ((W x₀ z).toReal /
            ((1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal)) by
          rw [← inv_div, Real.log_inv]] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hzW_pos.le
        have hdiv : (W x₀ z).toReal *
            (((1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal) / (W x₀ z).toReal - 1) =
            (1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal - (W x₀ z).toReal := by
          field_simp [hzW_pos.ne']
        rw [mul_neg, hdiv] at hmul
        have hden_le1 : (1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal ≤ 1 := by
          have h1t : 0 ≤ 1 - t n := sub_nonneg.mpr (ht_lt n).le
          have hq_le1 : (q_star z).toReal ≤ 1 :=
            ENNReal.toReal_mono ENNReal.one_ne_top (q_star.coe_le_one z)
          have hW_le1 : (W x₀ z).toReal ≤ 1 :=
            ENNReal.toReal_mono ENNReal.one_ne_top ((W x₀).coe_le_one z)
          nlinarith [(ht_pos n).le]
        linarith [hzW_pos.le]
    have hsplit : ∀ n : ℕ,
        (W x₀ y).toReal * Real.log ((t n)⁻¹) ≤ C + (Fintype.card Y : ℝ) := fun n ↦ by
      have hy_val : (W x₀ y).toReal *
          Real.log ((W x₀ y).toReal / ((1 - t n) * (q_star y).toReal + t n * (W x₀ y).toReal)) =
          (W x₀ y).toReal * Real.log ((t n)⁻¹) := by
        rw [hq0, mul_zero, zero_add]
        have hdiv : (W x₀ y).toReal / (t n * (W x₀ y).toReal) = (t n)⁻¹ := by
          field_simp [hW_pos.ne', (ht_pos n).ne']
        rw [hdiv]
      have hsingle : (W x₀ y).toReal * Real.log ((t n)⁻¹) - (Fintype.card Y : ℝ) ≤
          ∑ z : Y, (W x₀ z).toReal * Real.log ((W x₀ z).toReal /
            ((1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal)) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun z : Y ↦ (W x₀ z).toReal *
          Real.log ((W x₀ z).toReal / ((1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal)))
          (Finset.mem_univ y)
        have hrest : -((Finset.univ.erase y).card : ℝ) ≤ ∑ z ∈ Finset.univ.erase y,
            (W x₀ z).toReal * Real.log ((W x₀ z).toReal /
              ((1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal)) := by
          calc -((Finset.univ.erase y).card : ℝ)
              = ∑ _z ∈ Finset.univ.erase y, (-1 : ℝ) := by simp
            _ ≤ ∑ z ∈ Finset.univ.erase y, (W x₀ z).toReal * Real.log ((W x₀ z).toReal /
                  ((1 - t n) * (q_star z).toReal + t n * (W x₀ z).toReal)) :=
                Finset.sum_le_sum fun z _ ↦ hterm_ge z n
        have hcard_le : ((Finset.univ.erase y).card : ℝ) ≤ Fintype.card Y := by
          exact_mod_cast (Finset.card_erase_le.trans_eq Finset.card_univ)
        linarith
      linarith [hbound_n n]
    have ht_inv_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ Real.log ((t n)⁻¹)) Filter.atTop Filter.atTop := by
      have heq : ∀ n : ℕ, (t n)⁻¹ = (n : ℝ) + 2 := fun n ↦ inv_inv _
      simp_rw [heq]
      exact Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul_tendsto : Filter.Tendsto (fun n : ℕ ↦ (W x₀ y).toReal * Real.log ((t n)⁻¹))
        Filter.atTop Filter.atTop :=
      ht_inv_tendsto.const_mul_atTop hW_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hmul_tendsto (C + (Fintype.card Y : ℝ) + 1))
    linarith [hN N le_rfl, hsplit N]
  have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum_lim : Filter.Tendsto
      (fun n : ℕ ↦ ∑ y : Y, (W x₀ y).toReal *
        Real.log ((W x₀ y).toReal / ((1 - t n) * (q_star y).toReal + t n * (W x₀ y).toReal)))
      Filter.atTop
      (nhds (∑ y : Y, (W x₀ y).toReal * Real.log ((W x₀ y).toReal / (q_star y).toReal))) := by
    refine tendsto_finsetSum Finset.univ fun y _ ↦ ?_
    by_cases hyW : W x₀ y = 0
    · simp [hyW]
    · have hyq : q_star y ≠ 0 := hsupp ((W x₀).mem_support_iff y |>.2 hyW)
      have hq_pos : 0 < (q_star y).toReal := ENNReal.toReal_pos hyq (q_star.apply_ne_top y)
      have hden_lim : Filter.Tendsto
          (fun n : ℕ ↦ (1 - t n) * (q_star y).toReal + t n * (W x₀ y).toReal)
          Filter.atTop (nhds (q_star y).toReal) := by
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul
          (tendsto_const_nhds (x := (q_star y).toReal))
        have h2 := ht_lim.mul (tendsto_const_nhds (x := (W x₀ y).toReal))
        simpa using h1.add h2
      have hratio_lim : Filter.Tendsto
          (fun n : ℕ ↦ (W x₀ y).toReal / ((1 - t n) * (q_star y).toReal + t n * (W x₀ y).toReal))
          Filter.atTop (nhds ((W x₀ y).toReal / (q_star y).toReal)) :=
        (tendsto_const_nhds (x := (W x₀ y).toReal)).div hden_lim hq_pos.ne'
      have hratio_pos : 0 < (W x₀ y).toReal / (q_star y).toReal :=
        div_pos (ENNReal.toReal_pos hyW ((W x₀).apply_ne_top y)) hq_pos
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hratio_pos.ne').tendsto.comp hratio_lim)
  have hsum_le : (∑ y : Y, (W x₀ y).toReal * Real.log ((W x₀ y).toReal / (q_star y).toReal)) ≤ C :=
    le_of_tendsto hsum_lim (Filter.Eventually.of_forall hbound_n)
  rw [klDiv_pmf_eq_ofReal_sum_of_support_subset hsupp]
  exact ENNReal.ofReal_le_ofReal hsum_le

/-- **Kemperman–Topsøe minimax radius equality**: for every subset `A : Set (PMF Y)` on a nonempty
finite alphabet `Y`,
`ENNReal.ofReal (Real.log 2 * simplexSetCapacity A) = simplexInfoRadius A`. -/
theorem ofReal_mul_simplexSetCapacity_eq_simplexInfoRadius [Fintype Y] [MeasurableSingletonClass Y]
    [Nonempty Y] (A : Set (PMF Y)) :
    ENNReal.ofReal (Real.log 2 * simplexSetCapacity A) = simplexInfoRadius A := by
  classical
  refine le_antisymm (ofReal_mul_simplexSetCapacity_le_simplexInfoRadius A) ?_
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hne : Nonempty (PMF Y) := ⟨PMF.pure (Classical.arbitrary Y)⟩
    rw [simplexSetCapacity_empty, mul_zero, ENNReal.ofReal_zero, simplexInfoRadius_def]
    simp
  · let K : Set (PMF Y) := closure A
    have hK_comp : IsCompact K := isClosed_closure.isCompact
    have hK_ne : K.Nonempty := hA.mono subset_closure
    obtain ⟨T, hTK, hT_ne, _, hT_cap⟩ :=
      exists_finset_subset_card_le_simplexSetCapacity_eq hK_comp hK_ne
    have hcap_T : simplexSetCapacity (T : Set (PMF Y)) = simplexSetCapacity A :=
      hT_cap.trans (simplexSetCapacity_closure A)
    let α := ↥(T : Set (PMF Y))
    have _ : Nonempty α := hT_ne.to_subtype
    let W : DiscreteChannel α Y := Subtype.val
    obtain ⟨p_star, hp_star⟩ := optimalInputSet_nonempty W
    have hp_star_cap : channelMutualInfo p_star W = simplexSetCapacity A := by
      rw [mem_optimalInputSet_iff, ← simplexSetCapacity_eq_infoCapacity (T : Set (PMF Y)), hcap_T]
        at hp_star
      exact hp_star
    let q_star : PMF Y := channelOutputPMF p_star W
    have hkl_bound : ∀ p₀ ∈ A, klDiv p₀.toMeasure q_star.toMeasure ≤
        ENNReal.ofReal (Real.log 2 * simplexSetCapacity A) := by
      intro p₀ hp₀
      let T' : Finset (PMF Y) := insert p₀ T
      have hT'_sub_K : (T' : Set (PMF Y)) ⊆ K := by
        intro r hr
        rw [Finset.coe_insert, Set.mem_insert_iff] at hr
        rcases hr with rfl | hr
        · exact subset_closure hp₀
        · exact hTK hr
      have hT_sub_T' : (T : Set (PMF Y)) ⊆ (T' : Set (PMF Y)) := by
        intro r hr
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hr))
      have hcap_T' : simplexSetCapacity (T' : Set (PMF Y)) = simplexSetCapacity A := by
        refine le_antisymm ?_ ?_
        · exact (simplexSetCapacity_mono hT'_sub_K).trans_eq (simplexSetCapacity_closure A)
        · exact hcap_T.symm.trans_le (simplexSetCapacity_mono hT_sub_T')
      let α' := ↥(T' : Set (PMF Y))
      let ι : α → α' := fun x ↦ ⟨x.1, hT_sub_T' x.2⟩
      let p'_star : PMF α' := p_star.map ι
      let W' : DiscreteChannel α' Y := Subtype.val
      have hcomp_W : W' ∘ ι = W := rfl
      have hmi_p' : channelMutualInfo p'_star W' = simplexSetCapacity A := by
        dsimp only [p'_star]
        rw [← channelMutualInfo_comp_left, hcomp_W, hp_star_cap]
      have hcomp_q : channelOutputPMF p'_star W' = q_star := by
        dsimp only [p'_star]
        rw [channelOutputPMF_def, PMF.bind_map]
        rfl
      have hmax : ∀ p : PMF α', channelMutualInfo p W' ≤ channelMutualInfo p'_star W' := fun p ↦ by
        rw [hmi_p']
        exact (channelMutualInfo_le_infoCapacity p W').trans_eq
          ((simplexSetCapacity_eq_infoCapacity (T' : Set (PMF Y))).symm.trans hcap_T')
      let x₀ : α' := ⟨p₀, Finset.mem_coe.mpr (Finset.mem_insert_self p₀ T)⟩
      have hkt := klDiv_row_le_of_isMax_channelMutualInfo p'_star W' hmax x₀
      rw [hcomp_q, hmi_p'] at hkt
      exact hkt
    rw [simplexInfoRadius_def]
    exact iInf_le_of_le q_star (iSup_le fun p ↦ hkl_bound p.1 p.2)

end InfoRadiusAndDiameter
end InformationTheory
end
