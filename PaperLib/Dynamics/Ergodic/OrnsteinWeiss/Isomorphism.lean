module

public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import PaperLib.Meta.Megatheorem
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Ornstein–Weiss Exact Relative Copying, Bernoulli Isomorphism, and Sinai Factor Theorems

This module introduces the stationary `G`-process map
`PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap`, states the single canonical `megatheorem` for
the Ornstein–Weiss exact relative copying (Sinai–Ornstein extension) theorem
(`PaperLib.Dynamics.Ergodic.OrnsteinWeiss.ornstein_weiss_bernoulli_extension`) for finite
measurable partitions of generalized Bernoulli shifts over countable infinite groups admitting
Følner sets, and proves from it BOTH:
- the Ornstein–Weiss Bernoulli isomorphism theorem
  (`PaperLib.MulAction.BernoulliShift.ornstein_weiss_bernoulli_isomorphism`, covering zero, finite,
  and infinite entropy via a back-and-forth Borel–Cantelli and Lusin–Suslin construction), and
- the Ornstein–Weiss Sinai factor theorem
  (`PaperLib.MulAction.BernoulliShift.ornstein_weiss_sinai_factor`),

together with proved base/additivity results, a hypothesis-sharpness counterexample under standard
Lean axioms, and `@[megatheorem_corollary]` consequences (complete entropy invariance, Cartesian
square roots, product-coin Bernoulli factors, and finite-alphabet Bernoulli factors of prescribed
entropy).

## Main definitions

- `PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap`: strictly `G`-equivariant stationary
  `G`-process (itinerary) map `x ↦ (g ↦ P (g⁻¹ • x))` into `MulAction.BernoulliShift G A`.

## Main results

- `PaperLib.Dynamics.Ergodic.OrnsteinWeiss.ornstein_weiss_bernoulli_extension` (`megatheorem`):
  exact relative copying (Sinai–Ornstein extension) of any joint finite measurable partition
  `(Q, R)` of a generalized Bernoulli shift into an ergodic, essentially free, measure-preserving
  standard Borel `G`-action `(X, μ)` of at least its entropy, within any prescribed `ε > 0`.
- `PaperLib.MulAction.BernoulliShift.amenableKSEntropy_prod_eq_add`,
  `PaperLib.MulAction.BernoulliShift.isModZeroConjugate_of_measurableEquiv_base`,
  `PaperLib.MulAction.BernoulliShift.isModZeroFactor_mapBase_fst`: base additivity,
  base-equivalence conjugacy, and product-projection factor theorems (standard Lean axioms).
- `PaperLib.MulAction.BernoulliShift.ornstein_weiss_bernoulli_isomorphism`,
  `PaperLib.MulAction.BernoulliShift.ornstein_weiss_sinai_factor` (`@[megatheorem_corollary]`):
  proved Ornstein–Weiss Bernoulli isomorphism and Sinai factor theorems.
- `PaperLib.MulAction.BernoulliShift.isModZeroConjugate_iff_amenableKSEntropy_eq`,
  `PaperLib.MulAction.BernoulliShift.exists_isModZeroConjugate_bernoulliShift_prod_self`,
  `PaperLib.MulAction.BernoulliShift.exists_isModZeroConjugate_prod_self_of_amenableKSEntropy_pos`,
  `PaperLib.MulAction.BernoulliShift.exists_bool_prod_isModZeroFactor_of_amenableKSEntropy_pos`,
  `PaperLib.MulAction.BernoulliShift.exists_fin_isModZeroFactor_of_ofReal_le_amenableKSEntropy`:
  proved `@[megatheorem_corollary]` consequences.

## References

- D. S. Ornstein and B. Weiss (1987), *Entropy and isomorphism theorems for actions of amenable
  groups*, J. Analyse Math. 48, 1–141, doi:10.1007/BF02790325, Chapter III, §§4–6 (Theorems 4–7).
- D. Ornstein (1970), *Bernoulli shifts with the same entropy are isomorphic*, Adv. Math. 4,
  337–352, doi:10.1016/0001-8708(70)90029-0, Lemma 2.
- W. Krieger (1970), *On entropy and generators of measure-preserving transformations*, Trans.
  Amer. Math. Soc. 149, 453–464, doi:10.1090/S0002-9947-1970-0259068-3.
- D. Kerr and H. Li (2016), *Ergodic Theory: Independence and Dichotomies*, Springer Monographs in
  Mathematics, doi:10.1007/978-3-319-49847-8, ISBN 978-3-319-49845-4, Chapter 9.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u v

/-! ### Helper Lemmas (under standard Lean axioms) -/

private lemma sum_measureReal_singleton_eq_one {K : Type*} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] (ν : Measure K) [IsProbabilityMeasure ν] :
    ∑ a : K, ν.real {a} = 1 := by
  have hdisj : ((Finset.univ : Finset K) : Set K).PairwiseDisjoint (fun a : K ↦ ({a} : Set K)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [← measureReal_biUnion_finset hdisj (fun a _ ↦ MeasurableSet.singleton a),
    show (⋃ a ∈ (Finset.univ : Finset K), ({a} : Set K)) = Set.univ by ext a; simp,
    Measure.real, measure_univ, ENNReal.toReal_one]

private lemma sum_negMulLog_prod_measureReal {K₁ K₂ : Type*} [Fintype K₁] [Fintype K₂]
    [MeasurableSpace K₁] [MeasurableSingletonClass K₁]
    [MeasurableSpace K₂] [MeasurableSingletonClass K₂]
    (ν₁ : Measure K₁) (ν₂ : Measure K₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ∑ p : K₁ × K₂, Real.negMulLog ((ν₁.prod ν₂).real {p}) =
      (∑ a : K₁, Real.negMulLog (ν₁.real {a})) + (∑ b : K₂, Real.negMulLog (ν₂.real {b})) := by
  have hpt (a : K₁) (b : K₂) : (ν₁.prod ν₂).real {(a, b)} = ν₁.real {a} * ν₂.real {b} := by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  calc ∑ p : K₁ × K₂, Real.negMulLog ((ν₁.prod ν₂).real {p})
      = ∑ a : K₁, ∑ b : K₂, (ν₂.real {b} * Real.negMulLog (ν₁.real {a}) +
          ν₁.real {a} * Real.negMulLog (ν₂.real {b})) := by
        rw [Fintype.sum_prod_type]; simp_rw [hpt, Real.negMulLog_mul]
    _ = (∑ a : K₁, (∑ b : K₂, ν₂.real {b}) * Real.negMulLog (ν₁.real {a})) +
          (∑ a : K₁, ν₁.real {a}) * (∑ b : K₂, Real.negMulLog (ν₂.real {b})) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ a : K₁, Real.negMulLog (ν₁.real {a})) + (∑ b : K₂, Real.negMulLog (ν₂.real {b})) := by
        rw [sum_measureReal_singleton_eq_one ν₂, sum_measureReal_singleton_eq_one ν₁]; simp

private lemma nullSingletonClass_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [NullSingletonClass μ] [SigmaFinite ν] :
    NullSingletonClass (μ.prod ν) where
  measure_singleton p := by
    rcases p with ⟨a, b⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, measure_singleton, zero_mul]

private lemma le_log_max_two_ceil_exp (r : ℝ) :
    r ≤ Real.log ((max 2 (Nat.ceil (Real.exp r)) : ℕ) : ℝ) :=
  (Real.log_exp r).symm.trans_le <| Real.log_le_log (Real.exp_pos r)
    ((Nat.le_ceil (Real.exp r)).trans (Nat.cast_le.mpr (le_max_right 2 _)))

private lemma standardBorelSpace_ulift {α : Type*} [mα : MeasurableSpace α]
    [StandardBorelSpace α] :
    @StandardBorelSpace (ULift.{u} α) (MeasurableSpace.comap ULift.down mα) := by
  let _ := upgradeStandardBorel α
  let _ : MeasurableSpace (ULift.{u} α) := MeasurableSpace.comap ULift.down mα
  let τ : TopologicalSpace (ULift.{u} α) := TopologicalSpace.induced ULift.down inferInstance
  have hp : @PolishSpace (ULift.{u} α) τ := Equiv.ulift.polishSpace_induced
  have hb : @BorelSpace (ULift.{u} α) τ (MeasurableSpace.comap ULift.down mα) :=
    ⟨by rw [eq_borel_upgradeStandardBorel α, borel_comap]⟩
  exact @standardBorel_of_polish (ULift.{u} α) (MeasurableSpace.comap ULift.down mα) τ hb hp

private def measurableEquivULift (α : Type*) [mα : MeasurableSpace α] :
    @MeasurableEquiv α (ULift.{u} α) mα (MeasurableSpace.comap ULift.down mα) :=
  let _ : MeasurableSpace (ULift.{u} α) := MeasurableSpace.comap ULift.down mα
  { toEquiv := Equiv.ulift.symm
    measurable_toFun := measurable_iff_comap_le.mpr (by
      rw [MeasurableSpace.comap_comp]; exact le_of_eq (MeasurableSpace.comap_id (m := mα)))
    measurable_invFun := comap_measurable ULift.down }

private lemma sum_negMulLog_nonneg {K : Type*} [Fintype K] [MeasurableSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] :
    0 ≤ ∑ a : K, Real.negMulLog (ν.real {a}) :=
  Finset.sum_nonneg fun a _ ↦ Real.negMulLog_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ {a})).trans_eq (by simp))

private lemma hasFoelnerSets_multiplicative_int : TauCeti.HasFoelnerSets (Multiplicative ℤ) := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  have _ : IsTopologicalGroup (Multiplicative ℤ) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  exact TauCeti.Amenable.hasFoelnerSets

namespace PaperLib.Dynamics.Ergodic.OrnsteinWeiss

/-! ### Stationary `G`-Process Map and Ornstein–Weiss Exact Relative Copying Pillar -/

/-- **Stationary `G`-process (itinerary) map**: given a `G`-action on `X` and an observable
`P : X → A`, assigns to each `x : X` the configuration `g ↦ P (g⁻¹ • x)` in
`MulAction.BernoulliShift G A`. This map is strictly `G`-equivariant with respect to the left
shift action on `MulAction.BernoulliShift G A`. -/
@[expose]
def processMap (G : Type*) {X A : Type*} [Group G] [MulAction G X] (P : X → A) (x : X) :
    MulAction.BernoulliShift G A :=
  MulAction.BernoulliShift.ofFn fun g ↦ P (g⁻¹ • x)

/-- Coordinate evaluation of `processMap G P x` at `g : G`. -/
@[simp]
lemma processMap_apply {G X A : Type*} [Group G] [MulAction G X]
    (P : X → A) (x : X) (g : G) :
    processMap G P x g = P (g⁻¹ • x) := rfl

/-- `processMap G P` commutes strictly with the left `G`-action. -/
@[simp]
theorem processMap_smul {G X A : Type*} [Group G] [MulAction G X]
    (P : X → A) (h : G) (x : X) :
    processMap G P (h • x) = h • processMap G P x := by
  ext g; simp [mul_smul]

/-- `processMap G P` is measurable whenever `P` is measurable and `G` acts measurably. -/
@[fun_prop]
theorem measurable_processMap {G X A : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableConstSMul G X]
    {P : X → A} (hP : Measurable P) :
    Measurable (processMap G P) :=
  MulAction.BernoulliShift.measurable_ofFn_comp fun g ↦ hP.comp (measurable_const_smul g⁻¹)

/-- The stationary `G`-process map of the identity-coordinate evaluation on `BernoulliShift G K`
is the identity map. -/
@[simp]
theorem processMap_eval_one (G K : Type*) [Group G] :
    processMap G (fun ω : MulAction.BernoulliShift G K ↦ ω 1) = id := by
  funext ω; ext g; simp

/-- Post-composition of an observable corresponds to coordinatewise `mapBase` on `processMap`. -/
theorem processMap_comp {G X A B : Type*} [Group G] [MulAction G X]
    (f : A → B) (P : X → A) :
    processMap G (f ∘ P) = MulAction.BernoulliShift.mapBase G f ∘ processMap G P := rfl

/-- Every measurable observable `P : X → A` induces a mod-zero measurable factor map from `(X, μ)`
onto its stationary `G`-process law `μ.map (processMap G P)`. -/
theorem isModZeroFactorMap_processMap {G X A : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableConstSMul G X]
    {μ : Measure X} {P : X → A} (hP : Measurable P) :
    MulAction.IsModZeroFactorMap G μ (μ.map (processMap G P)) (processMap G P) :=
  ⟨⟨measurable_processMap hP, rfl⟩, fun g ↦ Eventually.of_forall (processMap_smul P g)⟩

/-- **Ornstein–Weiss exact relative copying theorem** (Sinai–Ornstein extension theorem for
factors of generalized Bernoulli shifts over amenable groups): let `G` be a countable infinite
group admitting Følner sets, let `(X, μ)` be a standard Borel probability space equipped with an
ergodic, essentially free, measure-preserving action of `G`, and let `(K, ν)` be a standard Borel
probability space. Let `A` and `B` be finite discrete measurable spaces, and let `P : X → A`,
`Q : MulAction.BernoulliShift G K → A`, and `R : MulAction.BernoulliShift G K → B` be measurable
maps such that:
1. `P` and `Q` have the same stationary `G`-process law:
   `μ.map (processMap G P) = (MulAction.BernoulliShift.measure G ν).map (processMap G Q)`, and
2. the joint stationary `G`-process of `(Q, R)` has amenable Kolmogorov–Sinai entropy at most
   `amenableKSEntropy G μ`.

Then for every `ε > 0`, there exist measurable maps `P' : X → A` and `S : X → B` such that
`(P', S)` has the exact same stationary `G`-process law as `(Q, R)` and
`μ {x | P' x ≠ P x} < ENNReal.ofReal ε` (D. S. Ornstein and B. Weiss (1987), *Entropy and
isomorphism theorems for actions of amenable groups*, J. Analyse Math. 48, 1–141,
doi:10.1007/BF02790325, Chapter III, §§4–6; generalizing D. Ornstein (1970), *Bernoulli shifts
with the same entropy are isomorphic*, Adv. Math. 4, 337–352, doi:10.1016/0001-8708(70)90029-0,
Lemma 2; see also D. Kerr and H. Li (2016), *Ergodic Theory: Independence and Dichotomies*,
Springer Monographs in Mathematics, doi:10.1007/978-3-319-49847-8, ISBN 978-3-319-49845-4,
Chapter 9). -/
megatheorem ornstein_weiss_bernoulli_extension
    {G : Type*} [Group G] [Countable G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X]
    [ErgodicSMul G X μ] [MulAction.IsEssentiallyFree G X μ]
    {K : Type*} [MeasurableSpace K] [StandardBorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν]
    {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] [DiscreteMeasurableSpace B]
    (P : X → A) (Q : MulAction.BernoulliShift G K → A) (R : MulAction.BernoulliShift G K → B)
    (hP : Measurable P) (hQ : Measurable Q) (hR : Measurable R)
    (hdist : μ.map (processMap G P) =
      (MulAction.BernoulliShift.measure G ν).map (processMap G Q))
    (hle : amenableKSEntropy G
        ((MulAction.BernoulliShift.measure G ν).map (processMap G fun ω ↦ (Q ω, R ω))) ≤
      amenableKSEntropy G μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P' : X → A) (S : X → B),
      Measurable P' ∧ Measurable S ∧
      μ.map (processMap G fun x ↦ (P' x, S x)) =
        (MulAction.BernoulliShift.measure G ν).map (processMap G fun ω ↦ (Q ω, R ω)) ∧
      μ {x | P' x ≠ P x} < ENNReal.ofReal ε

/-! ### Base Cases and Hypothesis-Sharpness Checks (under standard Lean axioms) -/

/-- Unconditional base case of `ornstein_weiss_bernoulli_extension` when `B = PUnit`:
`(P' := P, S := fun _ ↦ PUnit.unit)` achieves zero copying error and exact joint law from `hdist`
alone under standard Lean axioms. -/
private theorem ornstein_weiss_bernoulli_extension_punit
    {G : Type*} [Group G]
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MulAction G X] [MeasurableConstSMul G X]
    {K : Type*} [MeasurableSpace K] (ν : Measure K)
    {A : Type*} [MeasurableSpace A]
    (P : X → A) (Q : MulAction.BernoulliShift G K → A) (R : MulAction.BernoulliShift G K → PUnit)
    (hP : Measurable P) (hQ : Measurable Q)
    (hdist : μ.map (processMap G P) =
      (MulAction.BernoulliShift.measure G ν).map (processMap G Q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P' : X → A) (S : X → PUnit),
      Measurable P' ∧ Measurable S ∧
      μ.map (processMap G fun x ↦ (P' x, S x)) =
        (MulAction.BernoulliShift.measure G ν).map (processMap G fun ω ↦ (Q ω, R ω)) ∧
      μ {x | P' x ≠ P x} < ENNReal.ofReal ε := by
  refine ⟨P, fun _ ↦ PUnit.unit, hP, measurable_const, ?_, ?_⟩
  · let ι : A → A × PUnit := fun a ↦ (a, PUnit.unit)
    have hι : Measurable ι := measurable_id.prodMk measurable_const
    have h1 : (fun x ↦ (P x, PUnit.unit)) = ι ∘ P := rfl
    have h2 : (fun ω ↦ (Q ω, R ω)) = ι ∘ Q := by
      funext ω
      cases R ω
      rfl
    rw [h1, h2, processMap_comp, processMap_comp,
      ← Measure.map_map (MulAction.BernoulliShift.measurable_mapBase hι) (measurable_processMap hP),
      ← Measure.map_map (MulAction.BernoulliShift.measurable_mapBase hι) (measurable_processMap hQ),
      hdist]
  · simp [ENNReal.ofReal_pos.mpr hε]

/-- **Hypothesis sharpness (`hle` cannot be dropped)**: under standard Lean axioms, dropping the
entropy inequality `hle` makes `ornstein_weiss_bernoulli_extension` literally false (the uniform
`Fin 3`-shift of entropy `log 3` cannot be copied into the uniform `Fin 2`-shift of entropy
`log 2`). -/
private theorem not_ornstein_weiss_bernoulli_extension_without_hle :
    let G := Multiplicative ℤ
    let μ := MulAction.BernoulliShift.measure G (uniformOn (Set.univ : Set (Fin 2)))
    let ν := uniformOn (Set.univ : Set (Fin 3))
    let Q : MulAction.BernoulliShift G (Fin 3) → Unit := fun _ ↦ ()
    let R : MulAction.BernoulliShift G (Fin 3) → Fin 3 := fun ω ↦ ω 1
    ¬ ∃ (P' : MulAction.BernoulliShift G (Fin 2) → Unit)
        (S : MulAction.BernoulliShift G (Fin 2) → Fin 3),
        Measurable P' ∧ Measurable S ∧
        μ.map (processMap G fun x ↦ (P' x, S x)) =
          (MulAction.BernoulliShift.measure G ν).map (processMap G fun ω ↦ (Q ω, R ω)) := by
  intro G μ ν Q R ⟨P', S, hP', hS, hjoint⟩
  have hG : TauCeti.HasFoelnerSets G := hasFoelnerSets_multiplicative_int
  have hS_law : μ.map (processMap G S) = MulAction.BernoulliShift.measure G ν := by
    have hmap := congrArg (Measure.map (MulAction.BernoulliShift.mapBase G Prod.snd)) hjoint
    rw [Measure.map_map (MulAction.BernoulliShift.measurable_mapBase measurable_snd)
        (measurable_processMap (hP'.prodMk hS)),
      Measure.map_map (MulAction.BernoulliShift.measurable_mapBase measurable_snd)
        (measurable_processMap (measurable_const.prodMk
          (MulAction.BernoulliShift.measurable_eval 1)))] at hmap
    change μ.map (processMap G S) =
      (MulAction.BernoulliShift.measure G ν).map (processMap G R) at hmap
    simpa [R, processMap_eval_one] using hmap
  have hfac : MulAction.IsModZeroFactor G (MulAction.BernoulliShift.measure G ν) μ :=
    ⟨processMap G S,
      ⟨⟨measurable_processMap hS, hS_law⟩, fun g ↦ Eventually.of_forall (processMap_smul S g)⟩⟩
  have hle := MeasureTheory.amenableKSEntropy_le_of_isModZeroFactor hfac
  have h2 : amenableKSEntropy G μ = ENNReal.ofReal (Real.log 2) := by
    simpa [μ] using MulAction.BernoulliShift.amenableKSEntropy_uniformOn_eq_log_card (K := Fin 2) hG
  have h3 : amenableKSEntropy G (MulAction.BernoulliShift.measure G ν) =
      ENNReal.ofReal (Real.log 3) := by
    simpa [ν] using MulAction.BernoulliShift.amenableKSEntropy_uniformOn_eq_log_card (K := Fin 3) hG
  rw [h2, h3, ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by norm_num))] at hle
  have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end PaperLib.Dynamics.Ergodic.OrnsteinWeiss

open MulAction MulAction.BernoulliShift

namespace PaperLib.MulAction.BernoulliShift

/-! ### Base Cases and Entropy Additivity (under standard Lean axioms) -/

/-- **Product-base additivity of amenable Kolmogorov–Sinai entropy**: for any group `G` admitting
Følner sets and finite standard measurable probability spaces `(K₁, ν₁)` and `(K₂, ν₂)`, the
amenable Kolmogorov–Sinai entropy of the product-base Bernoulli shift
`(BernoulliShift G (K₁ × K₂), measure G (ν₁.prod ν₂))` equals the sum of the amenable entropies
of the factor Bernoulli shifts. -/
theorem amenableKSEntropy_prod_eq_add
    {G K₁ K₂ : Type*} [Group G] (hG : TauCeti.HasFoelnerSets G)
    [Finite K₁] [Finite K₂]
    [MeasurableSpace K₁] [MeasurableSingletonClass K₁]
    [MeasurableSpace K₂] [MeasurableSingletonClass K₂]
    (ν₁ : Measure K₁) (ν₂ : Measure K₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    amenableKSEntropy G (measure G (ν₁.prod ν₂)) =
      amenableKSEntropy G (measure G ν₁) + amenableKSEntropy G (measure G ν₂) := by
  cases nonempty_fintype K₁
  cases nonempty_fintype K₂
  rw [amenableKSEntropy_eq_of_hasFoelnerSets hG (ν₁.prod ν₂),
    amenableKSEntropy_eq_of_hasFoelnerSets hG ν₁,
    amenableKSEntropy_eq_of_hasFoelnerSets hG ν₂,
    sum_negMulLog_prod_measureReal ν₁ ν₂,
    ENNReal.ofReal_add (sum_negMulLog_nonneg ν₁) (sum_negMulLog_nonneg ν₂)]

/-- **Base-isomorphism conjugacy of generalized Bernoulli shifts**: any measure-preserving
measurable equivalence `e : K₁ ≃ᵐ K₂` between base probability spaces `(K₁, ν₁)` and `(K₂, ν₂)`
induces a mod-zero measurable conjugacy between the corresponding generalized Bernoulli shifts over
any group `G`. -/
theorem isModZeroConjugate_of_measurableEquiv_base
    {G K₁ K₂ : Type*} [Group G] [MeasurableSpace K₁] [MeasurableSpace K₂]
    {ν₁ : Measure K₁} {ν₂ : Measure K₂}
    [IsProbabilityMeasure ν₁]
    (e : K₁ ≃ᵐ K₂) (he : MeasurePreserving e ν₁ ν₂) :
    IsModZeroConjugate G (measure G ν₁) (measure G ν₂) := by
  let E : BernoulliShift G K₁ ≃ᵐ BernoulliShift G K₂ :=
    { toFun := mapBase G e
      invFun := mapBase G e.symm
      left_inv := fun ω ↦ by ext g; simp
      right_inv := fun ω ↦ by ext g; simp
      measurable_toFun := measurable_mapBase e.measurable
      measurable_invFun := measurable_mapBase e.symm.measurable }
  exact IsModZeroConjugate.of_measurableEquiv E
    (measurePreserving_mapBase G he) (fun g ω ↦ mapBase_smul e g ω)

/-- **Product-base projection factor of generalized Bernoulli shifts**: for any group `G` and
probability spaces `(K₁, ν₁)` and `(K₂, ν₂)`, the generalized Bernoulli shift over `(K₁, ν₁)` is a
mod-zero measurable factor of the product-base generalized Bernoulli shift over
`(K₁ × K₂, ν₁.prod ν₂)`. -/
theorem isModZeroFactor_mapBase_fst
    {G K₁ K₂ : Type*} [Group G] [MeasurableSpace K₁] [MeasurableSpace K₂]
    (ν₁ : Measure K₁) (ν₂ : Measure K₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    IsModZeroFactor G (measure G ν₁) (measure G (ν₁.prod ν₂)) :=
  ⟨mapBase G Prod.fst, isModZeroFactorMap_mapBase G measurePreserving_fst⟩

/-! ### Proved Ornstein–Weiss Isomorphism and Sinai Factor Theorems -/

private lemma measure_dirac_eq {G K : Type*} [MeasurableSpace K] (k : K) :
    measure G (Measure.dirac k) = Measure.dirac (ofFn fun _ : G ↦ k) :=
  Measure.infinitePi_dirac (fun _ : G ↦ k)

private lemma amenableKSEntropy_dirac_eq_zero {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (x₀ : X) :
    amenableKSEntropy G (Measure.dirac x₀) = 0 := by
  classical
  rw [amenableKSEntropy_def]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) zero_le
  have hpart (F : Finset G) :
      partitionEntropy (Measure.dirac x₀) (P.groupRefinement F) = 0 := by
    rw [partitionEntropy_def]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    have hAm : MeasurableSet A := Finpartition.measurableSet_of_mem_groupRefinement hP F hA
    rw [Measure.real, Measure.dirac_apply' x₀ hAm]
    by_cases hmem : x₀ ∈ A <;> simp [Set.indicator, hmem]
  have ham : amenablePartitionEntropy G (Measure.dirac x₀) P = 0 := by
    refine le_antisymm ?_ (amenablePartitionEntropy_nonneg P)
    have hle := amenablePartitionEntropy_le_div (G := G) (μ := Measure.dirac x₀)
      P (Finset.singleton_nonempty (1 : G))
    rw [hpart {1}] at hle
    simpa using hle
  rw [ham, ENNReal.ofReal_zero]

private lemma exists_eq_dirac_of_amenableKSEntropy_eq_zero {G K : Type*} [Group G]
    [MeasurableSpace K] [StandardBorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (h0 : amenableKSEntropy G (measure G ν) = 0) :
    ∃ k : K, ν = Measure.dirac k := by
  have hzo : IsZeroOneMeasure ν := ⟨fun E hE ↦ by
    by_contra hnot
    push Not at hnot
    have hE0 : 0 < ν E := pos_iff_ne_zero.mpr hnot.1
    have hE1 : ν E < 1 := lt_of_le_of_ne prob_le_one hnot.2
    have hEc0 : 0 < ν Eᶜ := by rw [prob_compl_eq_one_sub hE]; exact tsub_pos_of_lt hE1
    have hE_ne : E ≠ ∅ := fun h ↦ by simp [h] at hE0
    have hEc_ne : Eᶜ ≠ ∅ := fun h ↦ by simp [h] at hEc0
    have hne : E ≠ Eᶜ := fun h ↦ hE_ne (by
      ext x; have hx := Set.ext_iff.mp h x; simp only [Set.mem_compl_iff, iff_not_self] at hx)
    let P₀ : Finpartition (Set.univ : Set K) :=
      { parts := {E, Eᶜ}
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact absurd rfl hAB
          · exact disjoint_compl_right
          · exact disjoint_compl_left
          · exact absurd rfl hAB
        sup_parts := by rw [Finset.sup_insert, Finset.sup_singleton]; exact Set.union_compl_self E
        bot_notMem := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Set.bot_eq_empty, not_or]
          exact ⟨hE_ne.symm, hEc_ne.symm⟩ }
    have hP₀ : ∀ A ∈ P₀.parts, MeasurableSet A := fun A hA ↦ by
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> [exact hE; exact hE.compl]
    have hH : 0 < partitionEntropy ν P₀ := by
      rw [partitionEntropy_def]
      change 0 < ∑ A ∈ ({E, Eᶜ} : Finset (Set K)), Real.negMulLog (ν.real A)
      rw [Finset.sum_pair hne]
      have hreal_pos : 0 < ν.real E := ENNReal.toReal_pos hE0.ne' (measure_ne_top ν E)
      have hreal_lt : ν.real E < 1 := by
        rw [Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hE1
      have h1 : 0 < Real.negMulLog (ν.real E) := by
        rw [Real.negMulLog, neg_mul, neg_pos]
        exact mul_neg_of_pos_of_neg hreal_pos (Real.log_neg hreal_pos hreal_lt)
      have h2 : 0 ≤ Real.negMulLog (ν.real Eᶜ) :=
        Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp))
      linarith
    have hle := ofReal_partitionEntropy_le_amenableKSEntropy (G := G) ν hP₀
    rw [h0] at hle
    exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hH)⟩
  exact hzo.exists_eq_dirac

private lemma exists_measure_pos_lt_one_of_amenableKSEntropy_pos {G K : Type*} [Group G]
    [MeasurableSpace K] [StandardBorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (hpos : 0 < amenableKSEntropy G (measure G ν)) :
    ∃ E : Set K, MeasurableSet E ∧ 0 < ν E ∧ ν E < 1 := by
  by_contra h
  push Not at h
  have hzo : IsZeroOneMeasure ν := ⟨fun E hE ↦ by
    by_cases h0 : ν E = 0
    · exact Or.inl h0
    · exact Or.inr (le_antisymm prob_le_one (h E hE (pos_iff_ne_zero.mpr h0)))⟩
  obtain ⟨k, rfl⟩ := hzo.exists_eq_dirac
  rw [measure_dirac_eq, amenableKSEntropy_dirac_eq_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma isModZeroConjugate_dirac {G K₁ K₂ : Type*} [Group G] [Countable G]
    [MeasurableSpace K₁] [StandardBorelSpace K₁]
    [MeasurableSpace K₂] [StandardBorelSpace K₂] (k₁ : K₁) (k₂ : K₂) :
    IsModZeroConjugate G (measure G (Measure.dirac k₁)) (measure G (Measure.dirac k₂)) := by
  rw [measure_dirac_eq, measure_dirac_eq]
  let ω₁ : BernoulliShift G K₁ := ofFn fun _ ↦ k₁
  let ω₂ : BernoulliShift G K₂ := ofFn fun _ ↦ k₂
  have hsmul₁ (g : G) : g • ω₁ = ω₁ := by ext _; simp [ω₁]
  have hsmul₂ (g : G) : g • ω₂ = ω₂ := by ext _; simp [ω₂]
  have hs₁ : MeasurableSet {x : BernoulliShift G K₁ | (fun _ ↦ ω₁) ((fun _ ↦ ω₂) x) = x} := by
    rw [show {x : BernoulliShift G K₁ | (fun _ ↦ ω₁) ((fun _ ↦ ω₂) x) = x} = {ω₁} by
      ext x; exact eq_comm]
    exact MeasurableSet.singleton ω₁
  have hs₂ : MeasurableSet {y : BernoulliShift G K₂ | (fun _ ↦ ω₂) ((fun _ ↦ ω₁) y) = y} := by
    rw [show {y : BernoulliShift G K₂ | (fun _ ↦ ω₂) ((fun _ ↦ ω₁) y) = y} = {ω₂} by
      ext y; exact eq_comm]
    exact MeasurableSet.singleton ω₂
  exact ⟨fun _ ↦ ω₂, fun _ ↦ ω₁,
    ⟨⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩,
      fun g ↦ Eventually.of_forall fun _ ↦ (hsmul₂ g).symm⟩,
    ⟨⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩,
      fun g ↦ Eventually.of_forall fun _ ↦ (hsmul₁ g).symm⟩,
    (MeasureTheory.ae_dirac_iff hs₁).mpr rfl, (MeasureTheory.ae_dirac_iff hs₂).mpr rfl⟩

private lemma measurable_decide_set {X : Type*} [MeasurableSpace X] {s : Set X}
    [∀ x, Decidable (x ∈ s)] (hs : MeasurableSet s) :
    Measurable fun x : X ↦ decide (x ∈ s) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · convert hs.compl using 1; ext x; simp
  · convert hs using 1; ext x; simp

private lemma exists_separating_bool_seq {G K : Type*} [Group G]
    [MeasurableSpace K] [StandardBorelSpace K] :
    ∃ u : ℕ → BernoulliShift G K → Bool,
      (∀ m, Measurable (u m)) ∧
      ∀ ω₁ ω₂ : BernoulliShift G K,
        (∀ g : G, ∀ m : ℕ, u m (g⁻¹ • ω₁) = u m (g⁻¹ • ω₂)) → ω₁ = ω₂ := by
  classical
  obtain ⟨S, hS_meas, hS_sep⟩ :=
    exists_seq_separating K (p := MeasurableSet) (s₀ := Set.univ) MeasurableSet.univ Set.univ
  refine ⟨fun m ω ↦ decide (ω 1 ∈ S m),
    fun m ↦ measurable_decide_set ((measurable_eval 1) (hS_meas m)), fun ω₁ ω₂ h ↦ ?_⟩
  ext g
  refine hS_sep (ω₁ g) trivial (ω₂ g) trivial fun m ↦ ?_
  have hgm := h g m
  dsimp only at hgm
  have h1 : (g⁻¹ • ω₁) 1 = ω₁ g := by simp
  have h2 : (g⁻¹ • ω₂) 1 = ω₂ g := by simp
  rw [h1, h2] at hgm
  exact decide_eq_decide.mp hgm

private lemma measure_eq_of_cyl_nat_bool {G : Type*}
    {μ₁ μ₂ : Measure (BernoulliShift G (ℕ → Bool))} [IsProbabilityMeasure μ₁]
    (h : ∀ (S : Finset (G × ℕ)) (c : G × ℕ → Bool),
      μ₁ {ω | ∀ p ∈ S, ω p.1 p.2 = c p} = μ₂ {ω | ∀ p ∈ S, ω p.1 p.2 = c p}) :
    μ₁ = μ₂ := by
  classical
  let cyl (S : Finset (G × ℕ)) (c : G × ℕ → Bool) : Set (BernoulliShift G (ℕ → Bool)) :=
    {ω | ∀ p ∈ S, ω p.1 p.2 = c p}
  have hcyl_meas (S : Finset (G × ℕ)) (c : G × ℕ → Bool) : MeasurableSet (cyl S c) := by
    rw [show cyl S c = ⋂ p ∈ S, (fun ω : BernoulliShift G (ℕ → Bool) ↦ ω p.1 p.2) ⁻¹' {c p} by
      ext ω; simp [cyl]]
    exact MeasurableSet.biInter S.countable_toSet fun p _ ↦
      ((measurable_pi_apply p.2).comp (measurable_eval p.1)) (.singleton (c p))
  let C : Set (Set (BernoulliShift G (ℕ → Bool))) :=
    insert ∅ {s | ∃ (S : Finset (G × ℕ)) (c : G × ℕ → Bool), s = cyl S c}
  have hpi : IsPiSystem C := by
    rintro s (rfl | ⟨S₁, c₁, rfl⟩) t (rfl | ⟨S₂, c₂, rfl⟩) hne
    · simp at hne
    · simp at hne
    · simp at hne
    obtain ⟨ω₀, hω₁, hω₂⟩ := hne
    refine Or.inr ⟨S₁ ∪ S₂, fun p ↦ if p ∈ S₁ then c₁ p else c₂ p, ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, cyl, Set.mem_ofPred_eq, Finset.mem_union]
    refine ⟨fun ⟨h1, h2⟩ p hp ↦ ?_, fun hω ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
    · by_cases hp1 : p ∈ S₁
      · simp [hp1, h1 p hp1]
      · simp [hp1, h2 p (hp.resolve_left hp1)]
    · simpa [hp] using hω p (Or.inl hp)
    · by_cases hp1 : p ∈ S₁
      · simpa [hp1, (hω₁ p hp1).symm.trans (hω₂ p hp)] using hω p (Or.inl hp1)
      · simpa [hp1] using hω p (Or.inr hp)
  have hgen : (inferInstance : MeasurableSpace (BernoulliShift G (ℕ → Bool))) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ by
      rcases hs with rfl | ⟨S, c, rfl⟩
      · exact MeasurableSet.empty
      · exact hcyl_meas S c)
    change MeasurableSpace.pi ≤ MeasurableSpace.generateFrom C
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨g, A, hA, rfl⟩
    have hle_eval : MeasurableSpace.comap (fun ω : BernoulliShift G (ℕ → Bool) ↦ ω g)
        MeasurableSpace.pi ≤ MeasurableSpace.generateFrom C := by
      rw [MeasurableSpace.pi_eq_generateFrom_projections, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨j, B, _, rfl⟩, rfl⟩
      have hsub : (fun ω : BernoulliShift G (ℕ → Bool) ↦ ω g) ⁻¹'
          ((fun f : ℕ → Bool ↦ f j) ⁻¹' B) = ⋃ b ∈ B, cyl {(g, j)} (fun _ ↦ b) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion₂, cyl, Set.mem_ofPred_eq,
          Finset.mem_singleton, forall_eq]
        exact ⟨fun hB ↦ ⟨ω g j, hB, rfl⟩, fun ⟨_, hb, heq⟩ ↦ heq ▸ hb⟩
      rw [hsub]
      exact MeasurableSet.biUnion (Set.to_countable B) fun b _ ↦
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{(g, j)}, fun _ ↦ b, rfl⟩)
    exact hle_eval _ ⟨A, hA, rfl⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ ↦ Set.univ) hgen hpi
    (Set.iUnion_const _) (fun _ ↦ Or.inr ⟨∅, fun _ ↦ false, by ext ω; simp [cyl]⟩)
    (fun _ ↦ by rw [measure_univ]; exact ENNReal.one_ne_top) fun s hs ↦ ?_
  rcases hs with rfl | ⟨S, c, rfl⟩
  · simp only [measure_empty]
  · exact h S c

private lemma ae_equivariant_of_injOn {G Y₁ Y₂ Z : Type*} [Group G]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Z]
    [MulAction G Y₁] [MulAction G Y₂] [MeasurableConstSMul G Y₂] [MulAction G Z]
    {η₁ : Measure Y₁} {η₂ : Measure Y₂} [SMulInvariantMeasure G Y₂ η₂]
    {Φ₁ : Y₁ → Z} {Φ₂ : Y₂ → Z} {ψ₂ : Z → Y₂} {A₂ : Set Y₂}
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
    (hsmul₁ : ∀ (g : G) (x : Y₁), Φ₁ (g • x) = g • Φ₁ x)
    (hsmul₂ : ∀ (g : G) (y : Y₂), Φ₂ (g • y) = g • Φ₂ y)
    (hmap : η₁.map Φ₁ = η₂.map Φ₂)
    (hA₂ : MeasurableSet A₂) (hA₂_null : η₂ A₂ᶜ = 0)
    (he₂ : MeasurableEmbedding (Φ₂ ∘ (Subtype.val : A₂ → Y₂)))
    (hψ₂_apply : ∀ {y : Y₂}, y ∈ A₂ → ψ₂ (Φ₂ y) = y) (g : G) :
    ∀ᵐ x ∂η₁, ψ₂ (Φ₁ (g • x)) = g • ψ₂ (Φ₁ x) := by
  let E₂ : Set Z := (Φ₂ ∘ Subtype.val) '' ((Subtype.val : A₂ → Y₂) ⁻¹' ((g • ·) ⁻¹' A₂))
  have hE₂_meas : MeasurableSet E₂ :=
    he₂.measurableSet_image.mpr (measurable_subtype_coe ((measurable_const_smul g) hA₂))
  have hE₂_null : (η₁.map Φ₁) E₂ᶜ = 0 := by
    rw [hmap, Measure.map_apply hΦ₂ hE₂_meas.compl]
    have hsub : Φ₂ ⁻¹' E₂ᶜ ⊆ A₂ᶜ ∪ (g • ·) ⁻¹' A₂ᶜ := fun y hy ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, not_or, not_not] at hnot
      exact hy ⟨⟨y, hnot.1⟩, hnot.2, rfl⟩
    have hsmul_null : η₂ ((g • ·) ⁻¹' A₂ᶜ) = 0 := by
      rw [(MeasureTheory.measurePreserving_smul g η₂).measure_preimage hA₂.compl.nullMeasurableSet,
        hA₂_null]
    exact measure_mono_null hsub (measure_union_null hA₂_null hsmul_null)
  rw [Measure.map_apply hΦ₁ hE₂_meas.compl] at hE₂_null
  filter_upwards [ae_iff.mpr hE₂_null] with x hx
  obtain ⟨⟨y, hyA⟩, hgyA, hyz⟩ := hx
  change Φ₂ y = Φ₁ x at hyz
  rw [hsmul₁ g x, ← hyz, ← hsmul₂ g y, hψ₂_apply hgyA, hψ₂_apply hyA]

private lemma isModZeroConjugate_of_injOn_conull {G Y₁ Y₂ Z : Type*} [Group G]
    [MeasurableSpace Y₁] [StandardBorelSpace Y₁]
    [MeasurableSpace Y₂] [StandardBorelSpace Y₂]
    [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    [MulAction G Y₁] [MeasurableConstSMul G Y₁]
    [MulAction G Y₂] [MeasurableConstSMul G Y₂] [MulAction G Z]
    {η₁ : Measure Y₁} {η₂ : Measure Y₂}
    [IsProbabilityMeasure η₁] [IsProbabilityMeasure η₂]
    [SMulInvariantMeasure G Y₁ η₁] [SMulInvariantMeasure G Y₂ η₂]
    {Φ₁ : Y₁ → Z} {Φ₂ : Y₂ → Z}
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
    (hsmul₁ : ∀ (g : G) (x : Y₁), Φ₁ (g • x) = g • Φ₁ x)
    (hsmul₂ : ∀ (g : G) (y : Y₂), Φ₂ (g • y) = g • Φ₂ y)
    (hmap : η₁.map Φ₁ = η₂.map Φ₂)
    {A₁ : Set Y₁} {A₂ : Set Y₂}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hA₁_null : η₁ A₁ᶜ = 0) (hA₂_null : η₂ A₂ᶜ = 0)
    (hinj₁ : Set.InjOn Φ₁ A₁) (hinj₂ : Set.InjOn Φ₂ A₂) :
    IsModZeroConjugate G η₁ η₂ := by
  have _ : StandardBorelSpace ↑A₁ := hA₁.standardBorel
  have _ : StandardBorelSpace ↑A₂ := hA₂.standardBorel
  have he₁ : MeasurableEmbedding (Φ₁ ∘ (Subtype.val : A₁ → Y₁)) :=
    (hΦ₁.comp measurable_subtype_coe).measurableEmbedding
      (fun a b hab ↦ Subtype.ext (hinj₁ a.2 b.2 hab))
  have he₂ : MeasurableEmbedding (Φ₂ ∘ (Subtype.val : A₂ → Y₂)) :=
    (hΦ₂.comp measurable_subtype_coe).measurableEmbedding
      (fun a b hab ↦ Subtype.ext (hinj₂ a.2 b.2 hab))
  have _ : Nonempty Y₁ := nonempty_of_isProbabilityMeasure η₁
  have _ : Nonempty Y₂ := nonempty_of_isProbabilityMeasure η₂
  let x₀ : Y₁ := Classical.arbitrary Y₁
  let y₀ : Y₂ := Classical.arbitrary Y₂
  let ψ₁ : Z → Y₁ :=
    Function.extend (Φ₁ ∘ (Subtype.val : A₁ → Y₁)) (Subtype.val : A₁ → Y₁) (fun _ ↦ x₀)
  let ψ₂ : Z → Y₂ :=
    Function.extend (Φ₂ ∘ (Subtype.val : A₂ → Y₂)) (Subtype.val : A₂ → Y₂) (fun _ ↦ y₀)
  have hψ₁ : Measurable ψ₁ := he₁.measurable_extend measurable_subtype_coe measurable_const
  have hψ₂ : Measurable ψ₂ := he₂.measurable_extend measurable_subtype_coe measurable_const
  have hψ₁_apply {x : Y₁} (hx : x ∈ A₁) : ψ₁ (Φ₁ x) = x :=
    he₁.injective.extend_apply (Subtype.val : A₁ → Y₁) (fun _ ↦ x₀) ⟨x, hx⟩
  have hψ₂_apply {y : Y₂} (hy : y ∈ A₂) : ψ₂ (Φ₂ y) = y :=
    he₂.injective.extend_apply (Subtype.val : A₂ → Y₂) (fun _ ↦ y₀) ⟨y, hy⟩
  have hψ₁_mp : MeasurePreserving ψ₁ (η₁.map Φ₁) η₁ := ⟨hψ₁, by
    rw [Measure.map_map hψ₁ hΦ₁, Measure.map_congr (by
      filter_upwards [ae_iff.mpr hA₁_null] with x hx; exact hψ₁_apply hx)]
    exact Measure.map_id⟩
  have hψ₂_mp : MeasurePreserving ψ₂ (η₁.map Φ₁) η₂ := ⟨hψ₂, by
    rw [hmap, Measure.map_map hψ₂ hΦ₂, Measure.map_congr (by
      filter_upwards [ae_iff.mpr hA₂_null] with y hy; exact hψ₂_apply hy)]
    exact Measure.map_id⟩
  have hB₁_null : (η₂.map Φ₂) (Set.range (Φ₁ ∘ (Subtype.val : A₁ → Y₁)))ᶜ = 0 := by
    rw [← hmap, Measure.map_apply hΦ₁ he₁.measurableSet_range.compl]
    exact measure_mono_null (fun x hx ↦ show x ∈ A₁ᶜ from fun hxA ↦ hx ⟨⟨x, hxA⟩, rfl⟩) hA₁_null
  have hB₂_null : (η₁.map Φ₁) (Set.range (Φ₂ ∘ (Subtype.val : A₂ → Y₂)))ᶜ = 0 := by
    rw [hmap, Measure.map_apply hΦ₂ he₂.measurableSet_range.compl]
    exact measure_mono_null (fun y hy ↦ show y ∈ A₂ᶜ from fun hyA ↦ hy ⟨⟨y, hyA⟩, rfl⟩) hA₂_null
  refine ⟨ψ₂ ∘ Φ₁, ψ₁ ∘ Φ₂,
    ⟨hψ₂_mp.comp ⟨hΦ₁, rfl⟩,
      ae_equivariant_of_injOn hΦ₁ hΦ₂ hsmul₁ hsmul₂ hmap hA₂ hA₂_null he₂ hψ₂_apply⟩,
    ⟨hψ₁_mp.comp ⟨hΦ₂, hmap.symm⟩,
      ae_equivariant_of_injOn hΦ₂ hΦ₁ hsmul₂ hsmul₁ hmap.symm hA₁ hA₁_null he₁ hψ₁_apply⟩,
    ?_, ?_⟩
  · rw [Measure.map_apply hΦ₁ he₂.measurableSet_range.compl] at hB₂_null
    filter_upwards [ae_iff.mpr hA₁_null, ae_iff.mpr hB₂_null] with x hxA hxB
    obtain ⟨⟨y, hyA⟩, hyz⟩ := hxB; change Φ₂ y = Φ₁ x at hyz
    change ψ₁ (Φ₂ (ψ₂ (Φ₁ x))) = x; rw [← hyz, hψ₂_apply hyA, hyz, hψ₁_apply hxA]
  · rw [Measure.map_apply hΦ₂ he₁.measurableSet_range.compl] at hB₁_null
    filter_upwards [ae_iff.mpr hA₂_null, ae_iff.mpr hB₁_null] with y hyA hyB
    obtain ⟨⟨x, hxA⟩, hxz⟩ := hyB; change Φ₁ x = Φ₂ y at hxz
    change ψ₂ (Φ₁ (ψ₁ (Φ₂ y))) = y; rw [← hxz, hψ₁_apply hxA, hxz, hψ₂_apply hyA]

private structure BackForthState (G Y₁ Y₂ : Type*) [Group G]
    [MulAction G Y₁] [MulAction G Y₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (η₁ : Measure Y₁) (η₂ : Measure Y₂) (k : ℕ) where
  P : Y₁ → Fin k → Bool
  Q : Y₂ → Fin k → Bool
  hP : Measurable P
  hQ : Measurable Q
  hdist : η₁.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G P) =
    η₂.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G Q)

private def boolSnoc {k : ℕ} (f : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) f b

@[simp]
private lemma boolSnoc_castSucc {k : ℕ} (f : Fin k → Bool) (b : Bool) (j : Fin k) :
    boolSnoc f b j.castSucc = f j :=
  Fin.snoc_castSucc (α := fun _ ↦ Bool) b f j

@[simp]
private lemma boolSnoc_last {k : ℕ} (f : Fin k → Bool) (b : Bool) :
    boolSnoc f b (Fin.last k) = b :=
  Fin.snoc_last (α := fun _ ↦ Bool) b f

private lemma snoc_processMap_eq {G Y₁ Y₂ : Type*} [Group G]
    [MulAction G Y₁] [MulAction G Y₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableConstSMul G Y₁] [MeasurableConstSMul G Y₂]
    {η₁ : Measure Y₁} {η₂ : Measure Y₂} {k : ℕ}
    {P₁ : Y₁ → Fin k → Bool} {R₁ : Y₁ → Bool}
    {P₂ : Y₂ → Fin k → Bool} {R₂ : Y₂ → Bool}
    (hP₁ : Measurable P₁) (hR₁ : Measurable R₁)
    (hP₂ : Measurable P₂) (hR₂ : Measurable R₂)
    (hjoint : η₁.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G fun x ↦ (P₁ x, R₁ x)) =
      η₂.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G fun y ↦ (P₂ y, R₂ y))) :
    η₁.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G fun x ↦ boolSnoc (P₁ x) (R₁ x)) =
      η₂.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G
        fun y ↦ boolSnoc (P₂ y) (R₂ y)) := by
  let snocFn : (Fin k → Bool) × Bool → (Fin (k + 1) → Bool) := fun p ↦ boolSnoc p.1 p.2
  have hsnoc : Measurable snocFn := measurable_of_finite _
  rw [show (fun x ↦ boolSnoc (P₁ x) (R₁ x)) = snocFn ∘ (fun x ↦ (P₁ x, R₁ x)) from rfl,
    show (fun y ↦ boolSnoc (P₂ y) (R₂ y)) = snocFn ∘ (fun y ↦ (P₂ y, R₂ y)) from rfl,
    PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap_comp,
    PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap_comp,
    ← Measure.map_map (measurable_mapBase hsnoc)
      (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap (hP₁.prodMk hR₁)),
    ← Measure.map_map (measurable_mapBase hsnoc)
      (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap (hP₂.prodMk hR₂)),
    hjoint]

private lemma abs_measureReal_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |μ.real A - μ.real B| ≤ μ.real (A \ B ∪ B \ A) :=
  abs_sub_le_iff.mpr
    ⟨(by linarith [measureReal_inter_add_sdiff (μ := μ) hB (s := A),
        measureReal_mono (μ := μ) (Set.inter_subset_right (s := A) (t := B))] :
        μ.real A - μ.real B ≤ μ.real (A \ B)).trans (measureReal_mono Set.subset_union_left),
     (by linarith [measureReal_inter_add_sdiff (μ := μ) hA (s := B),
        measureReal_mono (μ := μ) (Set.inter_subset_right (s := B) (t := A))] :
        μ.real B - μ.real A ≤ μ.real (B \ A)).trans (measureReal_mono Set.subset_union_right)⟩

private lemma one_sub_two_inv_ennreal : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
  have h : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero) h.symm

private lemma tsum_two_inv_shift (k₀ : ℕ) :
    ∑' l : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k₀ + l + 2) = (2⁻¹ : ℝ≥0∞) ^ (k₀ + 1) := by
  have hpow (l : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (k₀ + l + 2) =
      (2⁻¹ : ℝ≥0∞) ^ (k₀ + 2) * (2⁻¹ : ℝ≥0∞) ^ l := by
    rw [← pow_add]; congr 1; omega
  simp_rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, one_sub_two_inv_ennreal, inv_inv]
  rw [show k₀ + 2 = (k₀ + 1) + 1 from rfl, pow_succ, mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private lemma measurable_eventually_true {Y : Type*} [MeasurableSpace Y]
    {f : ℕ → Y → Bool} (hf : ∀ k, Measurable (f k)) :
    Measurable fun x : Y ↦
      @decide (∃ N : ℕ, ∀ k ≥ N, f k x = true) (Classical.propDecidable _) := by
  classical
  refine measurable_decide_set (s := {x : Y | ∃ N : ℕ, ∀ k ≥ N, f k x = true}) ?_
  rw [show {x : Y | ∃ N : ℕ, ∀ k ≥ N, f k x = true} =
      ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), f k ⁻¹' {true} by ext x; simp]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ hf k (.singleton true)

private lemma measure_eventually_true_ne_le {Y : Type*} [MeasurableSpace Y] {η : Measure Y}
    {f : ℕ → Y → Bool} {k₀ : ℕ}
    (hstep : ∀ l : ℕ, η {x | f (k₀ + l + 1) x ≠ f (k₀ + l) x} ≤ (2⁻¹ : ℝ≥0∞) ^ (k₀ + l + 2)) :
    η {x | @decide (∃ N : ℕ, ∀ k ≥ N, f k x = true) (Classical.propDecidable _) ≠ f k₀ x} ≤
      (2⁻¹ : ℝ≥0∞) ^ (k₀ + 1) := by
  classical
  have hsub : {x | decide (∃ N : ℕ, ∀ k ≥ N, f k x = true) ≠ f k₀ x} ⊆
      ⋃ l : ℕ, {x | f (k₀ + l + 1) x ≠ f (k₀ + l) x} := fun x hx ↦ by
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
    have hconst : ∀ l : ℕ, f (k₀ + l) x = f k₀ x := fun l ↦ by
      induction l with
      | zero => rfl
      | succ l ih => exact (hnot l).trans ih
    have hge : ∀ k ≥ k₀, f k x = f k₀ x := fun k hk ↦ by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk; exact hconst l
    apply hx
    cases hval : f k₀ x
    · simp only [decide_eq_false_iff_not, not_exists, not_forall]
      exact fun N ↦ ⟨max N k₀, le_max_left N k₀, by rw [hge _ (le_max_right N k₀), hval]; decide⟩
    · simp only [decide_eq_true_eq]
      exact ⟨k₀, fun k hk ↦ (hge k hk).trans hval⟩
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum hstep).trans_eq (tsum_two_inv_shift k₀)))

private lemma abs_cyl_stage_sub_le {G Y : Type*} [Group G] [MulAction G Y]
    [MeasurableSpace Y] [MeasurableConstSMul G Y] {η : Measure Y} [IsProbabilityMeasure η]
    [SMulInvariantMeasure G Y η] {lim stage : ℕ → Y → Bool}
    (hlim : ∀ j, Measurable (lim j)) (hstage : ∀ j, Measurable (stage j))
    (S : Finset (G × ℕ)) (c : G × ℕ → Bool) {k : ℕ}
    (hdiff : ∀ p ∈ S, η {x | lim p.2 x ≠ stage p.2 x} ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) :
    |η.real {x | ∀ p ∈ S, lim p.2 (p.1⁻¹ • x) = c p} -
      η.real {x | ∀ p ∈ S, stage p.2 (p.1⁻¹ • x) = c p}| ≤
      (S.card : ℝ) * (2⁻¹ : ℝ) ^ (k + 1) := by
  let A : Set Y := {x | ∀ p ∈ S, lim p.2 (p.1⁻¹ • x) = c p}
  let B : Set Y := {x | ∀ p ∈ S, stage p.2 (p.1⁻¹ • x) = c p}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ p ∈ S, (fun x : Y ↦ lim p.2 (p.1⁻¹ • x)) ⁻¹' {c p} by ext x; simp [A]]
    exact MeasurableSet.biInter S.countable_toSet fun p _ ↦
      ((hlim p.2).comp (measurable_const_smul p.1⁻¹)) (.singleton (c p))
  have hB : MeasurableSet B := by
    rw [show B = ⋂ p ∈ S, (fun x : Y ↦ stage p.2 (p.1⁻¹ • x)) ⁻¹' {c p} by ext x; simp [B]]
    exact MeasurableSet.biInter S.countable_toSet fun p _ ↦
      ((hstage p.2).comp (measurable_const_smul p.1⁻¹)) (.singleton (c p))
  have hsub : (A \ B) ∪ (B \ A) ⊆ ⋃ p ∈ S, (p.1⁻¹ • ·) ⁻¹' {x | lim p.2 x ≠ stage p.2 x} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_sdiff, A, B, Set.mem_ofPred_eq, not_forall] at hx
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
    rcases hx with ⟨h1, p, hp, h2⟩ | ⟨h1, p, hp, h2⟩
    · exact ⟨p, hp, fun heq ↦ h2 (heq.symm.trans (h1 p hp))⟩
    · exact ⟨p, hp, fun heq ↦ h2 (heq.trans (h1 p hp))⟩
  have hle : η ((A \ B) ∪ (B \ A)) ≤ (S.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) fun p hp ↦ ?_).trans_eq
      (by simp)
    have hm : MeasurableSet {x : Y | lim p.2 x ≠ stage p.2 x} :=
      (measurableSet_eq_fun (hlim p.2) (hstage p.2)).compl
    rw [(MeasureTheory.measurePreserving_smul p.1⁻¹ η).measure_preimage hm.nullMeasurableSet]
    exact hdiff p hp
  have hfin : (S.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))
  exact (abs_measureReal_sub_le hA hB).trans ((ENNReal.toReal_mono hfin hle).trans_eq (by simp))

private lemma measurableSet_recovery {G Y : Type*} [Group G] [Countable G] [MulAction G Y]
    [MeasurableSpace Y] [MeasurableConstSMul G Y] {lim obs : ℕ → Y → Bool}
    (hlim : ∀ j, Measurable (lim j)) (hobs : ∀ m, Measurable (obs m)) (idx : ℕ → ℕ → ℕ) :
    MeasurableSet {x : Y | ∀ (g : G) (m : ℕ), ∃ R : ℕ, ∀ r ≥ R,
      lim (idx m r) (g⁻¹ • x) = obs m (g⁻¹ • x)} := by
  rw [show {x : Y | ∀ (g : G) (m : ℕ), ∃ R : ℕ, ∀ r ≥ R,
        lim (idx m r) (g⁻¹ • x) = obs m (g⁻¹ • x)} =
      ⋂ g : G, ⋂ m : ℕ, ⋃ R : ℕ, ⋂ r : ℕ, ⋂ (_ : R ≤ r),
        {x : Y | lim (idx m r) (g⁻¹ • x) = obs m (g⁻¹ • x)} by ext x; simp]
  exact MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun m ↦
    MeasurableSet.iUnion fun R ↦ MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun ((hlim _).comp (measurable_const_smul g⁻¹))
        ((hobs m).comp (measurable_const_smul g⁻¹))

private lemma ae_recovery_of_pair_bound {G Y : Type*} [Group G] [Countable G] [MulAction G Y]
    [MeasurableSpace Y] [MeasurableConstSMul G Y] {η : Measure Y} [SMulInvariantMeasure G Y η]
    {lim : ℕ → Y → Bool} {idx : ℕ → ℕ → ℕ} {obs : ℕ → Y → Bool}
    (hbound : ∀ m r : ℕ, η {x | lim (idx m r) x ≠ obs m x} ≤ (2⁻¹ : ℝ≥0∞) ^ r) :
    η {x | ∀ (g : G) (m : ℕ), ∃ R : ℕ, ∀ r ≥ R,
      lim (idx m r) (g⁻¹ • x) = obs m (g⁻¹ • x)}ᶜ = 0 := by
  change η {x | ¬ ∀ (g : G) (m : ℕ), ∃ R : ℕ, ∀ r ≥ R,
    lim (idx m r) (g⁻¹ • x) = obs m (g⁻¹ • x)} = 0
  rw [← ae_iff, ae_all_iff]
  intro g
  rw [ae_all_iff]
  intro m
  have hsum : ∑' r : ℕ, η {x | lim (idx m r) x ≠ obs m x} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (hbound m))
    rw [ENNReal.tsum_geometric, one_sub_two_inv_ennreal, inv_inv]
    exact ENNReal.ofNat_ne_top
  have hbc := (MeasureTheory.measurePreserving_smul g⁻¹ η).quasiMeasurePreserving.ae
    (MeasureTheory.ae_eventually_notMem hsum)
  filter_upwards [hbc] with x hx
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hx
  exact ⟨R, fun r hr ↦ not_not.mp (hR r hr)⟩

/-- **Ornstein–Weiss Bernoulli isomorphism theorem**: let `G` be a countable infinite group
admitting Følner sets, and let `(K₁, ν₁)` and `(K₂, ν₂)` be standard Borel probability spaces. If
the generalized Bernoulli shifts `G ↷ (BernoulliShift G K₁, measure G ν₁)` and
`G ↷ (BernoulliShift G K₂, measure G ν₂)` have equal amenable Kolmogorov–Sinai entropy, then they
are mod-zero measurably conjugate (D. S. Ornstein and B. Weiss (1987), *Entropy and isomorphism
theorems for actions of amenable groups*, J. Analyse Math. 48, 1–141, doi:10.1007/BF02790325,
Chapter III, Theorem 6). -/
@[megatheorem_corollary]
theorem ornstein_weiss_bernoulli_isomorphism
    {G : Type*} [Group G] [Countable G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {K₁ : Type*} {K₂ : Type*} [MeasurableSpace K₁] [StandardBorelSpace K₁]
    [MeasurableSpace K₂] [StandardBorelSpace K₂]
    (ν₁ : Measure K₁) (ν₂ : Measure K₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hent : amenableKSEntropy G (measure G ν₁) = amenableKSEntropy G (measure G ν₂)) :
    IsModZeroConjugate G (measure G ν₁) (measure G ν₂) := by
  classical
  by_cases h0 : amenableKSEntropy G (measure G ν₁) = 0
  · obtain ⟨k₁, rfl⟩ := exists_eq_dirac_of_amenableKSEntropy_eq_zero ν₁ h0
    obtain ⟨k₂, rfl⟩ := exists_eq_dirac_of_amenableKSEntropy_eq_zero ν₂ (hent.symm.trans h0)
    exact isModZeroConjugate_dirac k₁ k₂
  have hpos₁ : 0 < amenableKSEntropy G (measure G ν₁) := pos_iff_ne_zero.mpr h0
  obtain ⟨E₁, hE₁_m, hE₁_p, hE₁_l⟩ := exists_measure_pos_lt_one_of_amenableKSEntropy_pos ν₁ hpos₁
  obtain ⟨E₂, hE₂_m, hE₂_p, hE₂_l⟩ :=
    exists_measure_pos_lt_one_of_amenableKSEntropy_pos ν₂ (hent ▸ hpos₁)
  have _ : IsEssentiallyFree G (BernoulliShift G K₁) (measure G ν₁) :=
    isEssentiallyFree_of_exists_measure_lt_one ν₁ hE₁_m hE₁_p hE₁_l
  have _ : IsEssentiallyFree G (BernoulliShift G K₂) (measure G ν₂) :=
    isEssentiallyFree_of_exists_measure_lt_one ν₂ hE₂_m hE₂_p hE₂_l
  obtain ⟨u, hu_meas, hu_sep⟩ := exists_separating_bool_seq (G := G) (K := K₁)
  obtain ⟨v, hv_meas, hv_sep⟩ := exists_separating_bool_seq (G := G) (K := K₂)
  let Y₁ := BernoulliShift G K₁
  let Y₂ := BernoulliShift G K₂
  let η₁ : Measure Y₁ := measure G ν₁
  let η₂ : Measure Y₂ := measure G ν₂
  have hstep : ∀ (k : ℕ) (st : BackForthState G Y₁ Y₂ η₁ η₂ k),
      ∃ st' : BackForthState G Y₁ Y₂ η₁ η₂ (k + 1),
        (∀ j : Fin k, η₁ {x | st'.P x j.castSucc ≠ st.P x j} ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 2)) ∧
        (∀ j : Fin k, η₂ {y | st'.Q y j.castSucc ≠ st.Q y j} ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 2)) ∧
        (∀ n, k = 2 * n → ∀ x, st'.P x (Fin.last k) = u n.unpair.1 x) ∧
        (∀ n, k = 2 * n + 1 → ∀ y, st'.Q y (Fin.last k) = v n.unpair.1 y) := by
    intro k st
    have hε : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hofReal : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) = (2⁻¹ : ℝ≥0∞) ^ (k + 2) := by
      rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    let snocFn : (Fin k → Bool) × Bool → (Fin (k + 1) → Bool) := fun p ↦ boolSnoc p.1 p.2
    by_cases heven : Even k
    · let n : ℕ := k / 2
      have hkn : k = 2 * n := by obtain ⟨r, rfl⟩ := heven; omega
      let R₁ : Y₁ → Bool := u n.unpair.1
      have hR₁ : Measurable R₁ := hu_meas n.unpair.1
      have hle : amenableKSEntropy G
          (η₁.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G fun x ↦ (st.P x, R₁ x))) ≤
          amenableKSEntropy G η₂ := hent ▸ MeasureTheory.amenableKSEntropy_le_of_isModZeroFactor
        ⟨_, PaperLib.Dynamics.Ergodic.OrnsteinWeiss.isModZeroFactorMap_processMap
          (st.hP.prodMk hR₁)⟩
      obtain ⟨Q', S, hQ', hS, hjoint, herr⟩ :=
        PaperLib.Dynamics.Ergodic.OrnsteinWeiss.ornstein_weiss_bernoulli_extension hG η₂ ν₁
          st.Q st.P R₁ st.hQ st.hP hR₁ st.hdist.symm hle hε
      refine ⟨⟨fun x ↦ boolSnoc (st.P x) (R₁ x), fun y ↦ boolSnoc (Q' y) (S y),
        (measurable_of_finite snocFn).comp (st.hP.prodMk hR₁),
        (measurable_of_finite snocFn).comp (hQ'.prodMk hS),
        snoc_processMap_eq st.hP hR₁ hQ' hS hjoint.symm⟩, ?_, ?_, ?_, ?_⟩
      · intro j
        rw [show {x | boolSnoc (st.P x) (R₁ x) j.castSucc ≠ st.P x j} = ∅ by ext x; simp,
          measure_empty]
        exact zero_le
      · intro j
        have hsub : {y | boolSnoc (Q' y) (S y) j.castSucc ≠ st.Q y j} ⊆ {y | Q' y ≠ st.Q y} :=
          fun y hy heq ↦ hy (by simp [heq])
        exact (measure_mono hsub).trans (herr.le.trans_eq hofReal)
      · intro n' hn' x
        have : n = n' := by omega
        subst this; simp [R₁]
      · intro n' hn'; omega
    · let n : ℕ := k / 2
      have hkn : k = 2 * n + 1 := by
        rw [Nat.not_even_iff_odd] at heven; obtain ⟨r, rfl⟩ := heven; omega
      let R₂ : Y₂ → Bool := v n.unpair.1
      have hR₂ : Measurable R₂ := hv_meas n.unpair.1
      have hle : amenableKSEntropy G
          (η₂.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G fun y ↦ (st.Q y, R₂ y))) ≤
          amenableKSEntropy G η₁ :=
        hent.symm ▸ MeasureTheory.amenableKSEntropy_le_of_isModZeroFactor
          ⟨_, PaperLib.Dynamics.Ergodic.OrnsteinWeiss.isModZeroFactorMap_processMap
            (st.hQ.prodMk hR₂)⟩
      obtain ⟨P', T, hP', hT, hjoint, herr⟩ :=
        PaperLib.Dynamics.Ergodic.OrnsteinWeiss.ornstein_weiss_bernoulli_extension hG η₁ ν₂
          st.P st.Q R₂ st.hP st.hQ hR₂ st.hdist hle hε
      refine ⟨⟨fun x ↦ boolSnoc (P' x) (T x), fun y ↦ boolSnoc (st.Q y) (R₂ y),
        (measurable_of_finite snocFn).comp (hP'.prodMk hT),
        (measurable_of_finite snocFn).comp (st.hQ.prodMk hR₂),
        snoc_processMap_eq hP' hT st.hQ hR₂ hjoint⟩, ?_, ?_, ?_, ?_⟩
      · intro j
        have hsub : {x | boolSnoc (P' x) (T x) j.castSucc ≠ st.P x j} ⊆ {x | P' x ≠ st.P x} :=
          fun x hx heq ↦ hx (by simp [heq])
        exact (measure_mono hsub).trans (herr.le.trans_eq hofReal)
      · intro j
        rw [show {y | boolSnoc (st.Q y) (R₂ y) j.castSucc ≠ st.Q y j} = ∅ by ext y; simp,
          measure_empty]
        exact zero_le
      · intro n' hn'; omega
      · intro n' hn' y
        have : n = n' := by omega
        subst this; simp [R₂]
  let st0 : BackForthState G Y₁ Y₂ η₁ η₂ 0 :=
    { P := fun _ ↦ Fin.elim0
      Q := fun _ ↦ Fin.elim0
      hP := measurable_const
      hQ := measurable_const
      hdist := by
        change η₁.map (fun _ : Y₁ ↦ ofFn (fun _ : G ↦ (Fin.elim0 : Fin 0 → Bool))) =
          η₂.map (fun _ : Y₂ ↦ ofFn (fun _ : G ↦ (Fin.elim0 : Fin 0 → Bool)))
        rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ] }
  let seq : (k : ℕ) → BackForthState G Y₁ Y₂ η₁ η₂ k :=
    Nat.rec st0 fun k st ↦ (hstep k st).choose
  let stageP (k j : ℕ) (x : Y₁) : Bool := if h : j < k then (seq k).P x ⟨j, h⟩ else false
  let stageQ (k j : ℕ) (y : Y₂) : Bool := if h : j < k then (seq k).Q y ⟨j, h⟩ else false
  have hstageP_meas (k j : ℕ) : Measurable (stageP k j) := by
    by_cases h : j < k <;> simp only [stageP, h, ↓reduceDIte]
    · exact (measurable_pi_apply ⟨j, h⟩).comp (seq k).hP
    · exact measurable_const
  have hstageQ_meas (k j : ℕ) : Measurable (stageQ k j) := by
    by_cases h : j < k <;> simp only [stageQ, h, ↓reduceDIte]
    · exact (measurable_pi_apply ⟨j, h⟩).comp (seq k).hQ
    · exact measurable_const
  let pLim (j : ℕ) (x : Y₁) : Bool := decide (∃ N : ℕ, ∀ k ≥ N, stageP k j x = true)
  let qLim (j : ℕ) (y : Y₂) : Bool := decide (∃ N : ℕ, ∀ k ≥ N, stageQ k j y = true)
  have hpLim_meas (j : ℕ) : Measurable (pLim j) :=
    measurable_eventually_true fun k ↦ hstageP_meas k j
  have hqLim_meas (j : ℕ) : Measurable (qLim j) :=
    measurable_eventually_true fun k ↦ hstageQ_meas k j
  have hpLim_diff (j k₀ : ℕ) (hjk : j < k₀) :
      η₁ {x | pLim j x ≠ stageP k₀ j x} ≤ (2⁻¹ : ℝ≥0∞) ^ (k₀ + 1) :=
    measure_eventually_true_ne_le fun l ↦ by
      have hjl : j < k₀ + l := by omega
      have hjl1 : j < k₀ + l + 1 := by omega
      have hspec := (hstep (k₀ + l) (seq (k₀ + l))).choose_spec.1 ⟨j, hjl⟩
      have heq : {x | stageP (k₀ + l + 1) j x ≠ stageP (k₀ + l) j x} =
          {x | ((hstep (k₀ + l) (seq (k₀ + l))).choose).P x (⟨j, hjl⟩ : Fin (k₀ + l)).castSucc ≠
            (seq (k₀ + l)).P x ⟨j, hjl⟩} := by
        ext x; simp only [stageP, hjl, hjl1, ↓reduceDIte]; rfl
      rw [heq]; exact hspec
  have hqLim_diff (j k₀ : ℕ) (hjk : j < k₀) :
      η₂ {y | qLim j y ≠ stageQ k₀ j y} ≤ (2⁻¹ : ℝ≥0∞) ^ (k₀ + 1) :=
    measure_eventually_true_ne_le fun l ↦ by
      have hjl : j < k₀ + l := by omega
      have hjl1 : j < k₀ + l + 1 := by omega
      have hspec := (hstep (k₀ + l) (seq (k₀ + l))).choose_spec.2.1 ⟨j, hjl⟩
      have heq : {y | stageQ (k₀ + l + 1) j y ≠ stageQ (k₀ + l) j y} =
          {y | ((hstep (k₀ + l) (seq (k₀ + l))).choose).Q y (⟨j, hjl⟩ : Fin (k₀ + l)).castSucc ≠
            (seq (k₀ + l)).Q y ⟨j, hjl⟩} := by
        ext y; simp only [stageQ, hjl, hjl1, ↓reduceDIte]; rfl
      rw [heq]; exact hspec
  let Φ₁ : Y₁ → BernoulliShift G (ℕ → Bool) :=
    PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G (fun x j ↦ pLim j x)
  let Φ₂ : Y₂ → BernoulliShift G (ℕ → Bool) :=
    PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G (fun y j ↦ qLim j y)
  have hΦ₁_meas : Measurable Φ₁ :=
    PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap (Measurable.of_eval hpLim_meas)
  have hΦ₂_meas : Measurable Φ₂ :=
    PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap (Measurable.of_eval hqLim_meas)
  have hmap_eq : η₁.map Φ₁ = η₂.map Φ₂ := by
    have _ : IsProbabilityMeasure (η₁.map Φ₁) :=
      ⟨by rw [Measure.map_apply hΦ₁_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine measure_eq_of_cyl_nat_bool fun S c ↦ ?_
    let cyl : Set (BernoulliShift G (ℕ → Bool)) := {ω | ∀ p ∈ S, ω p.1 p.2 = c p}
    have hcyl_meas : MeasurableSet cyl := by
      rw [show cyl = ⋂ p ∈ S, (fun ω : BernoulliShift G (ℕ → Bool) ↦ ω p.1 p.2) ⁻¹' {c p} by
        ext ω; simp [cyl]]
      exact MeasurableSet.biInter S.countable_toSet fun p _ ↦
        ((measurable_pi_apply p.2).comp (measurable_eval p.1)) (.singleton (c p))
    have hreal_eq : (η₁.map Φ₁).real cyl = (η₂.map Φ₂).real cyl := by
      refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      have hpow_tendsto : Tendsto (fun k : ℕ ↦ 2 * (S.card : ℝ) * (2⁻¹ : ℝ) ^ (k + 1))
          atTop (nhds 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
          (by positivity) (by norm_num)).comp (tendsto_add_atTop_nat 1)
        simpa using h1.const_mul (2 * (S.card : ℝ))
      obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hpow_tendsto ε hε
      let k : ℕ := max k₀ (S.sup Prod.snd + 1)
      have hp_lt (p : G × ℕ) (hp : p ∈ S) : p.2 < k :=
        lt_of_le_of_lt (Finset.le_sup (f := Prod.snd) hp)
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      let L₁ : Set Y₁ := {x | ∀ p ∈ S, pLim p.2 (p.1⁻¹ • x) = c p}
      let L₂ : Set Y₂ := {y | ∀ p ∈ S, qLim p.2 (p.1⁻¹ • y) = c p}
      let S₁ : Set Y₁ := {x | ∀ p ∈ S, stageP k p.2 (p.1⁻¹ • x) = c p}
      let S₂ : Set Y₂ := {y | ∀ p ∈ S, stageQ k p.2 (p.1⁻¹ • y) = c p}
      have hE_eq : η₁ S₁ = η₂ S₂ := by
        let D : Set (BernoulliShift G (Fin k → Bool)) :=
          {z | ∀ (p : G × ℕ), p ∈ S → if h : p.2 < k then z p.1 ⟨p.2, h⟩ = c p else True}
        have hD_meas : MeasurableSet D := by
          rw [show D = ⋂ p ∈ S, {z : BernoulliShift G (Fin k → Bool) |
              if h : p.2 < k then z p.1 ⟨p.2, h⟩ = c p else True} by ext z; simp [D]]
          refine MeasurableSet.biInter S.countable_toSet fun p _ ↦ ?_
          by_cases hp : p.2 < k
          · simp only [hp, ↓reduceDIte]
            exact measurableSet_eq_fun
              ((measurable_pi_apply (⟨p.2, hp⟩ : Fin k)).comp (measurable_eval p.1))
              measurable_const
          · simp [hp]
        have h1 : S₁ = PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G (seq k).P ⁻¹' D := by
          ext x
          simp only [S₁, D, Set.mem_ofPred_eq, Set.mem_preimage,
            PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap_apply]
          exact forall₂_congr fun p hp ↦ by simp [stageP, hp_lt p hp]
        have h2 : S₂ = PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G (seq k).Q ⁻¹' D := by
          ext y
          simp only [S₂, D, Set.mem_ofPred_eq, Set.mem_preimage,
            PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap_apply]
          exact forall₂_congr fun p hp ↦ by simp [stageQ, hp_lt p hp]
        rw [h1, h2,
          ← Measure.map_apply
            (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap (seq k).hP) hD_meas,
          ← Measure.map_apply
            (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap (seq k).hQ) hD_meas,
          (seq k).hdist]
      have hdiff₁ : |η₁.real L₁ - η₁.real S₁| ≤ (S.card : ℝ) * (2⁻¹ : ℝ) ^ (k + 1) :=
        abs_cyl_stage_sub_le (η := η₁) hpLim_meas (hstageP_meas k) S c
          fun p hp ↦ hpLim_diff p.2 k (hp_lt p hp)
      have hdiff₂ : |η₂.real L₂ - η₂.real S₂| ≤ (S.card : ℝ) * (2⁻¹ : ℝ) ^ (k + 1) :=
        abs_cyl_stage_sub_le (η := η₂) hqLim_meas (hstageQ_meas k) S c
          fun p hp ↦ hqLim_diff p.2 k (hp_lt p hp)
      have hmap1 : (η₁.map Φ₁).real cyl = η₁.real L₁ := by
        rw [Measure.real, Measure.real, Measure.map_apply hΦ₁_meas hcyl_meas]; rfl
      have hmap2 : (η₂.map Φ₂).real cyl = η₂.real L₂ := by
        rw [Measure.real, Measure.real, Measure.map_apply hΦ₂_meas hcyl_meas]; rfl
      have hEreal : η₁.real S₁ = η₂.real S₂ := congrArg ENNReal.toReal hE_eq
      have hnn : 0 ≤ 2 * (S.card : ℝ) * (2⁻¹ : ℝ) ^ (k + 1) :=
        mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
          (pow_nonneg (inv_nonneg.mpr zero_le_two) _)
      have hlt : 2 * (S.card : ℝ) * (2⁻¹ : ℝ) ^ (k + 1) < ε := by
        have hd := hk₀ k (le_max_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd
      have htri : |η₁.real L₁ - η₂.real L₂| ≤
          |η₁.real L₁ - η₁.real S₁| + |η₂.real L₂ - η₂.real S₂| := by
        rw [show η₁.real L₁ - η₂.real L₂ = (η₁.real L₁ - η₁.real S₁) - (η₂.real L₂ - η₂.real S₂) by
          rw [hEreal]; exact (sub_sub_sub_cancel_right _ _ _).symm]
        exact abs_sub _ _
      rw [hmap1, hmap2]
      refine (htri.trans (add_le_add hdiff₁ hdiff₂)).trans ?_
      rw [← two_mul, ← mul_assoc]
      exact hlt.le
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq
  let A₁ : Set Y₁ := {x | ∀ (g : G) (m : ℕ), ∃ R : ℕ, ∀ r ≥ R,
    pLim (2 * Nat.pair m r) (g⁻¹ • x) = u m (g⁻¹ • x)}
  let A₂ : Set Y₂ := {y | ∀ (g : G) (m : ℕ), ∃ R : ℕ, ∀ r ≥ R,
    qLim (2 * Nat.pair m r + 1) (g⁻¹ • y) = v m (g⁻¹ • y)}
  have hA₁_meas : MeasurableSet A₁ :=
    measurableSet_recovery hpLim_meas hu_meas fun m r ↦ 2 * Nat.pair m r
  have hA₂_meas : MeasurableSet A₂ :=
    measurableSet_recovery hqLim_meas hv_meas fun m r ↦ 2 * Nat.pair m r + 1
  have h2inv_le_one : (2⁻¹ : ℝ≥0∞) ≤ 1 := by simp
  have hA₁_null : η₁ A₁ᶜ = 0 := ae_recovery_of_pair_bound fun m r ↦ by
    let n := Nat.pair m r
    have hstage (x : Y₁) : stageP (2 * n + 1) (2 * n) x = u m x := by
      have h := (hstep (2 * n) (seq (2 * n))).choose_spec.2.2.1 n rfl x
      rw [Nat.unpair_pair] at h; simp only [stageP, Nat.lt_succ_self, ↓reduceDIte]; exact h
    have hdiff : η₁ {x | pLim (2 * n) x ≠ u m x} ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n + 2) := by
      simpa only [hstage] using hpLim_diff (2 * n) (2 * n + 1) (Nat.lt_succ_self _)
    exact hdiff.trans
      (pow_le_pow_right_of_le_one' h2inv_le_one (by have := Nat.right_le_pair m r; omega))
  have hA₂_null : η₂ A₂ᶜ = 0 := ae_recovery_of_pair_bound fun m r ↦ by
    let n := Nat.pair m r
    have hstage (y : Y₂) : stageQ (2 * n + 2) (2 * n + 1) y = v m y := by
      have h := (hstep (2 * n + 1) (seq (2 * n + 1))).choose_spec.2.2.2 n rfl y
      rw [Nat.unpair_pair] at h; simp only [stageQ, Nat.lt_succ_self, ↓reduceDIte]; exact h
    have hdiff : η₂ {y | qLim (2 * n + 1) y ≠ v m y} ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n + 3) := by
      simpa only [hstage] using hqLim_diff (2 * n + 1) (2 * n + 2) (Nat.lt_succ_self _)
    exact hdiff.trans
      (pow_le_pow_right_of_le_one' h2inv_le_one (by have := Nat.right_le_pair m r; omega))
  have hinj₁ : Set.InjOn Φ₁ A₁ := fun x₁ hx₁ x₂ hx₂ hΦ ↦ hu_sep x₁ x₂ fun g m ↦ by
    obtain ⟨R₁, hR₁⟩ := hx₁ g m; obtain ⟨R₂, hR₂⟩ := hx₂ g m
    have heq : pLim (2 * Nat.pair m (max R₁ R₂)) (g⁻¹ • x₁) =
        pLim (2 * Nat.pair m (max R₁ R₂)) (g⁻¹ • x₂) := congrFun (congrFun hΦ g) _
    rwa [hR₁ _ (le_max_left R₁ R₂), hR₂ _ (le_max_right R₁ R₂)] at heq
  have hinj₂ : Set.InjOn Φ₂ A₂ := fun y₁ hy₁ y₂ hy₂ hΦ ↦ hv_sep y₁ y₂ fun g m ↦ by
    obtain ⟨R₁, hR₁⟩ := hy₁ g m; obtain ⟨R₂, hR₂⟩ := hy₂ g m
    have heq : qLim (2 * Nat.pair m (max R₁ R₂) + 1) (g⁻¹ • y₁) =
        qLim (2 * Nat.pair m (max R₁ R₂) + 1) (g⁻¹ • y₂) := congrFun (congrFun hΦ g) _
    rwa [hR₁ _ (le_max_left R₁ R₂), hR₂ _ (le_max_right R₁ R₂)] at heq
  exact isModZeroConjugate_of_injOn_conull hΦ₁_meas hΦ₂_meas
    (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap_smul _)
    (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap_smul _)
    hmap_eq hA₁_meas hA₂_meas hA₁_null hA₂_null hinj₁ hinj₂

/-- **Ornstein–Weiss Sinai factor theorem**: let `G` be a countable infinite group admitting Følner
sets, let `(X, μ)` be a standard Borel probability space equipped with an ergodic, essentially
free, measure-preserving action of `G` (where `ErgodicSMul G X μ` includes
`SMulInvariantMeasure G X μ`), and let `(K, ν)` be a standard Borel probability space whose
generalized Bernoulli shift has finite amenable Kolmogorov–Sinai entropy bounded above by
`amenableKSEntropy G μ`. Then `G ↷ (BernoulliShift G K, measure G ν)` is a mod-zero measurable
factor of `G ↷ (X, μ)` (D. S. Ornstein and B. Weiss (1987), *Entropy and isomorphism theorems for
actions of amenable groups*, J. Analyse Math. 48, 1–141, doi:10.1007/BF02790325, Chapter III,
Theorem 5). -/
@[megatheorem_corollary]
theorem ornstein_weiss_sinai_factor
    {G : Type*} [Group G] [Countable G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X]
    [ErgodicSMul G X μ] [IsEssentiallyFree G X μ]
    {K : Type*} [MeasurableSpace K] [StandardBorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (hfin : amenableKSEntropy G (measure G ν) ≠ ⊤)
    (hle : amenableKSEntropy G (measure G ν) ≤ amenableKSEntropy G μ) :
    IsModZeroFactor G (measure G ν) μ := by
  let r : ℝ := (amenableKSEntropy G (measure G ν)).toReal
  let n : ℕ := max 2 (Nat.ceil (Real.exp r))
  have hn : 2 ≤ n := le_max_left 2 _
  obtain ⟨ν₀, hν₀_prob, hsum, _⟩ :=
    MeasureTheory.exists_probabilityMeasure_fin_shannonEntropy_eq hn ENNReal.toReal_nonneg
      (le_log_max_two_ceil_exp r)
  have hent : amenableKSEntropy G (measure G ν₀) = amenableKSEntropy G (measure G ν) := by
    rw [amenableKSEntropy_eq_of_hasFoelnerSets hG ν₀, hsum, ENNReal.ofReal_toReal hfin]
  have hfac₁ : IsModZeroFactor G (measure G ν) (measure G ν₀) :=
    (ornstein_weiss_bernoulli_isomorphism hG ν₀ ν hent).isModZeroFactor_right
  let P : X → Unit := fun _ ↦ ()
  let Q : BernoulliShift G (Fin n) → Unit := fun _ ↦ ()
  let R : BernoulliShift G (Fin n) → Fin n := fun ω ↦ ω 1
  have hdist : μ.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G P) =
      (measure G ν₀).map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G Q) := by
    change μ.map (fun _ : X ↦ ofFn (fun _ : G ↦ ())) =
      (measure G ν₀).map (fun _ : BernoulliShift G (Fin n) ↦ ofFn (fun _ : G ↦ ()))
    rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  have hle_ext : amenableKSEntropy G
      ((measure G ν₀).map
        (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G fun ω ↦ (Q ω, R ω))) ≤
      amenableKSEntropy G μ :=
    (MeasureTheory.amenableKSEntropy_le_of_isModZeroFactor
      ⟨_, PaperLib.Dynamics.Ergodic.OrnsteinWeiss.isModZeroFactorMap_processMap
        (measurable_const.prodMk (measurable_eval 1))⟩).trans (hent.le.trans hle)
  obtain ⟨P', S, hP', hS, hjoint, _⟩ :=
    PaperLib.Dynamics.Ergodic.OrnsteinWeiss.ornstein_weiss_bernoulli_extension hG μ ν₀ P Q R
      measurable_const measurable_const (measurable_eval 1) hdist hle_ext zero_lt_one
  have hS_law : μ.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G S) = measure G ν₀ := by
    have hmap := congrArg (Measure.map (mapBase G Prod.snd)) hjoint
    rw [Measure.map_map (measurable_mapBase measurable_snd)
        (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap (hP'.prodMk hS)),
      Measure.map_map (measurable_mapBase measurable_snd)
        (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap
          (measurable_const.prodMk (measurable_eval 1)))] at hmap
    change μ.map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G S) =
      (measure G ν₀).map (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G R) at hmap
    simpa [R, PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap_eval_one] using hmap
  have hfac₂ : IsModZeroFactor G (measure G ν₀) μ :=
    ⟨PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap G S,
      ⟨⟨PaperLib.Dynamics.Ergodic.OrnsteinWeiss.measurable_processMap hS, hS_law⟩,
        fun g ↦ Eventually.of_forall (PaperLib.Dynamics.Ergodic.OrnsteinWeiss.processMap_smul S g)⟩⟩
  exact hfac₁.trans hfac₂

/-! ### Proved `@[megatheorem_corollary]` Consequences -/

/-- **Complete entropy invariant for generalized Bernoulli shifts**: for any countable infinite
group `G` admitting Følner sets and any standard Borel probability spaces `(K₁, ν₁)` and
`(K₂, ν₂)`, the generalized Bernoulli shifts `(BernoulliShift G K₁, measure G ν₁)` and
`(BernoulliShift G K₂, measure G ν₂)` are mod-zero measurably conjugate if and only if they have
equal amenable Kolmogorov–Sinai entropy. -/
@[megatheorem_corollary]
theorem isModZeroConjugate_iff_amenableKSEntropy_eq
    {G : Type*} [Group G] [Countable G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {K₁ K₂ : Type*} [MeasurableSpace K₁] [StandardBorelSpace K₁]
    [MeasurableSpace K₂] [StandardBorelSpace K₂]
    (ν₁ : Measure K₁) (ν₂ : Measure K₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    IsModZeroConjugate G (measure G ν₁) (measure G ν₂) ↔
      amenableKSEntropy G (measure G ν₁) = amenableKSEntropy G (measure G ν₂) :=
  ⟨MeasureTheory.amenableKSEntropy_congr, ornstein_weiss_bernoulli_isomorphism hG ν₁ ν₂⟩

private lemma exists_ulift_prod_self_of_base
    {G : Type*} [Group G] {K : Type u} [MeasurableSpace K] {ν : Measure K}
    {K₁ : Type} [mK₁ : MeasurableSpace K₁] [StandardBorelSpace K₁]
    (ν₁ : Measure K₁) [IsProbabilityMeasure ν₁] (E₁ : Set K₁)
    (hE₁ : MeasurableSet E₁) (hE₁_pos : 0 < ν₁ E₁) (hE₁_lt : ν₁ E₁ < 1)
    (hconj : IsModZeroConjugate G (measure G ν) (measure G (ν₁.prod ν₁))) :
    ∃ (K₀ : Type u) (_ : MeasurableSpace K₀) (_ : StandardBorelSpace K₀)
      (ν₀ : Measure K₀) (_ : IsProbabilityMeasure ν₀) (E₀ : Set K₀),
      MeasurableSet E₀ ∧ 0 < ν₀ E₀ ∧ ν₀ E₀ < 1 ∧
      IsModZeroConjugate G (measure G ν) (measure G (ν₀.prod ν₀)) := by
  let _ : MeasurableSpace (ULift.{u} K₁) := MeasurableSpace.comap ULift.down mK₁
  have _ : StandardBorelSpace (ULift.{u} K₁) := standardBorelSpace_ulift
  let e : K₁ ≃ᵐ ULift.{u} K₁ := measurableEquivULift.{u} K₁
  let ν₀ : Measure (ULift.{u} K₁) := ν₁.map e
  have _ : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have he : MeasurePreserving e ν₁ ν₀ := ⟨e.measurable, rfl⟩
  let E₀ : Set (ULift.{u} K₁) := e.symm ⁻¹' E₁
  have hE₀ : MeasurableSet E₀ := e.symm.measurable hE₁
  have hE₀_eq : ν₀ E₀ = ν₁ E₁ := by
    rw [Measure.map_apply e.measurable hE₀, show e ⁻¹' E₀ = E₁ by ext x; simp [E₀]]
  exact ⟨ULift.{u} K₁, inferInstance, inferInstance, ν₀, inferInstance, E₀, hE₀,
    hE₀_eq ▸ hE₁_pos, hE₀_eq ▸ hE₁_lt,
    hconj.trans (isModZeroConjugate_of_measurableEquiv_base (e.prodCongr e) (he.prod he))⟩

/-- **Product-base square root of positive-entropy generalized Bernoulli shifts**: for any
countable infinite group `G` admitting Følner sets and any standard Borel probability space
`(K, ν)` whose generalized Bernoulli shift has strictly positive amenable Kolmogorov–Sinai entropy,
there exist a standard Borel probability space `(K₀, ν₀)` in the same universe as `K` and a
measurable subset `E₀ ⊆ K₀` with `0 < ν₀ E₀ < 1` such that `(BernoulliShift G K, measure G ν)` is
mod-zero measurably conjugate to `(BernoulliShift G (K₀ × K₀), measure G (ν₀.prod ν₀))`. -/
@[megatheorem_corollary]
theorem exists_isModZeroConjugate_bernoulliShift_prod_self
    {G : Type u} [Group G] [Countable G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {K : Type v} [MeasurableSpace K] [StandardBorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (hpos : 0 < amenableKSEntropy G (measure G ν)) :
    ∃ (K₀ : Type v) (_ : MeasurableSpace K₀) (_ : StandardBorelSpace K₀)
      (ν₀ : Measure K₀) (_ : IsProbabilityMeasure ν₀) (E₀ : Set K₀),
      MeasurableSet E₀ ∧ 0 < ν₀ E₀ ∧ ν₀ E₀ < 1 ∧
      IsModZeroConjugate G (measure G ν) (measure G (ν₀.prod ν₀)) := by
  by_cases htop : amenableKSEntropy G (measure G ν) = ⊤
  · have : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
    obtain ⟨c, hc_prob, hc_pos, hc_lt, _, _⟩ :=
      MeasureTheory.exists_probabilityMeasure_bool_two_mul_shannonEntropy_le zero_lt_one
    let ν₁ : Measure (BernoulliShift (Multiplicative ℤ) Bool) := measure (Multiplicative ℤ) c
    have _ : NullSingletonClass ν₁ :=
      nullSingletonClass_measure_of_exists_measure_lt_one c (.singleton true) hc_pos hc_lt
    have _ : NullSingletonClass (ν₁.prod ν₁) := nullSingletonClass_prod_left ν₁ ν₁
    let E₁ : Set (BernoulliShift (Multiplicative ℤ) Bool) := {ω | ω 1 = true}
    have hE₁_meas : MeasurableSet E₁ := (measurable_eval (1 : Multiplicative ℤ)) (.singleton true)
    have hE₁_eq : ν₁ E₁ = c {true} := by
      rw [show E₁ = {ω : BernoulliShift (Multiplicative ℤ) Bool |
            ∀ g ∈ ({1} : Finset (Multiplicative ℤ)), ω g ∈ ({true} : Set Bool)} by
          ext ω; simp [E₁],
        measure_pi c (fun _ _ ↦ .singleton true), Finset.prod_singleton]
    have hent_prod : amenableKSEntropy G (measure G (ν₁.prod ν₁)) = ⊤ :=
      amenableKSEntropy_eq_top_of_nullSingletonClass (ν₁.prod ν₁)
    exact exists_ulift_prod_self_of_base ν₁ E₁ hE₁_meas (hE₁_eq ▸ hc_pos) (hE₁_eq ▸ hc_lt)
      (ornstein_weiss_bernoulli_isomorphism hG ν (ν₁.prod ν₁) (htop.trans hent_prod.symm))
  · let h : ℝ := (amenableKSEntropy G (measure G ν)).toReal
    let r : ℝ := h / 2
    have hr_pos : 0 < r := half_pos (ENNReal.toReal_pos hpos.ne' htop)
    obtain ⟨ν₁, hν₁_prob, hsum, h01⟩ :=
      MeasureTheory.exists_probabilityMeasure_fin_shannonEntropy_eq (le_max_left 2 _) hr_pos.le
        (le_log_max_two_ceil_exp r)
    have hent_prod : amenableKSEntropy G (measure G (ν₁.prod ν₁)) =
        amenableKSEntropy G (measure G ν) := by
      rw [amenableKSEntropy_eq_of_hasFoelnerSets hG (ν₁.prod ν₁),
        sum_negMulLog_prod_measureReal ν₁ ν₁, hsum, show r + r = h by dsimp only [r]; ring,
        ENNReal.ofReal_toReal htop]
    have ⟨h0_pos, h0_lt⟩ := h01 hr_pos
    exact exists_ulift_prod_self_of_base ν₁ {⟨0, by omega⟩} (.singleton _) h0_pos h0_lt
      (ornstein_weiss_bernoulli_isomorphism hG ν (ν₁.prod ν₁) hent_prod.symm)

/-- **Cartesian-square decomposition of positive-entropy generalized Bernoulli shifts**: for any
countable infinite group `G` admitting Følner sets and any standard Borel probability space
`(K, ν)` whose generalized Bernoulli shift has strictly positive amenable Kolmogorov–Sinai entropy,
`(BernoulliShift G K, measure G ν)` is mod-zero measurably conjugate to the Cartesian square
`((measure G ν₀).prod (measure G ν₀))` of an essentially free generalized Bernoulli shift over a
standard Borel probability space `(K₀, ν₀)` in the same universe as `K`. -/
@[megatheorem_corollary]
theorem exists_isModZeroConjugate_prod_self_of_amenableKSEntropy_pos
    {G : Type u} [Group G] [Countable G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {K : Type v} [MeasurableSpace K] [StandardBorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (hpos : 0 < amenableKSEntropy G (measure G ν)) :
    ∃ (K₀ : Type v) (_ : MeasurableSpace K₀) (_ : StandardBorelSpace K₀)
      (ν₀ : Measure K₀) (_ : IsProbabilityMeasure ν₀) (E₀ : Set K₀),
      MeasurableSet E₀ ∧ 0 < ν₀ E₀ ∧ ν₀ E₀ < 1 ∧
      IsEssentiallyFree G (BernoulliShift G K₀) (measure G ν₀) ∧
      IsModZeroConjugate G (measure G ν) ((measure G ν₀).prod (measure G ν₀)) := by
  obtain ⟨K₀, mK₀, hSB₀, ν₀, hprob₀, E₀, hE₀, hE₀_pos, hE₀_lt, hconj⟩ :=
    exists_isModZeroConjugate_bernoulliShift_prod_self hG ν hpos
  exact ⟨K₀, mK₀, hSB₀, ν₀, hprob₀, E₀, hE₀, hE₀_pos, hE₀_lt,
    isEssentiallyFree_of_exists_measure_lt_one ν₀ hE₀ hE₀_pos hE₀_lt,
    hconj.trans (isModZeroConjugate_prod G ν₀ ν₀)⟩

/-- **Product-coin Bernoulli factor of positive-entropy free ergodic actions**: for any countable
infinite group `G` admitting Følner sets and any standard Borel probability space `(X, μ)`
equipped with an ergodic, essentially free, measure-preserving `G`-action satisfying
`0 < amenableKSEntropy G μ`, there exists a probability measure `ν₀` on `Bool` with
`0 < ν₀ {true} < 1` such that `(BernoulliShift G (Bool × Bool), measure G (ν₀.prod ν₀))` is a
mod-zero measurable factor of `(X, μ)`. -/
@[megatheorem_corollary]
theorem exists_bool_prod_isModZeroFactor_of_amenableKSEntropy_pos
    {G : Type*} [Group G] [Countable G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X]
    [ErgodicSMul G X μ] [IsEssentiallyFree G X μ]
    (hpos : 0 < amenableKSEntropy G μ) :
    ∃ (ν₀ : Measure Bool) (_ : IsProbabilityMeasure ν₀),
      0 < ν₀ {true} ∧ ν₀ {true} < 1 ∧
      IsModZeroFactor G (measure G (ν₀.prod ν₀)) μ := by
  let r : ℝ := if amenableKSEntropy G μ = ⊤ then 1 else (amenableKSEntropy G μ).toReal
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hpos.ne' htop
  have hofReal_r_le : ENNReal.ofReal r ≤ amenableKSEntropy G μ := by
    dsimp only [r]; split_ifs with htop
    · rw [htop]; exact le_top
    · exact (ENNReal.ofReal_toReal htop).le
  obtain ⟨ν₀, hν₀_prob, htrue_pos, htrue_lt, _, h2le⟩ :=
    MeasureTheory.exists_probabilityMeasure_bool_two_mul_shannonEntropy_le hr_pos
  have hent : amenableKSEntropy G (measure G (ν₀.prod ν₀)) =
      ENNReal.ofReal (2 * ∑ b : Bool, Real.negMulLog (ν₀.real {b})) := by
    rw [amenableKSEntropy_eq_of_hasFoelnerSets hG (ν₀.prod ν₀),
      sum_negMulLog_prod_measureReal ν₀ ν₀, two_mul]
  exact ⟨ν₀, hν₀_prob, htrue_pos, htrue_lt,
    ornstein_weiss_sinai_factor hG μ (ν₀.prod ν₀) (hent ▸ ENNReal.ofReal_ne_top)
      (hent.le.trans ((ENNReal.ofReal_le_ofReal h2le).trans hofReal_r_le))⟩

/-- **Finite-alphabet Bernoulli factor of prescribed entropy**: for any countable infinite group
`G` admitting Følner sets, any standard Borel probability space `(X, μ)` equipped with an ergodic,
essentially free, measure-preserving `G`-action, and any `r : ℝ` with `0 ≤ r` and
`ENNReal.ofReal r ≤ amenableKSEntropy G μ`, there exist `n ≥ 2` and a probability measure `ν₀` on
`Fin n` whose generalized Bernoulli shift has amenable Kolmogorov–Sinai entropy `ENNReal.ofReal r`
and is a mod-zero measurable factor of `(X, μ)`. -/
@[megatheorem_corollary]
theorem exists_fin_isModZeroFactor_of_ofReal_le_amenableKSEntropy
    {G : Type*} [Group G] [Countable G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X]
    [ErgodicSMul G X μ] [IsEssentiallyFree G X μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r ≤ amenableKSEntropy G μ) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (ν₀ : Measure (Fin n)) (_ : IsProbabilityMeasure ν₀),
      amenableKSEntropy G (measure G ν₀) = ENNReal.ofReal r ∧
      IsModZeroFactor G (measure G ν₀) μ := by
  let n : ℕ := max 2 (Nat.ceil (Real.exp r))
  have hn : 2 ≤ n := le_max_left 2 _
  obtain ⟨ν₀, hν₀_prob, hsum, _⟩ :=
    MeasureTheory.exists_probabilityMeasure_fin_shannonEntropy_eq hn hr0
      (le_log_max_two_ceil_exp r)
  have hent : amenableKSEntropy G (measure G ν₀) = ENNReal.ofReal r := by
    rw [amenableKSEntropy_eq_of_hasFoelnerSets hG ν₀, hsum]
  have hfin : amenableKSEntropy G (measure G ν₀) ≠ ⊤ := hent ▸ ENNReal.ofReal_ne_top
  have hle : amenableKSEntropy G (measure G ν₀) ≤ amenableKSEntropy G μ := hent.le.trans hr
  exact ⟨n, hn, ν₀, hν₀_prob, hent, ornstein_weiss_sinai_factor hG μ ν₀ hfin hle⟩

/-! ### Non-Degenerate Joint-Hypothesis Witnesses (under standard Lean axioms) -/

/-- Non-degenerate joint-hypothesis witness for `ornstein_weiss_sinai_factor` (under standard Lean
axioms): over `Multiplicative ℤ`, the uniform `Fin 3`-shift and uniform `Fin 2`-shift satisfy all
hypotheses simultaneously with `0 < log 2 ≤ log 3 < ∞`. -/
example :
    ∃ (_ : TauCeti.HasFoelnerSets (Multiplicative ℤ))
      (_ : Countable (Multiplicative ℤ)) (_ : Infinite (Multiplicative ℤ)),
      let μ := measure (Multiplicative ℤ) (uniformOn (Set.univ : Set (Fin 3)))
      let ν := uniformOn (Set.univ : Set (Fin 2))
      ErgodicSMul (Multiplicative ℤ) (BernoulliShift (Multiplicative ℤ) (Fin 3)) μ ∧
      IsEssentiallyFree (Multiplicative ℤ) (BernoulliShift (Multiplicative ℤ) (Fin 3)) μ ∧
      0 < amenableKSEntropy (Multiplicative ℤ) (measure (Multiplicative ℤ) ν) ∧
      amenableKSEntropy (Multiplicative ℤ) (measure (Multiplicative ℤ) ν) ≠ ⊤ ∧
      amenableKSEntropy (Multiplicative ℤ) (measure (Multiplicative ℤ) ν) ≤
        amenableKSEntropy (Multiplicative ℤ) μ := by
  let G := Multiplicative ℤ
  have hCount : Countable G := Countable.of_equiv ℤ Multiplicative.ofAdd
  have hInf : Infinite G :=
    Infinite.of_surjective Multiplicative.toAdd fun z ↦ ⟨Multiplicative.ofAdd z, rfl⟩
  have hG : TauCeti.HasFoelnerSets G := hasFoelnerSets_multiplicative_int
  have h0_pos : 0 < uniformOn (Set.univ : Set (Fin 3)) {0} := by simp [uniformOn_univ]
  have h0_lt : uniformOn (Set.univ : Set (Fin 3)) {0} < 1 := by
    simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, Nat.cast_ofNat, one_div]
    exact ENNReal.inv_lt_one.mpr (by norm_num)
  have hEF : IsEssentiallyFree G (BernoulliShift G (Fin 3))
      (measure G (uniformOn (Set.univ : Set (Fin 3)))) :=
    isEssentiallyFree_of_exists_measure_lt_one _ (.singleton 0) h0_pos h0_lt
  have h2 : amenableKSEntropy G (measure G (uniformOn (Set.univ : Set (Fin 2)))) =
      ENNReal.ofReal (Real.log 2) := by
    simpa using amenableKSEntropy_uniformOn_eq_log_card (K := Fin 2) hG
  have h3 : amenableKSEntropy G (measure G (uniformOn (Set.univ : Set (Fin 3)))) =
      ENNReal.ofReal (Real.log 3) := by
    simpa using amenableKSEntropy_uniformOn_eq_log_card (K := Fin 3) hG
  refine ⟨hG, hCount, hInf, inferInstance, hEF, ?_, ?_, ?_⟩
  · rw [h2, ENNReal.ofReal_pos]; exact Real.log_pos (by norm_num)
  · rw [h2]; exact ENNReal.ofReal_ne_top
  · rw [h2, h3]; exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by norm_num) (by norm_num))

/-- Non-degenerate joint-hypothesis witness for `ornstein_weiss_bernoulli_isomorphism` (under
standard Lean axioms): over `Multiplicative ℤ`, the product-coin shift over `(Fin 2 × Fin 2)` and
the uniform shift over `Fin 4` have equal entropy `log 4` and are mod-zero conjugate. -/
example :
    ∃ (_ : TauCeti.HasFoelnerSets (Multiplicative ℤ)),
      let ν₁ := (uniformOn (Set.univ : Set (Fin 2))).prod (uniformOn (Set.univ : Set (Fin 2)))
      let ν₂ := uniformOn (Set.univ : Set (Fin 4))
      0 < amenableKSEntropy (Multiplicative ℤ) (measure (Multiplicative ℤ) ν₁) ∧
      amenableKSEntropy (Multiplicative ℤ) (measure (Multiplicative ℤ) ν₁) =
        amenableKSEntropy (Multiplicative ℤ) (measure (Multiplicative ℤ) ν₂) ∧
      IsModZeroConjugate (Multiplicative ℤ)
        (measure (Multiplicative ℤ) ν₁) (measure (Multiplicative ℤ) ν₂) := by
  let G := Multiplicative ℤ
  have hG : TauCeti.HasFoelnerSets G := hasFoelnerSets_multiplicative_int
  let ν₂ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  let ν₄ : Measure (Fin 4) := uniformOn (Set.univ : Set (Fin 4))
  have hent₁ : amenableKSEntropy G (measure G (ν₂.prod ν₂)) = ENNReal.ofReal (Real.log 4) := by
    rw [amenableKSEntropy_prod_eq_add hG ν₂ ν₂]
    have hlog2 : amenableKSEntropy G (measure G ν₂) = ENNReal.ofReal (Real.log 2) := by
      simpa [ν₂] using amenableKSEntropy_uniformOn_eq_log_card (K := Fin 2) hG
    rw [hlog2, ← ENNReal.ofReal_add (Real.log_nonneg one_le_two) (Real.log_nonneg one_le_two),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hent₂ : amenableKSEntropy G (measure G ν₄) = ENNReal.ofReal (Real.log 4) := by
    simpa [ν₄] using amenableKSEntropy_uniformOn_eq_log_card (K := Fin 4) hG
  let e : Fin 2 × Fin 2 ≃ᵐ Fin 4 :=
    { toEquiv := finProdFinEquiv
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  have he : MeasurePreserving e (ν₂.prod ν₂) ν₄ := by
    refine ⟨e.measurable, Measure.ext_of_singleton fun y ↦ ?_⟩
    rw [Measure.map_apply e.measurable (.singleton y),
      show e ⁻¹' {y} = {e.symm y} by ext p; exact e.toEquiv.eq_symm_apply.symm]
    rcases e.symm y with ⟨a, b⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp only [ν₂, ν₄, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, Nat.cast_ofNat,
      one_div]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  refine ⟨hG, ?_, hent₁.trans hent₂.symm, isModZeroConjugate_of_measurableEquiv_base e he⟩
  rw [hent₁, ENNReal.ofReal_pos]; exact Real.log_pos (by norm_num)

end PaperLib.MulAction.BernoulliShift
