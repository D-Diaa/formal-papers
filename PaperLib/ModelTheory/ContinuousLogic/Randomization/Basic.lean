module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import Mathlib.ModelTheory.Semantics

/-!
# Randomizations of First-Order Structures: Random Variables and Event Maps

This module develops the foundational measure-theoretic and model-theoretic infrastructure for
randomizations of discrete countable first-order structures over probability spaces, together with
the canonical binary-expansion isomorphism between Cantor space `(ℕ → Bool, fairCoinMeasure)` and
the half-open unit interval `([0, 1), unitIcoMeasure)`.

## Main declarations

- `PaperLib.FirstOrder.Language.RandomVar`, `PaperLib.FirstOrder.Language.RandomVar.mk`,
  `PaperLib.FirstOrder.Language.RandomVar.const`,
  `PaperLib.FirstOrder.Language.RandomVar.constSet`,
  `PaperLib.FirstOrder.Language.RandomVar.instEMetricSpace`,
  `PaperLib.FirstOrder.Language.RandomVar.instMetricSpace`,
  `PaperLib.FirstOrder.Language.RandomVar.instCompleteSpace`: random-variable sort modulo
  almost-everywhere equality, constant embedding, disagreement metric, closedness of constants, and
  Borel–Cantelli metric completeness.
- `PaperLib.FirstOrder.Language.eventMap`,
  `PaperLib.FirstOrder.Language.eventMap_ne_measure_toReal`,
  `PaperLib.FirstOrder.Language.dist_eventMap_le_sum`,
  `PaperLib.FirstOrder.Language.dist_eventMap_unary_le`: formula-event maps into
  `MeasureTheory.MeasureAlgebra μ`, Boolean laws, disagreement distance identity, and Lipschitz
  continuity.
- `PaperLib.FirstOrder.Language.RandomVar.fiberMap`,
  `PaperLib.FirstOrder.Language.eventMap_fiberMap`,
  `PaperLib.FirstOrder.Language.RandomVar.measurable_piecewise_aut`: fiberwise `L`-automorphism
  actions, isometry, bijectivity, and invariance of formula events.
- `PaperLib.MeasureTheory.MeasurePreservingAEIso`,
  `PaperLib.MeasureTheory.MeasurePreservingAEIso.mapMeasureAlgebra`,
  `PaperLib.MeasureTheory.MeasurePreservingAEIso.mapRandomVar`: almost-everywhere
  measure-preserving isomorphisms and induced metric/Boolean/randomization transfers.
- `PaperLib.MeasureTheory.UnitIco`, `PaperLib.MeasureTheory.unitIcoMeasure`,
  `PaperLib.MeasureTheory.dyadicLeft`, `PaperLib.MeasureTheory.unitIcoToBin`,
  `PaperLib.MeasureTheory.binVal`, `PaperLib.MeasureTheory.binToUnitIco`,
  `PaperLib.MeasureTheory.binaryExpansionIso`: Lebesgue measure on `[0, 1)` and its
  measure-preserving almost-everywhere isomorphism with Cantor space `(ℕ → Bool, fairCoinMeasure)`.

## References

- I. Ben Yaacov and H. J. Keisler, *Randomizations of models as metric structures*,
  Confluentes Math. 1 (2009), no. 2, 197–223, DOI `10.1142/S1793744209000080`.
- N. Cuervo Ovalle and I. Goldbring, *Computable presentations of randomizations*,
  J. Symbolic Logic (2026), DOI `10.1017/jsl.2026.10233`.
-/

public section

open _root_.Set _root_.Filter _root_.Function _root_.MeasureTheory
open scoped ENNReal NNReal symmDiff Topology FirstOrder

/-! ### 1. Random-Variable Sort, Disagreement Metric, and Completeness -/

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

section RandomVarDefs

/-- Almost-everywhere equality setoid on measurable functions `Ω → M`. -/
@[expose]
def RandomVar.setoid (M : Type*) [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) : Setoid {f : Ω → M // Measurable f} where
  r f g := f.1 =ᵐ[μ] g.1
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The sort of `M`-valued measurable random variables on `(Ω, μ)` modulo `μ`-almost-everywhere
equality. -/
@[expose]
def RandomVar (M : Type*) [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) : Type _ :=
  Quotient (RandomVar.setoid M μ)

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.RandomVar`. -/
theorem RandomVar_def (M : Type*) [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) : RandomVar M μ = Quotient (RandomVar.setoid M μ) := by rfl

end RandomVarDefs

section RandomVarCore

variable {M : Type*} [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω]

@[simp]
theorem RandomVar.setoid_rel_iff {μ : Measure Ω} {f g : {f : Ω → M // Measurable f}} :
    RandomVar.setoid M μ f g ↔ f.1 =ᵐ[μ] g.1 := Iff.rfl

/-- Equivalence class in `RandomVar M μ` of a measurable function `f : Ω → M`. -/
def RandomVar.mk (μ : Measure Ω) (f : Ω → M) (hf : Measurable f) : RandomVar M μ :=
  Quotient.mk (RandomVar.setoid M μ) ⟨f, hf⟩

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.RandomVar.mk`. -/
theorem RandomVar.mk_def (μ : Measure Ω) (f : Ω → M) (hf : Measurable f) :
    RandomVar.mk μ f hf = Quotient.mk (RandomVar.setoid M μ) ⟨f, hf⟩ := by rfl

/-- Induction principle for `PaperLib.FirstOrder.Language.RandomVar` along `RandomVar.mk`. -/
@[elab_as_elim]
theorem RandomVar.ind {μ : Measure Ω} {motive : RandomVar M μ → Prop}
    (h : ∀ (f : Ω → M) (hf : Measurable f), motive (RandomVar.mk μ f hf))
    (x : RandomVar M μ) : motive x := Quotient.ind (fun f ↦ h f.1 f.2) x

@[simp, grind =]
theorem RandomVar.mk_eq_mk_iff {μ : Measure Ω} {f g : Ω → M}
    {hf : Measurable f} {hg : Measurable g} :
    RandomVar.mk μ f hf = RandomVar.mk μ g hg ↔ f =ᵐ[μ] g := Quotient.eq

/-- Constant random variable taking value `a : M` everywhere on `Ω`. -/
def RandomVar.const (μ : Measure Ω) (a : M) : RandomVar M μ :=
  RandomVar.mk μ (fun _ ↦ a) measurable_const

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.RandomVar.const`. -/
theorem RandomVar.const_def (μ : Measure Ω) (a : M) :
    RandomVar.const μ a = RandomVar.mk μ (fun _ ↦ a) measurable_const := by rfl

/-- `RandomVar M μ` is nonempty whenever `M` is nonempty. -/
instance RandomVar.instNonempty [Nonempty M] {μ : Measure Ω} : Nonempty (RandomVar M μ) :=
  Nonempty.map (RandomVar.const μ) inferInstance

/-- `RandomVar M μ` is inhabited whenever `M` is inhabited. -/
instance RandomVar.instInhabited [Inhabited M] {μ : Measure Ω} : Inhabited (RandomVar M μ) :=
  ⟨RandomVar.const μ default⟩

end RandomVarCore

section RandomVarConstSet

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The subset of constant random variables in `RandomVar M μ`. -/
def RandomVar.constSet (M : Type*) [MeasurableSpace M] (μ : Measure Ω) : Set (RandomVar M μ) :=
  Set.range (RandomVar.const μ)

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.RandomVar.constSet`. -/
theorem RandomVar.constSet_def (M : Type*) [MeasurableSpace M] (μ : Measure Ω) :
    RandomVar.constSet M μ = Set.range (RandomVar.const μ) := by rfl

@[grind =]
theorem RandomVar.mem_constSet_iff {M : Type*} [MeasurableSpace M] {μ : Measure Ω}
    {x : RandomVar M μ} :
    x ∈ RandomVar.constSet M μ ↔ ∃ a : M, RandomVar.const μ a = x := Iff.rfl

end RandomVarConstSet

section RandomVarMeasurability

variable {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- For measurable maps into a countable discrete measurable space, the disagreement set
`{ω | f ω ≠ g ω}` is measurable. -/
theorem RandomVar.measurableSet_ne {f g : Ω → M} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω ≠ g ω} := by
  have heq : {ω | f ω = g ω} = ⋃ a : M, f ⁻¹' {a} ∩ g ⁻¹' {a} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨f ω, rfl, h.symm⟩, fun ⟨_, ha, hb⟩ ↦ ha.trans hb.symm⟩
  exact (heq ▸ MeasurableSet.iUnion fun _ ↦
    (hf MeasurableSet.of_discrete).inter (hg MeasurableSet.of_discrete)).compl

/-- For measurable maps into a countable discrete `L`-structure, the realization set of any
first-order formula `φ : L.Formula (Fin n)` is measurable. -/
theorem measurableSet_realize_of_measurable {L : Language} [L.Structure M] {n : ℕ}
    (φ : L.Formula (Fin n)) {f : Fin n → Ω → M} (hf : ∀ i, Measurable (f i)) :
    MeasurableSet {ω | φ.Realize (fun i ↦ f i ω)} := by
  have hEq : {ω | φ.Realize (fun i ↦ f i ω)} =
      ⋃ (v : Fin n → M) (_ : φ.Realize v), ⋂ i : Fin n, f i ⁻¹' {v i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, mem_singleton_iff, exists_prop]
    exact ⟨fun h ↦ ⟨fun i ↦ f i ω, h, fun _ ↦ rfl⟩,
      fun ⟨v, hv, hfv⟩ ↦ (funext hfv : (fun i ↦ f i ω) = v).symm ▸ hv⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun i ↦ hf i MeasurableSet.of_discrete

end RandomVarMeasurability

section RandomVarMetric

variable {M : Type*} [MeasurableSpace M] {Ω : Type*} [MeasurableSpace Ω]

/-- Extended disagreement metric `edist [f] [g] = μ {ω | f ω ≠ g ω}` on `RandomVar M μ`. -/
noncomputable instance RandomVar.instEMetricSpace (μ : Measure Ω) :
    EMetricSpace (RandomVar M μ) where
  edist := Quotient.lift₂ (fun f g ↦ μ {ω | f.1 ω ≠ g.1 ω}) fun _ _ _ _ hf hg ↦
    measure_congr (by filter_upwards [hf, hg] with ω hωf hωg; simp [hωf, hωg])
  edist_self := Quotient.ind fun _ ↦ by change μ {ω | _ ≠ _} = 0; simp
  edist_comm := Quotient.ind₂ fun _ _ ↦ by
    change μ {ω | _ ≠ _} = μ {ω | _ ≠ _}; congr 1; ext ω; exact ne_comm
  edist_triangle x y z := by
    induction x using Quotient.ind with | _ f =>
    induction y using Quotient.ind with | _ g =>
    induction z using Quotient.ind with | _ h =>
    change μ {ω | f.1 ω ≠ h.1 ω} ≤ μ {ω | f.1 ω ≠ g.1 ω} + μ {ω | g.1 ω ≠ h.1 ω}
    refine (measure_mono fun ω hfh ↦ ?_).trans (measure_union_le _ _)
    by_cases hfg : f.1 ω = g.1 ω
    · exact Or.inr fun hgh ↦ hfh (hfg.trans hgh)
    · exact Or.inl hfg
  eq_of_edist_eq_zero {x y} := by
    induction x using Quotient.ind; induction y using Quotient.ind
    exact fun h ↦ Quotient.sound (ae_iff.mpr h)

@[simp, grind =]
theorem RandomVar.edist_mk_mk {μ : Measure Ω} {f g : Ω → M}
    (hf : Measurable f) (hg : Measurable g) :
    edist (RandomVar.mk μ f hf) (RandomVar.mk μ g hg) = μ {ω | f ω ≠ g ω} := by rfl

/-- For a finite measure `μ`, `RandomVar M μ` carries the disagreement metric
`dist [f] [g] = μ.real {ω | f ω ≠ g ω}`. -/
noncomputable instance RandomVar.instMetricSpace {μ : Measure Ω} [IsFiniteMeasure μ] :
    MetricSpace (RandomVar M μ) :=
  EMetricSpace.toMetricSpace fun x y ↦ by
    induction x using RandomVar.ind; induction y using RandomVar.ind
    exact measure_ne_top μ _

/-- Definitional formula relating `dist` and `edist` on `RandomVar M μ`. -/
theorem RandomVar.dist_eq_edist_toReal {μ : Measure Ω} [IsFiniteMeasure μ]
    (x y : RandomVar M μ) : dist x y = (edist x y).toReal := by rfl

@[simp, grind =]
theorem RandomVar.dist_mk_mk {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → M}
    (hf : Measurable f) (hg : Measurable g) :
    dist (RandomVar.mk μ f hf) (RandomVar.mk μ g hg) = μ.real {ω | f ω ≠ g ω} := by rfl

/-- In a probability space, two distinct constant random variables are at distance `1`. -/
theorem RandomVar.dist_const_of_ne {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : M}
    (hab : a ≠ b) : dist (RandomVar.const μ a) (RandomVar.const μ b) = 1 := by
  rw [RandomVar.const_def, RandomVar.const_def, RandomVar.dist_mk_mk]; simp [hab, measureReal_def]

/-- In a probability space, two constant random variables are at distance `0` if equal and `1`
otherwise. -/
theorem RandomVar.dist_const_const {μ : Measure Ω} [IsProbabilityMeasure μ] (a b : M)
    [Decidable (a = b)] :
    dist (RandomVar.const μ a) (RandomVar.const μ b) = if a = b then 0 else 1 := by
  split_ifs with hab
  · subst hab; exact dist_self _
  · exact RandomVar.dist_const_of_ne hab

/-- In a probability space, the constant embedding `RandomVar.const μ : M → RandomVar M μ` is
injective. -/
theorem RandomVar.const_injective {μ : Measure Ω} [IsProbabilityMeasure μ] :
    Injective (RandomVar.const (M := M) μ) := fun _ _ hab ↦ by
  by_contra hne; have h1 := RandomVar.dist_const_of_ne (μ := μ) hne
  rw [hab, dist_self] at h1; exact zero_ne_one h1

/-- In a probability space, the set `RandomVar.constSet M μ` of constant random variables is
closed. -/
theorem RandomVar.isClosed_constSet {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IsClosed (RandomVar.constSet M μ) := by
  refine closure_subset_iff_isClosed.mp fun x hx ↦ ?_
  rw [Metric.mem_closure_iff] at hx
  obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := hx (1 / 2) (by norm_num)
  have hxy0 : dist x (RandomVar.const μ a) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
    rw [zero_add]
    obtain ⟨_, ⟨b, rfl⟩, hxb⟩ := hx (min ε (1 / 2)) (lt_min hε (by norm_num))
    have hab : a = b := by
      by_contra hne
      have h1 := RandomVar.dist_const_of_ne (μ := μ) hne
      have hlt : dist (RandomVar.const μ a) (RandomVar.const μ b) < 1 :=
        (dist_triangle _ x _).trans_lt <| by
          rw [dist_comm (RandomVar.const μ a) x]
          linarith [hxa, lt_of_lt_of_le hxb (min_le_right ε (1 / 2))]
      linarith
    subst hab; exact (lt_of_lt_of_le hxb (min_le_left _ _)).le
  exact ⟨a, (dist_eq_zero.mp hxy0).symm⟩

end RandomVarMetric

section RandomVarComplete

variable {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tsum_two_inv_real : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ k) = 2 := by
  simp_rw [← one_div]; exact tsum_geometric_two

/-- For a countable discrete measurable space `M` and finite measure `μ`, `(RandomVar M μ, dist)`
is a complete metric space (proved via a Borel–Cantelli fast-Cauchy subsequence). -/
instance RandomVar.instCompleteSpace {μ : Measure Ω} [IsFiniteMeasure μ] :
    CompleteSpace (RandomVar M μ) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases hM : IsEmpty M
  · obtain ⟨f₀, _⟩ := Quotient.exists_rep (u 0)
    have hΩ : IsEmpty Ω := ⟨fun ω ↦ hM.false (f₀.1 ω)⟩
    refine ⟨u 0, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    obtain ⟨fn, hfn⟩ := Quotient.exists_rep (u n); obtain ⟨f0, hf0⟩ := Quotient.exists_rep (u 0)
    have hEq : u n = u 0 := by
      rw [← hfn, ← hf0]; exact Quotient.sound (EventuallyEq.of_eq (funext fun ω ↦ hΩ.elim ω))
    simpa [hEq] using hε
  · rw [not_isEmpty_iff] at hM; obtain ⟨a₀⟩ := hM
    choose N hN using fun k : ℕ ↦ Metric.cauchySeq_iff.mp hu ((2 : ℝ)⁻¹ ^ k) (by positivity)
    let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hφ_ge : ∀ k, N k ≤ φ k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
    have hφ_step : ∀ k, φ k < φ (k + 1) := fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_step
    have hφ_dist : ∀ k, dist (u (φ k)) (u (φ (k + 1))) < (2 : ℝ)⁻¹ ^ k := fun k ↦
      hN k (φ k) (hφ_ge k) (φ (k + 1)) ((hφ_ge k).trans (hφ_step k).le)
    let f : ℕ → Ω → M := fun k ↦ (Quotient.out (u (φ k))).1
    have hf : ∀ k, Measurable (f k) := fun k ↦ (Quotient.out (u (φ k))).2
    have hrep : ∀ k, RandomVar.mk μ (f k) (hf k) = u (φ k) := fun k ↦ Quotient.out_eq (u (φ k))
    let B : ℕ → Set Ω := fun m ↦ ⋂ k ≥ m, {ω | f k ω = f (k + 1) ω}
    have hB : ∀ m, MeasurableSet (B m) := fun m ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ by
        rw [show {ω | f k ω = f (k + 1) ω} = {ω | f k ω ≠ f (k + 1) ω}ᶜ by ext; simp]
        exact (RandomVar.measurableSet_ne (hf k) (hf (k + 1))).compl
    let g : Ω → M := fun ω ↦ if h : ∃ m, ω ∈ B m then f (Nat.find h) ω else a₀
    have hg : Measurable g := by
      let C : ℕ → Set Ω := fun m ↦ B m \ ⋃ j < m, B j
      have hC : ∀ m, MeasurableSet (C m) := fun m ↦
        (hB m).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hB j)
      intro S hS
      have hpre : g ⁻¹' S = (⋃ m, C m ∩ f m ⁻¹' S) ∪ ((⋃ m, B m)ᶜ ∩ (fun _ ↦ a₀) ⁻¹' S) := by
        ext ω; simp only [g, mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
        by_cases hex : ∃ m, ω ∈ B m
        · rw [dite_eq_left hex]
          refine ⟨fun h ↦ Or.inl ⟨Nat.find hex, ⟨⟨Nat.find_spec hex, ?_⟩, h⟩⟩, ?_⟩
          · simp only [mem_iUnion, not_exists]; exact fun j hj hBj ↦ Nat.find_min hex hj hBj
          · rintro (⟨m, ⟨hBm, hmin⟩, hfm⟩ | ⟨hno, _⟩)
            · have hfind : Nat.find hex = m := le_antisymm (Nat.find_min' hex hBm) <| by
                by_contra hlt; push Not at hlt
                exact hmin (mem_iUnion.mpr ⟨Nat.find hex, mem_iUnion.mpr ⟨hlt, Nat.find_spec hex⟩⟩)
              rwa [hfind]
            · exact absurd hex (by simpa using hno)
        · rw [dite_eq_right hex]
          refine ⟨fun h ↦ Or.inr ⟨by simpa using hex, h⟩, ?_⟩
          rintro (⟨m, ⟨hBm, _⟩, _⟩ | ⟨_, h⟩)
          · exact absurd ⟨m, hBm⟩ hex
          · exact h
      rw [hpre]
      exact (MeasurableSet.iUnion fun m ↦ (hC m).inter (hf m hS)).union
        ((MeasurableSet.iUnion hB).compl.inter (measurable_const hS))
    have hconst : ∀ m ω, ω ∈ B m → ∀ k ≥ m, f k ω = f m ω := fun m ω hω k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        exact (show f k ω = f (k + 1) ω by simpa [B] using mem_iInter.mp (mem_iInter.mp hω k) hk)
          |>.symm.trans ih
    have hg_eq : ∀ m ω, ω ∈ B m → g ω = f m ω := fun m ω hω ↦ by
      have hex : ∃ j, ω ∈ B j := ⟨m, hω⟩
      simp only [g, dite_eq_left hex]
      exact (hconst (Nat.find hex) ω (Nat.find_spec hex) m (Nat.find_min' hex hω)).symm
    have hsub_tendsto : Tendsto (fun m ↦ u (φ m)) atTop (nhds (RandomVar.mk μ g hg)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have htail : Tendsto (fun m : ℕ ↦ (2 : ℝ) * (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htail) ε hε
      refine ⟨M₀, fun m hm ↦ ?_⟩
      rw [← hrep m, RandomVar.dist_mk_mk]
      have hinc : {ω | f m ω ≠ g ω} ⊆ ⋃ k : ℕ, {ω | f (m + k) ω ≠ f (m + k + 1) ω} := by
        intro ω hne
        have hnotB : ω ∉ B m := fun hBm ↦ hne (hg_eq m ω hBm).symm
        simp only [B, mem_iInter, mem_ofPred_eq, not_forall] at hnotB
        rcases hnotB with ⟨k, hkm, hfk⟩
        exact mem_iUnion.mpr ⟨k - m, by simpa [Nat.add_sub_cancel' hkm] using hfk⟩
      have hterm_le : ∀ k : ℕ,
          μ.real {ω | f (m + k) ω ≠ f (m + k + 1) ω} ≤ (2 : ℝ)⁻¹ ^ (m + k) := fun k ↦ by
        have hd := (hφ_dist (m + k)).le
        rwa [← hrep (m + k), ← hrep (m + k + 1), RandomVar.dist_mk_mk] at hd
      have hsum_geom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + k)) := by
        simpa [pow_add] using (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)).mul_left ((2 : ℝ)⁻¹ ^ m)
      have hgeom_eq : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (m + k)) = (2 : ℝ) * (2 : ℝ)⁻¹ ^ m := by
        simp_rw [pow_add]; rw [tsum_mul_left, tsum_two_inv_real, mul_comm]
      have hle_enn : μ {ω | f m ω ≠ g ω} ≤ ENNReal.ofReal ((2 : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
        calc μ {ω | f m ω ≠ g ω}
            ≤ ∑' k : ℕ, μ {ω | f (m + k) ω ≠ f (m + k + 1) ω} :=
              (measure_mono hinc).trans (measure_iUnion_le _)
          _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + k)) := tsum_le_tsum fun k ↦ by
              rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
              exact ENNReal.ofReal_le_ofReal (hterm_le k)
          _ = ENNReal.ofReal ((2 : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom, hgeom_eq]
      have hdist_le : μ.real {ω | f m ω ≠ g ω} ≤ (2 : ℝ) * (2 : ℝ)⁻¹ ^ m :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have hM₀m := hM₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM₀m
      exact hdist_le.trans_lt hM₀m
    exact ⟨RandomVar.mk μ g hg, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop
      hsub_tendsto⟩

end RandomVarComplete

/-! ### 2. Formula-Event Maps `eventMap` -/

section EventMap

variable {L : Language} {M : Type*} [L.Structure M]
variable [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The formula-event map `⟦φ(f₁, ..., fₙ)⟧ ∈ MeasureAlgebra μ` assigning to `φ : L.Formula (Fin n)`
and `fs : Fin n → RandomVar M μ` the measure-algebra class of `{ω | φ.Realize (fun i ↦ fᵢ ω)}`. -/
noncomputable def eventMap {μ : Measure Ω} {n : ℕ} (φ : L.Formula (Fin n))
    (fs : Fin n → RandomVar M μ) : MeasureAlgebra μ :=
  MeasureAlgebra.mk μ {ω | φ.Realize (fun i ↦ (Quotient.out (fs i)).1 ω)}
    (measurableSet_realize_of_measurable φ fun i ↦ (Quotient.out (fs i)).2)

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.eventMap`. -/
theorem eventMap_def {μ : Measure Ω} {n : ℕ} (φ : L.Formula (Fin n))
    (fs : Fin n → RandomVar M μ) :
    eventMap φ fs =
      MeasureAlgebra.mk μ {ω | φ.Realize (fun i ↦ (Quotient.out (fs i)).1 ω)}
        (measurableSet_realize_of_measurable φ fun i ↦ (Quotient.out (fs i)).2) := by rfl

@[simp]
theorem eventMap_mk {μ : Measure Ω} {n : ℕ} (φ : L.Formula (Fin n))
    (f : Fin n → Ω → M) (hf : ∀ i, Measurable (f i)) :
    eventMap φ (fun i ↦ RandomVar.mk μ (f i) (hf i)) =
      MeasureAlgebra.mk μ {ω | φ.Realize (fun i ↦ f i ω)}
        (measurableSet_realize_of_measurable φ hf) := by
  rw [eventMap_def, MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, (Quotient.out (RandomVar.mk μ (f i) (hf i))).1 ω = f i ω :=
    ae_all_iff.mpr fun i ↦ RandomVar.mk_eq_mk_iff.mp (Quotient.out_eq (RandomVar.mk μ (f i) (hf i)))
  filter_upwards [hall] with ω hω
  change φ.Realize (fun i ↦ (Quotient.out (RandomVar.mk μ (f i) (hf i))).1 ω) ↔
    φ.Realize (fun i ↦ f i ω)
  rw [show (fun i ↦ (Quotient.out (RandomVar.mk μ (f i) (hf i))).1 ω) = fun i ↦ f i ω from
    funext hω]

@[simp, grind =]
theorem eventMap_bot {μ : Measure Ω} {n : ℕ} (fs : Fin n → RandomVar M μ) :
    eventMap (⊥ : L.Formula (Fin n)) fs = ⊥ := by
  rw [eventMap_def, ← MeasureAlgebra.mk_empty μ, MeasureAlgebra.mk_eq_mk_iff]
  simp [Formula.Realize]

@[simp, grind =]
theorem eventMap_not {μ : Measure Ω} {n : ℕ} (φ : L.Formula (Fin n))
    (fs : Fin n → RandomVar M μ) : eventMap (∼φ) fs = (eventMap φ fs)ᶜ := by
  rw [eventMap_def, eventMap_def, ← MeasureAlgebra.mk_compl]; rfl

@[simp, grind =]
theorem eventMap_imp {μ : Measure Ω} {n : ℕ} (φ ψ : L.Formula (Fin n))
    (fs : Fin n → RandomVar M μ) : eventMap (φ ⟹ ψ) fs = (eventMap φ fs)ᶜ ⊔ eventMap ψ fs := by
  rw [eventMap_def, eventMap_def, eventMap_def, ← MeasureAlgebra.mk_compl,
    ← MeasureAlgebra.mk_union]
  congr 1; ext ω; simp [Formula.Realize, imp_iff_not_or]

@[simp, grind =]
theorem eventMap_inf {μ : Measure Ω} {n : ℕ} (φ ψ : L.Formula (Fin n))
    (fs : Fin n → RandomVar M μ) : eventMap (φ ⊓ ψ) fs = eventMap φ fs ⊓ eventMap ψ fs := by
  rw [eventMap_def, eventMap_def, eventMap_def, ← MeasureAlgebra.mk_inter]
  congr 1; ext ω; simp [Formula.Realize]

@[simp, grind =]
theorem eventMap_sup {μ : Measure Ω} {n : ℕ} (φ ψ : L.Formula (Fin n))
    (fs : Fin n → RandomVar M μ) : eventMap (φ ⊔ ψ) fs = eventMap φ fs ⊔ eventMap ψ fs := by
  rw [eventMap_def, eventMap_def, eventMap_def, ← MeasureAlgebra.mk_union]
  congr 1; ext ω; simp [Formula.Realize]

/-- Two logically equivalent formulas in `M` induce identical formula-event maps. -/
theorem eventMap_congr_iff {μ : Measure Ω} {n : ℕ} {φ ψ : L.Formula (Fin n)}
    (h : ∀ v : Fin n → M, φ.Realize v ↔ ψ.Realize v) (fs : Fin n → RandomVar M μ) :
    eventMap φ fs = eventMap ψ fs := by
  rw [eventMap_def, eventMap_def]; congr 1; ext ω; exact h _

/-- The measure of the inequality event `⟦x₀ ≠ x₁⟧` equals the extended disagreement distance
`edist f g`. -/
theorem eventMap_ne_measure {μ : Measure Ω} (f g : RandomVar M μ) :
    (eventMap (∼((Term.var (0 : Fin 2) : L.Term (Fin 2)).equal (Term.var 1))) ![f, g]).measure =
      edist f g := by
  induction f using RandomVar.ind with | _ f hf =>
  induction g using RandomVar.ind with | _ g hg =>
  have hmeas : ∀ i : Fin 2, Measurable (![f, g] i) := fun i ↦ by fin_cases i <;> assumption
  have hvec : ![RandomVar.mk μ f hf, RandomVar.mk μ g hg] =
      fun i : Fin 2 ↦ RandomVar.mk μ (![f, g] i) (hmeas i) := by ext i; fin_cases i <;> rfl
  rw [hvec, eventMap_mk, MeasureAlgebra.measure_mk, RandomVar.edist_mk_mk]; rfl

/-- For a finite measure `μ`, the real measure of the inequality event `⟦x₀ ≠ x₁⟧` equals the
disagreement distance `dist f g`. -/
theorem eventMap_ne_measure_toReal {μ : Measure Ω} [IsFiniteMeasure μ] (f g : RandomVar M μ) :
    (eventMap (∼((Term.var (0 : Fin 2) : L.Term (Fin 2)).equal (Term.var 1)))
      ![f, g]).measure.toReal = dist f g := by
  rw [eventMap_ne_measure (L := L), RandomVar.dist_eq_edist_toReal]

/-- Every formula-event map `eventMap φ` is 1-Lipschitz in each coordinate with respect to the
sum of disagreement distances. -/
theorem dist_eventMap_le_sum {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    (φ : L.Formula (Fin n)) (fs gs : Fin n → RandomVar M μ) :
    dist (eventMap φ fs) (eventMap φ gs) ≤ ∑ i : Fin n, dist (fs i) (gs i) := by
  let f : Fin n → Ω → M := fun i ↦ (Quotient.out (fs i)).1
  let g : Fin n → Ω → M := fun i ↦ (Quotient.out (gs i)).1
  rw [eventMap_def, eventMap_def, MeasureAlgebra.dist_mk_mk]
  have hsub : {ω | φ.Realize (fun i ↦ f i ω)} ∆ {ω | φ.Realize (fun i ↦ g i ω)} ⊆
      ⋃ i : Fin n, {ω | f i ω ≠ g i ω} := by
    intro ω hω; by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
    have hfun : (fun i ↦ f i ω) = fun i ↦ g i ω := funext hnot
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [mem_ofPred_eq, hfun] at h1; exact h2 h1
    · rw [mem_ofPred_eq, ← hfun] at h1; exact h2 h1
  calc μ.real ({ω | φ.Realize (fun i ↦ f i ω)} ∆ {ω | φ.Realize (fun i ↦ g i ω)})
      ≤ (∑ i : Fin n, μ {ω | f i ω ≠ g i ω}).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
          ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _))
    _ = ∑ i : Fin n, μ.real {ω | f i ω ≠ g i ω} := by
        rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl
    _ = ∑ i : Fin n, dist (fs i) (gs i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [← Quotient.out_eq (fs i), ← Quotient.out_eq (gs i)]; rfl

/-- Unary formula-event maps are 1-Lipschitz: `dist (eventMap φ ![f]) (eventMap φ ![g]) ≤ dist f g`.
-/
theorem dist_eventMap_unary_le {μ : Measure Ω} [IsFiniteMeasure μ]
    (φ : L.Formula (Fin 1)) (f g : RandomVar M μ) :
    dist (eventMap φ ![f]) (eventMap φ ![g]) ≤ dist f g := by
  simpa using dist_eventMap_le_sum φ ![f] ![g]

end EventMap

/-! ### 3. Fiberwise `L`-Automorphisms -/

section FiberMap

variable {L : Language} {M : Type*} [L.Structure M]
variable [MeasurableSpace M] [DiscreteMeasurableSpace M] [Countable M]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coordinatewise measurable families of `L`-automorphisms preserve measurability under
fiberwise evaluation `ω ↦ τ ω (f ω)`. -/
theorem RandomVar.measurable_fiberApply {τ : Ω → (M ≃[L] M)}
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) {f : Ω → M} (hf : Measurable f) :
    Measurable (fun ω ↦ τ ω (f ω)) := fun S hS ↦ by
  have hpre : (fun ω ↦ τ ω (f ω)) ⁻¹' S = ⋃ a : M, f ⁻¹' {a} ∩ (fun ω ↦ τ ω a) ⁻¹' S := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨f ω, rfl, h⟩, fun ⟨_, ha, hSa⟩ ↦ ha ▸ hSa⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ (hf MeasurableSet.of_discrete).inter (hτ a hS)

private lemma measurable_fiberSymm {τ : Ω → (M ≃[L] M)}
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) (a : M) :
    Measurable (fun ω ↦ (τ ω).symm a) := fun S _ ↦ by
  have hpre : (fun ω ↦ (τ ω).symm a) ⁻¹' S = ⋃ b : M, ⋃ (_ : b ∈ S), (fun ω ↦ τ ω b) ⁻¹' {a} := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_singleton_iff, exists_prop]
    exact ⟨fun h ↦ ⟨(τ ω).symm a, h, (τ ω).apply_symm_apply a⟩,
      fun ⟨b, hb, hba⟩ ↦ (by rw [← hba, (τ ω).symm_apply_apply] : (τ ω).symm a = b).symm ▸ hb⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ hτ b MeasurableSet.of_discrete

/-- Fiberwise action of a measurable family of `L`-automorphisms `τ : Ω → (M ≃[L] M)` on
`RandomVar M μ`. -/
def RandomVar.fiberMap (μ : Measure Ω) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) : RandomVar M μ → RandomVar M μ :=
  Quotient.map (fun f ↦ ⟨fun ω ↦ τ ω (f.1 ω), RandomVar.measurable_fiberApply hτ f.2⟩)
    fun _ _ hfg ↦ Eventually.mono hfg fun ω hω ↦ congrArg (τ ω) hω

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.RandomVar.fiberMap`. -/
theorem RandomVar.fiberMap_def (μ : Measure Ω) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) :
    RandomVar.fiberMap μ τ hτ =
      Quotient.map (fun f ↦ ⟨fun ω ↦ τ ω (f.1 ω), RandomVar.measurable_fiberApply hτ f.2⟩)
        fun _ _ hfg ↦ Eventually.mono hfg fun ω hω ↦ congrArg (τ ω) hω := by rfl

@[simp, grind =]
theorem RandomVar.fiberMap_mk (μ : Measure Ω) (τ : Ω → (M ≃[L] M))
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) (f : Ω → M) (hf : Measurable f) :
    RandomVar.fiberMap μ τ hτ (RandomVar.mk μ f hf) =
      RandomVar.mk μ (fun ω ↦ τ ω (f ω)) (RandomVar.measurable_fiberApply hτ hf) := by rfl

/-- Composition law for fiberwise `L`-automorphisms on `RandomVar M μ`. -/
theorem RandomVar.fiberMap_comp (μ : Measure Ω) {τ₁ τ₂ : Ω → (M ≃[L] M)}
    (hτ₁ : ∀ a : M, Measurable (fun ω ↦ τ₁ ω a))
    (hτ₂ : ∀ a : M, Measurable (fun ω ↦ τ₂ ω a))
    (hτ₂₁ : ∀ a : M, Measurable (fun ω ↦ ((τ₂ ω).comp (τ₁ ω)) a)) (x : RandomVar M μ) :
    RandomVar.fiberMap μ τ₂ hτ₂ (RandomVar.fiberMap μ τ₁ hτ₁ x) =
      RandomVar.fiberMap μ (fun ω ↦ (τ₂ ω).comp (τ₁ ω)) hτ₂₁ x := by
  induction x using RandomVar.ind; rfl

@[simp, grind =]
theorem RandomVar.fiberMap_id (μ : Measure Ω) (x : RandomVar M μ) :
    RandomVar.fiberMap (L := L) μ (fun _ ↦ _root_.FirstOrder.Language.Equiv.refl L M)
      (fun _ ↦ measurable_const) x = x := by
  induction x using RandomVar.ind; rfl

/-- If every fiber `τ ω` is involutive, then `RandomVar.fiberMap μ τ hτ` is involutive. -/
theorem RandomVar.fiberMap_involutive (μ : Measure Ω) {τ : Ω → (M ≃[L] M)}
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) (hinv : ∀ ω, Involutive (τ ω)) :
    Involutive (RandomVar.fiberMap μ τ hτ) := fun x ↦ by
  induction x using RandomVar.ind with | _ f hf =>
  rw [RandomVar.fiberMap_mk, RandomVar.fiberMap_mk, RandomVar.mk_eq_mk_iff]
  exact EventuallyEq.of_eq (funext fun ω ↦ hinv ω (f ω))

/-- Every measurable fiberwise `L`-automorphism induces a bijection on `RandomVar M μ`. -/
theorem RandomVar.fiberMap_bijective (μ : Measure Ω) {τ : Ω → (M ≃[L] M)}
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) :
    Bijective (RandomVar.fiberMap μ τ hτ) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨RandomVar.fiberMap μ (fun ω ↦ (τ ω).symm) (measurable_fiberSymm hτ), fun x ↦ ?_, fun x ↦ ?_⟩
  · induction x using RandomVar.ind with | _ f hf =>
    rw [RandomVar.fiberMap_mk, RandomVar.fiberMap_mk, RandomVar.mk_eq_mk_iff]
    exact EventuallyEq.of_eq (funext fun ω ↦ (τ ω).symm_apply_apply (f ω))
  · induction x using RandomVar.ind with | _ f hf =>
    rw [RandomVar.fiberMap_mk, RandomVar.fiberMap_mk, RandomVar.mk_eq_mk_iff]
    exact EventuallyEq.of_eq (funext fun ω ↦ (τ ω).apply_symm_apply (f ω))

@[simp, grind =]
theorem RandomVar.edist_fiberMap (μ : Measure Ω) {τ : Ω → (M ≃[L] M)}
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) (x y : RandomVar M μ) :
    edist (RandomVar.fiberMap μ τ hτ x) (RandomVar.fiberMap μ τ hτ y) = edist x y := by
  induction x using RandomVar.ind; induction y using RandomVar.ind
  rw [RandomVar.fiberMap_mk, RandomVar.fiberMap_mk, RandomVar.edist_mk_mk, RandomVar.edist_mk_mk]
  congr 1; ext ω; exact (τ ω).injective.ne_iff

@[simp, grind =]
theorem RandomVar.dist_fiberMap (μ : Measure Ω) [IsFiniteMeasure μ] {τ : Ω → (M ≃[L] M)}
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) (x y : RandomVar M μ) :
    dist (RandomVar.fiberMap μ τ hτ x) (RandomVar.fiberMap μ τ hτ y) = dist x y := by
  rw [RandomVar.dist_eq_edist_toReal, RandomVar.dist_eq_edist_toReal, RandomVar.edist_fiberMap]

/-- For a finite measure `μ`, every fiberwise `L`-automorphism is an isometry of `RandomVar M μ`. -/
theorem RandomVar.isometry_fiberMap (μ : Measure Ω) [IsFiniteMeasure μ] {τ : Ω → (M ≃[L] M)}
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) :
    Isometry (RandomVar.fiberMap μ τ hτ) := Isometry.of_dist_eq (RandomVar.dist_fiberMap μ hτ)

/-- Fiberwise `L`-automorphisms preserve every formula event `eventMap φ fs`. -/
@[simp]
theorem eventMap_fiberMap (μ : Measure Ω) {τ : Ω → (M ≃[L] M)}
    (hτ : ∀ a : M, Measurable (fun ω ↦ τ ω a)) {n : ℕ} (φ : L.Formula (Fin n))
    (fs : Fin n → RandomVar M μ) :
    eventMap φ (fun i ↦ RandomVar.fiberMap μ τ hτ (fs i)) = eventMap φ fs := by
  let f : Fin n → Ω → M := fun i ↦ (Quotient.out (fs i)).1
  have hf : ∀ i, Measurable (f i) := fun i ↦ (Quotient.out (fs i)).2
  have hfs : fs = fun i ↦ RandomVar.mk μ (f i) (hf i) :=
    funext fun i ↦ (Quotient.out_eq (fs i)).symm
  have hmap : (fun i ↦ RandomVar.fiberMap μ τ hτ (fs i)) =
      fun i ↦ RandomVar.mk μ (fun ω ↦ τ ω (f i ω)) (RandomVar.measurable_fiberApply hτ (hf i)) := by
    ext i; rw [hfs]; rfl
  rw [hmap, eventMap_mk, hfs, eventMap_mk]
  congr 1; ext ω; exact StrongHomClass.realize_formula (τ ω) φ

end FiberMap

section PiecewiseAut

variable {L : Language} {M : Type*} [L.Structure M] [MeasurableSpace M]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Piecewise constant fiberwise `L`-automorphisms on a measurable set `A` satisfy coordinatewise
measurability. -/
theorem RandomVar.measurable_piecewise_aut {A : Set Ω} [∀ ω, Decidable (ω ∈ A)]
    (hA : MeasurableSet A) (σ : M ≃[L] M) :
    ∀ a : M,
      Measurable (fun ω ↦ (if ω ∈ A then σ else _root_.FirstOrder.Language.Equiv.refl L M) a) :=
  fun a ↦ by
    rw [show (fun ω ↦ (if ω ∈ A then σ else _root_.FirstOrder.Language.Equiv.refl L M) a) =
        fun ω ↦ if ω ∈ A then σ a else a by ext ω; split_ifs <;> rfl]
    exact Measurable.ite hA measurable_const measurable_const

end PiecewiseAut

end PaperLib.FirstOrder.Language

/-! ### 4. Measure-Preserving Almost-Everywhere Isomorphisms -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- An almost-everywhere measure-preserving isomorphism between measure spaces `(Ω₁, μ₁)` and
`(Ω₂, μ₂)`. -/
structure MeasurePreservingAEIso {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) where
  /-- Forward measurable map `Ω₁ → Ω₂`. -/
  toFun : Ω₁ → Ω₂
  /-- Inverse measurable map `Ω₂ → Ω₁`. -/
  invFun : Ω₂ → Ω₁
  /-- The forward map preserves measure from `μ₁` to `μ₂`. -/
  measurePreserving_toFun : MeasurePreserving toFun μ₁ μ₂
  /-- The inverse map preserves measure from `μ₂` to `μ₁`. -/
  measurePreserving_invFun : MeasurePreserving invFun μ₂ μ₁
  /-- `invFun ∘ toFun = id` almost everywhere with respect to `μ₁`. -/
  left_inv_ae : invFun ∘ toFun =ᵐ[μ₁] id
  /-- `toFun ∘ invFun = id` almost everywhere with respect to `μ₂`. -/
  right_inv_ae : toFun ∘ invFun =ᵐ[μ₂] id

namespace MeasurePreservingAEIso

section Basic

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}

/-- The identity almost-everywhere measure-preserving isomorphism on `(Ω₁, μ₁)`. -/
def refl (μ : Measure Ω₁) : MeasurePreservingAEIso μ μ where
  toFun := id; invFun := id
  measurePreserving_toFun := MeasurePreserving.id μ
  measurePreserving_invFun := MeasurePreserving.id μ
  left_inv_ae := EventuallyEq.rfl; right_inv_ae := EventuallyEq.rfl

/-- Symmetry (inversion) of an almost-everywhere measure-preserving isomorphism. -/
def symm (e : MeasurePreservingAEIso μ₁ μ₂) : MeasurePreservingAEIso μ₂ μ₁ where
  toFun := e.invFun; invFun := e.toFun
  measurePreserving_toFun := e.measurePreserving_invFun
  measurePreserving_invFun := e.measurePreserving_toFun
  left_inv_ae := e.right_inv_ae; right_inv_ae := e.left_inv_ae

@[simp, grind =]
theorem symm_toFun (e : MeasurePreservingAEIso μ₁ μ₂) : e.symm.toFun = e.invFun := by rfl

@[simp, grind =]
theorem symm_invFun (e : MeasurePreservingAEIso μ₁ μ₂) : e.symm.invFun = e.toFun := by rfl

/-- Induced equivalence of measure algebras `MeasureAlgebra μ₁ ≃ MeasureAlgebra μ₂`. -/
def mapMeasureAlgebra (e : MeasurePreservingAEIso μ₁ μ₂) :
    MeasureAlgebra μ₁ ≃ MeasureAlgebra μ₂ where
  toFun := Quotient.map (fun A ↦ ⟨e.invFun ⁻¹' A.1, e.measurePreserving_invFun.measurable A.2⟩)
    fun A B h ↦ by
      change μ₂ ((e.invFun ⁻¹' A.1) ∆ (e.invFun ⁻¹' B.1)) = 0
      rw [← Set.preimage_symmDiff,
        e.measurePreserving_invFun.measure_preimage (A.2.symmDiff B.2).nullMeasurableSet, h]
  invFun := Quotient.map (fun B ↦ ⟨e.toFun ⁻¹' B.1, e.measurePreserving_toFun.measurable B.2⟩)
    fun A B h ↦ by
      change μ₁ ((e.toFun ⁻¹' A.1) ∆ (e.toFun ⁻¹' B.1)) = 0
      rw [← Set.preimage_symmDiff,
        e.measurePreserving_toFun.measure_preimage (A.2.symmDiff B.2).nullMeasurableSet, h]
  left_inv := Quotient.ind fun A ↦ Quotient.sound <| by
    change μ₁ (((e.invFun ∘ e.toFun) ⁻¹' A.1) ∆ A.1) = 0
    rw [measure_symmDiff_eq_zero_iff]
    filter_upwards [e.left_inv_ae] with ω hω
    exact Iff.of_eq (congrArg (· ∈ A.1) hω)
  right_inv := Quotient.ind fun B ↦ Quotient.sound <| by
    change μ₂ (((e.toFun ∘ e.invFun) ⁻¹' B.1) ∆ B.1) = 0
    rw [measure_symmDiff_eq_zero_iff]
    filter_upwards [e.right_inv_ae] with ω hω
    exact Iff.of_eq (congrArg (· ∈ B.1) hω)

/-- Definitional unfolding of `MeasurePreservingAEIso.mapMeasureAlgebra`. -/
theorem mapMeasureAlgebra_def (e : MeasurePreservingAEIso μ₁ μ₂) (a : MeasureAlgebra μ₁) :
    e.mapMeasureAlgebra a =
      Quotient.map (fun A ↦ ⟨e.invFun ⁻¹' A.1, e.measurePreserving_invFun.measurable A.2⟩)
        (fun A B h ↦ by
          change μ₂ ((e.invFun ⁻¹' A.1) ∆ (e.invFun ⁻¹' B.1)) = 0
          rw [← Set.preimage_symmDiff,
            e.measurePreserving_invFun.measure_preimage (A.2.symmDiff B.2).nullMeasurableSet, h])
        a := by rfl

@[simp, grind =]
theorem mapMeasureAlgebra_mk (e : MeasurePreservingAEIso μ₁ μ₂) (A : Set Ω₁)
    (hA : MeasurableSet A) :
    e.mapMeasureAlgebra (MeasureAlgebra.mk μ₁ A hA) =
      MeasureAlgebra.mk μ₂ (e.invFun ⁻¹' A) (e.measurePreserving_invFun.measurable hA) := by rfl

@[simp, grind =]
theorem mapMeasureAlgebra_symm (e : MeasurePreservingAEIso μ₁ μ₂) :
    e.mapMeasureAlgebra.symm = e.symm.mapMeasureAlgebra := by rfl

@[simp, grind =]
theorem mapMeasureAlgebra_measure (e : MeasurePreservingAEIso μ₁ μ₂) (a : MeasureAlgebra μ₁) :
    (e.mapMeasureAlgebra a).measure = a.measure := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  rw [mapMeasureAlgebra_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
    e.measurePreserving_invFun.measure_preimage hA.nullMeasurableSet]

@[simp, grind =]
theorem mapMeasureAlgebra_bot (e : MeasurePreservingAEIso μ₁ μ₂) :
    e.mapMeasureAlgebra ⊥ = ⊥ := by rfl

@[simp, grind =]
theorem mapMeasureAlgebra_top (e : MeasurePreservingAEIso μ₁ μ₂) :
    e.mapMeasureAlgebra ⊤ = ⊤ := by rfl

@[simp, grind =]
theorem mapMeasureAlgebra_sup (e : MeasurePreservingAEIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    e.mapMeasureAlgebra (a ⊔ b) = e.mapMeasureAlgebra a ⊔ e.mapMeasureAlgebra b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind; rfl

@[simp, grind =]
theorem mapMeasureAlgebra_inf (e : MeasurePreservingAEIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    e.mapMeasureAlgebra (a ⊓ b) = e.mapMeasureAlgebra a ⊓ e.mapMeasureAlgebra b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind; rfl

@[simp, grind =]
theorem mapMeasureAlgebra_compl (e : MeasurePreservingAEIso μ₁ μ₂) (a : MeasureAlgebra μ₁) :
    e.mapMeasureAlgebra aᶜ = (e.mapMeasureAlgebra a)ᶜ := by
  induction a using MeasureAlgebra.ind; rfl

@[simp, grind =]
theorem mapMeasureAlgebra_symmDiff (e : MeasurePreservingAEIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    e.mapMeasureAlgebra (a ∆ b) = e.mapMeasureAlgebra a ∆ e.mapMeasureAlgebra b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  rw [← MeasureAlgebra.mk_symmDiff, mapMeasureAlgebra_mk, mapMeasureAlgebra_mk,
    mapMeasureAlgebra_mk, ← MeasureAlgebra.mk_symmDiff]; rfl

@[simp, grind =]
theorem edist_mapMeasureAlgebra (e : MeasurePreservingAEIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    edist (e.mapMeasureAlgebra a) (e.mapMeasureAlgebra b) = edist a b := by
  rw [MeasureAlgebra.edist_eq, MeasureAlgebra.edist_eq, ← mapMeasureAlgebra_symmDiff,
    mapMeasureAlgebra_measure]

@[simp, grind =]
theorem dist_mapMeasureAlgebra [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (e : MeasurePreservingAEIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    dist (e.mapMeasureAlgebra a) (e.mapMeasureAlgebra b) = dist a b := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← mapMeasureAlgebra_symmDiff,
    mapMeasureAlgebra_measure]

/-- Induced equivalence of random-variable sorts `RandomVar M μ₁ ≃ RandomVar M μ₂`. -/
def mapRandomVar (e : MeasurePreservingAEIso μ₁ μ₂) (M : Type*) [MeasurableSpace M] :
    PaperLib.FirstOrder.Language.RandomVar M μ₁ ≃ PaperLib.FirstOrder.Language.RandomVar M μ₂ where
  toFun := Quotient.map (fun f ↦ ⟨f.1 ∘ e.invFun, f.2.comp e.measurePreserving_invFun.measurable⟩)
    fun _ _ h ↦ e.measurePreserving_invFun.quasiMeasurePreserving.ae_eq_comp h
  invFun := Quotient.map (fun g ↦ ⟨g.1 ∘ e.toFun, g.2.comp e.measurePreserving_toFun.measurable⟩)
    fun _ _ h ↦ e.measurePreserving_toFun.quasiMeasurePreserving.ae_eq_comp h
  left_inv := Quotient.ind fun f ↦ Quotient.sound <| e.left_inv_ae.mono fun _ hω ↦ congrArg f.1 hω
  right_inv := Quotient.ind fun g ↦ Quotient.sound <| e.right_inv_ae.mono fun _ hω ↦ congrArg g.1 hω

/-- Definitional unfolding of `MeasurePreservingAEIso.mapRandomVar`. -/
theorem mapRandomVar_def (e : MeasurePreservingAEIso μ₁ μ₂) (M : Type*) [MeasurableSpace M] :
    (e.mapRandomVar M :
        PaperLib.FirstOrder.Language.RandomVar M μ₁ →
          PaperLib.FirstOrder.Language.RandomVar M μ₂) =
      Quotient.map (fun f ↦ ⟨f.1 ∘ e.invFun, f.2.comp e.measurePreserving_invFun.measurable⟩)
        fun _ _ h ↦ e.measurePreserving_invFun.quasiMeasurePreserving.ae_eq_comp h := by rfl

@[simp, grind =]
theorem mapRandomVar_mk (e : MeasurePreservingAEIso μ₁ μ₂) {M : Type*} [MeasurableSpace M]
    (f : Ω₁ → M) (hf : Measurable f) :
    e.mapRandomVar M (PaperLib.FirstOrder.Language.RandomVar.mk μ₁ f hf) =
      PaperLib.FirstOrder.Language.RandomVar.mk μ₂ (f ∘ e.invFun)
        (hf.comp e.measurePreserving_invFun.measurable) := by rfl

@[simp, grind =]
theorem mapRandomVar_symm (e : MeasurePreservingAEIso μ₁ μ₂) (M : Type*) [MeasurableSpace M] :
    (e.mapRandomVar M).symm = e.symm.mapRandomVar M := by rfl

@[simp, grind =]
theorem mapRandomVar_const (e : MeasurePreservingAEIso μ₁ μ₂) {M : Type*} [MeasurableSpace M]
    (a : M) :
    e.mapRandomVar M (PaperLib.FirstOrder.Language.RandomVar.const μ₁ a) =
      PaperLib.FirstOrder.Language.RandomVar.const μ₂ a := by rfl

@[simp, grind =]
theorem edist_mapRandomVar (e : MeasurePreservingAEIso μ₁ μ₂) {M : Type*} [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M]
    (x y : PaperLib.FirstOrder.Language.RandomVar M μ₁) :
    edist (e.mapRandomVar M x) (e.mapRandomVar M y) = edist x y := by
  induction x using PaperLib.FirstOrder.Language.RandomVar.ind with | _ f hf =>
  induction y using PaperLib.FirstOrder.Language.RandomVar.ind with | _ g hg =>
  rw [mapRandomVar_mk, mapRandomVar_mk, PaperLib.FirstOrder.Language.RandomVar.edist_mk_mk,
    PaperLib.FirstOrder.Language.RandomVar.edist_mk_mk]
  exact e.measurePreserving_invFun.measure_preimage
    (PaperLib.FirstOrder.Language.RandomVar.measurableSet_ne hf hg).nullMeasurableSet

@[simp, grind =]
theorem dist_mapRandomVar [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (e : MeasurePreservingAEIso μ₁ μ₂) {M : Type*} [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M]
    (x y : PaperLib.FirstOrder.Language.RandomVar M μ₁) :
    dist (e.mapRandomVar M x) (e.mapRandomVar M y) = dist x y := by
  rw [PaperLib.FirstOrder.Language.RandomVar.dist_eq_edist_toReal,
    PaperLib.FirstOrder.Language.RandomVar.dist_eq_edist_toReal, edist_mapRandomVar]

/-- Transfer of formula-event maps along an almost-everywhere measure-preserving isomorphism. -/
@[simp, grind =]
theorem eventMap_mapRandomVar (e : MeasurePreservingAEIso μ₁ μ₂)
    {L : _root_.FirstOrder.Language} {M : Type*} [L.Structure M] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M] {n : ℕ} (φ : L.Formula (Fin n))
    (fs : Fin n → PaperLib.FirstOrder.Language.RandomVar M μ₁) :
    PaperLib.FirstOrder.Language.eventMap (μ := μ₂) φ (e.mapRandomVar M ∘ fs) =
      e.mapMeasureAlgebra (PaperLib.FirstOrder.Language.eventMap (μ := μ₁) φ fs) := by
  let f : Fin n → Ω₁ → M := fun i ↦ (Quotient.out (fs i)).1
  have hf : ∀ i, Measurable (f i) := fun i ↦ (Quotient.out (fs i)).2
  have hfs : fs = fun i ↦ PaperLib.FirstOrder.Language.RandomVar.mk μ₁ (f i) (hf i) :=
    funext fun i ↦ (Quotient.out_eq (fs i)).symm
  have hcomp : e.mapRandomVar M ∘ fs =
      fun i ↦ PaperLib.FirstOrder.Language.RandomVar.mk μ₂ (f i ∘ e.invFun)
        ((hf i).comp e.measurePreserving_invFun.measurable) := by ext i; rw [hfs]; rfl
  rw [hcomp, PaperLib.FirstOrder.Language.eventMap_mk, hfs,
    PaperLib.FirstOrder.Language.eventMap_mk,
    mapMeasureAlgebra_mk]; rfl

end Basic

end MeasurePreservingAEIso

/-! ### 5. Half-Open Unit Interval `[0, 1)` and Binary Expansion Isomorphism -/

section UnitIcoSection

/-- The half-open unit interval `[0, 1) ⊆ ℝ`. -/
abbrev UnitIco := Set.Ico (0 : ℝ) 1

/-- Normalized Lebesgue measure restricted to the half-open unit interval `UnitIco`. -/
noncomputable def unitIcoMeasure : Measure UnitIco := volume.comap Subtype.val

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitIcoMeasure`. -/
theorem unitIcoMeasure_def : unitIcoMeasure = volume.comap Subtype.val := by rfl

private lemma measurableEmbedding_unitIco_val :
    MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
  ⟨Subtype.val_injective, measurable_subtype_coe, fun _ hs ↦ measurableSet_Ico.subtype_image hs⟩

/-- `unitIcoMeasure s` equals the Lebesgue volume of the image `Subtype.val '' s` in `ℝ`. -/
theorem unitIcoMeasure_apply (s : Set UnitIco) :
    unitIcoMeasure s = volume (Subtype.val '' s) :=
  measurableEmbedding_unitIco_val.comap_apply volume s

/-- `PaperLib.MeasureTheory.unitIcoMeasure` is a probability measure on `UnitIco`. -/
instance instIsProbabilityMeasureUnitIcoMeasure : IsProbabilityMeasure unitIcoMeasure where
  measure_univ := by
    rw [unitIcoMeasure_apply, Subtype.coe_image_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

/-- `unitIcoMeasure` on a preimage `Subtype.val ⁻¹' s` equals `volume (s ∩ Set.Ico 0 1)`. -/
theorem unitIcoMeasure_preimage_val (s : Set ℝ) :
    unitIcoMeasure (Subtype.val ⁻¹' s) = volume (s ∩ Set.Ico 0 1) := by
  rw [unitIcoMeasure_apply, Subtype.image_preimage_coe, inter_comm]

/-- For `0 ≤ a ≤ b ≤ 1`, the real `unitIcoMeasure` of `[a, b)` inside `UnitIco` is `b - a`. -/
theorem unitIcoMeasure_real_preimage_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIcoMeasure.real (Subtype.val ⁻¹' Set.Ico a b) = b - a := by
  rw [measureReal_def, unitIcoMeasure_preimage_val,
    inter_eq_left.mpr (Set.Ico_subset_Ico ha hb), Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- For `0 ≤ a ≤ b ≤ 1`, the real `unitIcoMeasure` of `(a, b)` inside `UnitIco` is `b - a`. -/
theorem unitIcoMeasure_real_preimage_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIcoMeasure.real (Subtype.val ⁻¹' Set.Ioo a b) = b - a := by
  have hinter : Set.Ioo a b ∩ Set.Ico (0 : ℝ) 1 = Set.Ioo a b :=
    inter_eq_left.mpr fun _ hx ↦ ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩
  rw [measureReal_def, unitIcoMeasure_preimage_val, hinter, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

@[simp, grind =]
theorem unitIcoMeasure_singleton (x : UnitIco) : unitIcoMeasure {x} = 0 := by
  rw [unitIcoMeasure_apply, image_singleton, Real.volume_singleton]

end UnitIcoSection

section BinaryExpansion

/-- Left endpoint of the dyadic interval in `[0, 1)` indexed by a finite binary word `σ`. -/
noncomputable def dyadicLeft (σ : List Bool) : ℝ :=
  ∑ i : Fin σ.length, if σ[i] then (2 : ℝ)⁻¹ ^ (i.1 + 1) else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.dyadicLeft`. -/
theorem dyadicLeft_def (σ : List Bool) :
    dyadicLeft σ = ∑ i : Fin σ.length, if σ[i] then (2 : ℝ)⁻¹ ^ (i.1 + 1) else 0 := by rfl

private def dyadicNat (σ : List Bool) : ℕ :=
  σ.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

private lemma dyadicNat_append_singleton (σ : List Bool) (b : Bool) :
    dyadicNat (σ ++ [b]) = 2 * dyadicNat σ + if b then 1 else 0 := by
  simp [dyadicNat, List.foldl_append]

private lemma dyadicNat_lt_two_pow (σ : List Bool) : dyadicNat σ < 2 ^ σ.length := by
  induction σ using List.reverseRecOn with
  | nil => simp [dyadicNat]
  | append_singleton σ b ih =>
    rw [dyadicNat_append_singleton, List.length_append, List.length_singleton, pow_succ']
    cases b <;> simp <;> omega

private lemma dyadicLeft_append_singleton (σ : List Bool) (b : Bool) :
    dyadicLeft (σ ++ [b]) = dyadicLeft σ + if b then (2 : ℝ)⁻¹ ^ (σ.length + 1) else 0 := by
  unfold dyadicLeft
  let e : Fin (σ ++ [b]).length ≃ Fin (σ.length + 1) := finCongr (by simp)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hget : (σ ++ [b])[i.1]'(by simp [Nat.lt_succ_of_lt i.2]) = σ[i.1]'i.2 :=
      List.getElem_append_left i.2
    simp [e, hget]
  · simp [e]

private lemma dyadicLeft_eq_dyadicNat (σ : List Bool) :
    dyadicLeft σ = (dyadicNat σ : ℝ) * (2 : ℝ)⁻¹ ^ σ.length := by
  induction σ using List.reverseRecOn with
  | nil => simp [dyadicLeft, dyadicNat]
  | append_singleton σ b ih =>
    rw [dyadicLeft_append_singleton, ih, dyadicNat_append_singleton, List.length_append,
      List.length_singleton]
    cases b <;> simp [pow_succ'] <;> ring

private lemma dyadicLeft_add_width_le_one (σ : List Bool) :
    dyadicLeft σ + (2 : ℝ)⁻¹ ^ σ.length ≤ 1 := by
  rw [dyadicLeft_eq_dyadicNat, ← add_one_mul]
  have hcast : ((dyadicNat σ : ℝ) + 1) ≤ (2 : ℝ) ^ σ.length := by
    exact_mod_cast dyadicNat_lt_two_pow σ
  exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans_eq
    (by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow])

/-- Canonical binary expansion `UnitIco → (ℕ → Bool)` sending `x ∈ [0, 1)` to its sequence of
binary digits `⌊2^(n+1) x⌋ mod 2 = 1`. -/
noncomputable def unitIcoToBin (x : UnitIco) (n : ℕ) : Bool :=
  decide (Nat.floor ((2 : ℝ) ^ (n + 1) * x.1) % 2 = 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitIcoToBin`. -/
theorem unitIcoToBin_def (x : UnitIco) (n : ℕ) :
    unitIcoToBin x n = decide (Nat.floor ((2 : ℝ) ^ (n + 1) * x.1) % 2 = 1) := by rfl

private lemma floor_two_mul_div_two {y : ℝ} (hy : 0 ≤ y) : Nat.floor (2 * y) / 2 = Nat.floor y := by
  have h1 : 2 * Nat.floor y ≤ Nat.floor (2 * y) :=
    Nat.le_floor (by push_cast; linarith [Nat.floor_le hy])
  have h2 : Nat.floor (2 * y) < 2 * Nat.floor y + 2 := by
    have hlt : (Nat.floor (2 * y) : ℝ) < (2 * Nat.floor y + 2 : ℕ) := by
      have := Nat.floor_le (by linarith : 0 ≤ 2 * y)
      have := Nat.lt_floor_add_one y
      push_cast; linarith
    exact_mod_cast hlt
  omega

private lemma mem_wordCylinder_unitIcoToBin_iff_floor (x : UnitIco) (σ : List Bool) :
    unitIcoToBin x ∈ PiNat.wordCylinder σ ↔ Nat.floor ((2 : ℝ) ^ σ.length * x.1) = dyadicNat σ := by
  induction σ using List.reverseRecOn with
  | nil =>
    simp only [PiNat.wordCylinder_nil, mem_univ, List.length_nil, pow_zero, one_mul,
      dyadicNat, List.foldl_nil, true_iff]
    exact Nat.floor_eq_zero.mpr x.2.2
  | append_singleton σ b ih =>
    rw [Computability.wordCylinder_append_singleton]
    simp only [mem_inter_iff, mem_ofPred_eq, ih, List.length_append, List.length_singleton,
      dyadicNat_append_singleton]
    have hdiv : Nat.floor ((2 : ℝ) ^ (σ.length + 1) * x.1) / 2 =
        Nat.floor ((2 : ℝ) ^ σ.length * x.1) := by
      rw [pow_succ', mul_assoc]; exact floor_two_mul_div_two (mul_nonneg (by positivity) x.2.1)
    rw [← hdiv, unitIcoToBin_def]
    set k := Nat.floor ((2 : ℝ) ^ (σ.length + 1) * x.1)
    cases b <;> simp <;> omega

/-- The preimage of a binary prefix cylinder `PiNat.wordCylinder σ` under `unitIcoToBin` is the
corresponding dyadic half-open interval `[dyadicLeft σ, dyadicLeft σ + 2⁻¹ ^ σ.length)`. -/
theorem preimage_unitIcoToBin_wordCylinder (σ : List Bool) :
    unitIcoToBin ⁻¹' PiNat.wordCylinder σ =
      Subtype.val ⁻¹' Set.Ico (dyadicLeft σ) (dyadicLeft σ + (2 : ℝ)⁻¹ ^ σ.length) := by
  ext x
  have hpos : (0 : ℝ) < (2 : ℝ) ^ σ.length := by positivity
  rw [mem_preimage, mem_wordCylinder_unitIcoToBin_iff_floor, mem_preimage, mem_Ico,
    dyadicLeft_eq_dyadicNat, ← add_one_mul, Nat.floor_eq_iff (mul_nonneg hpos.le x.2.1),
    inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀' hpos, lt_div_iff₀' hpos]

/-- Real value `∑' n, (if X n then 2⁻¹^(n+1) else 0)` of an infinite binary sequence `X`. -/
noncomputable def binVal (X : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if X n then (2 : ℝ)⁻¹ ^ (n + 1) else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.binVal`. -/
theorem binVal_def (X : ℕ → Bool) :
    binVal X = ∑' n : ℕ, if X n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by rfl

private lemma hasSum_two_inv_shift (N : ℕ) :
    HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (N + k + 1)) ((2 : ℝ)⁻¹ ^ N) := by
  have h0 : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) 2 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    convert hg using 1; norm_num
  have h1 := h0.mul_left ((2 : ℝ)⁻¹ ^ (N + 1))
  convert h1 using 1
  · ext k; rw [add_right_comm, pow_add]
  · rw [pow_succ, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]

private lemma summable_binVal_shift (X : ℕ → Bool) (N : ℕ) :
    Summable (fun k : ℕ ↦ if X (N + k) then (2 : ℝ)⁻¹ ^ (N + k + 1) else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) (hasSum_two_inv_shift N).summable

/-- `binVal X` is always nonnegative. -/
theorem binVal_nonneg (X : ℕ → Bool) : 0 ≤ binVal X :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- `binVal X` is always at most `1`. -/
theorem binVal_le_one (X : ℕ → Bool) : binVal X ≤ 1 := by
  have hle : (∑' k : ℕ, if X (0 + k) then (2 : ℝ)⁻¹ ^ (0 + k + 1) else 0) ≤
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (0 + k + 1) :=
    (summable_binVal_shift X 0).tsum_le_tsum
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) (hasSum_two_inv_shift 0).summable
  rw [(hasSum_two_inv_shift 0).tsum_eq, pow_zero] at hle
  simpa [binVal_def] using hle

private lemma binVal_split (X : ℕ → Bool) (N : ℕ) :
    binVal X = dyadicLeft (Computability.prefixWord X N) +
      ∑' k : ℕ, if X (N + k) then (2 : ℝ)⁻¹ ^ (N + k + 1) else 0 := by
  have hsum : Summable (fun n : ℕ ↦ if X n then (2 : ℝ)⁻¹ ^ (n + 1) else 0) := by
    simpa using summable_binVal_shift X 0
  rw [binVal_def, ← hsum.sum_add_tsum_nat_add N]
  congr 1
  · unfold dyadicLeft
    let e : Fin (Computability.prefixWord X N).length ≃ Fin N :=
      finCongr (Computability.length_prefixWord X N)
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if X i then (2 : ℝ)⁻¹ ^ (i + 1) else 0) N,
      ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < (Computability.prefixWord X N).length := by
      rw [Computability.length_prefixWord]; exact i.2
    simp [e, Computability.getElem_prefixWord X N i.1 hi]
  · exact tsum_congr fun k ↦ by rw [add_comm k N]

private lemma binVal_tail_le (X : ℕ → Bool) (N : ℕ) :
    (∑' k : ℕ, if X (N + k) then (2 : ℝ)⁻¹ ^ (N + k + 1) else 0) ≤ (2 : ℝ)⁻¹ ^ N :=
  ((summable_binVal_shift X N).tsum_le_tsum
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    (hasSum_two_inv_shift N).summable).trans_eq (hasSum_two_inv_shift N).tsum_eq

private lemma binVal_tail_lt {X : ℕ → Bool} {N k₀ : ℕ} (hk₀ : X (N + k₀) = false) :
    (∑' k : ℕ, if X (N + k) then (2 : ℝ)⁻¹ ^ (N + k + 1) else 0) < (2 : ℝ)⁻¹ ^ N :=
  ((summable_binVal_shift X N).tsum_lt_tsum (i := k₀)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) (by simp [hk₀])
    (hasSum_two_inv_shift N).summable).trans_eq (hasSum_two_inv_shift N).tsum_eq

/-- Map from Cantor space `ℕ → Bool` to `UnitIco` evaluating the binary expansion, sending
the all-ones sequence `binVal X = 1` to `0`. -/
noncomputable def binToUnitIco (X : ℕ → Bool) : UnitIco :=
  if h : binVal X < 1 then ⟨binVal X, ⟨binVal_nonneg X, h⟩⟩ else ⟨0, by norm_num⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.binToUnitIco`. -/
theorem binToUnitIco_def (X : ℕ → Bool) :
    binToUnitIco X =
      if h : binVal X < 1 then ⟨binVal X, ⟨binVal_nonneg X, h⟩⟩ else ⟨0, by norm_num⟩ := by rfl

/-- `binToUnitIco` is a left inverse to `unitIcoToBin` everywhere on `UnitIco`. -/
@[simp, grind =]
theorem binToUnitIco_unitIcoToBin (x : UnitIco) : binToUnitIco (unitIcoToBin x) = x := by
  have hval : binVal (unitIcoToBin x) = x.1 := by
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp <|
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)) ε hε
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN0
    set σ := Computability.prefixWord (unitIcoToBin x) N
    have hxIco : x.1 ∈ Set.Ico (dyadicLeft σ) (dyadicLeft σ + (2 : ℝ)⁻¹ ^ N) := by
      have hmem : x ∈ unitIcoToBin ⁻¹' PiNat.wordCylinder σ :=
        Computability.prefixWord_self_mem_wordCylinder (unitIcoToBin x) N
      rwa [preimage_unitIcoToBin_wordCylinder, Computability.length_prefixWord] at hmem
    have htail_nn : (0 : ℝ) ≤
        ∑' k : ℕ, if unitIcoToBin x (N + k) then (2 : ℝ)⁻¹ ^ (N + k + 1) else 0 :=
      tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    have hsplit := binVal_split (unitIcoToBin x) N
    have htail_le := binVal_tail_le (unitIcoToBin x) N
    exact (abs_le.mpr ⟨by linarith [hxIco.1, hxIco.2], by linarith [hxIco.1, hxIco.2]⟩).trans hN0.le
  apply Subtype.ext; rw [binToUnitIco_def, dite_eq_left (hval.symm ▸ x.2.2)]; exact hval

private lemma coord_preimage_eq_iUnion_wordCylinder (n : ℕ) (S : Set Bool) :
    (fun X : ℕ → Bool ↦ X n) ⁻¹' S =
      ⋃ (σ : List Bool) (_ : σ.length = n + 1 ∧ ∃ b ∈ S, σ[n]? = some b),
        PiNat.wordCylinder σ := by
  ext X; simp only [mem_preimage, mem_iUnion, exists_prop]
  refine ⟨fun hX ↦ ⟨Computability.prefixWord X (n + 1), ⟨Computability.length_prefixWord _ _,
      X n, hX, ?_⟩, Computability.prefixWord_self_mem_wordCylinder _ _⟩,
    fun ⟨σ, ⟨hlen, b, hbS, hget⟩, hmem⟩ ↦ ?_⟩
  · rw [List.getElem?_eq_getElem (by rw [Computability.length_prefixWord]; omega),
      Computability.getElem_prefixWord]
  · have hXn : X n = σ[n]'(by omega) := PiNat.mem_wordCylinder_iff.mp hmem n (by omega)
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget; rwa [hXn, hget]

/-- `unitIcoToBin` is measurable from `UnitIco` to `ℕ → Bool`. -/
theorem measurable_unitIcoToBin : Measurable unitIcoToBin := by
  refine measurable_pi_iff.mpr fun n S _ ↦ ?_
  change MeasurableSet (unitIcoToBin ⁻¹' ((fun X : ℕ → Bool ↦ X n) ⁻¹' S))
  rw [coord_preimage_eq_iUnion_wordCylinder, preimage_iUnion]
  refine MeasurableSet.iUnion fun σ ↦ ?_
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun _ ↦
    (preimage_unitIcoToBin_wordCylinder σ).symm ▸ measurable_subtype_coe measurableSet_Ico

private lemma pi_eq_generateFrom_wordCylinder :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) =
      MeasurableSpace.generateFrom (Set.range (PiNat.wordCylinder (α := Bool))) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun i ↦ ?_
    rintro _ ⟨S, _, rfl⟩
    rw [coord_preimage_eq_iUnion_wordCylinder]
    exact MeasurableSet.iUnion fun σ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨σ, rfl⟩
  · rintro _ ⟨σ, rfl⟩; exact PiNat.measurableSet_wordCylinder σ

private lemma isPiSystem_range_wordCylinder :
    IsPiSystem (Set.range (PiNat.wordCylinder (α := Bool))) := by
  rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ hne
  have hnotdisj : ¬ Disjoint (PiNat.wordCylinder σ) (PiNat.wordCylinder τ) :=
    Set.not_disjoint_iff_nonempty_inter.mpr hne
  rw [PiNat.disjoint_wordCylinder_iff, not_not] at hnotdisj
  rcases hnotdisj with hστ | hτσ
  · exact ⟨τ, (inter_eq_right.mpr hστ.wordCylinder_subset).symm⟩
  · exact ⟨σ, (inter_eq_left.mpr hτσ.wordCylinder_subset).symm⟩

/-- `unitIcoToBin` is measure-preserving from `(UnitIco, unitIcoMeasure)` to
`(ℕ → Bool, Computability.fairCoinMeasure)`. -/
theorem measurePreserving_unitIcoToBin :
    MeasurePreserving unitIcoToBin unitIcoMeasure Computability.fairCoinMeasure := by
  refine ⟨measurable_unitIcoToBin, ?_⟩
  have : IsProbabilityMeasure (unitIcoMeasure.map unitIcoToBin) :=
    (Measure.isProbabilityMeasure_map_iff measurable_unitIcoToBin.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite (Set.range (PiNat.wordCylinder (α := Bool)))
    pi_eq_generateFrom_wordCylinder isPiSystem_range_wordCylinder ?_ (by simp)
  rintro _ ⟨σ, rfl⟩
  have hnn : 0 ≤ dyadicLeft σ := by rw [dyadicLeft_eq_dyadicNat]; positivity
  rw [Measure.map_apply measurable_unitIcoToBin (PiNat.measurableSet_wordCylinder σ),
    preimage_unitIcoToBin_wordCylinder, unitIcoMeasure_preimage_val,
    inter_eq_left.mpr (Set.Ico_subset_Ico hnn (dyadicLeft_add_width_le_one σ)),
    Real.volume_Ico, add_sub_cancel_left, Computability.fairCoinMeasure_wordCylinder,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- `binVal : (ℕ → Bool) → ℝ` is continuous on Cantor space. -/
theorem continuous_binVal : Continuous binVal := by
  have hsum : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) := by
    convert (hasSum_two_inv_shift 0).summable using 1; ext n; simp
  refine continuous_tsum (fun n ↦ ?_) hsum fun n X ↦ ?_
  · exact Continuous.comp (continuous_of_discreteTopology (f := fun b : Bool ↦
      if b then (2 : ℝ)⁻¹ ^ (n + 1) else 0)) (continuous_apply n)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> [exact le_rfl; positivity]

/-- `binToUnitIco : (ℕ → Bool) → UnitIco` is measurable. -/
theorem measurable_binToUnitIco : Measurable binToUnitIco := by
  have hmeas : Measurable (fun X : ℕ → Bool ↦ (binToUnitIco X).1) := by
    have hEq : (fun X : ℕ → Bool ↦ (binToUnitIco X).1) =
        fun X ↦ if binVal X < 1 then binVal X else 0 := by
      ext X; rw [binToUnitIco_def]; split_ifs <;> rfl
    rw [hEq]
    exact Measurable.ite (measurableSet_lt continuous_binVal.measurable measurable_const)
      continuous_binVal.measurable measurable_const
  exact hmeas.subtype_mk

/-- `binToUnitIco` is measure-preserving from `(ℕ → Bool, Computability.fairCoinMeasure)` to
`(UnitIco, unitIcoMeasure)`. -/
theorem measurePreserving_binToUnitIco :
    MeasurePreserving binToUnitIco Computability.fairCoinMeasure unitIcoMeasure := by
  refine ⟨measurable_binToUnitIco, ?_⟩
  rw [← measurePreserving_unitIcoToBin.map_eq,
    Measure.map_map measurable_binToUnitIco measurable_unitIcoToBin,
    show binToUnitIco ∘ unitIcoToBin = id from funext binToUnitIco_unitIcoToBin, Measure.map_id]

/-- `unitIcoToBin ∘ binToUnitIco = id` holds at every sequence `X` that is not eventually `true`. -/
theorem unitIcoToBin_binToUnitIco_of_frequently_false {X : ℕ → Bool}
    (hX : ∀ N : ℕ, ∃ k : ℕ, X (N + k) = false) :
    unitIcoToBin (binToUnitIco X) = X := by
  obtain ⟨k₀, hk₀⟩ := hX 0
  have hlt1 : binVal X < 1 := by
    have h0 := binVal_split X 0
    rw [Computability.prefixWord_zero, show dyadicLeft [] = 0 by simp [dyadicLeft], zero_add] at h0
    rw [h0]; simpa using binVal_tail_lt (N := 0) (k₀ := k₀) (by simpa using hk₀)
  have hcoe : (binToUnitIco X).1 = binVal X := by rw [binToUnitIco_def, dite_eq_left hlt1]
  ext n; obtain ⟨k, hk⟩ := hX (n + 1)
  have htail_nn : (0 : ℝ) ≤
      ∑' j : ℕ, if X (n + 1 + j) then (2 : ℝ)⁻¹ ^ (n + 1 + j + 1) else 0 :=
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hmem : unitIcoToBin (binToUnitIco X) ∈
      PiNat.wordCylinder (Computability.prefixWord X (n + 1)) := by
    rw [← mem_preimage, preimage_unitIcoToBin_wordCylinder, mem_preimage, mem_Ico, hcoe,
      binVal_split X (n + 1), Computability.length_prefixWord]
    exact ⟨by linarith, by linarith [binVal_tail_lt hk]⟩
  have hget := PiNat.mem_wordCylinder_iff.mp hmem n (by rw [Computability.length_prefixWord]; omega)
  rwa [Computability.getElem_prefixWord] at hget

/-- `unitIcoToBin ∘ binToUnitIco = id` holds `fairCoinMeasure`-almost everywhere on `ℕ → Bool`. -/
theorem unitIcoToBin_comp_binToUnitIco_ae :
    unitIcoToBin ∘ binToUnitIco =ᵐ[Computability.fairCoinMeasure] id := by
  have hsub : {X : ℕ → Bool | ¬ (∀ N : ℕ, ∃ k : ℕ, X (N + k) = false)} ⊆
      ⋃ σ : List Bool, {PiNat.prependWord σ (fun _ ↦ true)} := by
    intro X hX; simp only [mem_ofPred_eq, not_forall, not_exists, Bool.not_eq_false] at hX
    rcases hX with ⟨N, hN⟩
    refine mem_iUnion.mpr ⟨Computability.prefixWord X N, mem_singleton_iff.mpr ?_⟩
    ext i
    by_cases hi : i < N
    · rw [PiNat.prependWord_apply_of_lt (by rw [Computability.length_prefixWord]; exact hi),
        Computability.getElem_prefixWord]
    · rw [PiNat.prependWord_apply_of_le (by rw [Computability.length_prefixWord]; omega)]
      exact (Nat.add_sub_cancel' (not_lt.mp hi)) ▸ hN (i - N)
  filter_upwards [ae_iff.mpr (measure_mono_null hsub
    (measure_iUnion_null fun _ ↦ Computability.fairCoinMeasure_singleton _))] with X hX
  exact unitIcoToBin_binToUnitIco_of_frequently_false hX

/-- The canonical measure-preserving almost-everywhere isomorphism between Cantor space
`(ℕ → Bool, Computability.fairCoinMeasure)` and `(UnitIco, unitIcoMeasure)` given by binary
expansion. -/
noncomputable def binaryExpansionIso :
    MeasurePreservingAEIso Computability.fairCoinMeasure unitIcoMeasure where
  toFun := binToUnitIco; invFun := unitIcoToBin
  measurePreserving_toFun := measurePreserving_binToUnitIco
  measurePreserving_invFun := measurePreserving_unitIcoToBin
  left_inv_ae := unitIcoToBin_comp_binToUnitIco_ae
  right_inv_ae := EventuallyEq.of_eq (funext binToUnitIco_unitIcoToBin)

@[simp, grind =]
theorem binaryExpansionIso_toFun : binaryExpansionIso.toFun = binToUnitIco := by rfl

@[simp, grind =]
theorem binaryExpansionIso_invFun : binaryExpansionIso.invFun = unitIcoToBin := by rfl

end BinaryExpansion

end PaperLib.MeasureTheory

/-! ### 6. Non-Vacuity Witnesses -/

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.MeasureTheory

section NonVacuityWitnesses

/-- Non-vacuity witness: `RandomVar Bool unitIcoMeasure` contains distinct constant random
variables at distance `1` as well as a non-constant indicator random variable at distance `1 / 2`
from `const unitIcoMeasure true`. -/
theorem exists_nontrivial_randomVar_unitIco :
    ∃ x y : RandomVar Bool unitIcoMeasure,
      x ∈ RandomVar.constSet Bool unitIcoMeasure ∧
      y ∉ RandomVar.constSet Bool unitIcoMeasure ∧
      dist x y = 1 / 2 := by
  let f : UnitIco → Bool := fun t ↦ decide (t.1 < (1 / 2 : ℝ))
  have hf : Measurable f := by
    have hEq : f = fun t : UnitIco ↦ if t.1 < (1 / 2 : ℝ) then true else false := by
      ext t; simp [f]
    rw [hEq]
    exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      measurable_const measurable_const
  let y : RandomVar Bool unitIcoMeasure := RandomVar.mk unitIcoMeasure f hf
  have hdist_true : dist (RandomVar.const unitIcoMeasure true) y = 1 / 2 := by
    dsimp only [y]; rw [RandomVar.const_def, RandomVar.dist_mk_mk]
    have hset : {t : UnitIco | true ≠ f t} = Subtype.val ⁻¹' Set.Ico (1 / 2 : ℝ) 1 := by
      ext t; simp only [mem_ofPred_eq, mem_preimage, mem_Ico, f]
      exact ⟨fun h ↦ ⟨not_lt.mp fun hlt ↦ h (decide_eq_true hlt).symm, t.2.2⟩,
        fun h heq ↦ not_lt.mpr h.1 (of_decide_eq_true heq.symm)⟩
    rw [hset, unitIcoMeasure_real_preimage_Ico (by norm_num) (by norm_num) le_rfl]; norm_num
  have hdist_false : dist (RandomVar.const unitIcoMeasure false) y = 1 / 2 := by
    dsimp only [y]; rw [RandomVar.const_def, RandomVar.dist_mk_mk]
    have hset : {t : UnitIco | false ≠ f t} = Subtype.val ⁻¹' Set.Ico (0 : ℝ) (1 / 2) := by
      ext t; simp only [mem_ofPred_eq, mem_preimage, mem_Ico, f, ne_eq, Bool.false_eq,
        decide_eq_false_iff_not, not_not]
      exact ⟨fun h ↦ ⟨t.2.1, h⟩, fun h ↦ h.2⟩
    rw [hset, unitIcoMeasure_real_preimage_Ico le_rfl (by norm_num) (by norm_num)]; norm_num
  refine ⟨RandomVar.const unitIcoMeasure true, y, ⟨true, rfl⟩, ?_, hdist_true⟩
  rintro ⟨b, hb⟩; cases b
  · rw [hb, dist_self] at hdist_false; norm_num at hdist_false
  · rw [hb, dist_self] at hdist_true; norm_num at hdist_true

/-- Non-vacuity witness for `eventMap`: over the empty language on `Bool` with `unitIcoMeasure`,
the inequality event between a constant random variable and a half-interval indicator has measure
`1 / 2`. -/
theorem exists_nontrivial_eventMap_unitIco :
    let : Language.empty.Structure Bool := Language.emptyStructure
    ∃ f g : RandomVar Bool unitIcoMeasure,
      (eventMap (L := Language.empty)
        (∼((Term.var (0 : Fin 2) : Language.empty.Term (Fin 2)).equal (Term.var 1)))
        ![f, g]).measure.toReal = 1 / 2 := by
  let : Language.empty.Structure Bool := Language.emptyStructure
  obtain ⟨x, y, -, -, hdist⟩ := exists_nontrivial_randomVar_unitIco
  exact ⟨x, y, by rw [eventMap_ne_measure_toReal, hdist]⟩

end NonVacuityWitnesses

end PaperLib.FirstOrder.Language
