module

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import PaperLib.Analysis.BanachLattice.RieszSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpOrder
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
public import TauCeti.MeasureTheory.Function.Lp.Order

import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Dedekind Completeness, Weak Units, and Conditional Expectation on `Lᵖ`

This module develops the lattice-completeness, weak-unit, and conditional-expectation order API
for real Lebesgue spaces `MeasureTheory.Lp ℝ p μ` (`1 ≤ p ≤ ∞`):

1. **Conditional completeness (`1 ≤ p < ∞`)**:
   - `MeasureTheory.Lp.conditionallyCompleteLattice`: equips `Lp ℝ p μ` with a
     `ConditionallyCompleteLattice` structure extending `Lp.instLattice` (via
     `MeasureTheory.Lp.isKBSpace`), exposed as a `def` rather than a global instance.
   - `MeasureTheory.Lp.conditionallyCompleteLattice_toLattice`,
     `MeasureTheory.Lp.isLUB_sSup_of_conditionallyCompleteLattice`,
     `MeasureTheory.Lp.isGLB_sInf_of_conditionallyCompleteLattice`: lattice-coherence and
     supremum/infimum characterization lemmas.
2. **Constant unit `constOneLp` on finite measure spaces**:
   - `MeasureTheory.Lp.constOneLp`, `MeasureTheory.Lp.coeFn_constOneLp`,
     `MeasureTheory.Lp.constOneLp_nonneg`, `MeasureTheory.Lp.isWeakUnit_constOneLp`,
     `MeasureTheory.Lp.abs_le_const_smul_constOneLp_iff`: the `Lᵖ`-class of `1` as a weak order
     unit (`PaperLib.RieszSpace.IsWeakUnit`).
3. **Conditional expectation `condExpLpCLM` order and projection API**:
   - `MeasureTheory.Lp.condExpLpCLM_constOneLp`, `MeasureTheory.Lp.condExpLpCLM_nonneg`,
     `MeasureTheory.Lp.condExpLpCLM_mono`, `MeasureTheory.Lp.condExpLpCLM_eq_zero_of_nonneg`,
     `MeasureTheory.Lp.isOrderContinuous_condExpLpCLM`,
     `MeasureTheory.Lp.mem_range_condExpLpCLM_iff`, `MeasureTheory.Lp.condExpLpCLM_tower_left`,
     `MeasureTheory.Lp.condExpLpCLM_tower_right`,
     `MeasureTheory.Lp.condExpLpCLM_bot_const_integral`.

## Main declarations

- `MeasureTheory.Lp.conditionallyCompleteLattice`
- `MeasureTheory.Lp.conditionallyCompleteLattice_toLattice`
- `MeasureTheory.Lp.isLUB_sSup_of_conditionallyCompleteLattice`
- `MeasureTheory.Lp.isGLB_sInf_of_conditionallyCompleteLattice`
- `MeasureTheory.Lp.isArchimedeanLatticeGroup`
- `MeasureTheory.Lp.constOneLp`, `MeasureTheory.Lp.constOneLp_def`
- `MeasureTheory.Lp.coeFn_constOneLp`, `MeasureTheory.Lp.constOneLp_nonneg`
- `MeasureTheory.Lp.isWeakUnit_constOneLp`, `MeasureTheory.Lp.abs_le_const_smul_constOneLp_iff`
- `MeasureTheory.Lp.condExpLpCLM_constOneLp`, `MeasureTheory.Lp.condExpLpCLM_nonneg`
- `MeasureTheory.Lp.condExpLpCLM_mono`, `MeasureTheory.Lp.condExpLpCLM_eq_zero_of_nonneg`
- `MeasureTheory.Lp.isOrderContinuous_condExpLpCLM`, `MeasureTheory.Lp.mem_range_condExpLpCLM_iff`
- `MeasureTheory.Lp.condExpLpCLM_tower_left`, `MeasureTheory.Lp.condExpLpCLM_tower_right`
- `MeasureTheory.Lp.condExpLpCLM_bot_const_integral`
-/

public section

open scoped ENNReal MeasureTheory

namespace MeasureTheory.Lp

open PaperLib

section DedekindCompleteness

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma exists_isLUB_of_bddAbove {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {A : Set (Lp ℝ p μ)} (hne : A.Nonempty) (hbdd : BddAbove A) :
    ∃ u : Lp ℝ p μ, IsLUB A u := by
  classical
  have hKB : IsKBSpace (Lp ℝ p μ) := isKBSpace hp
  have hMC : IsMonotonicallyComplete (Lp ℝ p μ) := hKB.isMonotonicallyComplete
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨b, hb⟩ := hbdd
  let f : Finset (Lp ℝ p μ) → Lp ℝ p μ := fun s ↦
    (insert a₀ s).sup' (Finset.insert_nonempty a₀ s) id - a₀
  have hf_nonneg : ∀ x ∈ Set.range f, 0 ≤ x := by
    rintro _ ⟨s, rfl⟩
    exact sub_nonneg.mpr (Finset.le_sup' id (Finset.mem_insert_self a₀ s))
  have hf_le_ub : ∀ {w : Lp ℝ p μ}, w ∈ upperBounds A → ∀ s : Finset (Lp ℝ p μ),
      (↑s : Set (Lp ℝ p μ)) ⊆ A → f s ≤ w - a₀ := by
    intro w hw s hs
    refine sub_le_sub_right (Finset.sup'_le (Finset.insert_nonempty a₀ s) id fun x hx ↦ ?_) a₀
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hw ha₀
    · exact hw (hs hxs)
  let S : Set (Lp ℝ p μ) :=
    { y | ∃ s : Finset (Lp ℝ p μ), (↑s : Set (Lp ℝ p μ)) ⊆ A ∧ f s = y }
  have hSne : S.Nonempty := ⟨f ∅, ∅, by simp, rfl⟩
  have hSnonneg : ∀ y ∈ S, 0 ≤ y := by
    rintro y ⟨s, _, rfl⟩
    exact hf_nonneg (f s) ⟨s, rfl⟩
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    refine ⟨f (s₁ ∪ s₂), ⟨s₁ ∪ s₂, by simp [hs₁, hs₂], rfl⟩,
      sub_le_sub_right (Finset.sup'_mono id
        (Finset.insert_subset_insert a₀ Finset.subset_union_left)
        (Finset.insert_nonempty a₀ s₁)) a₀,
      sub_le_sub_right (Finset.sup'_mono id
        (Finset.insert_subset_insert a₀ Finset.subset_union_right)
        (Finset.insert_nonempty a₀ s₂)) a₀⟩
  have hSbdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖b - a₀‖, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact norm_le_norm_of_nonneg_of_le (hf_nonneg (f s) ⟨s, rfl⟩) (hf_le_ub hb s hs)
  obtain ⟨v, hv⟩ := (isMonotonicallyComplete_iff (Lp ℝ p μ)).mp hMC
    (S := S) hSne hSnonneg hSdir hSbdd
  refine ⟨a₀ + v, ⟨fun x hx ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have hmemS : f {x} ∈ S := ⟨{x}, by simpa using hx, rfl⟩
    have hsub : x - a₀ ≤ f {x} := sub_le_sub_right
      (Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))) a₀
    have hxv : x - a₀ ≤ v := hsub.trans (hv.1 hmemS)
    exact (sub_le_iff_le_add.mp hxv).trans_eq (add_comm v a₀)
  · have hvw : v ≤ w - a₀ := hv.2 (by rintro _ ⟨s, hs, rfl⟩; exact hf_le_ub hw s hs)
    rw [add_comm]
    exact (add_le_add_left hvw a₀).trans_eq (sub_add_cancel w a₀)

private lemma exists_isGLB_of_bddBelow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {A : Set (Lp ℝ p μ)} (hne : A.Nonempty) (hbdd : BddBelow A) :
    ∃ l : Lp ℝ p μ, IsGLB A l := by
  have hbdd_neg : BddAbove (Neg.neg '' A) := by
    obtain ⟨l, hl⟩ := hbdd
    exact ⟨-l, fun y ⟨x, hx, hy⟩ ↦ hy ▸ neg_le_neg (hl hx)⟩
  obtain ⟨u, hu⟩ := exists_isLUB_of_bddAbove hp (hne.image Neg.neg) hbdd_neg
  refine ⟨-u, ⟨fun x hx ↦ neg_le.mp (hu.1 ⟨x, hx, rfl⟩), fun l hl ↦ le_neg.mp (hu.2 ?_)⟩⟩
  rintro y ⟨x, hx, rfl⟩
  exact neg_le_neg (hl hx)

/-- Conditional completeness structure on `Lp ℝ p μ` for finite exponent `1 ≤ p < ∞`, extending
`Lp.instLattice` via `MeasureTheory.Lp.isKBSpace`. Exposed as a `def` rather than a
global instance. -/
@[instance_reducible]
noncomputable def conditionallyCompleteLattice {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ConditionallyCompleteLattice (Lp ℝ p μ) :=
  let sSupFn : Set (Lp ℝ p μ) → Lp ℝ p μ := fun S ↦
    by
      classical
      exact if h : S.Nonempty ∧ BddAbove S then
        (exists_isLUB_of_bddAbove hp h.1 h.2).choose
      else 0
  let sInfFn : Set (Lp ℝ p μ) → Lp ℝ p μ := fun S ↦
    by
      classical
      exact if h : S.Nonempty ∧ BddBelow S then
        (exists_isGLB_of_bddBelow hp h.1 h.2).choose
      else 0
  { toLattice := Lp.instLattice
    sSup := sSupFn
    sInf := sInfFn
    isLUB_csSup := fun S hne hbdd ↦ by
      classical
      change IsLUB S (sSupFn S)
      dsimp only [sSupFn]
      split_ifs with h
      · exact (exists_isLUB_of_bddAbove hp h.1 h.2).choose_spec
      · exact absurd ⟨hne, hbdd⟩ h
    isGLB_csInf := fun S hne hbdd ↦ by
      classical
      change IsGLB S (sInfFn S)
      dsimp only [sInfFn]
      split_ifs with h
      · exact (exists_isGLB_of_bddBelow hp h.1 h.2).choose_spec
      · exact absurd ⟨hne, hbdd⟩ h }

/-- The underlying `Lattice` of `conditionallyCompleteLattice` is `Lp.instLattice`. -/
theorem conditionallyCompleteLattice_toLattice {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (conditionallyCompleteLattice (μ := μ) hp).toLattice = Lp.instLattice := by
  rfl

/-- On nonempty bounded-above subsets of `Lp ℝ p μ`, the `sSup` from
`conditionallyCompleteLattice` is a least upper bound with respect to the canonical `Lp` order. -/
theorem isLUB_sSup_of_conditionallyCompleteLattice {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S : Set (Lp ℝ p μ)} (hne : S.Nonempty) (hbdd : BddAbove S) :
    IsLUB S (@sSup (Lp ℝ p μ) (conditionallyCompleteLattice (μ := μ) hp).toSupSet S) :=
  (conditionallyCompleteLattice (μ := μ) hp).isLUB_csSup S hne hbdd

/-- On nonempty bounded-below subsets of `Lp ℝ p μ`, the `sInf` from
`conditionallyCompleteLattice` is a greatest lower bound with respect to the canonical `Lp`
order. -/
theorem isGLB_sInf_of_conditionallyCompleteLattice {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S : Set (Lp ℝ p μ)} (hne : S.Nonempty) (hbdd : BddBelow S) :
    IsGLB S (@sInf (Lp ℝ p μ) (conditionallyCompleteLattice (μ := μ) hp).toInfSet S) :=
  (conditionallyCompleteLattice (μ := μ) hp).isGLB_csInf S hne hbdd

/-- For any measure `μ` and exponent `p : ℝ≥0∞`, `Lp ℝ p μ` is an Archimedean lattice-ordered
group. -/
theorem isArchimedeanLatticeGroup {p : ℝ≥0∞} :
    IsArchimedeanLatticeGroup (Lp ℝ p μ) := by
  refine ⟨fun f g hf hg hbound ↦ ?_⟩
  have hf_ae : 0 ≤ᵐ[μ] (f : α → ℝ) := (Lp.coeFn_nonneg f).mpr hf
  have hg_ae : 0 ≤ᵐ[μ] (g : α → ℝ) := (Lp.coeFn_nonneg g).mpr hg
  have hbound_ae : ∀ᵐ ω ∂μ, ∀ n : ℕ, n • (f : α → ℝ) ω ≤ (g : α → ℝ) ω := by
    refine ae_all_iff.mpr fun n ↦ ?_
    have hn : (n : ℝ) • f ≤ g := by
      simpa only [Nat.cast_smul_eq_nsmul] using hbound n
    rw [← Lp.coeFn_le] at hn
    filter_upwards [hn, Lp.coeFn_smul (n : ℝ) f] with ω hle hsmul
    rw [hsmul, Pi.smul_apply, smul_eq_mul, ← nsmul_eq_mul] at hle
    exact hle
  refine Lp.ext ?_
  filter_upwards [hf_ae, hg_ae, hbound_ae, Lp.coeFn_zero ℝ p μ] with ω hω0 hωg hωb hωz
  exact (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hω0 hωg hωb).trans hωz.symm

end DedekindCompleteness

section WeakUnit

variable {α : Type*} [MeasurableSpace α]

/-- The equivalence class of the constant function `1` in `Lp ℝ p μ` on a finite measure space. -/
noncomputable def constOneLp (p : ℝ≥0∞) (μ : Measure α) [IsFiniteMeasure μ] : Lp ℝ p μ :=
  MemLp.toLp (fun _ : α ↦ (1 : ℝ)) (memLp_const 1)

/-- Definitional characterization of `constOneLp`. -/
theorem constOneLp_def (p : ℝ≥0∞) (μ : Measure α) [IsFiniteMeasure μ] :
    constOneLp p μ = MemLp.toLp (fun _ : α ↦ (1 : ℝ)) (memLp_const 1) := by
  rfl

/-- Almost-everywhere representative of `constOneLp p μ`. -/
@[simp]
theorem coeFn_constOneLp {p : ℝ≥0∞} {μ : Measure α} [IsFiniteMeasure μ] :
    ⇑(constOneLp p μ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  rw [constOneLp_def]
  exact (memLp_const (1 : ℝ)).coeFn_toLp

/-- `constOneLp p μ` is nonnegative in `Lp ℝ p μ`. -/
theorem constOneLp_nonneg {p : ℝ≥0∞} {μ : Measure α} [IsFiniteMeasure μ] :
    0 ≤ constOneLp p μ := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_constOneLp (p := p) (μ := μ)] with ω hω
  exact hω ▸ zero_le_one

/-- On any finite measure space, `constOneLp p μ` is a weak order unit of `Lp ℝ p μ`. -/
theorem isWeakUnit_constOneLp {p : ℝ≥0∞} {μ : Measure α} [IsFiniteMeasure μ] :
    PaperLib.RieszSpace.IsWeakUnit (constOneLp p μ) := by
  refine (PaperLib.RieszSpace.isWeakUnit_iff (constOneLp p μ)).mpr
    ⟨constOneLp_nonneg, fun f hf ↦ ?_⟩
  refine Lp.ext ?_
  have hinf : ⇑(|f| ⊓ constOneLp p μ) =ᵐ[μ] (0 : α → ℝ) := by
    have h0 : ⇑(0 : Lp ℝ p μ) =ᵐ[μ] (0 : α → ℝ) := Lp.coeFn_zero ℝ p μ
    exact hf ▸ h0
  filter_upwards [Lp.coeFn_inf |f| (constOneLp p μ), Lp.coeFn_abs f,
    coeFn_constOneLp (p := p) (μ := μ), hinf, Lp.coeFn_zero ℝ p μ] with ω h1 h2 h3 h4 h5
  have hmin : min |f ω| 1 = 0 := by
    have h0 := h1.symm.trans h4
    simpa only [Pi.inf_apply, h2, h3, Pi.zero_apply] using h0
  rcases min_cases |f ω| 1 with ⟨habs, _⟩ | ⟨hone, _⟩
  · exact (abs_eq_zero.mp (habs.symm.trans hmin)).trans h5.symm
  · exact False.elim (one_ne_zero (hone.symm.trans hmin))

/-- An `Lp` element satisfies `|f| ≤ C • constOneLp p μ` if and only if `|f ω| ≤ C` almost
everywhere. -/
theorem abs_le_const_smul_constOneLp_iff {p : ℝ≥0∞} {μ : Measure α}
    [IsFiniteMeasure μ] {f : Lp ℝ p μ} {C : ℝ} :
    |f| ≤ C • constOneLp p μ ↔ ∀ᵐ ω ∂μ, |f ω| ≤ C := by
  rw [← Lp.coeFn_le]
  constructor
  · intro h
    filter_upwards [h, Lp.coeFn_abs f, Lp.coeFn_smul C (constOneLp p μ),
      coeFn_constOneLp (p := p) (μ := μ)] with ω hω habs hsmul h1
    rw [habs, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one] at hω
    exact hω
  · intro h
    filter_upwards [h, Lp.coeFn_abs f, Lp.coeFn_smul C (constOneLp p μ),
      coeFn_constOneLp (p := p) (μ := μ)] with ω hω habs hsmul h1
    rw [habs, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
    exact hω

end WeakUnit

section CondExpOrderAPI

section SingleSigmaAlgebra

variable {α : Type*} {m m₀ : MeasurableSpace α} {μ : Measure α}

/-- Conditional expectation fixes the weak unit `constOneLp p μ` for any sub-σ-algebra `m ≤ m₀`.
-/
theorem condExpLpCLM_constOneLp {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    (hm : m ≤ m₀) : condExpLpCLM ℝ p m μ (constOneLp p μ) = constOneLp p μ :=
  condExpLpCLM_of_aestronglyMeasurable' hm
    ⟨fun _ ↦ (1 : ℝ), stronglyMeasurable_const, coeFn_constOneLp⟩

/-- `condExpLpCLM` is a positive operator on `Lp ℝ p μ`. -/
theorem condExpLpCLM_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    {f : Lp ℝ p μ} (hf : 0 ≤ f) : 0 ≤ condExpLpCLM ℝ p m μ f := by
  rw [← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [coeFn_condExpLpCLM (𝕜 := ℝ) f, condExp_nonneg (m := m) hf] with ω h1 h2
  exact h1 ▸ h2

/-- `condExpLpCLM` is monotone on `Lp ℝ p μ`. -/
theorem condExpLpCLM_mono {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    {f g : Lp ℝ p μ} (hfg : f ≤ g) :
    condExpLpCLM ℝ p m μ f ≤ condExpLpCLM ℝ p m μ g := by
  refine sub_nonneg.mp ?_
  simpa only [map_sub] using condExpLpCLM_nonneg (m := m) (sub_nonneg.mpr hfg)

/-- `condExpLpCLM` is strictly positive on nonnegative elements of `Lp ℝ p μ` when `m ≤ m₀`. -/
theorem condExpLpCLM_eq_zero_of_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {f : Lp ℝ p μ} (hf : 0 ≤ f) (hf0 : condExpLpCLM ℝ p m μ f = 0) :
    f = 0 := by
  have hint : Integrable (f : α → ℝ) μ := (Lp.memLp f).integrable Fact.out
  have hf_ae : 0 ≤ᵐ[μ] (f : α → ℝ) := (Lp.coeFn_nonneg f).mpr hf
  have hint_zero : ∫ ω, (f : α → ℝ) ω ∂μ = 0 := by
    calc ∫ ω, (f : α → ℝ) ω ∂μ
        = ∫ ω, μ[(f : α → ℝ) | m] ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, (condExpLpCLM ℝ p m μ f : α → ℝ) ω ∂μ :=
          integral_congr_ae (coeFn_condExpLpCLM (𝕜 := ℝ) f).symm
      _ = ∫ ω, (0 : Lp ℝ p μ) ω ∂μ := by rw [hf0]
      _ = 0 := by
          rw [integral_congr_ae (Lp.coeFn_zero ℝ p μ)]
          simp
  have hzero : (f : α → ℝ) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hf_ae hint).mp hint_zero
  exact Lp.ext (hzero.trans (Lp.coeFn_zero ℝ p μ).symm)

/-- Conditional expectation `condExpLpCLM` on `Lp ℝ p μ` (`1 ≤ p < ∞`) is order continuous. -/
theorem isOrderContinuous_condExpLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    (hp : p ≠ ∞) :
    VectorLattice.IsOrderContinuous (fun f : Lp ℝ p μ ↦ condExpLpCLM ℝ p m μ f) := by
  rw [VectorLattice.isOrderContinuous_iff]
  intro Γ _ _ _ x a hx
  obtain ⟨S, hSne, hSdir, hSglb, hSbound⟩ := VectorLattice.orderTendsto_iff.mp hx
  have hOC : HasOrderContinuousNorm (Lp ℝ p μ) := hasOrderContinuousNorm hp
  have hInf : sInf ((fun f : Lp ℝ p μ ↦ ‖f‖) '' S) = 0 :=
    (hasOrderContinuousNorm_iff_forall_isGLB_zero.mp hOC) hSne hSdir hSglb
  let T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := condExpLpCLM ℝ p m μ
  have hTmono : Monotone T := fun _ _ hfg ↦ condExpLpCLM_mono hfg
  refine VectorLattice.orderTendsto_iff.mpr
    ⟨T '' S, hSne.image T, hSdir.mono_comp fun _ _ h ↦ hTmono h, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact condExpLpCLM_nonneg (hSglb.1 hs)
  · intro w hw
    have h0mem : (0 : Lp ℝ p μ) ∈ closure (T '' S) := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      have hlt : sInf ((fun f : Lp ℝ p μ ↦ ‖f‖) '' S) < ε := hInf.symm ▸ hε
      obtain ⟨_, ⟨s, hs, rfl⟩, hs_norm⟩ := exists_lt_of_csInf_lt (hSne.image _) hlt
      refine ⟨T s, ⟨s, hs, rfl⟩, ?_⟩
      rw [dist_zero_left]
      have hle : ‖T s‖ ≤ ‖s‖ :=
        (T.le_opNorm s).trans (mul_le_of_le_one_left (norm_nonneg s) norm_condExpLpCLM_le)
      exact hle.trans_lt hs_norm
    have hsub : T '' S ⊆ Set.Ici w := fun y hy ↦ hw hy
    exact (isClosed_Ici.closure_subset_iff.mpr hsub) h0mem
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨γ₀, hγ₀⟩ := hSbound s hs
    refine ⟨γ₀, fun γ hγ ↦ ?_⟩
    change |T (x γ) - T a| ≤ T s
    rw [← T.map_sub]
    refine abs_le'.mpr ⟨?_, ?_⟩
    · exact (hTmono (le_abs_self _)).trans (hTmono (hγ₀ γ hγ))
    · rw [← T.map_neg]
      exact (hTmono (neg_le_abs _)).trans (hTmono (hγ₀ γ hγ))

/-- The range of `condExpLpCLM ℝ p m μ` for `m ≤ m₀` is precisely the subspace of
`m`-a.e.-strongly-measurable `Lᵖ` classes. -/
theorem mem_range_condExpLpCLM_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {f : Lp ℝ p μ} :
    f ∈ LinearMap.range (condExpLpCLM ℝ p m μ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ).toLinearMap ↔
      AEStronglyMeasurable[m] f μ := by
  constructor
  · rintro ⟨g, hg⟩
    change condExpLpCLM ℝ p m μ g = f at hg
    rw [← hg]
    exact aestronglyMeasurable_condExpLpCLM g
  · intro hf
    exact ⟨f, condExpLpCLM_of_aestronglyMeasurable' hm hf⟩

/-- On a probability space, conditioning an `L¹` function on the trivial σ-algebra `⊥` yields
the constant class `(∫ ω, f ω ∂μ) • constOneLp 1 μ`. -/
theorem condExpLpCLM_bot_const_integral [IsProbabilityMeasure μ] (f : Lp ℝ 1 μ) :
    condExpLpCLM ℝ 1 ⊥ μ f = (∫ ω, f ω ∂μ) • constOneLp 1 μ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_condExpLpCLM (𝕜 := ℝ) f, Lp.coeFn_smul (∫ ω, f ω ∂μ) (constOneLp 1 μ),
    coeFn_constOneLp (p := 1) (μ := μ)] with ω hce hsmul h1
  rw [hce, condExp_bot (μ := μ) (⇑f), hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]

end SingleSigmaAlgebra

section Tower

variable {α : Type*} {m₁ m₂ m₀ : MeasurableSpace α} {μ : Measure α}

/-- Left tower property on `Lᵖ`: `E[E[f | m₂] | m₁] = E[f | m₁]` when `m₁ ≤ m₂ ≤ m₀`. -/
theorem condExpLpCLM_tower_left {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (f : Lp ℝ p μ) :
    condExpLpCLM ℝ p m₁ μ (condExpLpCLM ℝ p m₂ μ f) = condExpLpCLM ℝ p m₁ μ f := by
  refine Lp.ext ?_
  exact (coeFn_condExpLpCLM (𝕜 := ℝ) (condExpLpCLM ℝ p m₂ μ f)).trans <|
    (condExp_congr_ae (coeFn_condExpLpCLM (𝕜 := ℝ) f)).trans <|
      (condExp_condExp_of_le hm₁₂ hm₂).trans (coeFn_condExpLpCLM (𝕜 := ℝ) f).symm

/-- Right tower property on `Lᵖ`: `E[E[f | m₁] | m₂] = E[f | m₁]` when `m₁ ≤ m₂ ≤ m₀`. -/
theorem condExpLpCLM_tower_right {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (f : Lp ℝ p μ) :
    condExpLpCLM ℝ p m₂ μ (condExpLpCLM ℝ p m₁ μ f) = condExpLpCLM ℝ p m₁ μ f :=
  condExpLpCLM_of_aestronglyMeasurable' hm₂
    ((aestronglyMeasurable_condExpLpCLM (𝕜 := ℝ) (p := p) (m := m₁) (μ := μ) f).mono hm₁₂)

end Tower

end CondExpOrderAPI

end MeasureTheory.Lp
