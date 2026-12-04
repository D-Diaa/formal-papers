module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Order.Floor
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Bochner--Sobolev Spaces on Intervals and Periodic Circles

Core Banach-valued Bochner--Sobolev regularity `BochnerSobolev.IsBochnerHm`, canonical weak time
derivatives `BochnerSobolev.bochnerTimeDeriv`, scale-invariant norms `BochnerSobolev.bochnerHmNorm`,
classical `C^m([a, b]; X)` compatibility, continuous linear map pushforward, and periodic spaces
`BochnerSobolev.IsPeriodicBochnerHm` with endpoint-jet gluing.

## Main declarations

* `BochnerSobolev.IsBochnerHm`, `BochnerSobolev.isBochnerHm_zero_iff`,
  `BochnerSobolev.IsBochnerHm.of_le`, `BochnerSobolev.IsBochnerHm.mono_Icc`: Banach-valued interval
  Bochner--Sobolev predicate `H^m(a, b; X)`.
* `BochnerSobolev.bochnerTimeDeriv`, `BochnerSobolev.IsBochnerHm.continuousOn_bochnerTimeDeriv`,
  `BochnerSobolev.IsBochnerHm.hasWeakLineDerivOn_bochnerTimeDeriv`,
  `BochnerSobolev.IsBochnerHm.memLp_bochnerTimeDeriv`,
  `BochnerSobolev.IsBochnerHm.bochnerTimeDeriv_sub_eq_intervalIntegral`,
  `BochnerSobolev.IsBochnerHm.bochnerTimeDeriv_one`: canonical weak time derivatives, jet
  uniqueness, fundamental theorem of calculus on `[a, b]`, and derivative-order shift.
* `BochnerSobolev.bochnerHmNorm`, `BochnerSobolev.IsBochnerHm.of_contDiffOn`,
  `BochnerSobolev.IsBochnerHm.compCLM`: scale-invariant `H^m(a, b; X)` norm, classical
  `C^m([a, b]; X)` derivative identification, and continuous linear map pushforward.
* `BochnerSobolev.IsPeriodicBochnerHm`, `BochnerSobolev.isPeriodicBochnerHm_iff`,
  `BochnerSobolev.IsPeriodicBochnerHm.compCLM`: `T`-periodic Bochner--Sobolev predicate and
  endpoint-jet gluing characterization.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace BochnerSobolev

/-! ### Section 1: Bochner--Sobolev membership `IsBochnerHm` -/

section IsBochnerHm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Witness-jet predicate characterizing `IsBochnerHm m a b u`. -/
def IsBochnerJet (m : ℕ) (a b : ℝ) (u : ℝ → X) (d : ℕ → ℝ → X) : Prop :=
  (m = 0 → d 0 =ᵐ[volume.restrict (Ioo a b)] u) ∧
    (1 ≤ m → ContinuousOn u (Icc a b) ∧ EqOn (d 0) u (Icc a b)) ∧
    (∀ k < m, ContinuousOn (d k) (Icc a b) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (d k) (d (k + 1)) 1) ∧
    (∀ k ≤ m, MemLp (d k) 2 (volume.restrict (Ioo a b)))

/-- Definitional unfolding of `IsBochnerJet`. -/
theorem isBochnerJet_def (m : ℕ) (a b : ℝ) (u : ℝ → X) (d : ℕ → ℝ → X) :
    IsBochnerJet m a b u d ↔
      (m = 0 → d 0 =ᵐ[volume.restrict (Ioo a b)] u) ∧
        (1 ≤ m → ContinuousOn u (Icc a b) ∧ EqOn (d 0) u (Icc a b)) ∧
        (∀ k < m, ContinuousOn (d k) (Icc a b) ∧
          HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (d k) (d (k + 1)) 1) ∧
        (∀ k ≤ m, MemLp (d k) 2 (volume.restrict (Ioo a b))) := by
  rfl

/-- `IsBochnerHm m a b u` states that `u : ℝ → X` belongs to the Bochner--Sobolev class
`H^m(a, b; X)`: there exists a weak time-derivative jet `d : ℕ → ℝ → X` in `L^2(a, b; X)` up to
order `m` whose lower-order components `k < m` are continuous on `[a, b]`, with `u` itself
continuous on `[a, b]` whenever `1 ≤ m`. -/
def IsBochnerHm (m : ℕ) (a b : ℝ) (u : ℝ → X) : Prop :=
  ∃ d : ℕ → ℝ → X,
    (m = 0 → d 0 =ᵐ[volume.restrict (Ioo a b)] u) ∧
      (1 ≤ m → ContinuousOn u (Icc a b) ∧ EqOn (d 0) u (Icc a b)) ∧
      (∀ k < m, ContinuousOn (d k) (Icc a b) ∧
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (d k) (d (k + 1)) 1) ∧
      (∀ k ≤ m, MemLp (d k) 2 (volume.restrict (Ioo a b)))

/-- Definitional unfolding of `IsBochnerHm`. -/
theorem isBochnerHm_def (m : ℕ) (a b : ℝ) (u : ℝ → X) :
    IsBochnerHm m a b u ↔
      ∃ d : ℕ → ℝ → X,
        (m = 0 → d 0 =ᵐ[volume.restrict (Ioo a b)] u) ∧
          (1 ≤ m → ContinuousOn u (Icc a b) ∧ EqOn (d 0) u (Icc a b)) ∧
          (∀ k < m, ContinuousOn (d k) (Icc a b) ∧
            HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (d k) (d (k + 1)) 1) ∧
          (∀ k ≤ m, MemLp (d k) 2 (volume.restrict (Ioo a b))) := by
  rfl

/-- Unfolding `IsBochnerHm` in terms of `IsBochnerJet`. -/
theorem isBochnerHm_iff_jet {m : ℕ} {a b : ℝ} {u : ℝ → X} :
    IsBochnerHm m a b u ↔ ∃ d, IsBochnerJet m a b u d := by
  rfl

private lemma IsBochnerJet.d0_ae_eq {m : ℕ} {a b : ℝ} {u : ℝ → X} {d : ℕ → ℝ → X}
    (hd : IsBochnerJet m a b u d) : d 0 =ᵐ[volume.restrict (Ioo a b)] u := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact hd.1 rfl
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      (hd.2.1 hm).2 (Ioo_subset_Icc_self ht)

private lemma IsBochnerJet.mono_Icc {m : ℕ} {a b c d : ℝ} {u : ℝ → X} {w : ℕ → ℝ → X}
    (hw : IsBochnerJet m a b u w) (hac : a ≤ c) (hdb : d ≤ b) : IsBochnerJet m c d u w := by
  have hIoo : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac hdb
  have hIcc : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  exact ⟨fun hm ↦ ae_restrict_of_ae_restrict_of_subset hIoo (hw.1 hm),
    fun hm ↦ ⟨(hw.2.1 hm).1.mono hIcc, (hw.2.1 hm).2.mono hIcc⟩,
    fun k hk ↦ ⟨(hw.2.2.1 k hk).1.mono hIcc, (hw.2.2.1 k hk).2.mono hIoo⟩,
    fun k hk ↦ (hw.2.2.2 k hk).mono_measure (Measure.restrict_mono hIoo le_rfl)⟩

@[simp, grind =]
theorem isBochnerHm_zero_iff {a b : ℝ} {u : ℝ → X} :
    IsBochnerHm 0 a b u ↔ MemLp u 2 (volume.restrict (Ioo a b)) := by
  constructor
  · rintro ⟨d, hd0, -, -, hmem⟩
    exact (hmem 0 le_rfl).ae_eq (hd0 rfl)
  · intro hu
    exact ⟨fun _ ↦ u, fun _ ↦ EventuallyEq.rfl, fun h ↦ absurd h (by omega),
      fun _ hk ↦ absurd hk (by omega), fun _ _ ↦ hu⟩

/-- Every `u ∈ H^m(a, b; X)` with `1 ≤ m` is continuous on `[a, b]`. -/
theorem IsBochnerHm.continuousOn {m : ℕ} {a b : ℝ} {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (hm : 1 ≤ m) : ContinuousOn u (Icc a b) := by
  obtain ⟨_, -, h1, -, -⟩ := hu
  exact (h1 hm).1

/-- Every `u ∈ H^m(a, b; X)` belongs to `L^2(a, b; X)`. -/
theorem IsBochnerHm.memLp {m : ℕ} {a b : ℝ} {u : ℝ → X} (hu : IsBochnerHm m a b u) :
    MemLp u 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨d, hd⟩ := isBochnerHm_iff_jet.1 hu
  exact (hd.2.2.2 0 (Nat.zero_le m)).ae_eq hd.d0_ae_eq

/-- Monotonicity of `IsBochnerHm` in the differentiability order `m₁ ≤ m₂`. -/
theorem IsBochnerHm.of_le {m₁ m₂ : ℕ} {a b : ℝ} {u : ℝ → X} (hmn : m₁ ≤ m₂)
    (hu : IsBochnerHm m₂ a b u) : IsBochnerHm m₁ a b u := by
  obtain ⟨d, hd⟩ := isBochnerHm_iff_jet.1 hu
  exact ⟨d, fun _ ↦ hd.d0_ae_eq, fun hm₁ ↦ hd.2.1 (hm₁.trans hmn),
    fun k hk ↦ hd.2.2.1 k (hk.trans_le hmn), fun k hk ↦ hd.2.2.2 k (hk.trans hmn)⟩

/-- Restriction of `IsBochnerHm` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsBochnerHm.mono_Icc {m : ℕ} {a b c d : ℝ} {u : ℝ → X} (hu : IsBochnerHm m a b u)
    (hac : a ≤ c) (hdb : d ≤ b) : IsBochnerHm m c d u := by
  obtain ⟨w, hw⟩ := isBochnerHm_iff_jet.1 hu
  exact isBochnerHm_iff_jet.2 ⟨w, hw.mono_Icc hac hdb⟩

/-- Constant curves belong to `H^m(a, b; X)` for every `m`. -/
theorem IsBochnerHm.const [CompleteSpace X] {m : ℕ} {a b : ℝ} (x₀ : X) :
    IsBochnerHm m a b (fun _ ↦ x₀) := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨measure_Ioo_lt_top⟩
  refine ⟨fun k ↦ if k = 0 then fun _ ↦ x₀ else 0,
    fun _ ↦ EventuallyEq.rfl,
    fun _ ↦ ⟨continuousOn_const, fun _ _ ↦ rfl⟩,
    fun k _ ↦ ?_, fun k _ ↦ ?_⟩
  · rcases k with _ | k
    · exact ⟨continuousOn_const, hasWeakLineDerivOn_const x₀⟩
    · exact ⟨continuousOn_const, hasWeakLineDerivOn_zero⟩
  · rcases k with _ | k
    · exact memLp_const x₀
    · exact MemLp.zero

/-- The zero curve belongs to `H^m(a, b; X)` for every `m`. -/
@[simp]
theorem IsBochnerHm.zero [CompleteSpace X] {m : ℕ} {a b : ℝ} :
    IsBochnerHm m a b (0 : ℝ → X) :=
  IsBochnerHm.const 0

/-- `IsBochnerHm` is closed under negation. -/
theorem IsBochnerHm.neg {m : ℕ} {a b : ℝ} {u : ℝ → X} (hu : IsBochnerHm m a b u) :
    IsBochnerHm m a b (-u) := by
  obtain ⟨d, h0, h1, hweak, hmem⟩ := hu
  refine ⟨fun k ↦ -d k, fun hm ↦ (h0 hm).neg,
    fun hm ↦ ⟨(h1 hm).1.neg, fun t ht ↦ congrArg Neg.neg ((h1 hm).2 ht)⟩,
    fun k hk ↦ ⟨(hweak k hk).1.neg, (hweak k hk).2.neg⟩,
    fun k hk ↦ (hmem k hk).neg⟩

/-- `IsBochnerHm` is closed under addition. -/
theorem IsBochnerHm.add {m : ℕ} {a b : ℝ} {u v : ℝ → X}
    (hu : IsBochnerHm m a b u) (hv : IsBochnerHm m a b v) :
    IsBochnerHm m a b (u + v) := by
  obtain ⟨d₁, h0₁, h1₁, hweak₁, hmem₁⟩ := hu
  obtain ⟨d₂, h0₂, h1₂, hweak₂, hmem₂⟩ := hv
  refine ⟨fun k ↦ d₁ k + d₂ k, fun hm ↦ (h0₁ hm).add (h0₂ hm),
    fun hm ↦ ⟨(h1₁ hm).1.add (h1₂ hm).1,
      fun t ht ↦ congrArg₂ (· + ·) ((h1₁ hm).2 ht) ((h1₂ hm).2 ht)⟩,
    fun k hk ↦ ⟨(hweak₁ k hk).1.add (hweak₂ k hk).1, (hweak₁ k hk).2.add (hweak₂ k hk).2⟩,
    fun k hk ↦ (hmem₁ k hk).add (hmem₂ k hk)⟩

/-- `IsBochnerHm` is closed under subtraction. -/
theorem IsBochnerHm.sub {m : ℕ} {a b : ℝ} {u v : ℝ → X}
    (hu : IsBochnerHm m a b u) (hv : IsBochnerHm m a b v) :
    IsBochnerHm m a b (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- `IsBochnerHm` is closed under scalar multiplication. -/
theorem IsBochnerHm.smul {m : ℕ} {a b : ℝ} {u : ℝ → X} (c : ℝ) (hu : IsBochnerHm m a b u) :
    IsBochnerHm m a b (c • u) := by
  obtain ⟨d, h0, h1, hweak, hmem⟩ := hu
  refine ⟨fun k ↦ c • d k, fun hm ↦ (h0 hm).const_smul c,
    fun hm ↦ ⟨(h1 hm).1.const_smul c, fun t ht ↦ congrArg (c • ·) ((h1 hm).2 ht)⟩,
    fun k hk ↦ ⟨(hweak k hk).1.const_smul c, (hweak k hk).2.const_smul c⟩,
    fun k hk ↦ (hmem k hk).const_smul c⟩

end IsBochnerHm

/-! ### Section 2: Canonical weak time derivatives `bochnerTimeDeriv` and jet uniqueness -/

section TimeDeriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma eqOn_Icc_of_continuousOn_ae_eq {a b : ℝ} (hab : a < b) {f g : ℝ → X}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hae : f =ᵐ[volume.restrict (Ioo a b)] g) :
    EqOn f g (Icc a b) :=
  (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
    (hg.mono Ioo_subset_Icc_self)).of_subset_closure hf hg Ioo_subset_Icc_self
    (closure_Ioo hab.ne).ge

private lemma IsBochnerJet.ae_eq {m₁ m₂ : ℕ} {a b : ℝ} {u : ℝ → X} {d₁ d₂ : ℕ → ℝ → X}
    (hd₁ : IsBochnerJet m₁ a b u d₁) (hd₂ : IsBochnerJet m₂ a b u d₂) :
    ∀ k, k ≤ m₁ → k ≤ m₂ → d₁ k =ᵐ[volume.restrict (Ioo a b)] d₂ k
  | 0, _, _ => hd₁.d0_ae_eq.trans hd₂.d0_ae_eq.symm
  | k + 1, hk₁, hk₂ => by
    have ih := hd₁.ae_eq hd₂ k (by omega) (by omega)
    exact ((hd₁.2.2.1 k (by omega)).2.congr_ae ih).ae_eq (hd₂.2.2.1 k (by omega)).2

private lemma IsBochnerJet.eqOn {m₁ m₂ : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    {d₁ d₂ : ℕ → ℝ → X} (hd₁ : IsBochnerJet m₁ a b u d₁) (hd₂ : IsBochnerJet m₂ a b u d₂)
    {k : ℕ} (hk₁ : k < m₁) (hk₂ : k < m₂) :
    EqOn (d₁ k) (d₂ k) (Icc a b) :=
  eqOn_Icc_of_continuousOn_ae_eq hab (hd₁.2.2.1 k hk₁).1 (hd₂.2.2.1 k hk₂).1
    (hd₁.ae_eq hd₂ k hk₁.le hk₂.le)

/-- Canonical `k`-th weak time derivative of `u : ℝ → X` on `(a, b)`.
At `k = 0` it equals `u`. At `k + 1` with `a < b`: if `u ∈ H^{k+2}(a, b; X)` it selects the
continuous `(k + 1)`-st jet component on `[a, b]`; otherwise if `u ∈ H^{k+1}(a, b; X)` it selects
a continuous representative on `[a, b]` when one exists and the `L^2` jet component otherwise;
outside this domain it returns `0`. -/
def bochnerTimeDeriv : ℕ → ℝ → ℝ → (ℝ → X) → ℝ → X
  | 0, _, _, u => u
  | k + 1, a, b, u => by
    classical
    exact if _hab : a < b then
      if h₂ : IsBochnerHm (k + 2) a b u then Exists.choose h₂ (k + 1)
      else if h₁ : IsBochnerHm (k + 1) a b u then
        if hc : ∃ w : ℝ → X, ContinuousOn w (Icc a b) ∧
            Exists.choose h₁ (k + 1) =ᵐ[volume.restrict (Ioo a b)] w then Exists.choose hc
        else Exists.choose h₁ (k + 1)
      else 0
    else 0

/-- Definitional formula for `bochnerTimeDeriv` at `0`. -/
@[simp, grind =]
theorem bochnerTimeDeriv_zero (a b : ℝ) (u : ℝ → X) : bochnerTimeDeriv 0 a b u = u := by
  rfl

/-- Almost-everywhere agreement on `(a, b)` between `bochnerTimeDeriv` and any witness jet. -/
theorem ae_eq_bochnerTimeDeriv_of_jet {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    {d : ℕ → ℝ → X} (hd : IsBochnerJet m a b u d) {k : ℕ} (hk : k ≤ m) :
    bochnerTimeDeriv k a b u =ᵐ[volume.restrict (Ioo a b)] d k := by
  rcases k with _ | k
  · exact hd.d0_ae_eq.symm
  · classical
    simp only [bochnerTimeDeriv, hab, ↓reduceDIte]
    by_cases h₂ : IsBochnerHm (k + 2) a b u
    · simp only [h₂, ↓reduceDIte]
      have hd₂ : IsBochnerJet (k + 2) a b u (Exists.choose h₂) := Exists.choose_spec h₂
      exact hd₂.ae_eq hd (k + 1) (by omega) hk
    · have h₁ : IsBochnerHm (k + 1) a b u := (isBochnerHm_iff_jet.2 ⟨d, hd⟩).of_le hk
      simp only [h₂, h₁, ↓reduceDIte]
      have hd₁ : IsBochnerJet (k + 1) a b u (Exists.choose h₁) := Exists.choose_spec h₁
      by_cases hc : ∃ w : ℝ → X, ContinuousOn w (Icc a b) ∧
          Exists.choose h₁ (k + 1) =ᵐ[volume.restrict (Ioo a b)] w
      · simp only [hc, ↓reduceDIte]
        exact (Exists.choose_spec hc).2.symm.trans (hd₁.ae_eq hd (k + 1) le_rfl hk)
      · simp only [hc, ↓reduceDIte]
        exact hd₁.ae_eq hd (k + 1) le_rfl hk

private lemma eqOn_bochnerTimeDeriv_of_jet {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    {d : ℕ → ℝ → X} (hd : IsBochnerJet m a b u d) {k : ℕ} (hk : k < m) :
    EqOn (bochnerTimeDeriv k a b u) (d k) (Icc a b) := by
  rcases k with _ | k
  · exact (hd.2.1 (by omega)).2.symm
  · classical
    have h₂ : IsBochnerHm (k + 2) a b u := (isBochnerHm_iff_jet.2 ⟨d, hd⟩).of_le hk
    simp only [bochnerTimeDeriv, hab, h₂, ↓reduceDIte]
    have hd₂ : IsBochnerJet (k + 2) a b u (Exists.choose h₂) := Exists.choose_spec h₂
    exact hd₂.eqOn hab hd (by omega) hk

/-- If `u ∈ H^k(a, b; X)` (`1 ≤ k`, `a < b`) and `w` is continuous on `[a, b]` and agrees almost
everywhere on `(a, b)` with `bochnerTimeDeriv k a b u`, then `bochnerTimeDeriv k a b u` agrees
pointwise on `[a, b]` with `w`. -/
theorem IsBochnerHm.eqOn_bochnerTimeDeriv_of_continuousOn_ae_eq {k : ℕ} {a b : ℝ} (hab : a < b)
    {u w : ℝ → X} (hu : IsBochnerHm k a b u) (hk : 1 ≤ k) (hw : ContinuousOn w (Icc a b))
    (hae : bochnerTimeDeriv k a b u =ᵐ[volume.restrict (Ioo a b)] w) :
    EqOn (bochnerTimeDeriv k a b u) w (Icc a b) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hcont : ContinuousOn (bochnerTimeDeriv (j + 1) a b u) (Icc a b) := by
    classical
    simp only [bochnerTimeDeriv, hab, ↓reduceDIte]
    by_cases h₂ : IsBochnerHm (j + 2) a b u
    · simp only [h₂, ↓reduceDIte]
      exact ((Exists.choose_spec h₂).2.2.1 (j + 1) (by omega)).1
    · simp only [h₂, hu, ↓reduceDIte]
      have hd₁ : IsBochnerJet (j + 1) a b u (Exists.choose hu) := Exists.choose_spec hu
      have hc : ∃ v : ℝ → X, ContinuousOn v (Icc a b) ∧
          Exists.choose hu (j + 1) =ᵐ[volume.restrict (Ioo a b)] v :=
        ⟨w, hw, (ae_eq_bochnerTimeDeriv_of_jet hab hd₁ le_rfl).symm.trans hae⟩
      simp only [hc, ↓reduceDIte]
      exact (Exists.choose_spec hc).1
  exact eqOn_Icc_of_continuousOn_ae_eq hab hcont hw hae

/-- For `a < b` and `u ∈ H^m(a, b; X)`, `bochnerTimeDeriv k a b u` is continuous on `[a, b]` for
every `k < m`. -/
theorem IsBochnerHm.continuousOn_bochnerTimeDeriv {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) {k : ℕ} (hk : k < m) :
    ContinuousOn (bochnerTimeDeriv k a b u) (Icc a b) := by
  obtain ⟨d, hd⟩ := isBochnerHm_iff_jet.1 hu
  exact (hd.2.2.1 k hk).1.congr (eqOn_bochnerTimeDeriv_of_jet hab hd hk)

/-- For `a < b` and `u ∈ H^m(a, b; X)`, `bochnerTimeDeriv (k + 1) a b u` is the weak derivative of
`bochnerTimeDeriv k a b u` on `(a, b)` for every `k < m`. -/
theorem IsBochnerHm.hasWeakLineDerivOn_bochnerTimeDeriv {m : ℕ} {a b : ℝ} (hab : a < b)
    {u : ℝ → X} (hu : IsBochnerHm m a b u) {k : ℕ} (hk : k < m) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (bochnerTimeDeriv k a b u) (bochnerTimeDeriv (k + 1) a b u) 1 := by
  obtain ⟨d, hd⟩ := isBochnerHm_iff_jet.1 hu
  exact ((hd.2.2.1 k hk).2.congr_ae
    (ae_eq_bochnerTimeDeriv_of_jet hab hd hk.le).symm).congr_ae_deriv
    (ae_eq_bochnerTimeDeriv_of_jet hab hd hk).symm

/-- For `a < b` and `u ∈ H^m(a, b; X)`, `bochnerTimeDeriv k a b u` belongs to `L^2(a, b; X)` for
every `k ≤ m`. -/
theorem IsBochnerHm.memLp_bochnerTimeDeriv {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) {k : ℕ} (hk : k ≤ m) :
    MemLp (bochnerTimeDeriv k a b u) 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨d, hd⟩ := isBochnerHm_iff_jet.1 hu
  exact (hd.2.2.2 k hk).ae_eq (ae_eq_bochnerTimeDeriv_of_jet hab hd hk).symm

/-- **Fundamental theorem of calculus for `bochnerTimeDeriv`.** -/
theorem IsBochnerHm.bochnerTimeDeriv_sub_eq_intervalIntegral {m : ℕ} {a b : ℝ} (hab : a < b)
    {u : ℝ → X} (hu : IsBochnerHm m a b u) {k : ℕ} (hk : k < m) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    bochnerTimeDeriv k a b u t - bochnerTimeDeriv k a b u s =
      ∫ r in s..t, bochnerTimeDeriv (k + 1) a b u r := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hint : IntegrableOn (bochnerTimeDeriv (k + 1) a b u) (Ioo a b) volume :=
    (hu.memLp_bochnerTimeDeriv hab hk).integrable one_le_two
  exact ((hu.hasWeakLineDerivOn_bochnerTimeDeriv hab hk).integral_eq_sub hint
    (hu.continuousOn_bochnerTimeDeriv hab hk) EventuallyEq.rfl hs ht).symm

private lemma isBochnerJet_bochnerTimeDeriv_one {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (hm : 1 ≤ m) :
    IsBochnerJet (m - 1) a b (bochnerTimeDeriv 1 a b u)
      (fun j ↦ bochnerTimeDeriv (j + 1) a b u) := by
  refine ⟨fun _ ↦ EventuallyEq.rfl,
    fun hm1 ↦ ⟨hu.continuousOn_bochnerTimeDeriv (k := 1) hab (by omega), fun _ _ ↦ rfl⟩,
    fun j hj ↦ ⟨hu.continuousOn_bochnerTimeDeriv (k := j + 1) hab (by omega),
      hu.hasWeakLineDerivOn_bochnerTimeDeriv (k := j + 1) hab (by omega)⟩,
    fun j hj ↦ hu.memLp_bochnerTimeDeriv (k := j + 1) hab (by omega)⟩

/-- **Derivative shift on `H^m(a, b; X)`.** -/
theorem IsBochnerHm.bochnerTimeDeriv_one {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (hm : 1 ≤ m) :
    IsBochnerHm (m - 1) a b (bochnerTimeDeriv 1 a b u) :=
  isBochnerHm_iff_jet.2 ⟨_, isBochnerJet_bochnerTimeDeriv_one hab hu hm⟩

/-- Pointwise agreement on `[a, b]` of iterated `bochnerTimeDeriv` after shifting by one order. -/
theorem IsBochnerHm.eqOn_bochnerTimeDeriv_one {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) {j : ℕ} (hj : j + 1 < m) :
    EqOn (bochnerTimeDeriv j a b (bochnerTimeDeriv 1 a b u))
      (bochnerTimeDeriv (j + 1) a b u) (Icc a b) :=
  eqOn_bochnerTimeDeriv_of_jet hab (isBochnerJet_bochnerTimeDeriv_one hab hu (by omega)) (by omega)

/-- Almost-everywhere agreement on `(a, b)` of iterated `bochnerTimeDeriv` after shifting by one
order. -/
theorem IsBochnerHm.ae_eq_bochnerTimeDeriv_one {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) {j : ℕ} (hj : j + 1 ≤ m) :
    bochnerTimeDeriv j a b (bochnerTimeDeriv 1 a b u) =ᵐ[volume.restrict (Ioo a b)]
      bochnerTimeDeriv (j + 1) a b u :=
  ae_eq_bochnerTimeDeriv_of_jet hab (isBochnerJet_bochnerTimeDeriv_one hab hu (by omega)) (by omega)

/-- Canonical witness jet formed by `bochnerTimeDeriv`. -/
theorem isBochnerJet_bochnerTimeDeriv {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) : IsBochnerJet m a b u (fun k ↦ bochnerTimeDeriv k a b u) :=
  ⟨fun _ ↦ EventuallyEq.rfl,
    fun hm ↦ ⟨hu.continuousOn hm, fun _ _ ↦ rfl⟩,
    fun k hk ↦ ⟨hu.continuousOn_bochnerTimeDeriv (k := k) hab hk,
      hu.hasWeakLineDerivOn_bochnerTimeDeriv (k := k) hab hk⟩,
    fun k hk ↦ hu.memLp_bochnerTimeDeriv (k := k) hab hk⟩

/-- Subinterval compatibility of `bochnerTimeDeriv` on `[c, d] ⊆ [a, b]` (`k < m`). -/
theorem IsBochnerHm.eqOn_bochnerTimeDeriv_mono_Icc {m : ℕ} {a b c d : ℝ} {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) {k : ℕ} (hk : k < m) :
    EqOn (bochnerTimeDeriv k c d u) (bochnerTimeDeriv k a b u) (Icc c d) := by
  have hab : a < b := lt_of_le_of_lt hac (lt_of_lt_of_le hcd hdb)
  exact eqOn_bochnerTimeDeriv_of_jet hcd ((isBochnerJet_bochnerTimeDeriv hab hu).mono_Icc hac hdb)
    hk

/-- Almost-everywhere subinterval compatibility of `bochnerTimeDeriv` on `(c, d) ⊆ (a, b)`. -/
theorem IsBochnerHm.ae_eq_bochnerTimeDeriv_mono_Icc {m : ℕ} {a b c d : ℝ} {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) {k : ℕ} (hk : k ≤ m) :
    bochnerTimeDeriv k c d u =ᵐ[volume.restrict (Ioo c d)] bochnerTimeDeriv k a b u := by
  have hab : a < b := lt_of_le_of_lt hac (lt_of_lt_of_le hcd hdb)
  exact ae_eq_bochnerTimeDeriv_of_jet hcd ((isBochnerJet_bochnerTimeDeriv hab hu).mono_Icc hac hdb)
    hk

/-- Pointwise compatibility of `bochnerTimeDeriv` across overlapping intervals `[a₁, b₁]` and
`[a₂, b₂]`. -/
theorem eqOn_bochnerTimeDeriv_inter {m : ℕ} {a₁ b₁ a₂ b₂ : ℝ} {u : ℝ → X}
    (hu₁ : IsBochnerHm m a₁ b₁ u) (hu₂ : IsBochnerHm m a₂ b₂ u)
    (hinter : max a₁ a₂ < min b₁ b₂) {k : ℕ} (hk : k < m) :
    EqOn (bochnerTimeDeriv k a₁ b₁ u) (bochnerTimeDeriv k a₂ b₂ u)
      (Icc (max a₁ a₂) (min b₁ b₂)) := by
  have h₁ := hu₁.eqOn_bochnerTimeDeriv_mono_Icc (le_max_left _ _) hinter (min_le_left _ _) hk
  have h₂ := hu₂.eqOn_bochnerTimeDeriv_mono_Icc (le_max_right _ _) hinter (min_le_right _ _) hk
  exact h₁.symm.trans h₂

/-- Almost-everywhere compatibility of `bochnerTimeDeriv` on `(a₁, b₁) ∩ (a₂, b₂)`. -/
theorem ae_eq_bochnerTimeDeriv_inter {m : ℕ} {a₁ b₁ a₂ b₂ : ℝ} {u : ℝ → X}
    (hu₁ : IsBochnerHm m a₁ b₁ u) (hu₂ : IsBochnerHm m a₂ b₂ u) {k : ℕ} (hk : k ≤ m) :
    bochnerTimeDeriv k a₁ b₁ u =ᵐ[volume.restrict (Ioo a₁ b₁ ∩ Ioo a₂ b₂)]
      bochnerTimeDeriv k a₂ b₂ u := by
  rw [Ioo_inter_Ioo]
  rcases le_or_gt (min b₁ b₂) (max a₁ a₂) with hle | hlt
  · simp [Ioo_eq_empty_of_le hle, EventuallyEq]
  · have h₁ := hu₁.ae_eq_bochnerTimeDeriv_mono_Icc (le_max_left _ _) hlt (min_le_left _ _) hk
    have h₂ := hu₂.ae_eq_bochnerTimeDeriv_mono_Icc (le_max_right _ _) hlt (min_le_right _ _) hk
    exact h₁.symm.trans h₂

end TimeDeriv

/-! ### Section 3: Scale-invariant norm, classical `C^m` identification, and CLM pushforward -/

section NormAndPushforward

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scale-invariant norm on `H^m(a, b; X)`. -/
def bochnerHmNorm (m : ℕ) (a b : ℝ) (u : ℝ → X) : ℝ :=
  Real.sqrt
    (∑ k ∈ Finset.range (m + 1),
      (1 / (b - a) ^ (2 * (m - k))) * ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b u t‖ ^ 2)

/-- Definitional formula for `bochnerHmNorm`. -/
theorem bochnerHmNorm_def (m : ℕ) (a b : ℝ) (u : ℝ → X) :
    bochnerHmNorm m a b u =
      Real.sqrt
        (∑ k ∈ Finset.range (m + 1),
          (1 / (b - a) ^ (2 * (m - k))) * ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b u t‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem bochnerHmNorm_zero (a b : ℝ) (u : ℝ → X) :
    bochnerHmNorm 0 a b u = Real.sqrt (∫ t in Ioo a b, ‖u t‖ ^ 2) := by
  simp [bochnerHmNorm]

/-- `bochnerHmNorm` is nonnegative. -/
theorem bochnerHmNorm_nonneg (m : ℕ) (a b : ℝ) (u : ℝ → X) : 0 ≤ bochnerHmNorm m a b u :=
  Real.sqrt_nonneg _

private lemma one_div_even_pow_nonneg (x : ℝ) (n : ℕ) : 0 ≤ 1 / x ^ (2 * n) := by
  rw [pow_mul]; exact one_div_nonneg.2 (pow_nonneg (sq_nonneg x) n)

/-- Squared formula for `bochnerHmNorm`. -/
theorem sq_bochnerHmNorm (m : ℕ) (a b : ℝ) (u : ℝ → X) :
    bochnerHmNorm m a b u ^ 2 =
      ∑ k ∈ Finset.range (m + 1),
        (1 / (b - a) ^ (2 * (m - k))) * ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b u t‖ ^ 2 := by
  rw [bochnerHmNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (one_div_even_pow_nonneg (b - a) (m - k)) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Squared formula for `bochnerHmNorm 0`. -/
theorem sq_bochnerHmNorm_zero (a b : ℝ) (u : ℝ → X) :
    bochnerHmNorm 0 a b u ^ 2 = ∫ t in Ioo a b, ‖u t‖ ^ 2 := by
  rw [bochnerHmNorm_zero, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Explicit shifted formula for `bochnerHmNorm (m - 1) a b (bochnerTimeDeriv 1 a b u)`. -/
theorem bochnerHmNorm_bochnerTimeDeriv_one {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (hm : 1 ≤ m) :
    bochnerHmNorm (m - 1) a b (bochnerTimeDeriv 1 a b u) =
      Real.sqrt
        (∑ k ∈ Finset.range m,
          (1 / (b - a) ^ (2 * (m - 1 - k))) *
            ∫ t in Ioo a b, ‖bochnerTimeDeriv (k + 1) a b u t‖ ^ 2) := by
  rw [bochnerHmNorm_def, Nat.sub_add_cancel hm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hu.ae_eq_bochnerTimeDeriv_one hab (Finset.mem_range.mp hk)] with t ht
  rw [ht]

/-- Component `L^2` bound
`bochnerHmNorm 0 a b (bochnerTimeDeriv k a b u) ≤ (b - a)^(m - k) * bochnerHmNorm m a b u`. -/
theorem bochnerHmNorm_zero_bochnerTimeDeriv_le {m k : ℕ} {a b : ℝ} (hab : a < b) (hk : k ≤ m)
    (u : ℝ → X) :
    bochnerHmNorm 0 a b (bochnerTimeDeriv k a b u) ≤
      (b - a) ^ (m - k) * bochnerHmNorm m a b u := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hrhs : 0 ≤ (b - a) ^ (m - k) * bochnerHmNorm m a b u :=
    mul_nonneg (pow_nonneg hba.le _) (bochnerHmNorm_nonneg _ _ _ _)
  rw [← Real.sqrt_sq hrhs, bochnerHmNorm_zero]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, sq_bochnerHmNorm, ← pow_mul, mul_comm (m - k) 2]
  let f : ℕ → ℝ := fun j ↦
    (1 / (b - a) ^ (2 * (m - j))) * ∫ t in Ioo a b, ‖bochnerTimeDeriv j a b u t‖ ^ 2
  have hterm : f k ≤ ∑ j ∈ Finset.range (m + 1), f j :=
    Finset.single_le_sum (f := f)
      (fun j _ ↦ mul_nonneg (one_div_even_pow_nonneg (b - a) (m - j))
        (integral_nonneg fun _ ↦ sq_nonneg _))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  calc
    ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b u t‖ ^ 2
        = (b - a) ^ (2 * (m - k)) * f k := by dsimp only [f]; field_simp [hba.ne']
    _ ≤ (b - a) ^ (2 * (m - k)) * ∑ j ∈ Finset.range (m + 1), f j :=
      mul_le_mul_of_nonneg_left hterm (pow_nonneg hba.le _)

omit [NormedSpace ℝ X] in
/-- Every map continuous on `[a, b]` belongs to `L^2(a, b; X)`. -/
lemma memLp_two_Ioo_of_continuousOn_Icc {a b : ℝ} {f : ℝ → X}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioo a b)) := by
  have hm : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hm]
  exact ((hf.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma isBochnerJet_iteratedDerivWithin [CompleteSpace X] {m : ℕ} {a b : ℝ} (hab : a < b)
    {u : ℝ → X} (hu : ContDiffOn ℝ m u (Icc a b)) :
    IsBochnerJet m a b u (fun k ↦ iteratedDerivWithin k u (Icc a b)) := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨hu.continuousOn, fun _ _ ↦ by simp⟩,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hck : ContinuousOn (iteratedDerivWithin k u (Icc a b)) (Icc a b) :=
      hu.continuousOn_iteratedDerivWithin (Nat.cast_le.2 hk.le) huniq
    have hck1 : ContinuousOn (iteratedDerivWithin (k + 1) u (Icc a b)) (Icc a b) :=
      hu.continuousOn_iteratedDerivWithin (Nat.cast_le.2 hk) huniq
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k u (Icc a b)) (Icc a b) :=
      hu.differentiableOn_iteratedDerivWithin (Nat.cast_lt.2 hk) huniq
    refine ⟨hck, hasWeakLineDerivOn_of_hasLineDerivAt
      ((hck.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hck1.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ ?_⟩
    dsimp only
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hda : DifferentiableAt ℝ (iteratedDerivWithin k u (Icc a b)) x :=
      (hdiff x (Ioo_subset_Icc_self hx)).differentiableAt hnhds
    have hderiv : iteratedDerivWithin (k + 1) u (Icc a b) x =
        deriv (iteratedDerivWithin k u (Icc a b)) x := by
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hnhds]
    rw [hderiv]
    simpa using hda.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  · exact memLp_two_Ioo_of_continuousOn_Icc
      (hu.continuousOn_iteratedDerivWithin (Nat.cast_le.2 hk) huniq)

/-- **Classical `C^m([a, b]; X)` regularity implies `IsBochnerHm m a b u`.** -/
theorem IsBochnerHm.of_contDiffOn [CompleteSpace X] {m : ℕ} {a b : ℝ} {u : ℝ → X}
    (hu : ContDiffOn ℝ m u (Icc a b)) (hab : a < b) : IsBochnerHm m a b u :=
  isBochnerHm_iff_jet.2 ⟨_, isBochnerJet_iteratedDerivWithin hab hu⟩

/-- **Identification of `bochnerTimeDeriv` with classical `iteratedDerivWithin` on `[a, b]`.** -/
theorem eqOn_bochnerTimeDeriv_iteratedDerivWithin [CompleteSpace X]
    {m : ℕ} {a b : ℝ} {u : ℝ → X} (hu : ContDiffOn ℝ m u (Icc a b)) (hab : a < b)
    {k : ℕ} (hk : k ≤ m) :
    EqOn (bochnerTimeDeriv k a b u) (iteratedDerivWithin k u (Icc a b)) (Icc a b) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
  · intro t _; simp
  · have hjet := isBochnerJet_iteratedDerivWithin hab hu
    have hu_hm : IsBochnerHm m a b u := isBochnerHm_iff_jet.2 ⟨_, hjet⟩
    exact (hu_hm.of_le hk).eqOn_bochnerTimeDeriv_of_continuousOn_ae_eq hab hkpos
      (hu.continuousOn_iteratedDerivWithin (Nat.cast_le.2 hk) (uniqueDiffOn_Icc hab))
      (ae_eq_bochnerTimeDeriv_of_jet hab hjet hk)

section CLM

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Pushforward of `IsBochnerHm` along a continuous linear map `L : X →L[ℝ] Y`. -/
theorem IsBochnerHm.compCLM {m : ℕ} {a b : ℝ} {u : ℝ → X} (hu : IsBochnerHm m a b u)
    (L : X →L[ℝ] Y) : IsBochnerHm m a b (fun t ↦ L (u t)) := by
  obtain ⟨d, h0, h1, hweak, hmem⟩ := hu
  refine ⟨fun k t ↦ L (d k t),
    fun hm ↦ (h0 hm).fun_comp L,
    fun hm ↦ ⟨L.continuous.comp_continuousOn (h1 hm).1,
      fun t ht ↦ congrArg L ((h1 hm).2 ht)⟩,
    fun k hk ↦ ⟨L.continuous.comp_continuousOn (hweak k hk).1, (hweak k hk).2.clm_comp L⟩,
    fun k hk ↦ L.comp_memLp' (hmem k hk)⟩

private lemma isBochnerJet_compCLM {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (L : X →L[ℝ] Y) :
    IsBochnerJet m a b (fun t ↦ L (u t)) (fun k t ↦ L (bochnerTimeDeriv k a b u t)) := by
  have hd := isBochnerJet_bochnerTimeDeriv hab hu
  exact ⟨fun hm ↦ (hd.1 hm).fun_comp L,
    fun hm ↦ ⟨L.continuous.comp_continuousOn (hd.2.1 hm).1,
      fun t ht ↦ congrArg L ((hd.2.1 hm).2 ht)⟩,
    fun k hk ↦ ⟨L.continuous.comp_continuousOn (hd.2.2.1 k hk).1, (hd.2.2.1 k hk).2.clm_comp L⟩,
    fun k hk ↦ L.comp_memLp' (hd.2.2.2 k hk)⟩

/-- Pointwise commutation of `bochnerTimeDeriv` with `L : X →L[ℝ] Y` on `[a, b]` for `k < m`. -/
theorem IsBochnerHm.eqOn_bochnerTimeDeriv_compCLM {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (L : X →L[ℝ] Y) {k : ℕ} (hk : k < m) :
    EqOn (bochnerTimeDeriv k a b (fun t ↦ L (u t)))
      (fun t ↦ L (bochnerTimeDeriv k a b u t)) (Icc a b) :=
  eqOn_bochnerTimeDeriv_of_jet hab (isBochnerJet_compCLM hab hu L) hk

/-- Almost-everywhere commutation of `bochnerTimeDeriv` with `L : X →L[ℝ] Y` on `(a, b)` for
`k ≤ m`. -/
theorem IsBochnerHm.ae_eq_bochnerTimeDeriv_compCLM {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (L : X →L[ℝ] Y) {k : ℕ} (hk : k ≤ m) :
    bochnerTimeDeriv k a b (fun t ↦ L (u t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ L (bochnerTimeDeriv k a b u t) :=
  ae_eq_bochnerTimeDeriv_of_jet hab (isBochnerJet_compCLM hab hu L) hk

/-- Operator-norm bound for `bochnerHmNorm` under `L : X →L[ℝ] Y`. -/
theorem IsBochnerHm.bochnerHmNorm_compCLM_le {m : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → X}
    (hu : IsBochnerHm m a b u) (L : X →L[ℝ] Y) :
    bochnerHmNorm m a b (fun t ↦ L (u t)) ≤ ‖L‖ * bochnerHmNorm m a b u := by
  have hrhs : 0 ≤ ‖L‖ * bochnerHmNorm m a b u :=
    mul_nonneg (norm_nonneg L) (bochnerHmNorm_nonneg m a b u)
  rw [← Real.sqrt_sq hrhs, bochnerHmNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, sq_bochnerHmNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have hLk_mem : MemLp (bochnerTimeDeriv k a b (fun t ↦ L (u t))) 2
      (volume.restrict (Ioo a b)) := (hu.compCLM L).memLp_bochnerTimeDeriv hab hk_le
  have huk_mem : MemLp (bochnerTimeDeriv k a b u) 2 (volume.restrict (Ioo a b)) :=
    hu.memLp_bochnerTimeDeriv hab hk_le
  have hint_L : Integrable (fun t ↦ ‖bochnerTimeDeriv k a b (fun s ↦ L (u s)) t‖ ^ 2)
      (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq_norm hLk_mem.aestronglyMeasurable).1 hLk_mem
  have hint_u : Integrable (fun t ↦ ‖bochnerTimeDeriv k a b u t‖ ^ 2)
      (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq_norm huk_mem.aestronglyMeasurable).1 huk_mem
  have hint : ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b (fun s ↦ L (u s)) t‖ ^ 2 ≤
      ‖L‖ ^ 2 * ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b u t‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hint_L (hint_u.const_mul (‖L‖ ^ 2)) ?_
    filter_upwards [hu.ae_eq_bochnerTimeDeriv_compCLM hab L hk_le] with t ht
    rw [ht, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
  calc
    (1 / (b - a) ^ (2 * (m - k))) *
        ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b (fun s ↦ L (u s)) t‖ ^ 2
        ≤ (1 / (b - a) ^ (2 * (m - k))) *
            (‖L‖ ^ 2 * ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b u t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hint (one_div_even_pow_nonneg (b - a) (m - k))
    _ = ‖L‖ ^ 2 * ((1 / (b - a) ^ (2 * (m - k))) *
          ∫ t in Ioo a b, ‖bochnerTimeDeriv k a b u t‖ ^ 2) := by ring

/-- Equality of `H^{m-1}(a, b; Y)` norms of `L ∘ ∂_t u` and `∂_t (L ∘ u)` when `1 ≤ m`. -/
theorem IsBochnerHm.bochnerHmNorm_compCLM_bochnerTimeDeriv_one {m : ℕ} {a b : ℝ} (hab : a < b)
    {u : ℝ → X} (hu : IsBochnerHm m a b u) (hm : 1 ≤ m) (L : X →L[ℝ] Y) :
    bochnerHmNorm (m - 1) a b (fun t ↦ L (bochnerTimeDeriv 1 a b u t)) =
      bochnerHmNorm (m - 1) a b (bochnerTimeDeriv 1 a b (fun t ↦ L (u t))) := by
  simp only [bochnerHmNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1
  have hj_le : j ≤ m - 1 := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hu1 : IsBochnerHm (m - 1) a b (bochnerTimeDeriv 1 a b u) := hu.bochnerTimeDeriv_one hab hm
  have h1 := hu1.ae_eq_bochnerTimeDeriv_compCLM hab L hj_le
  have h2 : (fun t ↦ L (bochnerTimeDeriv j a b (bochnerTimeDeriv 1 a b u) t)) =ᵐ[
      volume.restrict (Ioo a b)] fun t ↦ L (bochnerTimeDeriv (j + 1) a b u t) :=
    (hu.ae_eq_bochnerTimeDeriv_one hab (by omega)).fun_comp L
  have h3 := (hu.compCLM L).ae_eq_bochnerTimeDeriv_one hab (j := j) (by omega)
  have h4 := hu.ae_eq_bochnerTimeDeriv_compCLM hab L (k := j + 1) (by omega)
  refine integral_congr_ae ?_
  filter_upwards [h1.trans (h2.trans (h4.symm.trans h3.symm))] with t ht
  rw [ht]

end CLM

end NormAndPushforward

/-! ### Section 4: Periodic Bochner--Sobolev spaces `IsPeriodicBochnerHm` -/

section Periodic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `IsPeriodicBochnerHm m T u` states that `T > 0`, `u : ℝ → X` is `T`-periodic, and
`u ∈ H^m(a, b; X)` on every bounded interval `(a, b)` with `a < b`. -/
def IsPeriodicBochnerHm (m : ℕ) (T : ℝ) (u : ℝ → X) : Prop :=
  0 < T ∧ Function.Periodic u T ∧ ∀ a b : ℝ, a < b → IsBochnerHm m a b u

/-- Definitional formula for `IsPeriodicBochnerHm`. -/
theorem isPeriodicBochnerHm_def (m : ℕ) (T : ℝ) (u : ℝ → X) :
    IsPeriodicBochnerHm m T u ↔
      0 < T ∧ Function.Periodic u T ∧ ∀ a b : ℝ, a < b → IsBochnerHm m a b u := by
  rfl

/-- Period positivity from `IsPeriodicBochnerHm`. -/
theorem IsPeriodicBochnerHm.pos {m : ℕ} {T : ℝ} {u : ℝ → X} (hu : IsPeriodicBochnerHm m T u) :
    0 < T := hu.1

/-- Periodicity from `IsPeriodicBochnerHm`. -/
theorem IsPeriodicBochnerHm.periodic {m : ℕ} {T : ℝ} {u : ℝ → X}
    (hu : IsPeriodicBochnerHm m T u) : Function.Periodic u T := hu.2.1

/-- Interval regularity on any `a < b` from `IsPeriodicBochnerHm`. -/
theorem IsPeriodicBochnerHm.isBochnerHm {m : ℕ} {T : ℝ} {u : ℝ → X}
    (hu : IsPeriodicBochnerHm m T u) {a b : ℝ} (hab : a < b) : IsBochnerHm m a b u :=
  hu.2.2 a b hab

/-- Monotonicity of `IsPeriodicBochnerHm` in `m`. -/
theorem IsPeriodicBochnerHm.of_le {m₁ m₂ : ℕ} {T : ℝ} {u : ℝ → X} (hmn : m₁ ≤ m₂)
    (hu : IsPeriodicBochnerHm m₂ T u) : IsPeriodicBochnerHm m₁ T u :=
  ⟨hu.1, hu.2.1, fun a b hab ↦ (hu.2.2 a b hab).of_le hmn⟩

/-- Pushforward of `IsPeriodicBochnerHm` along `L : X →L[ℝ] Y`. -/
theorem IsPeriodicBochnerHm.compCLM {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {m : ℕ} {T : ℝ} {u : ℝ → X} (hu : IsPeriodicBochnerHm m T u)
    (L : X →L[ℝ] Y) : IsPeriodicBochnerHm m T (fun t ↦ L (u t)) :=
  ⟨hu.1, fun t ↦ congrArg L (hu.2.1 t), fun a b hab ↦ (hu.2.2 a b hab).compCLM L⟩

omit [NormedSpace ℝ X] in
/-- Every `T`-periodic `L^2(0, T; X)` function lies in `L^2(a, b; X)` for any `a ≤ b`. -/
lemma periodic_memLp_two_Ioo {T : ℝ} (hT : 0 < T) {f : ℝ → X} (hper : Function.Periodic f T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {a b : ℝ} (hab : a ≤ b) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hf_int0T : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (hf.integrable one_le_two)
  have hf_intab : IntegrableOn f (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1
      (hper.intervalIntegrable₀ hT.ne' hf_int0T a b)
  have hsq_per : Function.Periodic (fun t ↦ ‖f t‖ ^ 2) T := fun t ↦ by simp [hper t]
  have hsq_int0T : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
  have hsq_intab : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1
      (hsq_per.intervalIntegrable₀ hT.ne' hsq_int0T a b)
  exact (memLp_two_iff_integrable_sq_norm hf_intab.aestronglyMeasurable).2 hsq_intab

omit [NormedSpace ℝ X] in
private lemma periodic_continuous_of_continuousOn_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → X}
    (hper : Function.Periodic f T) (hc : ContinuousOn f (Icc 0 T)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  let z : ℤ := ⌊x / T⌋
  have hshift : ∀ m : ℤ, ContinuousOn f (Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) := fun m ↦ by
    have hcomp : ContinuousOn (fun t : ℝ ↦ f (t - (m : ℝ) * T))
        (Icc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) :=
      hc.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine hcomp.congr fun t _ ↦ ?_
    simpa using (hper.sub_int_mul_eq m (x := t)).symm
  have hunion : Icc (((z : ℝ) - 1) * T) (((z : ℝ) + 1) * T) =
      Icc (((z : ℝ) - 1) * T) ((z : ℝ) * T) ∪ Icc ((z : ℝ) * T) (((z : ℝ) + 1) * T) :=
    (Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
  have hcont_two : ContinuousOn f (Icc (((z : ℝ) - 1) * T) (((z : ℝ) + 1) * T)) := by
    rw [hunion]
    have hleft : ContinuousOn f (Icc (((z : ℝ) - 1) * T) ((z : ℝ) * T)) := by
      simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using hshift (z - 1)
    exact hleft.union_of_isClosed (hshift z) isClosed_Icc isClosed_Icc
  have hx1 : (z : ℝ) * T ≤ x := (le_div_iff₀ hT).1 (Int.floor_le (x / T))
  have hx2 : x < ((z : ℝ) + 1) * T := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (x / T))
  exact hcont_two.continuousAt (Icc_mem_nhds (by linarith) hx2)

private lemma eqOn_of_intervalIntegral_eq_of_continuousOn [CompleteSpace X] {T : ℝ} (hT : 0 < T)
    {g₁ g₂ : ℝ → X} (hc₁ : ContinuousOn g₁ (Icc 0 T)) (hc₂ : ContinuousOn g₂ (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T, ∫ r in 0..t, g₁ r = ∫ r in 0..t, g₂ r) :
    EqOn g₁ g₂ (Icc 0 T) := by
  let G₁ : ℝ → X := fun t ↦ g₁ (projIcc 0 T hT.le t)
  let G₂ : ℝ → X := fun t ↦ g₂ (projIcc 0 T hT.le t)
  have hproj : Continuous (fun t : ℝ ↦ (projIcc 0 T hT.le t : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hG₁ : Continuous G₁ := hc₁.comp_continuous hproj fun t ↦ (projIcc 0 T hT.le t).2
  have hG₂ : Continuous G₂ := hc₂.comp_continuous hproj fun t ↦ (projIcc 0 T hT.le t).2
  have hopen : EqOn g₁ g₂ (Ioo 0 T) := fun x hx ↦ by
    have hd₁ : HasDerivAt (fun t ↦ ∫ r in 0..t, G₁ r) (G₁ x) x :=
      intervalIntegral.integral_hasDerivAt_right (hG₁.intervalIntegrable 0 x)
        (hG₁.stronglyMeasurableAtFilter volume (𝓝 x)) hG₁.continuousAt
    have hd₂ : HasDerivAt (fun t ↦ ∫ r in 0..t, G₂ r) (G₂ x) x :=
      intervalIntegral.integral_hasDerivAt_right (hG₂.intervalIntegrable 0 x)
        (hG₂.stronglyMeasurableAtFilter volume (𝓝 x)) hG₂.continuousAt
    have hfeq : (fun t ↦ ∫ r in 0..t, G₁ r) =ᶠ[𝓝 x] (fun t ↦ ∫ r in 0..t, G₂ r) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      have hsub : uIcc 0 t ⊆ Icc 0 T := by
        rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le
      have hi₁ : ∫ r in 0..t, G₁ r = ∫ r in 0..t, g₁ r :=
        intervalIntegral.integral_congr fun r hr ↦ by simp [G₁, projIcc_of_mem hT.le (hsub hr)]
      have hi₂ : ∫ r in 0..t, G₂ r = ∫ r in 0..t, g₂ r :=
        intervalIntegral.integral_congr fun r hr ↦ by simp [G₂, projIcc_of_mem hT.le (hsub hr)]
      rw [hi₁, hi₂, hint t (Ioo_subset_Icc_self ht)]
    simpa [G₁, G₂, projIcc_of_mem hT.le (Ioo_subset_Icc_self hx)] using
      (hd₁.congr_of_eventuallyEq hfeq.symm).unique hd₂
  exact hopen.of_subset_closure hc₁ hc₂ Ioo_subset_Icc_self (closure_Ioo hT.ne).ge

/-- **Endpoint-jet gluing characterization of `IsPeriodicBochnerHm`.** -/
theorem isPeriodicBochnerHm_iff {m : ℕ} {T : ℝ} {u : ℝ → X} (hT : 0 < T)
    (hper : Function.Periodic u T) :
    IsPeriodicBochnerHm m T u ↔
      IsBochnerHm m 0 T u ∧ ∀ k < m, bochnerTimeDeriv k 0 T u 0 = bochnerTimeDeriv k 0 T u T := by
  constructor
  · intro hu
    refine ⟨hu.isBochnerHm hT, ?_⟩
    have hu_big : IsBochnerHm m (-T) (2 * T) u := hu.isBochnerHm (by linarith)
    set D : ℕ → ℝ → X := fun k ↦ bochnerTimeDeriv k (-T) (2 * T) u
    have hshift : ∀ k < m, ∀ t ∈ Icc 0 T, D k (t + T) = D k t := by
      intro k
      induction k with
      | zero => intro _ t _; exact hper t
      | succ k ih =>
        intro hk1
        have : CompleteSpace X :=
          (hu_big.hasWeakLineDerivOn_bochnerTimeDeriv (by linarith)
            (k := 0) (by omega)).completeSpace
        have ihk := ih (by omega)
        have hEq : EqOn (fun r ↦ D (k + 1) (r + T)) (D (k + 1)) (Icc 0 T) := by
          refine eqOn_of_intervalIntegral_eq_of_continuousOn hT ?_ ?_ fun t ht ↦ ?_
          · exact (hu_big.continuousOn_bochnerTimeDeriv (by linarith) hk1).comp
              (continuous_id.add continuous_const).continuousOn fun r hr ↦
                ⟨by linarith [hr.1], by linarith [hr.2]⟩
          · exact (hu_big.continuousOn_bochnerTimeDeriv (by linarith) hk1).mono
              (Icc_subset_Icc (by linarith) (by linarith))
          · rw [intervalIntegral.integral_comp_add_right, zero_add,
              ← hu_big.bochnerTimeDeriv_sub_eq_intervalIntegral (by linarith) (by omega)
                ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
              ← hu_big.bochnerTimeDeriv_sub_eq_intervalIntegral (by linarith) (by omega)
                ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
            have hT0 : D k T = D k 0 := by simpa using ihk 0 ⟨le_rfl, hT.le⟩
            change D k (t + T) - D k T = D k t - D k 0
            rw [ihk t ht, hT0]
        intro t ht; exact hEq ht
    intro k hk
    have hmono := hu_big.eqOn_bochnerTimeDeriv_mono_Icc (c := 0) (d := T)
      (by linarith) hT (by linarith) hk
    rw [hmono ⟨le_rfl, hT.le⟩, hmono ⟨hT.le, le_rfl⟩]
    simpa using (hshift k hk 0 ⟨le_rfl, hT.le⟩).symm
  · rintro ⟨hu0T, hmatch⟩
    refine ⟨hT, hper, fun a b hab ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [isBochnerHm_zero_iff] at hu0T ⊢
      exact periodic_memLp_two_Ioo hT hper hu0T hab.le
    · have : CompleteSpace X :=
        (hu0T.hasWeakLineDerivOn_bochnerTimeDeriv hT (k := 0) hm).completeSpace
      let wrap : ℝ → ℝ := fun t ↦ T * Int.fract (t / T)
      have hwrap_per : Function.Periodic wrap T := fun t ↦ by
        simp [wrap, add_div, div_self hT.ne', Int.fract_add_one]
      have hwrap_Ico : ∀ t ∈ Ico 0 T, wrap t = t := fun t ht ↦ by
        simp [wrap, Int.fract_eq_self.2 ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).2 ht.2⟩,
          mul_div_cancel₀ t hT.ne']
      have hwrap_decomp : ∀ t : ℝ, t = wrap t + ⌊t / T⌋ • T := fun t ↦ by
        simp only [wrap, Int.fract, zsmul_eq_mul]; field_simp [hT.ne']; ring
      let d_per : ℕ → ℝ → X := fun k t ↦ bochnerTimeDeriv k 0 T u (wrap t)
      have hd_per_per : ∀ k, Function.Periodic (d_per k) T := fun k t ↦
        congrArg (bochnerTimeDeriv k 0 T u) (hwrap_per t)
      have hd_per_Ico : ∀ k, EqOn (d_per k) (bochnerTimeDeriv k 0 T u) (Ico 0 T) :=
        fun k t ht ↦ congrArg (bochnerTimeDeriv k 0 T u) (hwrap_Ico t ht)
      have hd_per_Icc : ∀ k < m, EqOn (d_per k) (bochnerTimeDeriv k 0 T u) (Icc 0 T) := by
        intro k hk t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp [d_per, wrap, div_self hT.ne', hmatch k hk]
        · exact hd_per_Ico k ⟨ht.1, hlt⟩
      have hd_per_0 : d_per 0 = u := funext fun t ↦ by
        have h2 : u t = u (wrap t + ⌊t / T⌋ • T) := congrArg u (hwrap_decomp t)
        change u (wrap t) = u t
        rw [h2]
        simpa [zsmul_eq_mul] using (hper.int_mul ⌊t / T⌋ (wrap t)).symm
      have hd_per_cont : ∀ k < m, Continuous (d_per k) := fun k hk ↦
        periodic_continuous_of_continuousOn_Icc hT (hd_per_per k)
          ((hu0T.continuousOn_bochnerTimeDeriv hT hk).congr (hd_per_Icc k hk))
      have hd_per_mem : ∀ k ≤ m, MemLp (d_per k) 2 (volume.restrict (Ioo a b)) := fun k hk ↦
        periodic_memLp_two_Ioo hT (hd_per_per k) ((hu0T.memLp_bochnerTimeDeriv hT hk).ae_eq
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
            (hd_per_Ico k (Ioo_subset_Ico_self ht)).symm)) hab.le
      refine ⟨d_per, fun hm0 ↦ absurd hm0 (by omega),
        fun _ ↦ ⟨(hd_per_0 ▸ hd_per_cont 0 hm).continuousOn, fun t _ ↦ congrFun hd_per_0 t⟩,
        fun k hk ↦ ⟨(hd_per_cont k hk).continuousOn, ?_⟩, hd_per_mem⟩
      have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
      have hint_0T : IntervalIntegrable (d_per (k + 1)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
          (((hu0T.memLp_bochnerTimeDeriv hT hk).ae_eq
            (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
              (hd_per_Ico (k + 1) (Ioo_subset_Ico_self ht)).symm)).integrable one_le_two)
      have hint_all : ∀ s₁ s₂, IntervalIntegrable (d_per (k + 1)) volume s₁ s₂ :=
        (hd_per_per (k + 1)).intervalIntegrable₀ hT.ne' hint_0T
      have hper_zero : ∫ r in 0..T, d_per (k + 1) r = 0 := by
        have hae : EqOn (d_per (k + 1)) (bochnerTimeDeriv (k + 1) 0 T u) (Ioo 0 T) :=
          fun r hr ↦ hd_per_Ico (k + 1) (Ioo_subset_Ico_self hr)
        rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo hae, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hT.le,
          ← hu0T.bochnerTimeDeriv_sub_eq_intervalIntegral hT hk ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩,
          hmatch k hk, sub_self]
      have hftc_zero : ∀ t : ℝ, ∫ r in 0..t, d_per (k + 1) r = d_per k t - d_per k 0 := by
        intro t
        set s : ℝ := wrap t
        set z : ℤ := ⌊t / T⌋
        have hs_mem : s ∈ Ico 0 T := ⟨mul_nonneg hT.le (Int.fract_nonneg _),
          by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (t / T)) hT⟩
        have ht_eq : t = s + z • T := hwrap_decomp t
        rw [ht_eq, ← integral_add_adjacent_intervals (hint_all 0 s) (hint_all s (s + z • T)),
          (hd_per_per (k + 1)).intervalIntegral_add_zsmul_eq z s hint_all,
          (hd_per_per (k + 1)).intervalIntegral_add_eq s 0, zero_add, hper_zero, smul_zero,
          add_zero]
        have hs_sub : uIoc 0 s ⊆ Ico 0 T := by
          rw [uIoc_of_le hs_mem.1]; exact fun r hr ↦ ⟨hr.1.le, hr.2.trans_lt hs_mem.2⟩
        rw [intervalIntegral.integral_congr_ae
            (Eventually.of_forall fun r hr ↦ hd_per_Ico (k + 1) (hs_sub hr)),
          ← hu0T.bochnerTimeDeriv_sub_eq_intervalIntegral hT hk ⟨le_rfl, hT.le⟩
            (Ico_subset_Icc_self hs_mem),
          ← hd_per_Icc k hk (Ico_subset_Icc_self hs_mem),
          ← hd_per_Icc k hk ⟨le_rfl, hT.le⟩]
        have hd_z : d_per k (s + z • T) = d_per k s := by
          simpa [zsmul_eq_mul] using (hd_per_per k).int_mul z s
        rw [hd_z]
      have hint_ab : IntegrableOn (d_per (k + 1)) (Ioo a b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 (hint_all a b)
      have hprim := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
        (v := 1) (d_per k a)).add (hasWeakLineDerivOn_intervalIntegral_left hint_ab)
      refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_
      simp only [Pi.add_apply]
      rw [← integral_interval_sub_left (hint_all 0 t) (hint_all 0 a), hftc_zero t, hftc_zero a]
      abel

end Periodic

end BochnerSobolev
