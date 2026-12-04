module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification

/-!
# Kolmogorov–Chentsov Hölder Modifications on the Real Line

This module extends the Kolmogorov–Chentsov continuity theorem from compact intervals and `[0, ∞)`
to the whole real line `ℝ` without separability or nonemptiness assumptions on the target complete
metric space `E`. By patching canonical compact-interval Hölder modifications across symmetric
integer horizons `Set.Icc (-(k + 1 : ℕ) : ℝ) (k + 1 : ℕ)` (`k : ℕ`), it constructs a global
modification on `ℝ` whose sample paths are everywhere continuous, globally `γ`-Hölder on every
compact interval `Set.Icc a b` for all `0 < γ < (q - 1) / p`, locally `γ`-Hölder on `ℝ`, and
unique up to `P`-indistinguishability.

## Main declarations

* `ProbabilityTheory.exists_locallyHolder_modification_real`: existence and indistinguishability
  uniqueness of an everywhere-continuous, compactly and locally `γ`-Hölder modification on `ℝ` for
  any process satisfying the almost-everywhere Kolmogorov condition on every symmetric integer
  horizon `Set.Icc (-(K : ℝ)) K` (`1 ≤ K`).
* `ProbabilityTheory.IsAEKolmogorovProcess.exists_locallyHolder_modification_real`: specialization
  when `X : ℝ → Ω → E` satisfies `IsAEKolmogorovProcess X P p q M` globally on `ℝ`.
* `ProbabilityTheory.IsAEKolmogorovProcess.exists_ae_holderOnWith_isModification_real`:
  almost-sure pathwise `HolderOnWith` corollary on every compact interval `Set.Icc a b`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Global continuous and locally Hölder modification on `ℝ` -/

section GlobalRealModification

private lemma abs_lt_nat_ceil_add_one (t : ℝ) : |t| < ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) :=
  (Nat.le_ceil |t|).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈|t|⌉₊)

private lemma mem_Icc_nat_ceil_add_one (t : ℝ) :
    t ∈ Icc (-((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) (⌈|t|⌉₊ + 1 : ℕ) :=
  ⟨(abs_lt.mp (abs_lt_nat_ceil_add_one t)).1.le, (abs_lt.mp (abs_lt_nat_ceil_add_one t)).2.le⟩

private lemma mem_Icc_nat_ceil_max_abs_add_one {a b s : ℝ} (hs : s ∈ Icc a b) :
    s ∈ Icc (-((⌈max |a| |b|⌉₊ + 1 : ℕ) : ℝ)) (⌈max |a| |b|⌉₊ + 1 : ℕ) := by
  have habs : |s| < ((⌈max |a| |b|⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 : |s| ≤ max |a| |b| := abs_le.mpr
      ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hs.1),
       hs.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    exact h1.trans_lt ((Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩

/-- **Global Continuous and Locally Hölder Modification Theorem on `ℝ`**: if `X : ℝ → Ω → E`
into a complete metric space satisfies the almost-everywhere Kolmogorov condition on every symmetric
compact horizon `Set.Icc (-(K : ℝ)) K` (`K : ℕ`, `1 ≤ K`) with exponents `p > 0`, `q > 1`, and
horizon constant `M_K : ℝ≥0`, then `X` admits a `P`-modification `Y : ℝ → Ω → E` whose sample paths
are everywhere continuous on `ℝ`, globally `γ`-Hölder on `Set.Icc a b` for all `a b : ℝ` and
`0 < γ < (q - 1) / p`, and locally `γ`-Hölder on `ℝ`, unique up to `Indistinguishable P`. -/
public theorem exists_locallyHolder_modification_real {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [MetricSpace E] [CompleteSpace E] {p q : ℝ} {X : ℝ → Ω → E} (hq : 1 < q)
    (hX : ∀ K : ℕ, 1 ≤ K →
      ∃ M_K : ℝ≥0, IsAEKolmogorovProcess (fun t : Icc (-(K : ℝ)) K ↦ X t) P p q M_K) :
    ∃ Y : ℝ → Ω → E, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p →
        ∀ a b : ℝ, MemHolderOn γ (Y · ω) (Icc a b)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : ℝ → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨fun _ ω ↦ isEmptyElim ω, fun _ ↦ Eventually.of_forall fun ω ↦ isEmptyElim ω,
      fun ω ↦ isEmptyElim ω, fun ω ↦ isEmptyElim ω, fun ω ↦ isEmptyElim ω,
      fun _ _ _ ↦ Eventually.of_forall fun ω ↦ isEmptyElim ω⟩
  classical
  let x₀ : E := X 0 (Classical.choice hΩ)
  have : Nonempty E := ⟨x₀⟩
  have hstage (k : ℕ) : ∃ Yk : Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ) → Ω → E,
      IsModification P (fun t : Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ) ↦ X t) Yk ∧
      (∀ ω, Continuous (Yk · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p → MemHolder γ (Yk · ω)) := by
    obtain ⟨M_k, hXk⟩ := hX (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hab : (-((k + 1 : ℕ) : ℝ)) ≤ (k + 1 : ℕ) := by
      have : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
      linarith
    exact ⟨hXk.holderModificationIcc hab hq, hXk.isModification_holderModificationIcc hab hq,
      hXk.continuous_holderModificationIcc hab hq, fun ω _ hγ₀ hγ ↦
        hXk.memHolder_holderModificationIcc hab hq ω hγ₀ hγ⟩
  choose Yk hYk_mod hYk_cont hYk_hold using hstage
  let Coh : Ω → Prop := fun ω ↦ ∀ k m : ℕ, ∀ hkm : k ≤ m, ∀ (t : ℝ)
    (ht : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ)),
    Yk k ⟨t, ht⟩ ω =
      Yk m ⟨t, ⟨(neg_le_neg (by exact_mod_cast Nat.add_le_add_right hkm 1)).trans ht.1,
        ht.2.trans (by exact_mod_cast Nat.add_le_add_right hkm 1)⟩⟩ ω
  have hcompat_all : ∀ᵐ ω ∂P, Coh ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hkm ↦ by
      let incl : Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ) →
          Icc (-((m + 1 : ℕ) : ℝ)) (m + 1 : ℕ) :=
        fun t ↦ ⟨t.1, ⟨(neg_le_neg (by exact_mod_cast Nat.add_le_add_right hkm 1)).trans t.2.1,
          t.2.2.trans (by exact_mod_cast Nat.add_le_add_right hkm 1)⟩⟩
      have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
      have hmod_km := (hYk_mod k).symm.trans ((hYk_mod m).reindex incl)
      filter_upwards [hmod_km.indistinguishable_of_continuous (.of_forall (hYk_cont k))
        (.of_forall fun ω ↦ (hYk_cont m ω).comp hincl_cont)] with ω hω t ht
      exact hω ⟨t, ht⟩
  let Y : ℝ → Ω → E := fun t ω ↦
    if Coh ω then Yk ⌈|t|⌉₊ ⟨t, mem_Icc_nat_ceil_add_one t⟩ ω else x₀
  have hY_eq_stage (ω : Ω) (hω : Coh ω) (N : ℕ)
      (t : Icc (-((N + 1 : ℕ) : ℝ)) (N + 1 : ℕ)) : Y t.1 ω = Yk N t ω := by
    simp only [Y, ite_eq_left hω]
    rcases le_total ⌈|t.1|⌉₊ N with hle | hge
    · exact hω ⌈|t.1|⌉₊ N hle t.1 (mem_Icc_nat_ceil_add_one t.1)
    · exact (hω N ⌈|t.1|⌉₊ hge t.1 t.2).symm
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 1) / p) (a b : ℝ) :
      MemHolderOn γ (Y · ω) (Icc a b) := by
    by_cases hω : Coh ω
    · obtain ⟨C, hC⟩ := hYk_hold ⌈max |a| |b|⌉₊ ω γ hγ₀ hγ; refine ⟨C, fun s hs t ht ↦ ?_⟩
      change edist (Y s ω) (Y t ω) ≤ (C : ℝ≥0∞) * edist s t ^ (γ : ℝ)
      rw [hY_eq_stage ω hω ⌈max |a| |b|⌉₊ ⟨s, mem_Icc_nat_ceil_max_abs_add_one hs⟩,
        hY_eq_stage ω hω ⌈max |a| |b|⌉₊ ⟨t, mem_Icc_nat_ceil_max_abs_add_one ht⟩]
      exact hC ⟨s, mem_Icc_nat_ceil_max_abs_add_one hs⟩ ⟨t, mem_Icc_nat_ceil_max_abs_add_one ht⟩
    · rw [show (Y · ω) = fun _ ↦ x₀ by ext; simp [Y, ite_eq_right hω]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith (Icc a b)⟩
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    by_cases hω : Coh ω
    · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hon : ContinuousOn (Y · ω) (Icc (-((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) (⌈|t|⌉₊ + 1 : ℕ)) := by
        rw [continuousOn_iff_continuous_domRestrict,
          show (Icc (-((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) (⌈|t|⌉₊ + 1 : ℕ)).domRestrict (Y · ω) =
            fun s ↦ Yk ⌈|t|⌉₊ s ω from funext fun s ↦ hY_eq_stage ω hω ⌈|t|⌉₊ s]
        exact hYk_cont ⌈|t|⌉₊ ω
      exact hon.continuousAt (mem_of_superset
        (isOpen_Ioo.mem_nhds (abs_lt.mp (abs_lt_nat_ceil_add_one t))) Ioo_subset_Icc_self)
    · rw [show (Y · ω) = fun _ ↦ x₀ by ext; simp [Y, ite_eq_right hω]]; exact continuous_const
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun t ↦ by
    filter_upwards [hYk_mod ⌈|t|⌉₊ ⟨t, mem_Icc_nat_ceil_add_one t⟩, hcompat_all] with
      ω hω_mod hω_coh
    simpa only [Y, ite_eq_left hω_coh] using hω_mod
  exact ⟨Y, hY_mod, hY_cont, hY_hold,
    fun ω γ hγ₀ hγ t ↦ ⟨Icc (t - 1) (t + 1),
      mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) Ioo_subset_Icc_self,
      hY_hold ω γ hγ₀ hγ (t - 1) (t + 1)⟩,
    fun _ hZ hZc ↦ (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc (.of_forall hY_cont)⟩

/-- Direct specialization of `exists_locallyHolder_modification_real` when `X : ℝ → Ω → E`
satisfies `IsAEKolmogorovProcess X P p q M` globally on `ℝ` with `1 < q`. -/
public theorem IsAEKolmogorovProcess.exists_locallyHolder_modification_real
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MetricSpace E] [CompleteSpace E]
    {p q : ℝ} {M : ℝ≥0} {X : ℝ → Ω → E} (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ → Ω → E, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p →
        ∀ a b : ℝ, MemHolderOn γ (Y · ω) (Icc a b)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : ℝ → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) :=
  ProbabilityTheory.exists_locallyHolder_modification_real hq fun K _ ↦
    ⟨M, hX.restrict (Icc (-(K : ℝ)) K)⟩

/-- Almost-sure pathwise `HolderOnWith` corollary of
`IsAEKolmogorovProcess.exists_locallyHolder_modification_real`: `X : ℝ → Ω → E` admits a
`P`-modification `Y` whose sample paths are `P`-almost surely continuous on `ℝ` and `γ`-Hölder
continuous on every compact interval `Set.Icc a b` for all `0 < γ < (q - 1) / p`. -/
public theorem IsAEKolmogorovProcess.exists_ae_holderOnWith_isModification_real
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MetricSpace E] [CompleteSpace E]
    {p q : ℝ} {M : ℝ≥0} {X : ℝ → Ω → E} (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ → Ω → E, IsModification P X Y ∧
      ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) ∧
        ∀ (a b : ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p →
          ∃ C : ℝ≥0, HolderOnWith C γ (fun t ↦ Y t ω) (Icc a b) := by
  obtain ⟨Y, hY_mod, hY_cont, hY_hold, _, _⟩ := hX.exists_locallyHolder_modification_real hq
  exact ⟨Y, hY_mod, .of_forall fun ω ↦
    ⟨hY_cont ω, fun a b γ hγ₀ hγ ↦ hY_hold ω γ hγ₀ hγ a b⟩⟩

end GlobalRealModification

end ProbabilityTheory
