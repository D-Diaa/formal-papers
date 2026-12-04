module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_4.DPrimeSequence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Zorn
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Hardy–Littlewood Maximal Operator Along Edwards–Hewitt $D'$-Sequences

This module defines the Hardy–Littlewood maximal operator (`MeasureTheory.dPrimeMaximal`)
associated to an Edwards–Hewitt $D'$-sequence $\{U_k\}_{k \ge 0}$ on a topological group $G$
equipped with a left Haar measure $\mu$:

$$M_U(f)(x) := \sup_{k \in \mathbb{N}} \frac{1}{\mu(x \cdot U_k)}
  \int_{x \cdot U_k} \|f(y)\|_e \, d\mu(y).$$

Using a greedy Zorn-based Vitali covering lemma on second-countable topological groups, we prove
the weak-type $(1, 1)$ maximal inequality, almost everywhere finiteness of the maximal function
for integrable and locally integrable functions, and almost everywhere convergence of the
$L^1$-oscillation averages to $0$ for integrable functions via $L^1$-density of compactly
supported continuous functions.

## Main declarations

- `MeasureTheory.dPrimeMaximal`, `MeasureTheory.dPrimeMaximal_def`,
  `MeasureTheory.setLAverage_le_dPrimeMaximal`, `MeasureTheory.dPrimeMaximal_le`,
  `MeasureTheory.lt_dPrimeMaximal_iff`, `MeasureTheory.dPrimeMaximal_zero`,
  `MeasureTheory.dPrimeMaximal_mono_ae`, `MeasureTheory.dPrimeMaximal_congr_ae`,
  `MeasureTheory.dPrimeMaximal_add_le`, `MeasureTheory.dPrimeMaximal_const_smul`,
  `MeasureTheory.dPrimeMaximal_le_eLpNormEssSup`: the $D'$-sequence Hardy–Littlewood maximal
  function and its order, sublinearity, and $L^\infty$ bounds.
- `MeasureTheory.exists_countable_pairwiseDisjoint_covering_of_antitone`: countable disjoint
  Vitali selection lemma for antitone families of sets with nonempty interior in a
  second-countable topological group.
- `MeasureTheory.mul_measure_lt_dPrimeMaximal_le`, `MeasureTheory.measure_lt_dPrimeMaximal_le`:
  weak-type $(1, 1)$ maximal inequality with doubling constant $C$.
- `MeasureTheory.ae_dPrimeMaximal_lt_top_of_integrable`,
  `MeasureTheory.ae_dPrimeMaximal_lt_top_of_locallyIntegrable`: almost everywhere finiteness of
  the maximal function for integrable and locally integrable functions.
- `MeasureTheory.measure_lt_limsup_setLAverage_enorm_sub_eq_zero_of_integrable`,
  `MeasureTheory.ae_tendsto_setLAverage_enorm_sub_of_integrable`: vanishing of the oscillation
  $\limsup$ and almost everywhere convergence of extended-norm $L^1$-oscillation averages for
  integrable functions.

## References

- R. E. Edwards and E. Hewitt, *Pointwise limits for sequences of convolution operators*,
  Acta Math. **113** (1965), 181–218, §2.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Hardy–Littlewood Maximal Operator Along a Sequence of Sets -/

section MaximalDef

variable {G E : Type*} [Group G] [MeasurableSpace G] [ENorm E]

/-- The **Hardy–Littlewood maximal function** along a sequence `U : ℕ → Set G`:
`dPrimeMaximal μ U f x = ⨆ k : ℕ, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ`. -/
noncomputable def dPrimeMaximal (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ

/-- Definitional unfolding of `MeasureTheory.dPrimeMaximal`. -/
theorem dPrimeMaximal_def (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    dPrimeMaximal μ U f x = ⨆ k : ℕ, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ :=
  rfl

/-- Every set average `⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ` is bounded above by `dPrimeMaximal μ U f x`. -/
theorem setLAverage_le_dPrimeMaximal (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G)
    (k : ℕ) :
    ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ ≤ dPrimeMaximal μ U f x :=
  le_iSup (fun k ↦ ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ) k

/-- Upper bound criterion for `MeasureTheory.dPrimeMaximal`. -/
theorem dPrimeMaximal_le {μ : Measure G} {U : ℕ → Set G} {f : G → E} {x : G} {c : ℝ≥0∞}
    (h : ∀ k, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ ≤ c) :
    dPrimeMaximal μ U f x ≤ c :=
  iSup_le h

/-- Strict lower bound characterization of `MeasureTheory.dPrimeMaximal`. -/
theorem lt_dPrimeMaximal_iff {μ : Measure G} {U : ℕ → Set G} {f : G → E} {x : G} {t : ℝ≥0∞} :
    t < dPrimeMaximal μ U f x ↔ ∃ k, t < ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ :=
  lt_iSup_iff

/-- Almost everywhere pointwise monotonicity of `MeasureTheory.dPrimeMaximal`. -/
theorem dPrimeMaximal_mono_ae {E' : Type*} [ENorm E'] {μ : Measure G} {U : ℕ → Set G}
    {f : G → E} {g : G → E'} (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : G) :
    dPrimeMaximal μ U f x ≤ dPrimeMaximal μ U g x :=
  dPrimeMaximal_le fun k ↦
    (setLAverage_mono_ae (x • U k) h).trans (setLAverage_le_dPrimeMaximal μ U g x k)

/-- Almost everywhere equal functions have identically equal maximal functions. -/
theorem dPrimeMaximal_congr_ae {μ : Measure G} {U : ℕ → Set G} {f g : G → E}
    (h : f =ᵐ[μ] g) (x : G) :
    dPrimeMaximal μ U f x = dPrimeMaximal μ U g x :=
  le_antisymm
    (dPrimeMaximal_mono_ae (h.mono fun _ hy ↦ le_of_eq (congrArg eNorm hy)) x)
    (dPrimeMaximal_mono_ae (h.mono fun _ hy ↦ le_of_eq (congrArg eNorm hy.symm)) x)

/-- $L^\infty$ bound: the maximal function is everywhere bounded by the essential supremum. -/
theorem dPrimeMaximal_le_eLpNormEssSup (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    dPrimeMaximal μ U f x ≤ eLpNormEssSup f μ :=
  dPrimeMaximal_le fun k ↦ setLAverage_le_essSup (x • U k) (fun y ↦ ‖f y‖ₑ)

end MaximalDef

section MaximalNormed

variable {G E : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E]

/-- The maximal function of the zero function is identically `0`. -/
@[simp]
theorem dPrimeMaximal_zero (μ : Measure G) (U : ℕ → Set G) (x : G) :
    dPrimeMaximal μ U (fun _ : G ↦ (0 : E)) x = 0 := by
  simp [dPrimeMaximal_def]

/-- Subadditivity of `MeasureTheory.dPrimeMaximal` when one summand is a.e. strongly measurable. -/
theorem dPrimeMaximal_add_le {μ : Measure G} {U : ℕ → Set G} {f g : G → E}
    (hf : AEStronglyMeasurable f μ) (x : G) :
    dPrimeMaximal μ U (f + g) x ≤ dPrimeMaximal μ U f x + dPrimeMaximal μ U g x := by
  refine dPrimeMaximal_le fun k ↦ ?_
  calc
    ⨍⁻ y in x • U k, ‖(f + g) y‖ₑ ∂μ
        ≤ ⨍⁻ y in x • U k, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ :=
          setLAverage_mono_ae (x • U k) (Eventually.of_forall fun y ↦ eNorm_add_le (f y) (g y))
    _ = (∫⁻ y in x • U k, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ) / μ (x • U k) := setLAverage_eq _ _ _
    _ = (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ + ∫⁻ y in x • U k, ‖g y‖ₑ ∂μ) / μ (x • U k) := by
          rw [lintegral_add_left' hf.restrict.eNorm]
    _ = (∫⁻ y in x • U k, ‖f y‖ₑ ∂μ) / μ (x • U k) +
          (∫⁻ y in x • U k, ‖g y‖ₑ ∂μ) / μ (x • U k) := ENNReal.add_div
    _ = ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ + ⨍⁻ y in x • U k, ‖g y‖ₑ ∂μ := by
          rw [← setLAverage_eq, ← setLAverage_eq]
    _ ≤ dPrimeMaximal μ U f x + dPrimeMaximal μ U g x :=
          add_le_add (setLAverage_le_dPrimeMaximal μ U f x k)
            (setLAverage_le_dPrimeMaximal μ U g x k)

/-- Positive homogeneity of `MeasureTheory.dPrimeMaximal` under scalar multiplication by a normed
field `𝕜`. -/
theorem dPrimeMaximal_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure G) (U : ℕ → Set G) (c : 𝕜) (f : G → E) (x : G) :
    dPrimeMaximal μ U (c • f) x = ‖c‖ₑ * dPrimeMaximal μ U f x := by
  have hc_ne_top : ‖c‖ₑ ≠ ∞ := eNorm_ne_top
  simp_rw [dPrimeMaximal_def, Pi.smul_apply, eNorm_smul, setLAverage_eq,
    lintegral_const_mul' _ _ hc_ne_top, ENNReal.div_eq_inv_mul, ← mul_assoc,
    mul_comm _ ‖c‖ₑ, mul_assoc, ENNReal.mul_iSup]

end MaximalNormed

/-! ### Greedy Vitali Covering Lemma on Second-Countable Topological Groups -/

section VitaliCovering

variable {G : Type*} [Group G]

/-- Auxiliary strong-recursive Vitali stage selection for a decreasing sequence of sets `U`. -/
private noncomputable def vitaliStage (U : ℕ → Set G) (S : Set G) (k : G → ℕ) : ℕ → Set G
  | n =>
    let A : Set G := {y ∈ S | k y = n ∧ ∀ m < n, ∀ z ∈ vitaliStage U S k m,
      Disjoint (y • U n) (z • U m)}
    let 𝒞 : Set (Set G) := {T : Set G | T ⊆ A ∧ T.PairwiseDisjoint (fun y ↦ y • U n)}
    have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒞, ∀ s ∈ c, s ⊆ ub := by
      intro c hc hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · intro y hy
        obtain ⟨s, hs, hys⟩ := Set.mem_sUnion.mp hy
        exact (hc hs).1 hys
      · intro y₁ hy₁ y₂ hy₂ hne
        obtain ⟨s₁, hs₁, hy₁s₁⟩ := Set.mem_sUnion.mp hy₁
        obtain ⟨s₂, hs₂, hy₂s₂⟩ := Set.mem_sUnion.mp hy₂
        rcases hch.total hs₁ hs₂ with h12 | h21
        · exact (hc hs₂).2 (h12 hy₁s₁) hy₂s₂ hne
        · exact (hc hs₁).2 hy₁s₁ (h21 hy₂s₂) hne
    (zorn_subset 𝒞 hchain).choose

private theorem vitaliStage_spec (U : ℕ → Set G) (S : Set G) (k : G → ℕ) (n : ℕ) :
    Maximal
      (fun T : Set G ↦
        T ⊆ {y ∈ S | k y = n ∧ ∀ m < n, ∀ z ∈ vitaliStage U S k m,
          Disjoint (y • U n) (z • U m)} ∧
        T.PairwiseDisjoint (fun y ↦ y • U n))
      (vitaliStage U S k n) := by
  rw [vitaliStage]
  exact Exists.choose_spec _

/-- **Greedy Vitali covering lemma** on a second-countable topological group: given an antitone
sequence `U : ℕ → Set G` of sets with nonempty interior, a set `S ⊆ G`, and a scale assignment
`k : G → ℕ`, there exists a countable subset `I ⊆ S` whose translates `y • U (k y)` are pairwise
disjoint and whose doubled translates `y • (U (k y) * (U (k y))⁻¹)` cover `S`. -/
theorem exists_countable_pairwiseDisjoint_covering_of_antitone
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    {U : ℕ → Set G} (hanti : Antitone U) (hint : ∀ k, (interior (U k)).Nonempty)
    (S : Set G) (k : G → ℕ) :
    ∃ I : Set G, I ⊆ S ∧ I.Countable ∧ I.PairwiseDisjoint (fun y ↦ y • U (k y)) ∧
      S ⊆ ⋃ y ∈ I, y • (U (k y) * (U (k y))⁻¹) := by
  let F : ℕ → Set G := vitaliStage U S k
  have hF : ∀ n,
      Maximal
        (fun T : Set G ↦
          T ⊆ {y ∈ S | k y = n ∧ ∀ m < n, ∀ z ∈ F m, Disjoint (y • U n) (z • U m)} ∧
          T.PairwiseDisjoint (fun y ↦ y • U n))
        (F n) := vitaliStage_spec U S k
  let I : Set G := ⋃ n, F n
  have hIS : I ⊆ S := by
    intro y hy
    obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy
    exact ((hF n).prop.1 hyn).1
  have hky : ∀ n, ∀ y ∈ F n, k y = n := fun n y hy ↦ ((hF n).prop.1 hy).2.1
  have hdisj : I.PairwiseDisjoint (fun y ↦ y • U (k y)) := by
    intro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨n₁, hyn₁⟩ := Set.mem_iUnion.mp hy₁
    obtain ⟨n₂, hyn₂⟩ := Set.mem_iUnion.mp hy₂
    change Disjoint (y₁ • U (k y₁)) (y₂ • U (k y₂))
    rw [hky n₁ y₁ hyn₁, hky n₂ y₂ hyn₂]
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact (((hF n₂).prop.1 hyn₂).2.2 n₁ hlt y₁ hyn₁).symm
    · exact (hF n₁).prop.2 hyn₁ hyn₂ hne
    · exact ((hF n₁).prop.1 hyn₁).2.2 n₂ hgt y₂ hyn₂
  have hcount : I.Countable := by
    refine hdisj.countable_of_nonempty_interior fun y _ ↦ ?_
    obtain ⟨u, hu⟩ := hint (k y)
    have hsmul : y • U (k y) = (Homeomorph.mulLeft y) '' U (k y) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    rw [hsmul, ← (Homeomorph.mulLeft y).image_interior]
    exact ⟨y * u, ⟨u, hu, rfl⟩⟩
  have hcover : S ⊆ ⋃ y ∈ I, y • (U (k y) * (U (k y))⁻¹) := by
    intro x hxS
    set n := k x with hn
    have hmem_of_not_disj :
        ∀ m ≤ n, ∀ z ∈ F m, ¬ Disjoint (x • U n) (z • U m) →
          x ∈ ⋃ y ∈ I, y • (U (k y) * (U (k y))⁻¹) := by
      intro m hmn z hzF hndisj
      rw [Set.not_disjoint_iff] at hndisj
      obtain ⟨w, ⟨u₁, hu₁, hxw⟩, ⟨u₂, hu₂, hzw⟩⟩ := hndisj
      have hu₁m : u₁ ∈ U m := hanti hmn hu₁
      have hEq : x = z * (u₂ * u₁⁻¹) := by
        have h1 : x * u₁ = z * u₂ := hxw.trans hzw.symm
        calc
          x = x * u₁ * u₁⁻¹ := by rw [mul_inv_cancel_right]
          _ = z * u₂ * u₁⁻¹ := by rw [h1]
          _ = z * (u₂ * u₁⁻¹) := by rw [mul_assoc]
      refine Set.mem_biUnion (Set.mem_iUnion.mpr ⟨m, hzF⟩) ?_
      rw [hky m z hzF]
      refine ⟨u₂ * u₁⁻¹, ⟨u₂, hu₂, u₁⁻¹, Set.mem_inv.mpr (by simpa using hu₁m), rfl⟩, hEq.symm⟩
    by_cases hprev : ∃ m < n, ∃ z ∈ F m, ¬ Disjoint (x • U n) (z • U m)
    · obtain ⟨m, hmn, z, hzF, hndisj⟩ := hprev
      exact hmem_of_not_disj m hmn.le z hzF hndisj
    · push Not at hprev
      by_cases hxF : x ∈ F n
      · obtain ⟨u, hu⟩ := hint n
        have huU : u ∈ U n := interior_subset hu
        refine Set.mem_biUnion (Set.mem_iUnion.mpr ⟨n, hxF⟩) ?_
        rw [hky n x hxF]
        refine ⟨u * u⁻¹, ⟨u, huU, u⁻¹, Set.mem_inv.mpr (by simpa using huU), rfl⟩, ?_⟩
        simp
      · have hxA : x ∈ {y ∈ S | k y = n ∧ ∀ m < n, ∀ z ∈ F m, Disjoint (y • U n) (z • U m)} :=
          ⟨hxS, hn.symm, hprev⟩
        have hnot_disj_Fn : ∃ z ∈ F n, ¬ Disjoint (x • U n) (z • U n) := by
          by_contra hall
          push Not at hall
          have hsub : insert x (F n) ⊆
              {y ∈ S | k y = n ∧ ∀ m < n, ∀ z ∈ F m, Disjoint (y • U n) (z • U m)} :=
            Set.insert_subset hxA (hF n).prop.1
          have hpd : (insert x (F n)).PairwiseDisjoint (fun y ↦ y • U n) :=
            (hF n).prop.2.insert fun z hz _ ↦ hall z hz
          have hle := (hF n).le_of_ge ⟨hsub, hpd⟩ (Set.subset_insert x (F n))
          exact hxF (hle (Set.mem_insert x (F n)))
        obtain ⟨z, hzF, hndisj⟩ := hnot_disj_Fn
        exact hmem_of_not_disj n le_rfl z hzF hndisj
  exact ⟨I, hIS, hcount, hdisj, hcover⟩

end VitaliCovering

/-! ### Weak-Type $(1, 1)$ Maximal Inequality -/

section WeakTypeOneOne

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ENorm E]

/-- **Weak-type $(1, 1)$ maximal inequality** along an Edwards–Hewitt $D'$-sequence with doubling
constant `C`: for every function `f : G → E` and threshold `t : ℝ≥0∞`,
`t * μ {x | t < dPrimeMaximal μ U f x} ≤ C * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem mul_measure_lt_dPrimeMaximal_le {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {C : ℝ≥0}
    (hC : ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k)) (f : G → E) (t : ℝ≥0∞) :
    t * μ {x : G | t < dPrimeMaximal μ U f x} ≤ (C : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  by_cases ht0 : t = 0
  · simp [ht0]
  by_cases httop : t = ∞
  · simp [httop]
  set S : Set G := {x : G | t < dPrimeMaximal μ U f x}
  classical
  have hk_ex : ∀ x : G, ∃ n : ℕ, x ∈ S → t < ⨍⁻ y in x • U n, ‖f y‖ₑ ∂μ := fun x ↦ by
    by_cases hx : x ∈ S
    · obtain ⟨n, hn⟩ := lt_dPrimeMaximal_iff.mp hx
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose k hk using hk_ex
  obtain ⟨I, hIS, hIcount, hIdisj, hIcover⟩ :=
    exists_countable_pairwiseDisjoint_covering_of_antitone hU.antitone hU.nonempty_interior S k
  have : Countable I := hIcount.to_subtype
  have hmeas_mul_inv : ∀ y : G, μ (y • (U (k y) * (U (k y))⁻¹)) = μ (U (k y) * (U (k y))⁻¹) := by
    intro y
    have hpre : y • (U (k y) * (U (k y))⁻¹) = (fun z ↦ y⁻¹ * z) ⁻¹' (U (k y) * (U (k y))⁻¹) := by
      ext z; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [hpre, MeasureTheory.measure_preimage_mul]
  have hterm : ∀ y : I, t * μ (U (k y)) ≤ ∫⁻ z in (y : G) • U (k y), ‖f z‖ₑ ∂μ := by
    intro y
    have hlt : t < ⨍⁻ z in (y : G) • U (k y), ‖f z‖ₑ ∂μ := hk y (hIS y.prop)
    rw [setLAverage_eq, hU.measure_smul] at hlt
    have hle := hlt.le
    exact (ENNReal.le_div_iff_mul_le (Or.inl (hU.measure_ne_zero (k y)))
      (Or.inl (hU.measure_ne_top (k y)))).mp hle
  calc
    t * μ S ≤ t * μ (⋃ y ∈ I, y • (U (k y) * (U (k y))⁻¹)) :=
          mul_le_mul_right (measure_mono hIcover) t
    _ ≤ t * ∑' y : I, μ ((y : G) • (U (k y) * (U (k y))⁻¹)) := by
          gcongr
          rw [Set.biUnion_eq_iUnion]
          exact measure_iUnion_le _
    _ = ∑' y : I, t * μ ((y : G) • (U (k y) * (U (k y))⁻¹)) := by
          rw [ENNReal.tsum_mul_left]
    _ = ∑' y : I, t * μ (U (k y) * (U (k y))⁻¹) := by
          congr 1; ext y; rw [hmeas_mul_inv]
    _ ≤ ∑' y : I, t * ((C : ℝ≥0∞) * μ (U (k y))) :=
          tsum_le_tsum fun y ↦ mul_le_mul_right (hC (k y)) t
    _ = (C : ℝ≥0∞) * ∑' y : I, t * μ (U (k y)) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext y; ring
    _ ≤ (C : ℝ≥0∞) * ∑' y : I, ∫⁻ z in (y : G) • U (k y), ‖f z‖ₑ ∂μ := by
          gcongr with y
          exact hterm y
    _ = (C : ℝ≥0∞) * ∫⁻ z in ⋃ y ∈ I, y • U (k y), ‖f z‖ₑ ∂μ := by
          rw [lintegral_biUnion hIcount (fun y _ ↦ hU.measurableSet_smul y (k y)) hIdisj]
    _ ≤ (C : ℝ≥0∞) * ∫⁻ z, ‖f z‖ₑ ∂μ :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) (C : ℝ≥0∞)

/-- Quotient form of the weak-type $(1, 1)$ maximal inequality: for any `t ≠ 0`,
`μ {x | t < dPrimeMaximal μ U f x} ≤ C * (∫⁻ y, ‖f y‖ₑ ∂μ) / t`. -/
theorem measure_lt_dPrimeMaximal_le {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {C : ℝ≥0}
    (hC : ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k)) (f : G → E) {t : ℝ≥0∞} (ht : t ≠ 0) :
    μ {x : G | t < dPrimeMaximal μ U f x} ≤ (C : ℝ≥0∞) * (∫⁻ y, ‖f y‖ₑ ∂μ) / t := by
  by_cases httop : t = ∞
  · simp [httop]
  · rw [ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl httop), mul_comm]
    exact mul_measure_lt_dPrimeMaximal_le hU hC f t

end WeakTypeOneOne

/-! ### Almost Everywhere Finiteness of the Maximal Function -/

section AeFinite

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]

/-- For an integrable function `f`, the $D'$-sequence maximal function `dPrimeMaximal μ U f` is
finite almost everywhere. -/
theorem ae_dPrimeMaximal_lt_top_of_integrable {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, dPrimeMaximal μ U f x < ∞ := by
  obtain ⟨C, hC⟩ := hU.exists_doubling
  rw [ae_iff]
  have hsub : ∀ n : ℕ, {x : G | ¬ dPrimeMaximal μ U f x < ∞} ⊆
      {x : G | (n + 1 : ℝ≥0∞) < dPrimeMaximal μ U f x} := by
    intro n x hx
    simp only [Set.mem_ofPred_eq, not_lt, top_le_iff] at hx
    simp only [Set.mem_ofPred_eq, hx]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩
  have hbound : ∀ n : ℕ,
      μ {x : G | ¬ dPrimeMaximal μ U f x < ∞} ≤
        ((C : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ∂μ) / (n + 1 : ℝ≥0∞) := fun n ↦
    (measure_mono (hsub n)).trans
      (measure_lt_dPrimeMaximal_le hU hC f (by positivity))
  have hfin : (C : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hf.2.ne
  have htend : Tendsto (fun n : ℕ ↦ ((C : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ∂μ) / (n + 1 : ℝ≥0∞))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0∞)) atTop (𝓝 ∞) :=
      (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [Nat.cast_add]
    simpa [ENNReal.div_top] using ENNReal.Tendsto.const_div hnat (Or.inr hfin)
  exact le_antisymm (ge_of_tendsto' htend hbound) zero_le

/-- For a locally integrable function `f`, the $D'$-sequence maximal function `dPrimeMaximal μ U f`
is finite almost everywhere. -/
theorem ae_dPrimeMaximal_lt_top_of_locallyIntegrable {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, dPrimeMaximal μ U f x < ∞ := by
  obtain ⟨V, hVopen, hVuniv, hVint⟩ := hf.exists_nat_integrableOn
  have hae_all : ∀ᵐ x ∂μ, ∀ n : ℕ, dPrimeMaximal μ U ((V n).indicator f) x < ∞ :=
    ae_all_iff.mpr fun n ↦
      ae_dPrimeMaximal_lt_top_of_integrable hU
        ((hVint n).integrable_indicator (hVopen n).measurableSet)
  filter_upwards [hae_all] with x hx
  have hxU : x ∈ ⋃ n, V n := hVuniv.symm ▸ Set.mem_univ x
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
  have hnhds : (fun u : G ↦ x * u) ⁻¹' V n ∈ 𝓝 (1 : G) := by
    have hcont : ContinuousAt (fun u : G ↦ x * u) 1 := (continuous_const_mul x).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [mul_one] using (hVopen n).mem_nhds hxn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU.tendsto_nhds_one _ hnhds)
  have hfin_lt : ∀ k : ℕ, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ < ∞ := fun k ↦
    setLAverage_lt_top (hU.integrableOn_smul hf x k).2.ne
  have htail : ∀ k ≥ N,
      ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ ≤ dPrimeMaximal μ U ((V n).indicator f) x := by
    intro k hk
    have hsub : x • U k ⊆ V n := by
      rintro _ ⟨u, hu, rfl⟩
      exact hN k hk hu
    have heq : ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ =
        ⨍⁻ y in x • U k, ‖(V n).indicator f y‖ₑ ∂μ :=
      setLAverage_congr_fun (hU.measurableSet_smul x k) fun y hy ↦ by
        rw [Set.indicator_of_mem (hsub hy)]
    rw [heq]
    exact setLAverage_le_dPrimeMaximal μ U ((V n).indicator f) x k
  let M : ℝ≥0∞ :=
    max (dPrimeMaximal μ U ((V n).indicator f) x)
      ((Finset.range N).sup fun k ↦ ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ)
  have hMlt : M < ∞ := by
    refine max_lt (hx n) ?_
    rw [Finset.sup_lt_iff ENNReal.zero_lt_top]
    intro k _
    exact hfin_lt k
  refine lt_of_le_of_lt (dPrimeMaximal_le fun k ↦ ?_) hMlt
  by_cases hk : k < N
  · exact le_trans (Finset.le_sup (f := fun j ↦ ⨍⁻ y in x • U j, ‖f y‖ₑ ∂μ)
      (Finset.mem_range.mpr hk)) (le_max_right _ _)
  · exact (htail k (Nat.le_of_not_lt hk)).trans (le_max_left _ _)

end AeFinite

/-! ### Almost Everywhere Convergence of $L^1$-Oscillation Averages -/

section OscillationConvergence

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For an integrable function `f : G → E` on a second-countable locally compact Hausdorff group
with a $D'$-sequence `U`, the set where the $\limsup$ of the extended-norm $L^1$-oscillation
averages exceeds any positive `ε` has Haar measure `0`. -/
theorem measure_lt_limsup_setLAverage_enorm_sub_eq_zero_of_integrable
    {μ : Measure G} [μ.IsHaarMeasure] {U : ℕ → Set G} (hU : IsDPrimeSequence μ U)
    {f : G → E} (hf : Integrable f μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    μ {x : G | ε < limsup (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop} = 0 := by
  by_cases hεtop : ε = ∞
  · simp [hεtop]
  obtain ⟨C, hC⟩ := hU.exists_doubling
  have hmet : TopologicalSpace.MetrizableSpace G :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable G
  have hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hε2_pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε2_ne_top : ε / 2 ≠ ∞ := ENNReal.div_ne_top hεtop two_ne_zero
  set S : Set G := {x : G | ε < limsup (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop}
  have hbound : ∀ δ : ℝ≥0∞, δ ≠ 0 → μ S ≤ ((C : ℝ≥0∞) + 1) * δ / (ε / 2) := by
    intro δ hδ
    have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
    obtain ⟨g, _, hfg_eLp, hg_cont, hg_memLp⟩ :=
      hf1.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.one_ne_top hδ
    have hfg_int : ∫⁻ y, ‖(f - g) y‖ₑ ∂μ ≤ δ :=
      lintegral_eNorm_le_eLpNorm_one.trans hfg_eLp
    have hfg_asm : AEStronglyMeasurable (f - g) μ :=
      hf.aestronglyMeasurable.sub hg_memLp.aestronglyMeasurable
    have hS_sub : S ⊆ {x : G | ε / 2 < dPrimeMaximal μ U (f - g) x} ∪
        {x : G | ε / 2 ≤ ‖(f - g) x‖ₑ} := by
      intro x hx
      have hlimsup_le :
          limsup (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop ≤
            dPrimeMaximal μ U (f - g) x + ‖(f - g) x‖ₑ := by
        have hpt : ∀ k : ℕ,
            ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ ≤
              (dPrimeMaximal μ U (f - g) x + ‖(f - g) x‖ₑ) +
                ⨍⁻ y in x • U k, ‖g y - g x‖ₑ ∂μ := by
          intro k
          have htri : ∀ y : G, ‖f y - f x‖ₑ ≤ ‖(f - g) y‖ₑ + ‖g y - g x‖ₑ + ‖(f - g) x‖ₑ := by
            intro y
            have heq : f y - f x = ((f - g) y + (g y - g x)) + (-(f - g) x) := by
              simp [Pi.sub_apply]
            calc
              ‖f y - f x‖ₑ = ‖((f - g) y + (g y - g x)) + (-(f - g) x)‖ₑ := by rw [heq]
              _ ≤ ‖(f - g) y + (g y - g x)‖ₑ + ‖-(f - g) x‖ₑ := eNorm_add_le _ _
              _ ≤ (‖(f - g) y‖ₑ + ‖g y - g x‖ₑ) + ‖(f - g) x‖ₑ := by
                    rw [eNorm_neg]
                    exact add_le_add_left (eNorm_add_le _ _) _
          have hμ0 : μ (x • U k) ≠ 0 := by rw [hU.measure_smul]; exact hU.measure_ne_zero k
          have hμtop : μ (x • U k) ≠ ∞ := by rw [hU.measure_smul]; exact hU.measure_ne_top k
          have hmeas_g : Measurable (fun y : G ↦ ‖g y - g x‖ₑ) :=
            (hg_cont.sub continuous_const).eNorm.measurable
          calc
            ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ
                ≤ ⨍⁻ y in x • U k, (‖(f - g) y‖ₑ + ‖g y - g x‖ₑ + ‖(f - g) x‖ₑ) ∂μ :=
                  setLAverage_mono_ae (x • U k) (Eventually.of_forall htri)
            _ = (∫⁻ y in x • U k, (‖(f - g) y‖ₑ + ‖g y - g x‖ₑ + ‖(f - g) x‖ₑ) ∂μ) /
                  μ (x • U k) := setLAverage_eq _ _ _
            _ = ((∫⁻ y in x • U k, ‖(f - g) y‖ₑ ∂μ + ∫⁻ y in x • U k, ‖g y - g x‖ₑ ∂μ) +
                  ∫⁻ _ in x • U k, ‖(f - g) x‖ₑ ∂μ) / μ (x • U k) := by
                  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hmeas_g]
            _ = ⨍⁻ y in x • U k, ‖(f - g) y‖ₑ ∂μ + ⨍⁻ y in x • U k, ‖g y - g x‖ₑ ∂μ +
                  ⨍⁻ _ in x • U k, ‖(f - g) x‖ₑ ∂μ := by
                  rw [ENNReal.add_div, ENNReal.add_div, ← setLAverage_eq, ← setLAverage_eq,
                    ← setLAverage_eq]
            _ = ⨍⁻ y in x • U k, ‖(f - g) y‖ₑ ∂μ + ⨍⁻ y in x • U k, ‖g y - g x‖ₑ ∂μ +
                  ‖(f - g) x‖ₑ := by
                  rw [setLAverage_const hμ0 hμtop]
            _ ≤ dPrimeMaximal μ U (f - g) x + ⨍⁻ y in x • U k, ‖g y - g x‖ₑ ∂μ +
                  ‖(f - g) x‖ₑ := by
                  gcongr
                  exact setLAverage_le_dPrimeMaximal μ U (f - g) x k
            _ = (dPrimeMaximal μ U (f - g) x + ‖(f - g) x‖ₑ) +
                  ⨍⁻ y in x • U k, ‖g y - g x‖ₑ ∂μ := by
                  ac_rfl
        have hgtend : Tendsto (fun k ↦ ⨍⁻ y in x • U k, ‖g y - g x‖ₑ ∂μ) atTop (𝓝 0) :=
          tendsto_setLAverage_enorm_sub_of_continuousAt hU hg_cont.continuousAt
        calc
          limsup (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop
              ≤ limsup (fun k ↦ (dPrimeMaximal μ U (f - g) x + ‖(f - g) x‖ₑ) +
                  ⨍⁻ y in x • U k, ‖g y - g x‖ₑ ∂μ) atTop :=
                limsup_le_limsup (Eventually.of_forall hpt)
          _ = limsup (fun _ : ℕ ↦ dPrimeMaximal μ U (f - g) x + ‖(f - g) x‖ₑ) atTop :=
                ENNReal.limsup_add_of_right_tendsto_zero hgtend _
          _ = dPrimeMaximal μ U (f - g) x + ‖(f - g) x‖ₑ := limsup_const _
      have hlt : ε < dPrimeMaximal μ U (f - g) x + ‖(f - g) x‖ₑ := lt_of_lt_of_le hx hlimsup_le
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
      have hsum : dPrimeMaximal μ U (f - g) x + ‖(f - g) x‖ₑ ≤ ε / 2 + ε / 2 :=
        add_le_add hnot.1 hnot.2.le
      rw [ENNReal.add_halves] at hsum
      exact not_lt_of_ge hsum hlt
    have h1 : μ {x : G | ε / 2 < dPrimeMaximal μ U (f - g) x} ≤
        (C : ℝ≥0∞) * (∫⁻ y, ‖(f - g) y‖ₑ ∂μ) / (ε / 2) :=
      measure_lt_dPrimeMaximal_le hU hC (f - g) hε2_pos.ne'
    have h2 : μ {x : G | ε / 2 ≤ ‖(f - g) x‖ₑ} ≤ (∫⁻ y, ‖(f - g) y‖ₑ ∂μ) / (ε / 2) :=
      meas_ge_le_lintegral_div hfg_asm.eNorm hε2_pos.ne' hε2_ne_top
    calc
      μ S ≤ μ ({x : G | ε / 2 < dPrimeMaximal μ U (f - g) x} ∪
            {x : G | ε / 2 ≤ ‖(f - g) x‖ₑ}) := measure_mono hS_sub
      _ ≤ μ {x : G | ε / 2 < dPrimeMaximal μ U (f - g) x} +
            μ {x : G | ε / 2 ≤ ‖(f - g) x‖ₑ} := measure_union_le _ _
      _ ≤ (C : ℝ≥0∞) * (∫⁻ y, ‖(f - g) y‖ₑ ∂μ) / (ε / 2) +
            (∫⁻ y, ‖(f - g) y‖ₑ ∂μ) / (ε / 2) := add_le_add h1 h2
      _ ≤ (C : ℝ≥0∞) * δ / (ε / 2) + δ / (ε / 2) := by
            gcongr
      _ = ((C : ℝ≥0∞) + 1) * δ / (ε / 2) := by
            rw [← ENNReal.add_div, add_mul, one_mul]
  have hC1_ne_top : ((C : ℝ≥0∞) + 1) / (ε / 2) ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩)
      hε2_pos.ne'
  have hzero : ∀ n : ℕ, μ S ≤ (((C : ℝ≥0∞) + 1) / (ε / 2)) * ((n + 1 : ℝ≥0∞)⁻¹) := by
    intro n
    have hinv_ne : ((n + 1 : ℝ≥0∞)⁻¹) ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr
        ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    calc
      μ S ≤ ((C : ℝ≥0∞) + 1) * (n + 1 : ℝ≥0∞)⁻¹ / (ε / 2) := hbound _ hinv_ne
      _ = (((C : ℝ≥0∞) + 1) / (ε / 2)) * (n + 1 : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_div_right_comm]
  have htend : Tendsto (fun n : ℕ ↦ (((C : ℝ≥0∞) + 1) / (ε / 2)) * (n + 1 : ℝ≥0∞)⁻¹)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [Nat.cast_add]
    simpa using ENNReal.Tendsto.const_mul hinv (Or.inr hC1_ne_top)
  exact le_antisymm (ge_of_tendsto' htend hzero) zero_le

/-- **Almost everywhere vanishing of $L^1$-oscillation averages** for an integrable function along
an Edwards–Hewitt $D'$-sequence on a second-countable locally compact Hausdorff topological
group. -/
theorem ae_tendsto_setLAverage_enorm_sub_of_integrable
    {μ : Measure G} [μ.IsHaarMeasure] {U : ℕ → Set G} (hU : IsDPrimeSequence μ U)
    {f : G → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hae_n : ∀ n : ℕ,
      ∀ᵐ x ∂μ, limsup (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop ≤ (n + 1 : ℝ≥0∞)⁻¹ := by
    intro n
    rw [ae_iff]
    have hpos : (0 : ℝ≥0∞) < (n + 1 : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    simpa only [not_le] using
      measure_lt_limsup_setLAverage_enorm_sub_eq_zero_of_integrable hU hf hpos
  filter_upwards [ae_all_iff.mpr hae_n] with x hx
  have hlimsup_zero : limsup (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop = 0 := by
    have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [Nat.cast_add]
    exact le_antisymm (ge_of_tendsto' hinv hx) zero_le
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hlt : limsup (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop < ε := by
    simpa [hlimsup_zero] using hε
  exact (eventually_lt_of_limsup_lt hlt).mono fun _ hk ↦ hk.le

end OscillationConvergence

end MeasureTheory
