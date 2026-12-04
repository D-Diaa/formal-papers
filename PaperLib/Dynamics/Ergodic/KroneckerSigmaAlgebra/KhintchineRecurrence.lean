module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Combinatorics.IPSet.NormDivergent
public import PaperLib.Dynamics.NilfactorGowers.HostKraCube

import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import PaperLib.Dynamics.Ergodic.MeasureAutomorphism
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Probability.Distributions.Uniform
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# Integer $\Delta_r^*$ Intersection Property and Classical Khintchine Recurrence

This module establishes the Ramsey finite-intersection property for integer $\Delta_r^*$ sets and
proves Khintchine's mean ergodic limiting formula, uniform integer Cesàro convergence, additive
syndeticity, and $\Delta_r^*$ / $\mathrm{IP}_r^*$ recurrence theorems together with sharp witnesses:

1. `Set.IsIntDeltaStar.inter` and `Set.IsIntDeltaStar.biInter_finset`:
   if `E₁` is `IsIntDeltaStar r₁` and `E₂` is `IsIntDeltaStar r₂`, then `E₁ ∩ E₂` is
   `IsIntDeltaStar ((r₁ + r₂ - 2).choose (r₁ - 1))` by the Erdős–Szekeres theorem.
2. `MeasureTheory.khintchineReturnTimes` and `MeasureTheory.khintchineReturnTimesStrict`:
   Khintchine $\varepsilon$-return-time sets in `ℤ`.
3. `MeasureTheory.khintchine_mean_limiting_formula`: forward-iterate mean ergodic limit
   `(N : ℝ)⁻¹ * ∑ n ∈ range N, μ.real (A ∩ T^[n] ⁻¹' A) → ‖metProjection T hT 1_A‖ ^ 2`.
4. `MeasureTheory.khintchine_uniform_cesaro_zpow`: uniform Cesàro convergence over intervals
   `Ioc M N` in `ℤ` as `N - M → ∞`.
5. `MeasureTheory.khintchine_recurrence` and `MeasureTheory.khintchine_delta_r_star`:
   both `khintchineReturnTimesStrict` and `khintchineReturnTimes` are additively syndetic in `ℤ`
   and `IsIntDeltaStar (⌊1 / (4 * ε)⌋₊ + 2)`.
6. `MeasureTheory.isIntDeltaStar_iInter_khintchineReturnTimes`: finite intersections of Khintchine
   return-time sets are `IsIntDeltaStar R`, `IsIPrStar R`, and `IsIP0Star`.
7. `MeasureTheory.exists_nontrivial_khintchine_sharp_delta`: sharp `Δ_3*` vs `¬ Δ_2*` witness on
   `ZMod 2`.

## Main declarations

- `Set.IsIntDeltaStar.inter`, `Set.IsIntDeltaStar.biInter_finset`.
- `MeasureTheory.khintchineReturnTimes`, `MeasureTheory.khintchineReturnTimesStrict`,
  `MeasureTheory.khintchine_mean_limiting_formula`, `MeasureTheory.khintchine_uniform_cesaro_zpow`,
  `MeasureTheory.khintchine_recurrence`, `MeasureTheory.khintchine_delta_r_star`,
  `MeasureTheory.isIntDeltaStar_iInter_khintchineReturnTimes`,
  `MeasureTheory.exists_nontrivial_khintchine_sharp_delta`.
-/

@[expose] public section

open Filter Finset Function Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Set

/-- Quantitative finite-intersection property of `Set.IsIntDeltaStar` via the Erdős–Szekeres
graph Ramsey bound. -/
theorem IsIntDeltaStar.inter {r₁ r₂ : ℕ} {E₁ E₂ : Set ℤ} (h₁ : E₁.IsIntDeltaStar r₁)
    (h₂ : E₂.IsIntDeltaStar r₂) :
    (E₁ ∩ E₂).IsIntDeltaStar ((r₁ + r₂ - 2).choose (r₁ - 1)) := by
  classical
  have hr₁ : 2 ≤ r₁ := by
    rcases r₁ with _ | _ | r₁'
    · exact False.elim (not_isIntDeltaStar_zero E₁ h₁)
    · exact False.elim (not_isIntDeltaStar_one E₁ h₁)
    · omega
  have hr₂ : 2 ≤ r₂ := by
    rcases r₂ with _ | _ | r₂'
    · exact False.elim (not_isIntDeltaStar_zero E₂ h₂)
    · exact False.elim (not_isIntDeltaStar_one E₂ h₂)
    · omega
  let R := (r₁ + r₂ - 2).choose (r₁ - 1)
  intro x hx_inj
  let G : SimpleGraph (Fin R) :=
    { Adj := fun i j ↦ i ≠ j ∧ x (max i j) - x (min i j) ∉ E₁
      symm := ⟨fun i j ⟨hne, hnot⟩ ↦ ⟨hne.symm, by rwa [max_comm, min_comm]⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩ }
  rcases SimpleGraph.exists_isNClique_or_isNIndepSet G (by omega : 1 ≤ r₁) (by omega : 1 ≤ r₂)
      (by simp [R]) with ⟨A, hA⟩ | ⟨B, hB⟩
  · exfalso
    let emb : Fin r₁ ↪o Fin R := A.orderEmbOfFin hA.card_eq
    have hy_inj : Function.Injective (fun k ↦ x (emb k)) :=
      fun k₁ k₂ h ↦ emb.injective (hx_inj h)
    obtain ⟨a, b, hab, hmem⟩ := h₁ (fun k ↦ x (emb k)) hy_inj
    have hadj : G.Adj (emb a) (emb b) :=
      hA.isClique (A.orderEmbOfFin_mem hA.card_eq a) (A.orderEmbOfFin_mem hA.card_eq b)
        (emb.injective.ne hab.ne)
    have hlt : emb a < emb b := emb.strictMono hab
    have hnot : x (emb b) - x (emb a) ∉ E₁ := by
      simpa [G, max_eq_right hlt.le, min_eq_left hlt.le] using hadj.2
    exact hnot hmem
  · let emb : Fin r₂ ↪o Fin R := B.orderEmbOfFin hB.card_eq
    have hy_inj : Function.Injective (fun k ↦ x (emb k)) :=
      fun k₁ k₂ h ↦ emb.injective (hx_inj h)
    obtain ⟨a, b, hab, hmem₂⟩ := h₂ (fun k ↦ x (emb k)) hy_inj
    have hlt : emb a < emb b := emb.strictMono hab
    have hnadj : ¬ G.Adj (emb a) (emb b) :=
      hB.isIndepSet (B.orderEmbOfFin_mem hB.card_eq a) (B.orderEmbOfFin_mem hB.card_eq b)
        (emb.injective.ne hab.ne)
    have hmem₁ : x (emb b) - x (emb a) ∈ E₁ := by
      by_contra hnot
      exact hnadj ⟨hlt.ne, by simpa [max_eq_right hlt.le, min_eq_left hlt.le] using hnot⟩
    exact ⟨emb a, emb b, hlt, ⟨hmem₁, hmem₂⟩⟩

/-- Finite intersection closure of `∃ r, E.IsIntDeltaStar r` over arbitrary `Finset ι`. -/
theorem IsIntDeltaStar.biInter_finset {ι : Type*} {s : Finset ι} {E : ι → Set ℤ}
    (hE : ∀ i ∈ s, ∃ r, (E i).IsIntDeltaStar r) :
    ∃ R, (⋂ i ∈ s, E i).IsIntDeltaStar R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨2, fun x _ ↦ ⟨0, 1, by decide, ?_⟩⟩
    simp
  | @insert a s ha ih =>
    obtain ⟨r₁, hr₁⟩ := hE a (Finset.mem_insert_self a s)
    obtain ⟨r₂, hr₂⟩ := ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
    refine ⟨(r₁ + r₂ - 2).choose (r₁ - 1), ?_⟩
    rw [show (⋂ i ∈ insert a s, E i) = E a ∩ ⋂ i ∈ s, E i by ext z; simp]
    exact hr₁.inter hr₂

end Set

namespace MeasureTheory

section KhintchineRecurrence

variable {X : Type*} [MeasurableSpace X]

/-- The Khintchine $\varepsilon$-return-times set
`{n : ℤ | (μ.real A) ^ 2 - ε ≤ μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)}` for an invertible
transformation `T : X ≃ᵐ X`. -/
def khintchineReturnTimes (T : X ≃ᵐ X) (μ : Measure X) (A : Set X) (ε : ℝ) : Set ℤ :=
  {n : ℤ | (μ.real A) ^ 2 - ε ≤ μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)}

/-- Definitional unfolding of `MeasureTheory.khintchineReturnTimes`. -/
lemma khintchineReturnTimes_def (T : X ≃ᵐ X) (μ : Measure X) (A : Set X) (ε : ℝ) :
    khintchineReturnTimes T μ A ε =
      {n : ℤ | (μ.real A) ^ 2 - ε ≤ μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)} := rfl

/-- Membership characterization for `MeasureTheory.khintchineReturnTimes`. -/
@[simp, grind =]
theorem mem_khintchineReturnTimes_iff {T : X ≃ᵐ X} {μ : Measure X} {A : Set X} {ε : ℝ} {n : ℤ} :
    n ∈ khintchineReturnTimes T μ A ε ↔
      (μ.real A) ^ 2 - ε ≤ μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) := Iff.rfl

/-- Strict Khintchine $\varepsilon$-return-times set
`{n : ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)}`. -/
def khintchineReturnTimesStrict (T : X ≃ᵐ X) (μ : Measure X) (A : Set X) (ε : ℝ) : Set ℤ :=
  {n : ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)}

/-- Definitional unfolding of `MeasureTheory.khintchineReturnTimesStrict`. -/
lemma khintchineReturnTimesStrict_def (T : X ≃ᵐ X) (μ : Measure X) (A : Set X) (ε : ℝ) :
    khintchineReturnTimesStrict T μ A ε =
      {n : ℤ | (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)} := rfl

/-- Membership characterization for `MeasureTheory.khintchineReturnTimesStrict`. -/
@[simp, grind =]
theorem mem_khintchineReturnTimesStrict_iff {T : X ≃ᵐ X} {μ : Measure X} {A : Set X} {ε : ℝ}
    {n : ℤ} :
    n ∈ khintchineReturnTimesStrict T μ A ε ↔
      (μ.real A) ^ 2 - ε < μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) := Iff.rfl

theorem khintchineReturnTimesStrict_subset (T : X ≃ᵐ X) (μ : Measure X) (A : Set X) (ε : ℝ) :
    khintchineReturnTimesStrict T μ A ε ⊆ khintchineReturnTimes T μ A ε := fun n hn ↦ by
  rw [mem_khintchineReturnTimes_iff]
  exact le_of_lt ((mem_khintchineReturnTimesStrict_iff).mp hn)

private lemma measureReal_inter_zpow_neg {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) (n : ℤ) :
    μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) = μ.real (A ∩ (T.toEquiv ^ n) ⁻¹' A) := by
  have hmp := measurePreserving_zpow_of_measurableEquiv hT n
  have hpre : (T.toEquiv ^ n) ⁻¹' (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) =
      A ∩ (T.toEquiv ^ n) ⁻¹' A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, ← Equiv.Perm.mul_apply, zpow_neg,
      inv_mul_cancel, Equiv.Perm.one_apply]
    exact and_comm
  have hm : MeasurableSet (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) :=
    hA.inter (hA.preimage (measurable_zpow_measurableEquiv T (-n)))
  have hmeas : μ (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) = μ (A ∩ (T.toEquiv ^ n) ⁻¹' A) := by
    rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre]
  simp only [measureReal_def, hmeas]

private lemma measureReal_inter_zpow_diff {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) (a b : ℤ) :
    μ.real ((T.toEquiv ^ a) ⁻¹' A ∩ (T.toEquiv ^ b) ⁻¹' A) =
      μ.real (A ∩ (T.toEquiv ^ (b - a)) ⁻¹' A) := by
  have hmp := measurePreserving_zpow_of_measurableEquiv hT a
  have hpre : (T.toEquiv ^ a) ⁻¹' (A ∩ (T.toEquiv ^ (b - a)) ⁻¹' A) =
      (T.toEquiv ^ a) ⁻¹' A ∩ (T.toEquiv ^ b) ⁻¹' A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, ← Equiv.Perm.mul_apply, ← zpow_add,
      sub_add_cancel]
  have hm : MeasurableSet (A ∩ (T.toEquiv ^ (b - a)) ⁻¹' A) :=
    hA.inter (hA.preimage (measurable_zpow_measurableEquiv T (b - a)))
  have hmeas : μ (A ∩ (T.toEquiv ^ (b - a)) ⁻¹' A) =
      μ ((T.toEquiv ^ a) ⁻¹' A ∩ (T.toEquiv ^ b) ⁻¹' A) := by
    rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre]
  simp only [measureReal_def, hmeas]

private lemma inner_indicator_compMeasurePreserving {μ : Measure X} {S : X → X}
    (hS : MeasurePreserving S μ μ) {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    ⟪indicatorConstLp 2 hA hμA (1 : ℝ),
        Lp.compMeasurePreservingₗᵢ ℝ S hS (indicatorConstLp 2 hA hμA (1 : ℝ))⟫_ℝ =
      μ.real (A ∩ S ⁻¹' A) := by
  rw [L2.inner_def, Lp.compMeasurePreservingₗᵢ_apply]
  have hae : (fun x ↦ inner ℝ (indicatorConstLp 2 hA hμA (1 : ℝ) x)
      ((Lp.compMeasurePreserving S hS (indicatorConstLp 2 hA hμA (1 : ℝ))) x)) =ᵐ[μ]
      (A ∩ S ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA) (hμs := hμA)
        (c := (1 : ℝ)),
      Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hA hμA (1 : ℝ)) hS,
      hS.quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (μ := μ)
        (s := A) (hs := hA) (hμs := hμA) (c := (1 : ℝ)))] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, Function.comp_apply, RCLike.inner_apply, conj_trivial]
    by_cases h1 : x ∈ A <;> by_cases h2 : S x ∈ A <;> simp [h1, h2]
  rw [integral_congr_ae hae, integral_indicator (hA.inter (hA.preimage hS.measurable)),
    setIntegral_const, smul_eq_mul, mul_one]

private lemma norm_sq_metProjection_indicator_ge {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    (μ.real A) ^ 2 ≤
      ‖metProjection (𝕜 := ℝ) T hT (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))‖ ^ 2 := by
  set u := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
  set p := metProjection (𝕜 := ℝ) T hT u
  let oneLp : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℝ)
  have hone_fix : oneLp ∈ fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT := by
    rw [mem_fixedSpace_iff (𝕜 := ℝ)]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving oneLp hT,
      hT.quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ))),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x h1 h2 h3
    rw [h1, h2, h3]; simp
  have horth : ⟪u - p, oneLp⟫_ℝ = 0 := by
    rw [inner_eq_zero_symm]
    exact (sub_metProjection_mem_orthogonal (𝕜 := ℝ) T hT u) oneLp hone_fix
  have hinner_one : ⟪u, oneLp⟫_ℝ = μ.real A := by
    rw [L2.inner_def]
    have hae : (fun x ↦ inner ℝ (u x) (oneLp x)) =ᵐ[μ] A.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA)
          (hμs := measure_ne_top μ A) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]; by_cases hx : x ∈ A <;> simp [hx]
    rw [integral_congr_ae hae, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hp_one : ⟪p, oneLp⟫_ℝ = μ.real A := by
    have hsub := inner_sub_left (𝕜 := ℝ) u p oneLp
    linarith [horth, hsub, hinner_one]
  have hone_norm : ‖oneLp‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [measureReal_def]
  have hcs : |μ.real A| ≤ ‖p‖ * 1 := by
    rw [← hp_one, ← hone_norm]; exact abs_real_inner_le_norm p oneLp
  rw [mul_one, abs_of_nonneg measureReal_nonneg] at hcs
  exact pow_le_pow_left₀ measureReal_nonneg hcs 2

/-- **Khintchine's mean limiting formula (forward iterates):** on a probability space `(X, μ)`
with `MeasurePreserving T μ μ`, the Cesàro averages `N⁻¹ ∑_{n < N} μ.real (A ∩ T^[n] ⁻¹' A)`
converge to `‖metProjection T hT 1_A‖ ^ 2 ≥ (μ.real A) ^ 2`. -/
theorem khintchine_mean_limiting_formula {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    let L := ‖metProjection (𝕜 := ℝ) T hT (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))‖ ^ 2
    (μ.real A) ^ 2 ≤ L ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, μ.real (A ∩ T^[n] ⁻¹' A))
        atTop (𝓝 L) := by
  set u := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
  set p := metProjection (𝕜 := ℝ) T hT u
  refine ⟨norm_sq_metProjection_indicator_ge hT hA, ?_⟩
  have hinner_p : ⟪u, p⟫_ℝ = ‖p‖ ^ 2 := by
    have horth : ⟪u - p, p⟫_ℝ = 0 := by
      rw [inner_eq_zero_symm]
      exact (sub_metProjection_mem_orthogonal (𝕜 := ℝ) T hT u) p
        (metProjection_mem_fixedSpace T hT u)
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [horth, real_inner_self_eq_norm_sq]
  have hlim := ((innerSL ℝ u).continuous.tendsto p).comp
    (birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) T hT u)
  rw [innerSL_apply_apply, hinner_p] at hlim
  refine hlim.congr fun N ↦ ?_
  simp only [Function.comp_apply, innerSL_apply_apply, birkhoffAverage, birkhoffSum,
    inner_smul_right, inner_sum, Function.id_def]
  congr 1
  have hiter : ∀ m : ℕ, (⇑(Lp.compMeasurePreserving T hT))^[m] u =
      Lp.compMeasurePreservingₗᵢ ℝ (T^[m]) (hT.iterate m) u := fun m ↦ by
    induction m with
    | zero =>
      rw [Function.iterate_zero, id_eq, Lp.compMeasurePreservingₗᵢ_apply]
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving u (hT.iterate 0)] with x hx
      rw [hx]; simp
    | succ k ih =>
      rw [Function.iterate_succ', Function.comp_apply, ih, Lp.compMeasurePreservingₗᵢ_apply,
        Lp.compMeasurePreservingₗᵢ_apply]
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (T^[k]) (hT.iterate k) u) hT,
        hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u (hT.iterate k)),
        Lp.coeFn_compMeasurePreserving u (hT.iterate (k + 1))] with x h1 h2 h3
      rw [h1, h2, h3, Function.comp_apply, Function.comp_apply, ← Function.iterate_succ_apply]; rfl
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change ⟪u, (⇑(Lp.compMeasurePreserving T hT))^[n] u⟫_ℝ = _
  rw [hiter n]
  exact inner_indicator_compMeasurePreserving (hT.iterate n) hA (measure_ne_top μ A)

/-- **Uniform integer Cesàro limiting formula:** for a probability-preserving measurable
equivalence `T : X ≃ᵐ X` and measurable `A ⊆ X`, the Cesàro averages
`(N - M)⁻¹ ∑_{n ∈ Ioc M N} μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)` converge to
`‖metProjection T hT 1_A‖ ^ 2 ≥ (μ.real A) ^ 2` uniformly as `N - M → ∞` over `M, N : ℤ`. -/
theorem khintchine_uniform_cesaro_zpow {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    let L := ‖metProjection (𝕜 := ℝ) T hT (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))‖ ^ 2
    (μ.real A) ^ 2 ≤ L ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ M N : ℤ, (K : ℤ) ≤ N - M →
        |((N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N,
          μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)) - L| < ε := by
  set u := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
  set p := metProjection (𝕜 := ℝ) T hT u
  refine ⟨norm_sq_metProjection_indicator_ge hT hA, fun ε hε ↦ ?_⟩
  have hinner_p : ⟪u, p⟫_ℝ = ‖p‖ ^ 2 := by
    have horth : ⟪u - p, p⟫_ℝ = 0 := by
      rw [inner_eq_zero_symm]
      exact (sub_metProjection_mem_orthogonal (𝕜 := ℝ) T hT u) p
        (metProjection_mem_fixedSpace T hT u)
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [horth, real_inner_self_eq_norm_sq]
  have hlim := birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) T hT u
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨K₀, hK₀⟩ :=
    hlim (ε / (max ‖u‖ 1)) (div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  refine ⟨max K₀ 1, le_max_right _ _, fun M N hMN ↦ ?_⟩
  set k : ℕ := (N - M).toNat
  have hk_ge : K₀ ≤ k := by omega
  have hk_coe : (k : ℤ) = N - M := Int.toNat_of_nonneg (by omega)
  have hdist := hK₀ k hk_ge
  let Uz : ℤ → (Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) := fun m ↦
    Lp.compMeasurePreservingₗᵢ ℝ (⇑(T.toEquiv ^ m)) (measurePreserving_zpow_of_measurableEquiv hT m)
  have hUz_add : ∀ a b : ℤ, ∀ w, Uz (a + b) w = Uz b (Uz a w) := fun a b w ↦ by
    simp only [Uz, Lp.compMeasurePreservingₗᵢ_apply]
    apply Lp.ext
    filter_upwards
      [Lp.coeFn_compMeasurePreserving w (measurePreserving_zpow_of_measurableEquiv hT (a + b)),
      Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (⇑(T.toEquiv ^ a))
        (measurePreserving_zpow_of_measurableEquiv hT a) w)
        (measurePreserving_zpow_of_measurableEquiv hT b),
      (measurePreserving_zpow_of_measurableEquiv hT b).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving w (measurePreserving_zpow_of_measurableEquiv hT a))] with
        x h1 h2 h3
    rw [h1, h2, h3, Function.comp_apply, zpow_add, Equiv.Perm.mul_apply]; rfl
  have hp_fix : ∀ m : ℤ, Uz m p = p := fun m ↦ by
    have hp1 : Uz 1 p = p := by
      have hpT : Lp.compMeasurePreserving T hT p = p :=
        (mem_fixedSpace_iff (𝕜 := ℝ) hT _).mp (metProjection_mem_fixedSpace T hT u)
      simp only [Uz, Lp.compMeasurePreservingₗᵢ_apply]
      apply Lp.ext
      filter_upwards
        [Lp.coeFn_compMeasurePreserving p (measurePreserving_zpow_of_measurableEquiv hT 1),
        Lp.coeFn_compMeasurePreserving p hT] with x h1 h2
      rw [hpT] at h2
      have hpow1 : (⇑(T.toEquiv ^ (1 : ℤ))) = ⇑T := by ext y; simp
      rw [h1, hpow1, ← h2]
    have hpos : ∀ j : ℕ, Uz (j : ℤ) p = p := fun j ↦ by
      induction j with
      | zero =>
        simp only [Uz, Nat.cast_zero, Lp.compMeasurePreservingₗᵢ_apply]
        apply Lp.ext
        filter_upwards
          [Lp.coeFn_compMeasurePreserving p (measurePreserving_zpow_of_measurableEquiv hT 0)]
          with x hx
        rw [hx]; simp
      | succ j ih => rw [Nat.cast_succ, hUz_add (j : ℤ) 1 p, ih, hp1]
    cases m with
    | ofNat j => exact hpos j
    | negSucc j =>
      calc Uz (Int.negSucc j) p = Uz (-(j + 1 : ℤ)) p := rfl
        _ = Uz (-(j + 1 : ℤ)) (Uz ((j + 1 : ℕ) : ℤ) p) := by rw [hpos (j + 1)]
        _ = p := by
          rw [← hUz_add _ _ p, show ((j + 1 : ℕ) : ℤ) + -(j + 1 : ℤ) = 0 by omega]
          simp only [Uz, Lp.compMeasurePreservingₗᵢ_apply]
          apply Lp.ext
          filter_upwards
            [Lp.coeFn_compMeasurePreserving p (measurePreserving_zpow_of_measurableEquiv hT 0)]
            with x hx
          rw [hx]; simp
  have hIoc_eq : Finset.Ioc M N = (Finset.range k).image fun j : ℕ ↦ M + 1 + (j : ℤ) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨(n - (M + 1)).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  let avg := birkhoffAverage ℝ (Lp.compMeasurePreserving T hT) id k u
  have havg_eq : ((N - M : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc M N, μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)) =
      ⟪u, Uz (M + 1) avg⟫_ℝ := by
    have hsum : ∑ n ∈ Finset.Ioc M N, μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) =
        ∑ j ∈ Finset.range k, ⟪u, Uz (M + 1 + (j : ℤ)) u⟫_ℝ := by
      rw [hIoc_eq, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [measureReal_inter_zpow_neg hT hA,
        ← inner_indicator_compMeasurePreserving
          (measurePreserving_zpow_of_measurableEquiv hT (M + 1 + (j : ℤ))) hA
          (measure_ne_top μ A)]
    have hUz_iter : ∀ j : ℕ, Uz (M + 1 + (j : ℤ)) u =
        Uz (M + 1) ((⇑(Lp.compMeasurePreserving T hT))^[j] u) := fun j ↦ by
      induction j with
      | zero =>
        rw [Nat.cast_zero, add_zero, Function.iterate_zero, id_eq]
      | succ j ih =>
        rw [Nat.cast_succ, ← add_assoc, hUz_add (M + 1 + (j : ℤ)) 1 u, ih,
          Function.iterate_succ', Function.comp_apply]
        have hstep : ∀ w : Lp ℝ 2 μ,
            Uz 1 (Uz (M + 1) w) = Uz (M + 1) (Lp.compMeasurePreserving T hT w) := fun w ↦ by
          rw [← hUz_add (M + 1) 1 w, add_comm (M + 1) 1, hUz_add 1 (M + 1) w]
          congr 1
        exact hstep _
    have havg_rew : Uz (M + 1) avg = (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, Uz (M + 1 + (j : ℤ)) u := by
      simp only [avg, birkhoffAverage, birkhoffSum, Function.id_def, map_smul, map_sum, hUz_iter]
    rw [hsum, havg_rew, inner_smul_right, inner_sum,
      show (N - M : ℝ) = (k : ℝ) by exact_mod_cast hk_coe.symm]
  rw [havg_eq, ← hinner_p, ← inner_sub_right]
  have hnorm_shift : ‖Uz (M + 1) avg - p‖ = ‖avg - p‖ := by
    conv_lhs => rw [← hp_fix (M + 1), ← map_sub, (Uz (M + 1)).norm_map]
  calc |⟪u, Uz (M + 1) avg - p⟫_ℝ|
      ≤ ‖u‖ * ‖Uz (M + 1) avg - p‖ := abs_real_inner_le_norm _ _
    _ = ‖u‖ * ‖avg - p‖ := by rw [hnorm_shift]
    _ ≤ max ‖u‖ 1 * ‖avg - p‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ < max ‖u‖ 1 * (ε / max ‖u‖ 1) :=
        mul_lt_mul_of_pos_left (by simpa [avg, dist_eq_norm] using hdist)
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    _ = ε := mul_div_cancel₀ ε (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'

/-- **Khintchine's recurrence theorem (syndeticity):** for any probability-preserving measurable
equivalence `T : X ≃ᵐ X`, measurable `A ⊆ X`, and `ε > 0`, `khintchineReturnTimesStrict T μ A ε`
(and hence `khintchineReturnTimes T μ A ε`) is additively syndetic in `ℤ`. -/
theorem khintchine_recurrence {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    (khintchineReturnTimesStrict T μ A ε).IsAddSyndeticSet ∧
      (khintchineReturnTimes T μ A ε).IsAddSyndeticSet := by
  obtain ⟨hL_ge, huni⟩ := khintchine_uniform_cesaro_zpow hT hA
  obtain ⟨K, hK_pos, hK⟩ := huni (ε / 2) (half_pos hε)
  have hstrict : (khintchineReturnTimesStrict T μ A ε).IsAddSyndeticSet := by
    refine ⟨Finset.Ioc (0 : ℤ) (K : ℤ), fun s ↦ ?_⟩
    have havg := hK s (s + K) (by omega)
    have havg_gt : (μ.real A) ^ 2 - ε <
        (K : ℝ)⁻¹ * ∑ n ∈ Finset.Ioc s (s + K), μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) := by
      have hsub : ((s + K : ℤ) - s : ℝ) = (K : ℝ) := by push_cast; ring
      rw [hsub] at havg
      linarith [(abs_lt.mp havg).1]
    by_contra hnone
    push Not at hnone
    have hle_sum : ∑ n ∈ Finset.Ioc s (s + K), μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) ≤
        (K : ℝ) * ((μ.real A) ^ 2 - ε) := by
      have hterm : ∀ n ∈ Finset.Ioc s (s + K),
          μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) ≤ (μ.real A) ^ 2 - ε := fun n hn ↦ by
        have ht : n - s ∈ Finset.Ioc (0 : ℤ) (K : ℤ) := by
          rw [Finset.mem_Ioc] at hn ⊢; omega
        have hnot := hnone (n - s) ht
        rw [mem_khintchineReturnTimesStrict_iff, sub_add_cancel] at hnot
        exact le_of_not_gt hnot
      calc ∑ n ∈ Finset.Ioc s (s + K), μ.real (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A)
          ≤ ∑ _n ∈ Finset.Ioc s (s + K), ((μ.real A) ^ 2 - ε) := Finset.sum_le_sum hterm
        _ = (K : ℝ) * ((μ.real A) ^ 2 - ε) := by
            rw [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
            congr 1; exact_mod_cast (by omega : (s + (K : ℤ) - s).toNat = K)
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have havg_le := mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hK_real_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hK_real_pos.ne', one_mul] at havg_le
    exact not_lt_of_ge havg_le havg_gt
  exact ⟨hstrict, hstrict.mono (khintchineReturnTimesStrict_subset T μ A ε)⟩

/-- **Khintchine $\Delta_r^*$ recurrence:** for any probability-preserving `T : X ≃ᵐ X`,
measurable `A ⊆ X`, and `ε > 0`, `khintchineReturnTimesStrict T μ A ε` (and hence
`khintchineReturnTimes T μ A ε`) is an integer `Δ_r*`-set of order `r = ⌊1 / (4 * ε)⌋₊ + 2`. -/
theorem khintchine_delta_r_star {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    (khintchineReturnTimesStrict T μ A ε).IsIntDeltaStar (⌊1 / (4 * ε)⌋₊ + 2) ∧
      (khintchineReturnTimes T μ A ε).IsIntDeltaStar (⌊1 / (4 * ε)⌋₊ + 2) := by
  let r : ℕ := ⌊1 / (4 * ε)⌋₊ + 2
  have hstrict : (khintchineReturnTimesStrict T μ A ε).IsIntDeltaStar r := by
    intro x _
    by_contra hnone
    push Not at hnone
    let f : X → ℝ := fun y ↦ ∑ k : Fin r, ((T.toEquiv ^ (x k)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y
    have hA_pre_m : ∀ k : Fin r, MeasurableSet ((T.toEquiv ^ (x k)) ⁻¹' A) := fun k ↦
      hA.preimage (measurable_zpow_measurableEquiv T (x k))
    have hterm_int : ∀ k : Fin r,
        Integrable (((T.toEquiv ^ (x k)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) μ :=
      fun k ↦ (integrable_const (1 : ℝ)).indicator (hA_pre_m k)
    have hf_int : Integrable f μ := integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k
    have hf_sq_int : Integrable (fun y ↦ f y ^ 2) μ := by
      have hbdd : ∀ y, ‖f y‖ ≤ (r : ℝ) := fun y ↦ by
        dsimp only [f]
        calc ‖∑ k : Fin r, ((T.toEquiv ^ (x k)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y‖
            ≤ ∑ k : Fin r, ‖((T.toEquiv ^ (x k)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k : Fin r, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              by_cases hy : y ∈ (T.toEquiv ^ (x k)) ⁻¹' A <;> simp [hy]
          _ = (r : ℝ) := by simp
      refine (integrable_const ((r : ℝ) ^ 2)).mono'
        (hf_int.aestronglyMeasurable.pow 2) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hbdd y) 2
    have hint_f : ∫ y, f y ∂μ = (r : ℝ) * μ.real A := by
      dsimp only [f]
      rw [integral_finsetSum Finset.univ (fun k _ ↦ hterm_int k)]
      have hterm : ∀ k : Fin r,
          ∫ y, ((T.toEquiv ^ (x k)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y ∂μ = μ.real A := fun k ↦ by
        rw [integral_indicator (hA_pre_m k), setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, (measurePreserving_zpow_of_measurableEquiv hT (x k)).measure_preimage
            hA.nullMeasurableSet, ← measureReal_def]
      simp [hterm]
    have hcs : ((r : ℝ) * μ.real A) ^ 2 ≤ ∫ y, f y ^ 2 ∂μ := by
      rw [← hint_f]
      have h0 : 0 ≤ ∫ y, (f y - ∫ z, f z ∂μ) ^ 2 ∂μ :=
        integral_nonneg fun y ↦ sq_nonneg _
      have hexp : (fun y ↦ (f y - ∫ z, f z ∂μ) ^ 2) =
          (fun y ↦ (f y ^ 2 - (2 * ∫ z, f z ∂μ) * f y) + (∫ z, f z ∂μ) ^ 2) := by
        ext y; ring
      have h1 : Integrable (fun y ↦ f y ^ 2 - (2 * ∫ z, f z ∂μ) * f y) μ :=
        hf_sq_int.sub (hf_int.const_mul _)
      rw [hexp, integral_add h1 (integrable_const _),
        integral_sub hf_sq_int (hf_int.const_mul _), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at h0
      linarith
    have hprod_int : ∀ i j : Fin r, Integrable (fun y ↦
        ((T.toEquiv ^ (x i)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y *
          ((T.toEquiv ^ (x j)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y) μ := fun i j ↦ by
      have heq : (fun y ↦ ((T.toEquiv ^ (x i)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y *
          ((T.toEquiv ^ (x j)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y) =
          ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x j)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases h1 : y ∈ (T.toEquiv ^ (x i)) ⁻¹' A <;>
          by_cases h2 : y ∈ (T.toEquiv ^ (x j)) ⁻¹' A <;> simp [h1, h2]
      rw [heq]; exact (integrable_const 1).indicator ((hA_pre_m i).inter (hA_pre_m j))
    have hsq_exp : ∫ y, f y ^ 2 ∂μ = ∑ i : Fin r, ∑ j : Fin r,
        μ.real ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x j)) ⁻¹' A) := by
      have hfn : (fun y ↦ f y ^ 2) = fun y ↦ ∑ i : Fin r, ∑ j : Fin r,
          ((T.toEquiv ^ (x i)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y *
            ((T.toEquiv ^ (x j)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y := by
        ext y; dsimp only [f]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      rw [hfn, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (fun y ↦ ((T.toEquiv ^ (x i)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y *
          ((T.toEquiv ^ (x j)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y) =
          ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x j)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases h1 : y ∈ (T.toEquiv ^ (x i)) ⁻¹' A <;>
          by_cases h2 : y ∈ (T.toEquiv ^ (x j)) ⁻¹' A <;> simp [h1, h2]
      rw [heq, integral_indicator ((hA_pre_m i).inter (hA_pre_m j)), setIntegral_const,
        smul_eq_mul, mul_one]
    have hoff_le : ∀ i j : Fin r, i ≠ j →
        μ.real ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x j)) ⁻¹' A) ≤ (μ.real A) ^ 2 - ε := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rw [measureReal_inter_zpow_diff hT hA, ← measureReal_inter_zpow_neg hT hA]
        exact le_of_not_gt (hnone i j hlt)
      · rw [Set.inter_comm, measureReal_inter_zpow_diff hT hA, ← measureReal_inter_zpow_neg hT hA]
        exact le_of_not_gt (hnone j i hlt)
    have hdiag : ∀ i : Fin r,
        μ.real ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x i)) ⁻¹' A) = μ.real A := fun i ↦ by
      rw [Set.inter_self, measureReal_def,
        (measurePreserving_zpow_of_measurableEquiv hT (x i)).measure_preimage hA.nullMeasurableSet,
        ← measureReal_def]
    have hsum_le : ∑ i : Fin r, ∑ j : Fin r,
        μ.real ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x j)) ⁻¹' A) ≤
        (r : ℝ) * μ.real A + (r : ℝ) * ((r : ℝ) - 1) * ((μ.real A) ^ 2 - ε) := by
      have hsplit : ∀ i : Fin r, ∑ j : Fin r,
          μ.real ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x j)) ⁻¹' A) ≤
          μ.real A + ((r : ℝ) - 1) * ((μ.real A) ^ 2 - ε) := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag i]
        refine add_le_add le_rfl ?_
        calc ∑ j ∈ Finset.univ.erase i,
              μ.real ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x j)) ⁻¹' A)
            ≤ ∑ _j ∈ Finset.univ.erase i, ((μ.real A) ^ 2 - ε) :=
              Finset.sum_le_sum fun j hj ↦ hoff_le i j (Finset.ne_of_mem_erase hj).symm
          _ = ((r : ℝ) - 1) * ((μ.real A) ^ 2 - ε) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_fin, nsmul_eq_mul]
              congr 1; dsimp only [r]; push_cast; ring
      calc ∑ i : Fin r, ∑ j : Fin r,
            μ.real ((T.toEquiv ^ (x i)) ⁻¹' A ∩ (T.toEquiv ^ (x j)) ⁻¹' A)
          ≤ ∑ _i : Fin r, (μ.real A + ((r : ℝ) - 1) * ((μ.real A) ^ 2 - ε)) :=
            Finset.sum_le_sum fun i _ ↦ hsplit i
        _ = (r : ℝ) * μ.real A + (r : ℝ) * ((r : ℝ) - 1) * ((μ.real A) ^ 2 - ε) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [hsq_exp] at hcs
    have hquad : (r : ℝ) * ((r : ℝ) - 1) * ε ≤ (r : ℝ) * (μ.real A * (1 - μ.real A)) := by
      linarith [hcs.trans hsum_le]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hdiv : ((r : ℝ) - 1) * ε ≤ μ.real A * (1 - μ.real A) := by nlinarith
    have hquarter : μ.real A * (1 - μ.real A) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (μ.real A - 1 / 2)]
    have hr_gt : 1 / (4 * ε) < (r : ℝ) - 1 := by
      have hfl := Nat.lt_floor_add_one (1 / (4 * ε))
      dsimp only [r]; push_cast; linarith
    have hmul_gt : 1 / 4 < ((r : ℝ) - 1) * ε := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < 4 * ε)).mp hr_gt
      linarith
    linarith
  exact ⟨hstrict, hstrict.mono (khintchineReturnTimesStrict_subset T μ A ε)⟩

/-- Finite intersection of Khintchine $\varepsilon$-return-times sets is an integer $\Delta_R^*$
set (and hence `IsIPrStar R` and `IsIP0Star`). -/
theorem isIntDeltaStar_iInter_khintchineReturnTimes {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {ι : Type*} (s : Finset ι) {A : ι → Set X}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, (⋂ i ∈ s, khintchineReturnTimes T μ (A i) ε).IsIntDeltaStar R ∧
      (⋂ i ∈ s, khintchineReturnTimes T μ (A i) ε).IsIPrStar R ∧
      (⋂ i ∈ s, khintchineReturnTimes T μ (A i) ε).IsIP0Star := by
  obtain ⟨R, hR⟩ := Set.IsIntDeltaStar.biInter_finset (s := s)
    (E := fun i ↦ khintchineReturnTimes T μ (A i) ε)
    fun i hi ↦ ⟨⌊1 / (4 * ε)⌋₊ + 2, (khintchine_delta_r_star hT (hA i hi) hε).2⟩
  have h0 : (0 : ℤ) ∈ ⋂ i ∈ s, khintchineReturnTimes T μ (A i) ε := by
    simp only [Set.mem_iInter, mem_khintchineReturnTimes_iff, neg_zero]
    intro i _
    have hle1 : μ.real (A i) ≤ 1 := by
      rw [measureReal_def]
      calc (μ (A i)).toReal ≤ (μ Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp
    have hnn : 0 ≤ μ.real (A i) := measureReal_nonneg
    have hid : (A i ∩ ⇑(T.toEquiv ^ (0 : ℤ)) ⁻¹' A i) = A i := by
      simp [Equiv.Perm.coe_one]
    rw [hid]
    nlinarith
  exact ⟨R, hR, hR.isIPrStar h0, (hR.isDistinctIPrStar h0).isIP0Star⟩

end KhintchineRecurrence

section KhintchineWitnesses

/-- **Sharp Khintchine $\Delta_r^*$ witness on `ZMod 2`:** for the translation `· + 1` on
`(ZMod 2, Measure.uniformOfFinset Finset.univ)` and `A = {0}`,
`khintchineReturnTimesStrict T μ A (1 / 4)` equals the even integers, which is `IsIntDeltaStar 3`
(and `IsAddSyndeticSet`), yet fails `IsIntDeltaStar 2`. -/
theorem exists_nontrivial_khintchine_sharp_delta :
    ∃ (μ : Measure (ZMod 2)) (T : ZMod 2 ≃ᵐ ZMod 2) (A : Set (ZMod 2)),
      Nontrivial (ZMod 2) ∧ IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
        MeasurableSet A ∧ μ.real A = 1 / 2 ∧
        (khintchineReturnTimesStrict T μ A (1 / 4)).IsAddSyndeticSet ∧
        (khintchineReturnTimesStrict T μ A (1 / 4)).IsIntDeltaStar 3 ∧
        ¬ (khintchineReturnTimesStrict T μ A (1 / 4)).IsIntDeltaStar 2 := by
  classical
  let μ : Measure (ZMod 2) := Measure.uniformOfFinset Finset.univ
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
  let T : ZMod 2 ≃ᵐ ZMod 2 :=
    { toFun := (· + 1)
      invFun := (· - 1)
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      measurable_toFun := measurable_id.add_const 1
      measurable_invFun := measurable_id.sub_const 1 }
  have hT : MeasurePreserving T μ μ := ⟨T.measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply T.measurable hs]
    dsimp only [μ]
    rw [Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
    congr 1
    have hcard : #{x ∈ (Finset.univ : Finset (ZMod 2)) | x ∈ T ⁻¹' s} =
        #{y ∈ (Finset.univ : Finset (ZMod 2)) | y ∈ s} :=
      Finset.card_bij (fun x _ ↦ T x)
        (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ T.injective h)
        (fun y hy ↦ ⟨T.symm y, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, T.apply_symm_apply y⟩)
    rw [hcard]⟩
  let A : Set (ZMod 2) := {0}
  have hA_meas : MeasurableSet A := measurableSet_singleton 0
  have hμA : μ.real A = 1 / 2 := by
    rw [measureReal_def, show A = {0} from rfl,
      show μ = Measure.uniformOfFinset Finset.univ from rfl,
      Measure.uniformOfFinset_apply_singleton]
    simp
  have hpow : ∀ (n : ℤ) (x : ZMod 2), (T.toEquiv ^ n) x = x + (n : ZMod 2) := by
    have hpos : ∀ (k : ℕ) (y : ZMod 2), (T.toEquiv ^ k) y = y + (k : ZMod 2) := fun k ↦ by
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [T]; ring
    intro n x
    cases n with
    | ofNat k => simpa using hpos k x
    | negSucc k =>
      have hinv : (T.toEquiv ^ (-((k + 1 : ℕ) : ℤ))) x = x - ((k + 1 : ℕ) : ZMod 2) := by
        have hp : (T.toEquiv ^ (k + 1)) (x - ((k + 1 : ℕ) : ZMod 2)) = x := by
          rw [hpos (k + 1)]; ring
        have := congrArg (T.toEquiv ^ (-((k + 1 : ℕ) : ℤ))) hp
        rw [← Equiv.Perm.mul_apply, zpow_neg, zpow_natCast, inv_mul_cancel,
          Equiv.Perm.one_apply] at this
        exact this.symm
      simpa [Int.negSucc_eq, sub_eq_add_neg] using hinv
  have hret_eq : khintchineReturnTimesStrict T μ A (1 / 4) = {n : ℤ | Even n} := by
    ext n
    simp only [mem_khintchineReturnTimesStrict_iff, hμA, Set.mem_ofPred_eq]
    have hzero : (1 / 2 : ℝ) ^ 2 - 1 / 4 = 0 := by norm_num
    rw [hzero]
    have hpre : (T.toEquiv ^ (-n)) ⁻¹' A = {(n : ZMod 2)} := by
      have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
      ext x; simp only [Set.mem_preimage, A, Set.mem_singleton_iff, hpow]
      constructor <;> intro h
      · have h2 : x - (n : ZMod 2) = 0 := by simpa [sub_eq_add_neg] using h
        calc x = x - (n : ZMod 2) + (n : ZMod 2) := by ring
          _ = 0 + (n : ZMod 2) := by rw [h2]
          _ = (n : ZMod 2) := zero_add _
      · subst h; simpa using htwo (n : ZMod 2)
    rw [hpre]
    have heven_iff : Even n ↔ (n : ZMod 2) = 0 := by
      rw [Int.even_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨fun h ↦ Int.dvd_of_emod_eq_zero h, fun h ↦ Int.emod_eq_zero_of_dvd h⟩
    by_cases hn : (n : ZMod 2) = 0
    · simp [A, hn, hμA, heven_iff.mpr hn]
    · have hdisj : ({0} ∩ {(n : ZMod 2)} : Set (ZMod 2)) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl; exact Ne.symm hn
      simp [A, hdisj, mt heven_iff.mp hn]
  refine ⟨μ, T, A, inferInstance, hprob, hT, hA_meas, hμA,
    (khintchine_recurrence hT hA_meas (by norm_num : (0 : ℝ) < 1 / 4)).1, ?_, ?_⟩
  · simpa using (khintchine_delta_r_star hT hA_meas (by norm_num : (0 : ℝ) < 1 / 4)).1
  · rw [hret_eq]
    intro h2
    obtain ⟨i, j, hij, hev⟩ := h2 (fun k : Fin 2 ↦ (k.1 : ℤ))
      (fun a b h ↦ Fin.ext (Int.ofNat.inj h))
    have hi0 : i = 0 := Fin.ext (by have := j.isLt; omega)
    have hj1 : j = 1 := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst hi0; subst hj1
    simp at hev

end KhintchineWitnesses

end MeasureTheory
