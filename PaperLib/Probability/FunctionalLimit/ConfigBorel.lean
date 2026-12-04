module

public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.UniformSpace.Compact

/-!
# Borel and Cylindrical Measurability of Configuration-Valued Skorokhod Paths

Establishes the coordinatewise càdlàg characterization and the coincidence of the Skorokhod $J_1$
Borel $\sigma$-algebra with the cylindrical $\sigma$-algebra on
`ProbabilityTheory.SkorokhodIcc T (S → Bool)` for any countable site type `S` and horizon `T > 0`,
under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.cantorEmbedConfig`: ternary Cantor embedding of `S → Bool` into `ℝ`
  associated with an injection `e : S ↪ ℕ`.

## Main results

- `PaperLib.ProbabilityTheory.isCadlag_config_iff`: a path `[0, T] → (S → Bool)` is càdlàg for
  the product topology if and only if each site coordinate `[0, T] → Bool` is càdlàg.
- `PaperLib.ProbabilityTheory.continuous_cantorEmbedConfig`,
  `PaperLib.ProbabilityTheory.injective_cantorEmbedConfig`,
  `PaperLib.ProbabilityTheory.isUniformInducing_cantorEmbedConfig`: topological and uniform
  embedding properties of `cantorEmbedConfig`.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.isUniformInducing_map`: postcomposition by a uniformly
  inducing map induces a uniformly inducing pushforward on `SkorokhodIcc`.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.borel_eq_cylindricalMeasurableSpace_config`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.instMeasurableSpace_eq_cylindricalMeasurableSpace_config`
  and `PaperLib.ProbabilityTheory.SkorokhodIcc.measurable_config_of_eval`: equality of the $J_1$
  Borel and cylindrical $\sigma$-algebras on `SkorokhodIcc T (S → Bool)` for countable `S` and
  `T > 0`.

## References

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Chapter 3.
- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985, Chapter I.
-/

public section

open Filter Set MeasureTheory TopologicalSpace ProbabilityTheory
open scoped Topology Uniformity

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Coordinatewise Càdlàg Characterization on Configuration Spaces -/

/-- A configuration-valued path $f : [0, T] \to (S \to \mathrm{Bool})$ is càdlàg for the product
topology if and only if each site coordinate $t \mapsto f(t)(x)$ is càdlàg in $\mathrm{Bool}$. -/
theorem isCadlag_config_iff {S : Type*} {T : ℝ} {f : Set.Icc (0 : ℝ) T → (S → Bool)} :
    IsCadlag f ↔ ∀ x : S, IsCadlag (fun t ↦ f t x) := by
  constructor
  · exact fun hf x ↦ hf.continuous_comp (continuous_apply x)
  · intro h
    refine ⟨fun t ↦ tendsto_pi_nhds.mpr fun x ↦ (h x).isRightContinuous t, fun t ↦ ?_⟩
    choose l hl using fun x : S ↦ (h x).2 t
    exact ⟨l, tendsto_pi_nhds.mpr hl⟩

/-! ### Part 2: Ternary Cantor Embedding of Configuration Spaces -/

/-- Ternary Cantor embedding of `S → Bool` into `ℝ` induced by an injection `e : S ↪ ℕ`, sending
$\eta$ to $\sum_{x \in S} 2 \mathbf{n}(\eta(x)) / 3^{e(x) + 1}$. -/
noncomputable def cantorEmbedConfig {S : Type*} (e : S ↪ ℕ) (η : S → Bool) : ℝ :=
  ∑' x : S, (2 * occInd (η x)) / (3 : ℝ) ^ (e x + 1)

private lemma cantorEmbedConfig_def {S : Type*} (e : S ↪ ℕ) (η : S → Bool) :
    cantorEmbedConfig e η = ∑' x : S, (2 * occInd (η x)) / (3 : ℝ) ^ (e x + 1) :=
  rfl

private lemma summable_two_div_three_pow :
    Summable (fun n : ℕ ↦ (2 : ℝ) / (3 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ ((1 : ℝ) / 3) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (hgeom.mul_left (2 / 3)).congr fun n ↦ ?_
  rw [one_div, inv_pow, pow_succ']; ring

private lemma summable_cantorTerm_bound {S : Type*} (e : S ↪ ℕ) :
    Summable (fun x : S ↦ (2 : ℝ) / (3 : ℝ) ^ (e x + 1)) :=
  summable_two_div_three_pow.comp_injective e.injective

private lemma abs_cantorTerm_le {S : Type*} (e : S ↪ ℕ) (η : S → Bool) (x : S) :
    |(2 * occInd (η x)) / (3 : ℝ) ^ (e x + 1)| ≤ (2 : ℝ) / (3 : ℝ) ^ (e x + 1) := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (e x + 1) := by positivity
  rw [abs_div, abs_of_pos hpos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (occInd_nonneg (η x))]
  exact div_le_div_of_nonneg_right (by linarith [occInd_le_one (η x)]) hpos.le

private lemma summable_cantorTerm {S : Type*} (e : S ↪ ℕ) (η : S → Bool) :
    Summable (fun x : S ↦ (2 * occInd (η x)) / (3 : ℝ) ^ (e x + 1)) :=
  (summable_cantorTerm_bound e).of_norm_bounded fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_cantorTerm_le e η x

/-- The ternary Cantor embedding `cantorEmbedConfig e : (S → Bool) → ℝ` is continuous for the
product topology on `S → Bool`. -/
@[continuity, fun_prop]
theorem continuous_cantorEmbedConfig {S : Type*} (e : S ↪ ℕ) :
    Continuous (cantorEmbedConfig e) := by
  refine continuous_tsum
    (f := fun (x : S) (η : S → Bool) ↦ (2 * occInd (η x)) / (3 : ℝ) ^ (e x + 1))
    (u := fun x : S ↦ (2 : ℝ) / (3 : ℝ) ^ (e x + 1)) ?_ (summable_cantorTerm_bound e) ?_
  · intro x
    have hocc : Continuous occInd := continuous_of_discreteTopology
    exact ((continuous_const.mul (hocc.comp (continuous_apply x))).div_const _)
  · intro x η
    rw [Real.norm_eq_abs]; exact abs_cantorTerm_le e η x

private lemma tsum_tail_two_div_three_pow (m : ℕ) :
    (∑' n : ℕ, if m < n then (2 : ℝ) / (3 : ℝ) ^ (n + 1) else 0) =
      (1 : ℝ) / (3 : ℝ) ^ (m + 1) := by
  let g : ℕ → ℝ := fun n ↦ if m < n then (2 : ℝ) / (3 : ℝ) ^ (n + 1) else 0
  have hg_sum : Summable g :=
    summable_two_div_three_pow.of_nonneg_of_le
      (fun n ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; positivity])
  have hshift := hg_sum.sum_add_tsum_nat_add (m + 1)
  have hfin : ∑ i ∈ Finset.range (m + 1), g i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : ¬ m < i := not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simp [g, hi_le]
  rw [hfin, zero_add] at hshift
  rw [← hshift]
  have hterm : ∀ k : ℕ, g (k + (m + 1)) =
      ((2 : ℝ) / (3 : ℝ) ^ (m + 2)) * ((1 : ℝ) / 3) ^ k := by
    intro k
    have hk : m < k + (m + 1) := by omega
    simp only [g, hk, ↓reduceIte]
    rw [one_div, inv_pow, show k + (m + 1) + 1 = (m + 2) + k by omega, pow_add]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)]
  have hpow : (3 : ℝ) ^ (m + 2) = (3 : ℝ) ^ (m + 1) * 3 := by rw [pow_succ]
  have hne : (3 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  rw [hpow]; field_simp [hne]; ring

/-- The ternary Cantor embedding `cantorEmbedConfig e : (S → Bool) → ℝ` is injective. -/
theorem injective_cantorEmbedConfig {S : Type*} (e : S ↪ ℕ) :
    Function.Injective (cantorEmbedConfig e) := by
  classical
  intro η₁ η₂ heq
  by_contra hne
  have hex : ∃ n : ℕ, ∃ x : S, e x = n ∧ η₁ x ≠ η₂ x := by
    have hdiff : ∃ x : S, η₁ x ≠ η₂ x := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hdiff with ⟨x, hx⟩
    exact ⟨e x, x, rfl, hx⟩
  let m := Nat.find hex
  obtain ⟨x₀, hx₀e, hx₀ne⟩ := Nat.find_spec hex
  let d : S → ℝ := fun x ↦ (2 * occInd (η₁ x) - 2 * occInd (η₂ x)) / (3 : ℝ) ^ (e x + 1)
  have hd_sum : Summable d := by
    have hsub := (summable_cantorTerm e η₁).sub (summable_cantorTerm e η₂)
    exact hsub.congr fun x ↦ by dsimp [d]; ring
  have hsum_zero : ∑' x : S, d x = 0 := by
    have hsub : cantorEmbedConfig e η₁ - cantorEmbedConfig e η₂ = ∑' x : S, d x := by
      rw [cantorEmbedConfig_def, cantorEmbedConfig_def,
        ← (summable_cantorTerm e η₁).tsum_sub (summable_cantorTerm e η₂)]
      refine tsum_congr fun x ↦ ?_
      dsimp [d]; ring
    linarith
  have hsplit : ∑' x : S, d x = d x₀ + ∑' x : S, if x = x₀ then 0 else d x := by
    have h1 := hd_sum.tsum_eq_add_tsum_ite x₀
    simpa [eq_comm] using h1
  let tail : S → ℝ := fun x ↦ if x = x₀ then 0 else d x
  let g : ℕ → ℝ := fun n ↦ if m < n then (2 : ℝ) / (3 : ℝ) ^ (n + 1) else 0
  have hg_sum : Summable g :=
    summable_two_div_three_pow.of_nonneg_of_le
      (fun n ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; positivity])
  have htail_le : ∀ x : S, |tail x| ≤ g (e x) := by
    intro x
    by_cases hx : x = x₀
    · simp only [tail, hx, ↓reduceIte, abs_zero]
      dsimp [g]; split_ifs <;> positivity
    · simp only [tail, hx, ↓reduceIte]
      by_cases hlt : m < e x
      · simp only [g, hlt, ↓reduceIte]
        have hpos : (0 : ℝ) < (3 : ℝ) ^ (e x + 1) := by positivity
        dsimp [d]
        rw [abs_div, abs_of_pos hpos]
        have hnum : |2 * occInd (η₁ x) - 2 * occInd (η₂ x)| ≤ 2 := by
          cases η₁ x <;> cases η₂ x <;> norm_num
        exact div_le_div_of_nonneg_right hnum hpos.le
      · have hex_lt : e x < m := by
          have hle : e x ≤ m := not_lt.mp hlt
          exact lt_of_le_of_ne hle fun h ↦ hx (e.injective (h.trans hx₀e.symm))
        have hmin := Nat.find_min hex hex_lt
        have heqx : η₁ x = η₂ x := by
          by_contra hneq
          exact hmin ⟨x, rfl, hneq⟩
        simp only [d, heqx, sub_self, zero_div, abs_zero]
        simp [g, hlt]
  have htail_sum : Summable tail :=
    (hg_sum.comp_injective e.injective).of_norm_bounded fun x ↦ by
      rw [Real.norm_eq_abs]; exact htail_le x
  have htail_abs_le : |∑' x : S, tail x| ≤ (1 : ℝ) / (3 : ℝ) ^ (m + 1) := by
    calc |∑' x : S, tail x|
        ≤ ∑' x : S, |tail x| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_sum.norm
      _ ≤ ∑' x : S, g (e x) :=
          Summable.tsum_le_tsum htail_le htail_sum.abs (hg_sum.comp_injective e.injective)
      _ ≤ ∑' n : ℕ, g n :=
          tsum_comp_le_tsum_of_inj hg_sum (fun n ↦ by dsimp [g]; split_ifs <;> positivity)
            e.injective
      _ = (1 : ℝ) / (3 : ℝ) ^ (m + 1) := tsum_tail_two_div_three_pow m
  have hdx0_abs : |d x₀| = (2 : ℝ) / (3 : ℝ) ^ (m + 1) := by
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
    dsimp [d]
    rw [hx₀e, abs_div, abs_of_pos hpos]
    have hnum : |2 * occInd (η₁ x₀) - 2 * occInd (η₂ x₀)| = 2 := by
      cases h1 : η₁ x₀ <;> cases h2 : η₂ x₀
      · exact False.elim (hx₀ne (h1.trans h2.symm))
      · norm_num
      · norm_num
      · exact False.elim (hx₀ne (h1.trans h2.symm))
    rw [hnum]
  have hdx0_eq : d x₀ = -(∑' x : S, tail x) := by linarith
  have hge : |d x₀| ≤ (1 : ℝ) / (3 : ℝ) ^ (m + 1) := by
    rw [hdx0_eq, abs_neg]
    exact htail_abs_le
  rw [hdx0_abs] at hge
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
  have h2le1 : (2 : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hge hpos.le
    field_simp [hpos.ne'] at this
    exact this
  linarith

/-- The ternary Cantor embedding `cantorEmbedConfig e : (S → Bool) → ℝ` is uniformly inducing
from the product uniformity on `S → Bool` into `ℝ`. -/
theorem isUniformInducing_cantorEmbedConfig {S : Type*} (e : S ↪ ℕ) :
    IsUniformInducing (cantorEmbedConfig e) := by
  have hce : Topology.IsClosedEmbedding (cantorEmbedConfig e) :=
    (continuous_cantorEmbedConfig e).isClosedEmbedding (injective_cantorEmbedConfig e)
  have hu : (inferInstance : UniformSpace (S → Bool)) =
      UniformSpace.comap (cantorEmbedConfig e) inferInstance := by
    refine unique_uniformity_of_compact (t := inferInstance) rfl ?_
    exact hce.isInducing.eq_induced.symm
  have hunif :
      𝓤 (S → Bool) =
        Filter.comap (fun p : (S → Bool) × (S → Bool) ↦
          (cantorEmbedConfig e p.1, cantorEmbedConfig e p.2)) (𝓤 ℝ) :=
    congrArg (fun u : UniformSpace (S → Bool) ↦ @uniformity (S → Bool) u) hu
  exact ⟨hunif.symm⟩

-- Nontriviality witness: on `Bool`, `cantorEmbedConfig` separates the all-`false` and all-`true`
-- configurations.
example :
    ∃ (e : Bool ↪ ℕ) (η₁ η₂ : Bool → Bool),
      η₁ ≠ η₂ ∧ cantorEmbedConfig e η₁ ≠ cantorEmbedConfig e η₂ := by
  let e : Bool ↪ ℕ :=
    ⟨fun b ↦ if b then 1 else 0, by rintro ⟨⟩ ⟨⟩ h <;> simp at h ⊢⟩
  refine ⟨e, fun _ ↦ false, fun _ ↦ true, ?_, ?_⟩
  · intro h; exact Bool.noConfusion (congrFun h true)
  · intro h; exact Bool.noConfusion (congrFun (injective_cantorEmbedConfig e h) true)

/-! ### Part 3: Uniformly Inducing Pushforward and Borel-Cylindrical Equality on Configurations -/

namespace SkorokhodIcc

open _root_.ProbabilityTheory.SkorokhodIcc

/-- Postcomposition along a uniformly inducing map $g : E \to F$ yields a uniformly inducing
pushforward `SkorokhodIcc.map g : SkorokhodIcc T E → SkorokhodIcc T F`. -/
theorem isUniformInducing_map {T : ℝ} {E F : Type*} [UniformSpace E] [UniformSpace F]
    {g : E → F} (hg : IsUniformInducing g) :
    IsUniformInducing
      (SkorokhodIcc.map g hg.uniformContinuous.continuous :
        SkorokhodIcc T E → SkorokhodIcc T F) := by
  refine ⟨le_antisymm ?_ (uniformContinuous_map hg.uniformContinuous).le_comap⟩
  intro W hW
  rcases uniformity_hasBasis.mem_iff.mp hW with ⟨⟨ε, U⟩, ⟨hε, hU⟩, hsub⟩
  have hU' : U ∈ Filter.comap (fun p : E × E ↦ (g p.1, g p.2)) (𝓤 F) := by
    rwa [hg.comap_uniformity]
  rcases Filter.mem_comap.mp hU' with ⟨V, hV, hVsub⟩
  refine Filter.mem_comap.mpr ⟨skorokhodEntourage T ε V,
    uniformity_hasBasis.mem_of_mem (i := (ε, V)) ⟨hε, hV⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨γ, hγt, hγV⟩
  exact hsub ⟨γ, hγt, fun t ↦ hVsub (hγV t)⟩

private lemma measurable_eval_config_coord {S : Type*} {T : ℝ}
    (t : Set.Icc (0 : ℝ) T) (x : S) :
    Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t x) := by
  let φ : (S → Bool) → ℝ := fun η ↦ occInd (η x)
  have hφ_cont : Continuous φ :=
    (continuous_of_discreteTopology (f := occInd)).comp (continuous_apply x)
  have hφ_unif : UniformContinuous φ :=
    CompactSpace.uniformContinuous_of_continuous hφ_cont
  have hocc_meas : Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ occInd (X t x)) :=
    (measurable_eval t).comp (measurable_map_of_uniformContinuous hφ_unif)
  have hocc_inj : Function.Injective occInd := by
    rintro ⟨⟩ ⟨⟩ h <;> simp at h ⊢
  intro s _
  have hpre : (fun X : SkorokhodIcc T (S → Bool) ↦ X t x) ⁻¹' s =
      (fun X : SkorokhodIcc T (S → Bool) ↦ occInd (X t x)) ⁻¹' (occInd '' s) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun h ↦ ⟨X t x, h, rfl⟩, fun ⟨b, hb, hbe⟩ ↦ hocc_inj hbe ▸ hb⟩
  rw [hpre]
  exact hocc_meas (Set.toFinite (occInd '' s)).measurableSet

/-- For any countable site type `S` and horizon `T > 0`, the Borel $\sigma$-algebra on
`SkorokhodIcc T (S → Bool)` coincides with the cylindrical $\sigma$-algebra generated by
evaluations at times $t \in [0, T]$. -/
theorem borel_eq_cylindricalMeasurableSpace_config {S : Type*} [Countable S]
    {T : ℝ} (hT : 0 < T) :
    borel (SkorokhodIcc T (S → Bool)) =
      SkorokhodIcc.cylindricalMeasurableSpace T (S → Bool) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let e : S ↪ ℕ := ⟨f, hf⟩
  let g : (S → Bool) → ℝ := cantorEmbedConfig e
  have hg_ui : IsUniformInducing g := isUniformInducing_cantorEmbedConfig e
  let m : SkorokhodIcc T (S → Bool) → SkorokhodIcc T ℝ :=
    SkorokhodIcc.map g hg_ui.uniformContinuous.continuous
  have hm_ind : Topology.IsInducing m := (isUniformInducing_map hg_ui).isInducing
  have hg_meas : Measurable g := (continuous_cantorEmbedConfig e).measurable
  refine le_antisymm ?_ ?_
  · have hcomap : borel (SkorokhodIcc T (S → Bool)) =
        MeasurableSpace.comap m (borel (SkorokhodIcc T ℝ)) := by
      have htop := hm_ind.eq_induced
      calc borel (SkorokhodIcc T (S → Bool))
          = @borel (SkorokhodIcc T (S → Bool))
              (TopologicalSpace.induced m inferInstance) := by rw [← htop]
        _ = MeasurableSpace.comap m (borel (SkorokhodIcc T ℝ)) := borel_comap
    rw [hcomap, borel_eq_cylindricalMeasurableSpace hT, cylindricalMeasurableSpace_def,
      MeasurableSpace.comap_iSup]
    refine iSup_le fun t ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp :
        (fun x : SkorokhodIcc T ℝ ↦ x t) ∘ m =
          g ∘ (fun X : SkorokhodIcc T (S → Bool) ↦ X t) :=
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hg_meas.comap_le).trans
      (le_iSup (fun s : Set.Icc (0 : ℝ) T ↦
        MeasurableSpace.comap (fun X : SkorokhodIcc T (S → Bool) ↦ X s) inferInstance) t)
  · rw [cylindricalMeasurableSpace_def]
    refine iSup_le fun t ↦ ?_
    have heval : Measurable (fun X : SkorokhodIcc T (S → Bool) ↦ X t) :=
      measurable_pi_iff.mpr fun x ↦ measurable_eval_config_coord t x
    exact heval.comap_le

/-- The canonical Borel `MeasurableSpace` instance on `SkorokhodIcc T (S → Bool)` equals
`SkorokhodIcc.cylindricalMeasurableSpace T (S → Bool)` for countable `S` and `T > 0`. -/
theorem instMeasurableSpace_eq_cylindricalMeasurableSpace_config {S : Type*} [Countable S]
    {T : ℝ} (hT : 0 < T) :
    (inferInstance : MeasurableSpace (SkorokhodIcc T (S → Bool))) =
      SkorokhodIcc.cylindricalMeasurableSpace T (S → Bool) :=
  borel_eq_cylindricalMeasurableSpace_config hT

/-- Coordinatewise measurability criterion for configuration-valued càdlàg processes: for
countable `S` and `T > 0`, a map `Φ : Ω → SkorokhodIcc T (S → Bool)` is Borel measurable whenever
each site-time evaluation `ω ↦ Φ ω t x` is measurable. -/
theorem measurable_config_of_eval {Ω S : Type*} [MeasurableSpace Ω] [Countable S]
    {T : ℝ} (hT : 0 < T) {Φ : Ω → SkorokhodIcc T (S → Bool)}
    (hΦ : ∀ (t : Set.Icc (0 : ℝ) T) (x : S), Measurable (fun ω ↦ Φ ω t x)) :
    Measurable Φ := by
  have hms :
      (SkorokhodIcc.instMeasurableSpace : MeasurableSpace (SkorokhodIcc T (S → Bool))) =
        SkorokhodIcc.cylindricalMeasurableSpace T (S → Bool) :=
    instMeasurableSpace_eq_cylindricalMeasurableSpace_config hT
  rw [measurable_iff_comap_le, hms, cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact (measurable_pi_iff.mpr (hΦ t)).comap_le

-- Nontriviality witness: for every `T > 0`, `SkorokhodIcc T (Bool → Bool)` contains a
-- non-continuous càdlàg configuration path jumping at `T / 2`.
example {T : ℝ} (hT : 0 < T) :
    ∃ X : SkorokhodIcc T (Bool → Bool), ¬ Continuous X := by
  classical
  let step : Set.Icc (0 : ℝ) T → Bool := fun t ↦ decide (T / 2 ≤ (t : ℝ))
  have hstep : IsCadlag step := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change Tendsto step (𝓝[>] t) (𝓝 (step t))
      dsimp only [step]
      by_cases ht : T / 2 ≤ (t : ℝ)
      · simp only [ht, decide_true]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hts : T / 2 ≤ (s : ℝ) := ht.trans (show (t : ℝ) < (s : ℝ) from hs).le
        simp [hts]
      · simp only [ht, decide_false]
        have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | (s : ℝ) < T / 2} :=
          isOpen_lt continuous_subtype_val continuous_const
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (not_le.mp ht))] with s hs
        have hns : ¬ T / 2 ≤ (s : ℝ) := not_le.mpr hs
        simp [hns]
    · by_cases ht : T / 2 < (t : ℝ)
      · have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | T / 2 < (s : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        refine ⟨true, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with s hs
        simp [step, hs.le]
      · refine ⟨false, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hns : ¬ T / 2 ≤ (s : ℝ) :=
          not_le.mpr ((show (s : ℝ) < (t : ℝ) from hs).trans_le (not_lt.mp ht))
        simp [step, hns]
  let f : Set.Icc (0 : ℝ) T → (Bool → Bool) := fun t _ ↦ step t
  have hf : IsCadlag f := isCadlag_config_iff.mpr fun _ ↦ hstep
  refine ⟨⟨f, hf⟩, fun hcont ↦ ?_⟩
  have hstep_cont : Continuous step := (continuous_apply true).comp hcont
  let t₀ : Set.Icc (0 : ℝ) T := ⟨T / 2, by linarith, by linarith⟩
  have hmem : step ⁻¹' {true} ∈ 𝓝 t₀ :=
    hstep_cont.continuousAt.preimage_mem_nhds (by simp [step, t₀])
  rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
  have hpos : 0 < min (δ / 2) (T / 4) := lt_min (half_pos hδ) (by linarith)
  let s : Set.Icc (0 : ℝ) T :=
    ⟨T / 2 - min (δ / 2) (T / 4), ⟨by linarith [min_le_right (δ / 2) (T / 4)], by linarith⟩⟩
  have hs_ball : s ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball]
    change |(s : ℝ) - T / 2| < δ
    rw [show (s : ℝ) - T / 2 = -min (δ / 2) (T / 4) by simp [s], abs_neg, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hs_true : step s = true := hball hs_ball
  have hs_false : step s = false := by
    have hns : ¬ T / 2 ≤ (s : ℝ) := not_le.mpr (sub_lt_self (T / 2) hpos)
    simp [step, hns]
  rw [hs_true] at hs_false
  exact Bool.noConfusion hs_false

end SkorokhodIcc

end PaperLib.ProbabilityTheory
