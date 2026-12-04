module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.TrajectorySpace
public import PaperLib.MeasureTheory.Geometric.MetricCurrent.CurveCurrent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Borel Kuratowski Inversion, Truncated McShane Approximation, and Clamped Arc-Length Curves

For a nonempty complete separable metric space $E$, this module establishes:
1. global injectivity of `PaperLib.MeasureTheory.kuratowskiSeq` and existence of a Borel measurable
   left-inverse on a tight compact exhaustion of any finite Borel measure on $E$;
2. truncated McShane approximations `PaperLib.MeasureTheory.mcShaneFin` on `Fin d → ℝ` converging
   pointwise and uniformly on compact sets along `PaperLib.MeasureTheory.kuratowskiFin`;
3. arc-length clamped curve constructors and uniform-grid variation bounds for $1$-Lipschitz
   trajectories in $E$.

## Main definitions

- `PaperLib.MeasureTheory.mcShaneFin`: truncated bounded-Lipschitz McShane extension along finite
  Kuratowski projections.
- `PaperLib.MeasureTheory.mkClampedArcCurve`: clamped arc-length curve constructor from a
  $1$-Lipschitz trajectory achieving full variation on $[0, L]$.

## Main results

- `PaperLib.MeasureTheory.kuratowskiSeq_injective`,
  `PaperLib.MeasureTheory.exists_compactExhaustion_invKuratowski`: global injectivity and Borel
  left-inverse of the Kuratowski map on a tight compact exhaustion.
- `PaperLib.MeasureTheory.isBoundedLip_mcShaneFin`,
  `PaperLib.MeasureTheory.tendsto_mcShaneFin_kuratowskiFin`,
  `PaperLib.MeasureTheory.tendstoUniformlyOn_mcShaneFin_of_isCompact`: Lipschitz/sup-norm bounds
  and pointwise/compact-uniform convergence of truncated McShane extensions.
- `PaperLib.MeasureTheory.eVariationOn_Icc_le_of_oneLip`,
  `PaperLib.MeasureTheory.sum_abs_rs_le_toReal_eVariationOn`,
  `PaperLib.MeasureTheory.measurable_rs_of_measurable_curve`: variation bounds and measurability of
  Riemann–Stieltjes pairings along $1$-Lipschitz curves.

## References

- E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. **40** (1934),
  837–842, <https://doi.org/10.1090/s0002-9904-1934-05978-0>.
- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390,
  <https://doi.org/10.1016/j.jfa.2012.08.009>.
- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, <https://doi.org/10.1007/978-1-4612-4190-4>.
-/

universe u

namespace PaperLib.MeasureTheory

public section

open Filter Set
open _root_.MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Borel left-inverse of the Kuratowski map on a compact exhaustion -/

/-- Global injectivity of the centered Kuratowski coordinate sequence map on a separable metric
space. -/
theorem kuratowskiSeq_injective (E : Type u) [MetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] :
    Function.Injective (kuratowskiSeq E) := fun x y hxy ↦
  dist_le_zero.mp <| (dist_le_iff_forall_abs_kuratowskiCoord_sub_le E x y).mpr fun k ↦ by
    have hk := congrFun hxy k
    rw [kuratowskiSeq_apply, kuratowskiSeq_apply] at hk
    simp [hk]

private lemma measurable_dite_subtype {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Set X} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {f : A → Y} (hf : Measurable f)
    {g : X → Y} (hg : Measurable g) :
    Measurable (fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else g x) := by
  intro B hB
  have heq : (fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else g x) ⁻¹' B =
      ((Subtype.val : A → X) '' (f ⁻¹' B)) ∪ (Aᶜ ∩ g ⁻¹' B) := by
    ext x
    by_cases hx : x ∈ A
    · simp only [mem_preimage, hx, ↓reduceDIte, mem_union, mem_image, Subtype.exists,
        mem_inter_iff, mem_compl_iff, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ ⟨x, hx, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ heq ▸ h⟩
    · simp only [mem_preimage, hx, ↓reduceDIte, mem_union, mem_image, Subtype.exists,
        mem_inter_iff, mem_compl_iff, not_false_eq_true, true_and]
      exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, hx', _, heq⟩ ↦ (hx (heq ▸ hx')).elim) id⟩
  rw [heq]
  exact (MeasurableSet.subtype_image hA (hf hB)).union (hA.compl.inter (hg hB))

private noncomputable def approxInvAux {E : Type u} (S : ℕ → Set (ℕ → ℝ))
    [∀ r, DecidablePred (· ∈ S r)] (invStage : ∀ r : ℕ, S r → E) (x₀ : E) :
    ℕ → (ℕ → ℝ) → E
  | 0, z => if hz : z ∈ S 0 then invStage 0 ⟨z, hz⟩ else x₀
  | n + 1, z =>
      if hz : z ∈ S (n + 1) then invStage (n + 1) ⟨z, hz⟩ else approxInvAux S invStage x₀ n z

/-- Tight compact exhaustion and Borel left-inverse of `kuratowskiSeq` on a Polish metric space. -/
theorem exists_compactExhaustion_invKuratowski
    {E : Type u} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E]
    (μ_star : Measure E) [IsFiniteMeasure μ_star] :
    ∃ (K : ℕ → Set E) (invIota : (ℕ → ℝ) → E),
      (∀ r, IsCompact (K r)) ∧
      (∀ r, (K r).Nonempty) ∧
      Monotone K ∧
      (∀ r, μ_star (K r)ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ (r + 1)) ∧
      Measurable invIota ∧
      (∀ z ∈ ⋃ r : ℕ, kuratowskiSeq E '' K r, kuratowskiSeq E (invIota z) = z) := by
  classical
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have htight := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := μ_star))
  have hex0 : ∀ r : ℕ, ∃ C : Set E, IsCompact C ∧ μ_star Cᶜ ≤ (1 / 2 : ℝ≥0∞) ^ (r + 1) :=
    fun r ↦ by
      have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (r + 1) :=
        ENNReal.pow_pos (by simp) (r + 1)
      obtain ⟨C, hC_comp, hC_le⟩ := htight _ hpos
      exact ⟨C, hC_comp, hC_le μ_star rfl⟩
  let x₀ : E := TopologicalSpace.denseSeq E 0
  let K : ℕ → Set E := fun r ↦ insert x₀ (⋃ j ∈ Finset.range (r + 1), (hex0 j).choose)
  have hK_comp : ∀ r, IsCompact (K r) := fun r ↦
    ((Finset.range (r + 1)).isCompact_biUnion fun j _ ↦ (hex0 j).choose_spec.1).insert x₀
  have hK_ne : ∀ r, (K r).Nonempty := fun r ↦ ⟨x₀, mem_insert x₀ _⟩
  have hK_mono : Monotone K := fun r₁ r₂ hr x hx ↦ by
    rcases mem_insert_iff.mp hx with rfl | hx_un
    · exact mem_insert x₀ _
    · apply mem_insert_of_mem
      rcases mem_iUnion₂.mp hx_un with ⟨j, hj, hxj⟩
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr
        ((Finset.mem_range.mp hj).trans_le (Nat.add_le_add_right hr 1)), hxj⟩
  have hK_compl : ∀ r, μ_star (K r)ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ (r + 1) := fun r ↦ by
    have hsub : (hex0 r).choose ⊆ K r := fun x hx ↦
      mem_insert_of_mem x₀ (mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_self r), hx⟩)
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hex0 r).choose_spec.2
  let S : ℕ → Set (ℕ → ℝ) := fun r ↦ kuratowskiSeq E '' K r
  have hS_comp : ∀ r, IsCompact (S r) :=
    fun r ↦ (hK_comp r).image (continuous_kuratowskiSeq E)
  have hS_meas : ∀ r, MeasurableSet (S r) := fun r ↦ (hS_comp r).isClosed.measurableSet
  have hinj := kuratowskiSeq_injective E
  let invStage : ∀ r : ℕ, S r → E := fun r ↦
    have : CompactSpace (K r) := isCompact_iff_compactSpace.mp (hK_comp r)
    let e_r : K r ≃ S r := Equiv.Set.image (kuratowskiSeq E) (K r) hinj
    let he_cont : Continuous e_r :=
      Continuous.subtype_mk ((continuous_kuratowskiSeq E).comp continuous_subtype_val) _
    Subtype.val ∘ (he_cont.homeoOfEquivCompactToT2).symm
  have hinvStage_cont : ∀ r, Continuous (invStage r) := fun r ↦ by
    dsimp only [invStage]
    exact continuous_subtype_val.comp (Homeomorph.continuous_symm _)
  have hinvStage_spec : ∀ (r : ℕ) (z : S r), kuratowskiSeq E (invStage r z) = z.1 :=
    fun r z ↦ by
      have : CompactSpace (K r) := isCompact_iff_compactSpace.mp (hK_comp r)
      let e_r : K r ≃ S r := Equiv.Set.image (kuratowskiSeq E) (K r) hinj
      let he_cont : Continuous e_r :=
        Continuous.subtype_mk ((continuous_kuratowskiSeq E).comp continuous_subtype_val) _
      have hz := (he_cont.homeoOfEquivCompactToT2).apply_symm_apply z
      exact congrArg Subtype.val hz
  let approxInv : ℕ → (ℕ → ℝ) → E := approxInvAux S invStage x₀
  have happrox_meas : ∀ n, Measurable (approxInv n) := by
    intro n
    induction n with
    | zero =>
      exact measurable_dite_subtype (hS_meas 0) (hinvStage_cont 0).measurable measurable_const
    | succ n ih =>
      exact measurable_dite_subtype (hS_meas (n + 1)) (hinvStage_cont (n + 1)).measurable ih
  let invIota : (ℕ → ℝ) → E := fun z ↦
    if h : ∃ r : ℕ, z ∈ S r then invStage h.choose ⟨z, h.choose_spec⟩ else x₀
  have happrox_tend : ∀ z : ℕ → ℝ, Tendsto (fun n ↦ approxInv n z) atTop (𝓝 (invIota z)) :=
    fun z ↦ by
      by_cases hex : ∃ r : ℕ, z ∈ S r
      · let r₀ : ℕ := hex.choose
        have hr₀ : z ∈ S r₀ := hex.choose_spec
        have h_eq : ∀ n ≥ r₀, approxInv n z = invIota z := fun n hn ↦ by
          have hz_n : z ∈ S n := image_mono (hK_mono hn) hr₀
          have hstep : approxInv n z = invStage n ⟨z, hz_n⟩ := by
            cases n with
            | zero => simp only [approxInv, approxInvAux, hz_n, ↓reduceDIte]
            | succ m => simp only [approxInv, approxInvAux, hz_n, ↓reduceDIte]
          rw [hstep]
          have hinv_eq : invIota z = invStage r₀ ⟨z, hr₀⟩ := by
            simp only [invIota, hex, ↓reduceDIte, r₀]
          rw [hinv_eq]
          apply hinj
          rw [hinvStage_spec n ⟨z, hz_n⟩, hinvStage_spec r₀ ⟨z, hr₀⟩]
        exact tendsto_atTop_of_eventually_const h_eq
      · have h_eq : ∀ n : ℕ, approxInv n z = x₀ := by
          intro n
          induction n with
          | zero =>
            have hz0 : z ∉ S 0 := fun h0 ↦ hex ⟨0, h0⟩
            simp only [approxInv, approxInvAux, hz0, ↓reduceDIte]
          | succ m ih =>
            have hzm : z ∉ S (m + 1) := fun hm ↦ hex ⟨m + 1, hm⟩
            simp only [approxInv, approxInvAux, hzm, ↓reduceDIte]
            exact ih
        have hinv0 : invIota z = x₀ := by simp only [invIota, hex, ↓reduceDIte]
        rw [hinv0]
        exact tendsto_const_nhds.congr fun n ↦ (h_eq n).symm
  have hinv_meas : Measurable invIota :=
    measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr happrox_tend)
  refine ⟨K, invIota, hK_comp, hK_ne, hK_mono, hK_compl, hinv_meas, fun z hz ↦ ?_⟩
  have hex : ∃ r : ℕ, z ∈ S r := mem_iUnion.mp hz
  have hinv_eq : invIota z = invStage hex.choose ⟨z, hex.choose_spec⟩ := by
    simp only [invIota, hex, ↓reduceDIte]
  rw [hinv_eq]
  exact hinvStage_spec hex.choose ⟨z, hex.choose_spec⟩

/-! ### Truncated McShane approximation along Kuratowski projections -/

private lemma finset_inf'_sub_le {α Y : Type*} [PseudoMetricSpace Y]
    {s : Finset α} (hs : s.Nonempty) {b : α → Y → ℝ} {L : ℝ}
    (hb : ∀ i ∈ s, ∀ u v : Y, |b i u - b i v| ≤ L * dist u v) (u v : Y) :
    s.inf' hs (fun i ↦ b i u) - s.inf' hs (fun i ↦ b i v) ≤ L * dist u v := by
  suffices h : s.inf' hs (fun i ↦ b i u) - L * dist u v ≤ s.inf' hs (fun i ↦ b i v) by linarith
  rw [Finset.le_inf'_iff]
  intro i hi
  have h1 : s.inf' hs (fun j ↦ b j u) ≤ b i u := Finset.inf'_le (fun j ↦ b j u) hi
  have h2 : b i u - b i v ≤ L * dist u v := (le_abs_self _).trans (hb i hi u v)
  linarith

private lemma abs_finset_inf'_sub_le {α Y : Type*} [PseudoMetricSpace Y]
    {s : Finset α} (hs : s.Nonempty) {b : α → Y → ℝ} {L : ℝ}
    (hb : ∀ i ∈ s, ∀ u v : Y, |b i u - b i v| ≤ L * dist u v) (u v : Y) :
    |s.inf' hs (fun i ↦ b i u) - s.inf' hs (fun i ↦ b i v)| ≤ L * dist u v := by
  rw [abs_sub_le_iff]
  refine ⟨finset_inf'_sub_le hs hb u v, ?_⟩
  rw [dist_comm]
  exact finset_inf'_sub_le hs hb v u

private lemma finUniv_nonempty {d : ℕ} (hd : 0 < d) :
    (Finset.univ : Finset (Fin d)).Nonempty :=
  ⟨⟨0, hd⟩, Finset.mem_univ _⟩

/-- Truncated McShane extension $\Phi_d : (\mathrm{Fin}\,d \to \mathbb{R}) \to \mathbb{R}$ of a
bounded Lipschitz function $f : E \to \mathbb{R}$ from the first $d$ dense points of $E$. -/
noncomputable def mcShaneFin (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) (hd : 0 < d)
    (f : E → ℝ) (u : Fin d → ℝ) : ℝ :=
  max (-supNorm f) (min (supNorm f)
    (Finset.univ.inf' (finUniv_nonempty hd) fun i : Fin d ↦
      f (TopologicalSpace.denseSeq E i.val) +
        lipConst f * dist u (kuratowskiFin E d (TopologicalSpace.denseSeq E i.val))))

private lemma mcShaneFin_eq (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) (hd : 0 < d)
    (f : E → ℝ) (u : Fin d → ℝ) :
    mcShaneFin E d hd f u = max (-supNorm f) (min (supNorm f)
      (Finset.univ.inf' (finUniv_nonempty hd) fun i : Fin d ↦
        f (TopologicalSpace.denseSeq E i.val) +
          lipConst f * dist u (kuratowskiFin E d (TopologicalSpace.denseSeq E i.val)))) := rfl

/-- `mcShaneFin` preserves boundedness, Lipschitz constant, and nonnegativity. -/
theorem isBoundedLip_mcShaneFin (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) (hd : 0 < d) (f : E → ℝ) :
    IsBoundedLip (mcShaneFin E d hd f) ∧
      lipConst (mcShaneFin E d hd f) ≤ lipConst f ∧
      supNorm (mcShaneFin E d hd f) ≤ supNorm f ∧
      ((∀ x, 0 ≤ f x) → ∀ u, 0 ≤ mcShaneFin E d hd f u) := by
  let raw : (Fin d → ℝ) → ℝ := fun u ↦
    Finset.univ.inf' (finUniv_nonempty hd) fun i : Fin d ↦
      f (TopologicalSpace.denseSeq E i.val) +
        lipConst f * dist u (kuratowskiFin E d (TopologicalSpace.denseSeq E i.val))
  have hraw_lip : ∀ u v : Fin d → ℝ, |raw u - raw v| ≤ lipConst f * dist u v :=
    fun u v ↦ abs_finset_inf'_sub_le (finUniv_nonempty hd)
      (b := fun i x ↦ f (TopologicalSpace.denseSeq E i.val) +
        lipConst f * dist x (kuratowskiFin E d (TopologicalSpace.denseSeq E i.val)))
      (fun i _ x y ↦ by
        rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (lipConst_nonneg f)]
        exact mul_le_mul_of_nonneg_left
          (abs_dist_sub_le x y (kuratowskiFin E d (TopologicalSpace.denseSeq E i.val)))
          (lipConst_nonneg f)) u v
  have hmc_lip : ∀ u v : Fin d → ℝ,
      |mcShaneFin E d hd f u - mcShaneFin E d hd f v| ≤ lipConst f * dist u v := fun u v ↦ by
    rw [mcShaneFin_eq, mcShaneFin_eq]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact hraw_lip u v
  have hmc_sup : ∀ u : Fin d → ℝ, |mcShaneFin E d hd f u| ≤ supNorm f := fun u ↦ by
    rw [mcShaneFin_eq, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self (supNorm_nonneg f)) (min_le_left _ _)⟩
  refine ⟨⟨⟨lipConst f, lipConst_nonneg f, hmc_lip⟩, supNorm f, supNorm_nonneg f, hmc_sup⟩,
    lipConst_le (lipConst_nonneg f) hmc_lip,
    supNorm_le (supNorm_nonneg f) hmc_sup, fun hf_nn u ↦ ?_⟩
  rw [mcShaneFin_eq]
  refine le_max_of_le_right (le_min (supNorm_nonneg f) ?_)
  rw [Finset.le_inf'_iff]
  intro i _
  exact add_nonneg (hf_nn _) (mul_nonneg (lipConst_nonneg f) dist_nonneg)

private lemma le_mcShaneFin_kuratowskiFin (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) (hd : 0 < d)
    {f : E → ℝ} (hf : IsBoundedLip f) (x : E) :
    f x ≤ mcShaneFin E d hd f (kuratowskiFin E d x) := by
  rw [mcShaneFin_eq]
  have hfx_abs := abs_le.mp (hf.abs_le_supNorm x)
  refine le_max_of_le_right (le_min hfx_abs.2 ?_)
  rw [Finset.le_inf'_iff]
  intro i _
  rw [dist_kuratowskiFin_denseSeq E d i x]
  have hsub := abs_sub_le_lipConst_mul_dist hf.isLip x (TopologicalSpace.denseSeq E i.val)
  linarith [le_abs_self (f x - f (TopologicalSpace.denseSeq E i.val))]

/-- Pointwise convergence of `mcShaneFin` along `kuratowskiFin` to $f$ on $E$. -/
theorem tendsto_mcShaneFin_kuratowskiFin (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E]
    {f : E → ℝ} (hf : IsBoundedLip f) (x : E) :
    Tendsto (fun n : ℕ ↦ mcShaneFin E (n + 1) (Nat.succ_pos n) f (kuratowskiFin E (n + 1) x))
      atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL1 : 0 < 2 * (lipConst f + 1) := by have := lipConst_nonneg f; positivity
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E) x
    (ε / (2 * (lipConst f + 1))) (div_pos hε hL1)
  refine ⟨k, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hlow := le_mcShaneFin_kuratowskiFin E (n + 1) (Nat.succ_pos n) hf x
  let ik : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hn⟩
  have hraw_le :
      (Finset.univ.inf' (finUniv_nonempty (Nat.succ_pos n)) fun i : Fin (n + 1) ↦
        f (TopologicalSpace.denseSeq E i.val) +
          lipConst f * dist (kuratowskiFin E (n + 1) x)
            (kuratowskiFin E (n + 1) (TopologicalSpace.denseSeq E i.val))) ≤
        f (TopologicalSpace.denseSeq E k) +
          lipConst f * dist x (TopologicalSpace.denseSeq E k) := by
    refine (Finset.inf'_le _ (Finset.mem_univ ik)).trans_eq ?_
    dsimp only [ik]
    rw [dist_kuratowskiFin_denseSeq E (n + 1) ⟨k, Nat.lt_succ_of_le hn⟩ x]
  have hdiff_zk : f (TopologicalSpace.denseSeq E k) - f x ≤
      lipConst f * dist x (TopologicalSpace.denseSeq E k) := by
    rw [dist_comm]
    exact (le_abs_self _).trans
      (abs_sub_le_lipConst_mul_dist hf.isLip (TopologicalSpace.denseSeq E k) x)
  have h2L : 2 * lipConst f * dist x (TopologicalSpace.denseSeq E k) < ε := by
    have hlt_mul : dist x (TopologicalSpace.denseSeq E k) * (2 * (lipConst f + 1)) < ε :=
      (lt_div_iff₀ hL1).mp hk
    have : 2 * lipConst f * dist x (TopologicalSpace.denseSeq E k) ≤
        dist x (TopologicalSpace.denseSeq E k) * (2 * (lipConst f + 1)) := by
      nlinarith [lipConst_nonneg f, (dist_nonneg : 0 ≤ dist x (TopologicalSpace.denseSeq E k))]
    linarith
  have hfx_abs := abs_le.mp (hf.abs_le_supNorm x)
  have hup : mcShaneFin E (n + 1) (Nat.succ_pos n) f (kuratowskiFin E (n + 1) x) < f x + ε := by
    rw [mcShaneFin_eq]
    refine max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) ?_)
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- Uniform convergence of `mcShaneFin` along `kuratowskiFin` on compact subsets of $E$. -/
theorem tendstoUniformlyOn_mcShaneFin_of_isCompact
    {E : Type u} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E]
    {f : E → ℝ} (hf : IsBoundedLip f) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun x : E ↦ mcShaneFin E (n + 1) (Nat.succ_pos n) f (kuratowskiFin E (n + 1) x))
      f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L1 : ℝ := lipConst f + 1
  have hL1 : 0 < L1 := by dsimp [L1]; have := lipConst_nonneg f; positivity
  let δ : ℝ := ε / (3 * L1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨pts, hcover⟩ := hK.elim_finite_subcover (fun y : E ↦ Metric.ball y δ)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  have hev_pts : ∀ᶠ n : ℕ in atTop, ∀ y ∈ pts,
      |mcShaneFin E (n + 1) (Nat.succ_pos n) f (kuratowskiFin E (n + 1) y) - f y| < ε / 3 := by
    rw [Finset.eventually_all]
    intro y _
    have ht := tendsto_mcShaneFin_kuratowskiFin E hf y
    filter_upwards [Metric.tendsto_nhds.mp ht (ε / 3) (by positivity)] with n hn
    rwa [Real.dist_eq] at hn
  filter_upwards [hev_pts] with n hn x hxK
  obtain ⟨y, hy_in, hx_ball⟩ := mem_iUnion₂.mp (hcover hxK)
  rw [Metric.mem_ball] at hx_ball
  let Φ_n : E → ℝ :=
    fun z ↦ mcShaneFin E (n + 1) (Nat.succ_pos n) f (kuratowskiFin E (n + 1) z)
  have hΦ_lip : ∀ z₁ z₂ : E, |Φ_n z₁ - Φ_n z₂| ≤ lipConst f * dist z₁ z₂ := fun z₁ z₂ ↦ by
    have hmc := isBoundedLip_mcShaneFin E (n + 1) (Nat.succ_pos n) f
    exact ((abs_sub_le_lipConst_mul_dist hmc.1.isLip _ _).trans
      (mul_le_mul_of_nonneg_left (dist_kuratowskiFin_le E (n + 1) z₁ z₂)
        (lipConst_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hmc.2.1 dist_nonneg)
  have h1 := hΦ_lip x y
  have h2 := hn y hy_in
  have h3 := abs_sub_le_lipConst_mul_dist hf.isLip y x
  rw [dist_comm y x] at h3
  have hlip_lt : lipConst f * dist x y < ε / 3 := by
    have hle : lipConst f * dist x y ≤ L1 * dist x y := by
      dsimp [L1]; nlinarith [(dist_nonneg : 0 ≤ dist x y)]
    have hlt_δ : L1 * dist x y < L1 * δ := mul_lt_mul_of_pos_left hx_ball hL1
    have hδ_eq : L1 * δ = ε / 3 := by dsimp [δ]; field_simp [hL1.ne']
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  have htri : |Φ_n x - f x| ≤ |Φ_n x - Φ_n y| + |Φ_n y - f y| + |f y - f x| := by
    rw [show Φ_n x - f x = ((Φ_n x - Φ_n y) + (Φ_n y - f y)) + (f y - f x) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-! ### Clamped arc-length curves and variation bounds on $1$-Lipschitz trajectories -/

/-- The variation of a $1$-Lipschitz curve $c : \mathbb{R} \to E$ on $[a, b]$ is at most
`ENNReal.ofReal (b - a)`. -/
lemma eVariationOn_Icc_le_of_oneLip {E : Type u} [PseudoMetricSpace E]
    {c : ℝ → E} (hc : ∀ s t : ℝ, dist (c s) (c t) ≤ |s - t|) (a b : ℝ) :
    eVariationOn c (Icc a b) ≤ ENNReal.ofReal (b - a) := by
  refine iSup_le fun ⟨n, ⟨u, hm, hmem⟩⟩ ↦ ?_
  have hstep : ∀ i ∈ Finset.range n,
      edist (c (u (i + 1))) (c (u i)) ≤ ENNReal.ofReal (u (i + 1) - u i) := fun i _ ↦ by
    have h := hc (u (i + 1)) (u i)
    rw [abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))] at h
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal h
  calc ∑ i ∈ Finset.range n, edist (c (u (i + 1))) (c (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) := Finset.sum_le_sum hstep
    _ = ENNReal.ofReal (u n - u 0) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hm (Nat.le_succ i)),
          Finset.sum_range_sub (fun k ↦ u k) n]
    _ ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal (by linarith [(hmem n).2, (hmem 0).1])

private lemma toReal_eVariationOn_Icc_eq_of_full
    {E : Type u} [PseudoMetricSpace E]
    {c : ℝ → E} (hc : ∀ s t : ℝ, dist (c s) (c t) ≤ |s - t|)
    {L : ℝ} (hfull : (eVariationOn c (Icc 0 L)).toReal = L)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    (eVariationOn c (Icc 0 t)).toReal = t := by
  have h1 := eVariationOn_Icc_le_of_oneLip hc 0 t
  have h2 := eVariationOn_Icc_le_of_oneLip hc t L
  rw [sub_zero] at h1
  have h1_top : eVariationOn c (Icc 0 t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have h2_top : eVariationOn c (Icc t L) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have hadd_enn : eVariationOn c (Icc 0 t) + eVariationOn c (Icc t L) =
      eVariationOn c (Icc 0 L) := by
    simpa [univ_inter] using eVariationOn.Icc_add_Icc c (s := univ) ht.1 ht.2 (mem_univ t)
  have hadd_real : (eVariationOn c (Icc 0 t)).toReal + (eVariationOn c (Icc t L)).toReal = L := by
    rw [← ENNReal.toReal_add h1_top h2_top, hadd_enn, hfull]
  have h1_r : (eVariationOn c (Icc 0 t)).toReal ≤ t :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal ht.1)
  have h2_r : (eVariationOn c (Icc t L)).toReal ≤ L - t :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2))
  linarith

/-- Clamps a $1$-Lipschitz trajectory $c : \mathbb{R} \to E$ achieving full variation $L$ on
$[0, L]$ into an `ArcLengthCurve E` of length $L$. -/
noncomputable def mkClampedArcCurve {E : Type u} [PseudoMetricSpace E]
    (c : ℝ → E) (hc : ∀ s t : ℝ, dist (c s) (c t) ≤ |s - t|)
    (L : ℝ) (hL : 0 ≤ L) (hfull : (eVariationOn c (Icc 0 L)).toReal = L) :
    ArcLengthCurve E where
  length := L
  length_nonneg := hL
  toFun t := c (max 0 (min t L))
  toFun_of_le_zero t ht := by
    rw [min_eq_left (ht.trans hL), max_eq_left ht, min_eq_left hL, max_eq_right le_rfl]
  toFun_of_length_le t ht := by
    rw [min_eq_right ht, max_eq_right hL, min_eq_right le_rfl, max_eq_right hL]
  bvo := by
    have hlip : LipschitzOnWith 1 (fun t ↦ c (max 0 (min t L))) (Icc 0 L) :=
      LipschitzOnWith.of_dist_le_mul fun s _ t _ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        refine (hc _ _).trans ?_
        refine (abs_max_sub_max_le_max 0 (min s L) 0 (min t L)).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
        exact (abs_min_sub_min_le_max s L t L).trans
          (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
    simpa [inter_self] using hlip.locallyBoundedVariationOn 0 L ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩
  arcLength_Icc t ht := by
    have heqOn : Set.EqOn (fun s ↦ c (max 0 (min s L))) c (Icc 0 t) := fun s hs ↦ by
      dsimp only
      rw [min_eq_left (hs.2.trans ht.2), max_eq_right hs.1]
    rw [eVariationOn.eq_of_eqOn heqOn]
    exact toReal_eVariationOn_Icc_eq_of_full hc hfull ht

@[simp]
lemma mkClampedArcCurve_length {E : Type u} [PseudoMetricSpace E]
    (c : ℝ → E) (hc : ∀ s t : ℝ, dist (c s) (c t) ≤ |s - t|)
    (L : ℝ) (hL : 0 ≤ L) (hfull : (eVariationOn c (Icc 0 L)).toReal = L) :
    (mkClampedArcCurve c hc L hL hfull).length = L := by rfl

@[simp]
lemma mkClampedArcCurve_apply {E : Type u} [PseudoMetricSpace E]
    (c : ℝ → E) (hc : ∀ s t : ℝ, dist (c s) (c t) ≤ |s - t|)
    (L : ℝ) (hL : 0 ≤ L) (hfull : (eVariationOn c (Icc 0 L)).toReal = L) (t : ℝ) :
    mkClampedArcCurve c hc L hL hfull t = c (max 0 (min t L)) := by rfl

/-- Any finite mass-admissible Riemann-Stieltjes sum along a $1$-Lipschitz curve $c$ on $[0, L]$ is
bounded by the variation `(eVariationOn c (Icc 0 L)).toReal`. -/
theorem sum_abs_rs_le_toReal_eVariationOn
    {E : Type u} [PseudoMetricSpace E]
    {c : ℝ → E} (hc : ∀ s t : ℝ, dist (c s) (c t) ≤ |s - t|)
    {L : ℝ} (hL : 0 ≤ L) {ω : ℕ → MetricForm1 E} (hω : IsAdmissibleMassSeq ω) (N : ℕ) :
    ∑ p ∈ Finset.range N,
      |riemannStieltjesIntegral (fun t ↦ (ω p).f (c t)) (fun t ↦ (ω p).π (c t)) 0 L| ≤
      (eVariationOn c (Icc 0 L)).toReal := by
  have hvar_top : eVariationOn c (Icc 0 L) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (by simpa using eVariationOn_Icc_le_of_oneLip hc 0 L)
  let C_err : ℝ := ∑ p ∈ Finset.range N, lipConst (ω p).f * L ^ 2
  have h_bound_m : ∀ m : ℕ,
      ∑ p ∈ Finset.range N,
        |riemannStieltjesIntegral (fun t ↦ (ω p).f (c t)) (fun t ↦ (ω p).π (c t)) 0 L| ≤
        (eVariationOn c (Icc 0 L)).toReal + C_err * (1 / ((m : ℝ) + 1)) := fun m ↦ by
    let M : ℕ := m + 1
    have hM_pos : 0 < M := Nat.succ_pos m
    let grid : ℕ → ℝ := uniformGridPt 0 L M
    have hgrid_mono : Monotone grid := monotone_uniformGridPt hL M
    have hgrid_mem : ∀ j ≤ M, grid j ∈ Icc 0 L := fun j hj ↦ uniformGridPt_mem_Icc hL hM_pos hj
    let leftSum : ℕ → ℝ := fun p ↦
      ∑ j ∈ Finset.range M,
        (ω p).f (c (grid j)) * ((ω p).π (c (grid (j + 1))) - (ω p).π (c (grid j)))
    have hdiff_p : ∀ p ∈ Finset.range N,
        |riemannStieltjesIntegral (fun t ↦ (ω p).f (c t)) (fun t ↦ (ω p).π (c t)) 0 L| ≤
          |leftSum p| + lipConst (ω p).f * L ^ 2 / ((m : ℝ) + 1) := fun p _ ↦ by
      have hrs := abs_riemannStieltjesIntegral_sub_sum_le hL hM_pos
        (L_F := lipConst (ω p).f) (K := 1)
        (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist (ω p).hf.isLip _ _).trans
          (mul_le_mul_of_nonneg_left (hc s t) (lipConst_nonneg _)))
        (fun s _ t _ ↦ ((abs_sub_le_lipConst_mul_dist (ω p).hπ _ _).trans
          (mul_le_mul_of_nonneg_left (hc s t) (lipConst_nonneg _))).trans
          (mul_le_mul_of_nonneg_right (hω.1 p) (abs_nonneg _)))
        grid (fun j _ ↦ ⟨le_rfl, hgrid_mono (Nat.le_succ j)⟩)
      have hM_cast : (M : ℝ) = (m : ℝ) + 1 := by dsimp [M]; push_cast; rfl
      rw [sub_zero, mul_one, hM_cast] at hrs
      linarith [abs_sub_abs_le_abs_sub
        (riemannStieltjesIntegral (fun t ↦ (ω p).f (c t)) (fun t ↦ (ω p).π (c t)) 0 L)
        (leftSum p)]
    have hsum_left : ∑ p ∈ Finset.range N, |leftSum p| ≤ (eVariationOn c (Icc 0 L)).toReal := by
      calc ∑ p ∈ Finset.range N, |leftSum p|
          ≤ ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range M,
              |(ω p).f (c (grid j))| * dist (c (grid (j + 1))) (c (grid j)) := by
            refine Finset.sum_le_sum fun p _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact ((abs_sub_le_lipConst_mul_dist (ω p).hπ _ _).trans
              (mul_le_mul_of_nonneg_right (hω.1 p) dist_nonneg)).trans_eq (one_mul _)
        _ = ∑ j ∈ Finset.range M,
              (∑ p ∈ Finset.range N, |(ω p).f (c (grid j))|) *
                dist (c (grid (j + 1))) (c (grid j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ j ∈ Finset.range M, dist (c (grid (j + 1))) (c (grid j)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle1_enn : (∑ p ∈ Finset.range N, ENNReal.ofReal |(ω p).f (c (grid j))|) ≤ 1 :=
              (sum_le_tsum (Finset.range N)).trans (hω.2 (c (grid j)))
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hle1_enn
            have hle1 : ∑ p ∈ Finset.range N, |(ω p).f (c (grid j))| ≤ 1 := by
              have h := ENNReal.toReal_mono ENNReal.one_ne_top hle1_enn
              rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
                ENNReal.toReal_one] at h
            exact mul_le_of_le_one_left dist_nonneg hle1
        _ ≤ (eVariationOn c (Icc 0 L)).toReal := by
            have hsum_enn : ENNReal.ofReal (∑ j ∈ Finset.range M,
                dist (c (grid (j + 1))) (c (grid j))) ≤ eVariationOn c (Icc 0 L) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
              simp_rw [← edist_dist]
              exact eVariationOn.sum_le_of_monotoneOn_Iic
                (hgrid_mono.monotoneOn _) hgrid_mem
            have h := ENNReal.toReal_mono hvar_top hsum_enn
            rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)] at h
    calc ∑ p ∈ Finset.range N,
            |riemannStieltjesIntegral (fun t ↦ (ω p).f (c t)) (fun t ↦ (ω p).π (c t)) 0 L|
        ≤ ∑ p ∈ Finset.range N, (|leftSum p| + lipConst (ω p).f * L ^ 2 / ((m : ℝ) + 1)) :=
          Finset.sum_le_sum hdiff_p
      _ = (∑ p ∈ Finset.range N, |leftSum p|) + C_err * (1 / ((m : ℝ) + 1)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          dsimp only [C_err]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ (eVariationOn c (Icc 0 L)).toReal + C_err * (1 / ((m : ℝ) + 1)) :=
          add_le_add hsum_left le_rfl
  have htend : Tendsto (fun m : ℕ ↦ (eVariationOn c (Icc 0 L)).toReal +
      C_err * (1 / ((m : ℝ) + 1))) atTop (𝓝 (eVariationOn c (Icc 0 L)).toReal) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (eVariationOn c (Icc 0 L)).toReal)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C_err)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend h_bound_m

/-- Measurability of the Riemann-Stieltjes integral along a measurable family of $1$-Lipschitz
curves. -/
theorem measurable_rs_of_measurable_curve {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] {c : Ω → ℝ → E}
    (hc_lip : ∀ w s t, dist (c w s) (c w t) ≤ |s - t|)
    (hc_meas : ∀ t : ℝ, Measurable (fun w ↦ c w t))
    {f π : E → ℝ} (hf : IsLip f) (hπ : IsLip π) {L : ℝ} (hL : 0 ≤ L) :
    Measurable (fun w ↦ riemannStieltjesIntegral (fun t ↦ f (c w t)) (fun t ↦ π (c w t)) 0 L) := by
  let S_grid : ℕ → Ω → ℝ := fun m w ↦
    ∑ j ∈ Finset.range (m + 1),
      f (c w (uniformGridPt 0 L (m + 1) j)) *
        (π (c w (uniformGridPt 0 L (m + 1) (j + 1))) - π (c w (uniformGridPt 0 L (m + 1) j)))
  have hmeas_m : ∀ m : ℕ, Measurable (S_grid m) := fun m ↦
    Finset.measurable_sum (Finset.range (m + 1)) fun j _ ↦
      (hf.continuous.measurable.comp (hc_meas _)).mul
        ((hπ.continuous.measurable.comp (hc_meas _)).sub
          (hπ.continuous.measurable.comp (hc_meas _)))
  refine measurable_of_tendsto_metrizable hmeas_m (tendsto_pi_nhds.mpr fun w ↦ ?_)
  let C_w : ℝ := lipConst f * lipConst π * L ^ 2
  have h0 : Tendsto (fun m : ℕ ↦ C_w * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C_w
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) h0)
  have hm_pos : 0 < m + 1 := Nat.succ_pos m
  have hrs := abs_riemannStieltjesIntegral_sub_sum_le hL hm_pos
    (L_F := lipConst f) (K := lipConst π)
    (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist hf _ _).trans
      (mul_le_mul_of_nonneg_left (hc_lip w s t) (lipConst_nonneg f)))
    (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist hπ _ _).trans
      (mul_le_mul_of_nonneg_left (hc_lip w s t) (lipConst_nonneg π)))
    (uniformGridPt 0 L (m + 1))
    (fun j _ ↦ ⟨le_rfl, monotone_uniformGridPt hL (m + 1) (Nat.le_succ j)⟩)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hrs.trans_eq (by dsimp [C_w]; push_cast; ring)

end

end PaperLib.MeasureTheory
