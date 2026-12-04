module

public import PaperLib.Probability.Diffusion.BesselDiffusion.ProjectiveFamily
public import PaperLib.Probability.Diffusion.BesselDiffusion.Semigroup
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.MarkovProcess.FellerStrongMarkov
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension

import PaperLib.Probability.Martingale.SupermartingaleMaximal
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Canonical Squared Bessel and Bessel Path Laws

This module constructs the canonical continuous-path probability laws of the squared Bessel
diffusion ($\mathrm{BESQ}^\delta$) and Bessel diffusion ($\mathrm{BES}^\delta$) of arbitrary
nonnegative dimension $\delta \ge 0$ on $C(\mathbb{R}_{\ge 0}, \mathbb{R})$ and
$C(\mathbb{R}_{\ge 0}, \mathbb{R}_{\ge 0})$ via Kolmogorov–Chentsov continuous modification,
characterizes their finite-dimensional marginals and monotone-grid iterated integrals, and
establishes the square-root duality between $\mathrm{BES}^\delta$ and $\mathrm{BESQ}^\delta$.

## Main declarations

* `ProbabilityTheory.besqPathLaw`: canonical continuous-path probability law of
  $\mathrm{BESQ}^\delta$ on `C(ℝ≥0, ℝ)`, with `isProbabilityMeasure_besqPathLaw`,
  `besqPathLaw_map_evalFinset`, `besqPathLaw_eq_of_map_evalFinset`, `besqPathLaw_hasLaw_eval`,
  `besqPathLaw_ae_eval_zero`, `besqPathLaw_ae_nonneg`, and `besqPathLaw_lintegral_grid`.
* `ProbabilityTheory.besqPathLawNN`: canonical nonnegative-valued path law of $\mathrm{BESQ}^\delta$
  on `C(ℝ≥0, ℝ≥0)`, with `besqPathLawNN_def`, `isProbabilityMeasure_besqPathLawNN`, and
  `besqPathLaw_eq_map_coe`.
* `ProbabilityTheory.besselPathLaw`, `ProbabilityTheory.besselPathLawNN`: canonical Bessel
  continuous-path probability laws on `C(ℝ≥0, ℝ)` and `C(ℝ≥0, ℝ≥0)`, with `besselPathLaw_def`,
  `besselPathLawNN_def`, `isProbabilityMeasure_besselPathLaw`,
  `isProbabilityMeasure_besselPathLawNN`, `besselPathLaw_eq_map_coe`,
  `besselPathLaw_ae_eval_zero`, `besselPathLaw_ae_nonneg`, and `besselPathLaw_map_sq`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set TopologicalSpace TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Kolmogorov–Chentsov Continuous Modification and Canonical Path Laws -/

section CanonicalPathLaws

private lemma besqProjectiveFamily_map_eval {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ)
    {I : Finset ℝ≥0} {s : ℝ≥0} (hs : s ∈ I) :
    (besqProjectiveFamily δ x I).map (fun v : I → ℝ ↦ v ⟨s, hs⟩) = besqKernel δ s x := by
  have hm_sub : Measurable (fun v : ({s} : Finset ℝ≥0) → ℝ ↦
      v ⟨s, Finset.mem_singleton_self s⟩) := measurable_pi_apply _
  have hsub : ({s} : Finset ℝ≥0) ⊆ I := Finset.singleton_subset_iff.mpr hs
  have hcomp : (fun v : I → ℝ ↦ v ⟨s, hs⟩) =
      (fun w : ({s} : Finset ℝ≥0) → ℝ ↦ w ⟨s, Finset.mem_singleton_self s⟩) ∘
        Finset.restrict₂ (π := fun _ ↦ ℝ) hsub := rfl
  rw [hcomp, ← Measure.map_map hm_sub (Finset.measurable_restrict₂ hsub),
    ← isProjectiveMeasureFamily_besqProjectiveFamily hδ x I {s} hsub,
    besqProjectiveFamily_def]
  have hm1 : Measurable (fun v : Fin ({s} : Finset ℝ≥0).card → ℝ ↦
      fun t : ({s} : Finset ℝ≥0) ↦ v ((({s} : Finset ℝ≥0).orderIsoOfFin rfl).symm t)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply _
  rw [Measure.map_map hm_sub hm1]
  have hcard : ({s} : Finset ℝ≥0).card = 1 := Finset.card_singleton s
  let f : Fin 1 ↪o Fin ({s} : Finset ℝ≥0).card :=
    { toFun := fun i ↦ ⟨i.1, by rw [hcard]; exact i.2⟩
      inj' := fun a b h ↦ Fin.ext (congrArg Fin.val h)
      map_rel_iff' := fun {a b} ↦ Iff.rfl }
  have hidx : (({s} : Finset ℝ≥0).orderIsoOfFin rfl).symm
      ⟨s, Finset.mem_singleton_self s⟩ = f 0 := by
    apply Fin.ext
    have hlt := ((({s} : Finset ℝ≥0).orderIsoOfFin rfl).symm
      ⟨s, Finset.mem_singleton_self s⟩).isLt
    change ((({s} : Finset ℝ≥0).orderIsoOfFin rfl).symm
      ⟨s, Finset.mem_singleton_self s⟩).1 = 0
    omega
  have hf_eq : ((fun v : ({s} : Finset ℝ≥0) → ℝ ↦ v ⟨s, Finset.mem_singleton_self s⟩) ∘
      fun (v : Fin ({s} : Finset ℝ≥0).card → ℝ) (t : ({s} : Finset ℝ≥0)) ↦
        v ((({s} : Finset ℝ≥0).orderIsoOfFin rfl).symm t)) =
      (fun w : Fin 1 → ℝ ↦ w 0) ∘ fun (v : Fin ({s} : Finset ℝ≥0).card → ℝ) (i : Fin 1) ↦
        v (f i) := by
    funext v
    simp [hidx]
  have hf_meas : Measurable (fun v : Fin ({s} : Finset ℝ≥0).card → ℝ ↦
      fun i : Fin 1 ↦ v (f i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  rw [hf_eq, ← Measure.map_map (measurable_pi_apply 0) hf_meas,
    map_strictMono_besqChainLaw hδ x _ f (Finset.orderEmbOfFin _ _).monotone,
    besqChainLaw_one]
  have ht0 : ((({s} : Finset ℝ≥0).orderEmbOfFin rfl) ∘ f) 0 = s := by
    have hmem : (({s} : Finset ℝ≥0).orderEmbOfFin rfl (f 0) : ℝ≥0) ∈ ({s} : Finset ℝ≥0) :=
      Finset.orderEmbOfFin_mem _ _ _
    exact Finset.mem_singleton.mp hmem
  have hm_const : Measurable (fun (y : ℝ) (_ : Fin 1) ↦ y) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hm_eval : Measurable (fun w : Fin 1 → ℝ ↦ w 0) := measurable_pi_apply 0
  rw [Measure.map_map hm_eval hm_const]
  have hid : ((fun w : Fin 1 → ℝ ↦ w 0) ∘ fun (y : ℝ) (_ : Fin 1) ↦ y) = id := rfl
  rw [hid, Measure.map_id, ht0]

private lemma besqProjectiveFamily_map_pair {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ)
    {s t : ℝ≥0} (hst : s < t) :
    (besqProjectiveFamily δ x ({s, t} : Finset ℝ≥0)).map
        (fun v ↦ (v ⟨s, Finset.mem_insert_self s _⟩,
          v ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩)) =
      (besqKernel δ s x).bind fun y ↦ (besqKernel δ (t - s) y).map (fun z ↦ (y, z)) := by
  have hcard : ({s, t} : Finset ℝ≥0).card = 2 := Finset.card_pair hst.ne
  let f : Fin 2 ↪o Fin ({s, t} : Finset ℝ≥0).card :=
    { toFun := fun i ↦ ⟨i.1, by rw [hcard]; exact i.2⟩
      inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h)
      map_rel_iff' := fun {a b} ↦ Iff.rfl }
  have hord0 : (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) (f 0) = s := by
    have h01 : (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) (f 0) <
        (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) (f 1) :=
      (Finset.orderEmbOfFin _ _).strictMono (f.strictMono (by decide : (0 : Fin 2) < 1))
    have hm0 := Finset.orderEmbOfFin_mem ({s, t} : Finset ℝ≥0) rfl (f 0)
    have hm1 := Finset.orderEmbOfFin_mem ({s, t} : Finset ℝ≥0) rfl (f 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> rw [h0, h1] at h01
    · exact (lt_irrefl _ h01).elim
    · exact h0
    · exact (not_lt_of_gt hst h01).elim
    · exact (lt_irrefl _ h01).elim
  have hord1 : (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) (f 1) = t := by
    have h01 : (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) (f 0) <
        (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) (f 1) :=
      (Finset.orderEmbOfFin _ _).strictMono (f.strictMono (by decide : (0 : Fin 2) < 1))
    rw [hord0] at h01
    have hm1 := Finset.orderEmbOfFin_mem ({s, t} : Finset ℝ≥0) rfl (f 1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    rcases hm1 with h1 | h1
    · rw [h1] at h01; exact (lt_irrefl _ h01).elim
    · exact h1
  have hf_iso0 : (({s, t} : Finset ℝ≥0).orderIsoOfFin rfl).symm
      ⟨s, Finset.mem_insert_self s _⟩ = f 0 := by
    apply (({s, t} : Finset ℝ≥0).orderIsoOfFin rfl).injective
    apply Subtype.ext
    rw [OrderIso.apply_symm_apply]
    exact hord0.symm
  have hf_iso1 : (({s, t} : Finset ℝ≥0).orderIsoOfFin rfl).symm
      ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩ = f 1 := by
    apply (({s, t} : Finset ℝ≥0).orderIsoOfFin rfl).injective
    apply Subtype.ext
    rw [OrderIso.apply_symm_apply]
    exact hord1.symm
  let g : (({s, t} : Finset ℝ≥0) → ℝ) → ℝ × ℝ :=
    fun v ↦ (v ⟨s, Finset.mem_insert_self s _⟩,
      v ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩)
  have hg_meas : Measurable g := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hmI : Measurable (fun v : Fin ({s, t} : Finset ℝ≥0).card → ℝ ↦
      fun u : ({s, t} : Finset ℝ≥0) ↦ v ((({s, t} : Finset ℝ≥0).orderIsoOfFin rfl).symm u)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hf_meas : Measurable (fun v : Fin ({s, t} : Finset ℝ≥0).card → ℝ ↦
      fun i : Fin 2 ↦ v (f i)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp : g ∘ (fun (v : Fin ({s, t} : Finset ℝ≥0).card → ℝ) (u : ({s, t} : Finset ℝ≥0)) ↦
        v ((({s, t} : Finset ℝ≥0).orderIsoOfFin rfl).symm u)) =
      (fun w : Fin 2 → ℝ ↦ (w 0, w 1)) ∘ fun (v : Fin ({s, t} : Finset ℝ≥0).card → ℝ)
        (i : Fin 2) ↦ v (f i) := by
    funext v
    simp [g, hf_iso0, hf_iso1]
  have hpair_meas : Measurable (fun w : Fin 2 → ℝ ↦ (w 0, w 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  change ((besqProjectiveFamily δ x {s, t}).map g) = _
  rw [besqProjectiveFamily_def, Measure.map_map hg_meas hmI, hcomp,
    ← Measure.map_map hpair_meas hf_meas,
    map_strictMono_besqChainLaw hδ x _ f (Finset.orderEmbOfFin _ _).monotone,
    besqChainLaw_succ_succ, besqChainLaw_one]
  have ht_eq0 : (((({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) ∘ f) ∘ Fin.castSucc) 0 = s := hord0
  have ht_eq1 : (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl ∘ f) (Fin.last 1) -
      (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl ∘ f) (Fin.last 0).castSucc = t - s := by
    change (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) (f 1) -
      (({s, t} : Finset ℝ≥0).orderEmbOfFin rfl) (f 0) = t - s
    rw [hord0, hord1]
  rw [ht_eq0, ht_eq1]
  have hstep_meas : Measurable (fun v : Fin 1 → ℝ ↦
      (besqKernel δ (t - s) (v (Fin.last 0))).map (Fin.snoc (α := fun _ ↦ ℝ) v)) :=
    measurable_besqStepKernel hδ (t - s) 0
  rw [Measure.map_bind hstep_meas.aemeasurable hpair_meas.aemeasurable]
  have hm1 : Measurable (fun y : ℝ ↦ (fun _ : Fin 1 ↦ y)) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hk_pair : Measurable (fun v : Fin 1 → ℝ ↦
      ((besqKernel δ (t - s) (v (Fin.last 0))).map (Fin.snoc (α := fun _ ↦ ℝ) v)).map
        (fun w : Fin 2 → ℝ ↦ (w 0, w 1))) :=
    (Measure.measurable_map _ hpair_meas).comp hstep_meas
  rw [Measure.bind_map hm1.aemeasurable hk_pair.aemeasurable]
  refine Measure.bind_congr_right (.of_forall fun y ↦ ?_)
  have hsnoc : Measurable (fun z : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ y) z) := by
    have heq : (fun z : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ y) z) =
        (fun p : (Fin 1 → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) ∘
          fun z ↦ ((fun _ : Fin 1 ↦ y), z) := rfl
    rw [heq]
    exact measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
  change ((besqKernel δ (t - s) y).map
      (fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ y) z)).map
      (fun w : Fin 2 → ℝ ↦ (w 0, w 1)) = (besqKernel δ (t - s) y).map (fun z ↦ (y, z))
  rw [Measure.map_map hpair_meas hsnoc]
  congr 1

private lemma hasLaw_besqRawLaw_eval {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) (s : ℝ≥0) :
    HasLaw (fun ω : ℝ≥0 → ℝ ↦ ω s) (besqKernel δ s x) (besqRawLaw δ x) := by
  refine ⟨(measurable_pi_apply s).aemeasurable, ?_⟩
  have hm_pt : Measurable (fun v : ({s} : Finset ℝ≥0) → ℝ ↦ v ⟨s, Finset.mem_singleton_self s⟩) :=
    measurable_pi_apply _
  have hmap_eq : (besqRawLaw δ x).map (fun ω : ℝ≥0 → ℝ ↦ ω s) =
      ((besqRawLaw δ x).map ({s} : Finset ℝ≥0).restrict).map
        (fun v : ({s} : Finset ℝ≥0) → ℝ ↦ v ⟨s, Finset.mem_singleton_self s⟩) := by
    rw [Measure.map_map hm_pt (Finset.measurable_restrict {s})]
    rfl
  rw [hmap_eq, map_restrict_besqRawLaw hδ x {s},
    besqProjectiveFamily_map_eval hδ x (Finset.mem_singleton_self s)]

private lemma hasLaw_besqRawLaw_pair {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) {s t : ℝ≥0} (hst : s < t) :
    HasLaw (fun ω : ℝ≥0 → ℝ ↦ (ω s, ω t))
      ((besqKernel δ s x).bind fun y ↦ (besqKernel δ (t - s) y).map (fun z ↦ (y, z)))
      (besqRawLaw δ x) := by
  have hm_g : Measurable (fun v : ({s, t} : Finset ℝ≥0) → ℝ ↦
      (v ⟨s, Finset.mem_insert_self s _⟩,
       v ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  refine ⟨((measurable_pi_apply s).prodMk (measurable_pi_apply t)).aemeasurable, ?_⟩
  change (besqRawLaw δ x).map ((fun v : ({s, t} : Finset ℝ≥0) → ℝ ↦
      (v ⟨s, Finset.mem_insert_self s _⟩,
       v ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩)) ∘
      ({s, t} : Finset ℝ≥0).restrict) = _
  rw [← Measure.map_map hm_g (Finset.measurable_restrict {s, t}),
    map_restrict_besqRawLaw hδ x {s, t}, besqProjectiveFamily_map_pair hδ x hst]

private lemma isAEKolmogorovProcess_besqRawLaw {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ} (hx : 0 ≤ x)
    (K : ℕ) : ∃ M_K : ℝ≥0, IsAEKolmogorovProcess
      (fun t : Set.Icc (0 : ℝ≥0) K ↦ fun ω : ℝ≥0 → ℝ ↦ ω t.1) (besqRawLaw δ x) 4 2 M_K := by
  have := isProbabilityMeasure_besqRawLaw hδ x
  let C1 : ℝ := x ^ 2 + 2 * (δ + 2) * x * (K : ℝ) + δ * (δ + 2) * (K : ℝ) ^ 2
  let M_real : ℝ := 48 * C1 + 24 * (δ + 4) ^ 2 * (C1 + 1) * (K : ℝ) + (δ + 6) ^ 4 * (K : ℝ) ^ 2
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hM_nn : 0 ≤ M_real := by dsimp [M_real]; positivity
  refine ⟨⟨M_real, hM_nn⟩, IsKolmogorovProcess.IsAEKolmogorovProcess
    (IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun t ↦ measurable_pi_apply t.1) (fun s t ↦ ?_) (by norm_num) (by norm_num))⟩
  wlog hst : s.1 ≤ t.1 generalizing s t
  · have hts : t.1 ≤ s.1 := le_of_not_ge hst
    have hsym : (fun ω : ℝ≥0 → ℝ ↦ edist (ω s.1) (ω t.1) ^ (4 : ℝ)) =
        fun ω ↦ edist (ω t.1) (ω s.1) ^ (4 : ℝ) := by
      funext ω; rw [edist_comm]
    rw [hsym, edist_comm]
    exact this t s hts
  rcases eq_or_lt_of_le hst with heq | hlt
  · have heq_sub : s = t := Subtype.ext heq
    subst heq_sub
    simp
  · have hsK : (s.1 : ℝ) ≤ K := by exact_mod_cast s.2.2
    have hts_le_K : ((t.1 - s.1 : ℝ≥0) : ℝ) ≤ K := by
      rw [NNReal.coe_sub hlt.le]
      have htK : (t.1 : ℝ) ≤ K := by exact_mod_cast t.2.2
      have hs0 : (0 : ℝ) ≤ s.1 := s.1.coe_nonneg
      linarith
    have hpair := hasLaw_besqRawLaw_pair hδ x hlt
    let κ : ℝ → Measure (ℝ × ℝ) := fun y ↦ (besqKernel δ (t.1 - s.1) y).map (fun z ↦ (y, z))
    have hκ : Measurable κ := by
      let κ₀ : Kernel ℝ ℝ := ⟨besqKernel δ (t.1 - s.1), measurable_besqKernel δ _⟩
      have : IsMarkovKernel κ₀ := ⟨fun y ↦ isProbabilityMeasure_besqKernel hδ _ y⟩
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have hpre : (fun y : ℝ ↦ κ y A) = fun y ↦
          ∫⁻ z, Set.indicator A (1 : ℝ × ℝ → ℝ≥0∞) (y, z) ∂κ₀ y := by
        funext y
        have hm : Measurable (fun z : ℝ ↦ (y, z)) := measurable_const.prodMk measurable_id
        rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA)]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : (y, z) ∈ A <;> simp [hz]
      rw [hpre]
      exact (measurable_const.indicator hA).lintegral_kernel_prod_right'
    have _hprob_κ (y : ℝ) : IsProbabilityMeasure (κ y) := by
      have := isProbabilityMeasure_besqKernel hδ (t.1 - s.1) y
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_const.prodMk measurable_id).aemeasurable).mpr inferInstance
    have hpow4 : (fun ω : ℝ≥0 → ℝ ↦ edist (ω s.1) (ω t.1) ^ (4 : ℝ)) =
        fun ω ↦ ENNReal.ofReal ((ω t.1 - ω s.1) ^ 4) := by
      funext ω
      rw [edist_dist, dist_comm, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 1
      have hsq : |ω t.1 - ω s.1| ^ 4 = ((ω t.1 - ω s.1) ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
      have h4 : (ω t.1 - ω s.1) ^ 4 = ((ω t.1 - ω s.1) ^ 2) ^ 2 := by ring
      exact hsq.trans h4.symm
    rw [hpow4]
    have := isProbabilityMeasure_besqKernel hδ s.1 x
    have hbind_int : Integrable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 4)
        ((besqKernel δ s.1 x).bind κ) := by
      have hm_sub4 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 4)
          ((besqKernel δ s.1 x).bind κ) :=
        ((measurable_snd.sub measurable_fst).pow_const 4).aestronglyMeasurable
      rw [Measure.integrable_bind_iff hκ hm_sub4]
      refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
      · have hm_y : Measurable (fun z : ℝ ↦ (y, z)) := measurable_const.prodMk measurable_id
        have := isProbabilityMeasure_besqKernel hδ (t.1 - s.1) y
        have hmap_int : Integrable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 4)
            ((besqKernel δ (t.1 - s.1) y).map (fun z ↦ (y, z))) := by
          have hsub4 : Measurable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 4) :=
            (measurable_snd.sub measurable_fst).pow_const 4
          rw [integrable_map_measure hsub4.aestronglyMeasurable hm_y.aemeasurable]
          change Integrable (fun z : ℝ ↦ (z - y) ^ 4) (besqKernel δ (t.1 - s.1) y)
          have hbin : (fun z : ℝ ↦ (z - y) ^ 4) =
              fun z ↦ z ^ 4 - 4 * y * z ^ 3 + 6 * y ^ 2 * z ^ 2 - 4 * y ^ 3 * z + y ^ 4 := by
            funext z; ring
          rw [hbin]
          have h1 := (integrable_pow_besqKernel δ y (t.1 - s.1) 4).sub
            ((integrable_pow_besqKernel δ y (t.1 - s.1) 3).const_mul (4 * y))
          have h2 := h1.add ((integrable_pow_besqKernel δ y (t.1 - s.1) 2).const_mul (6 * y ^ 2))
          have h3 := h2.sub ((integrable_pow_besqKernel δ y (t.1 - s.1) 1).const_mul (4 * y ^ 3))
          have h4 := h3.add (integrable_const (y ^ 4))
          exact h4.congr (.of_forall fun z ↦ by simp [pow_one, mul_assoc])
        exact hmap_int
      · have hae_norm : (fun y : ℝ ↦ ∫ p : ℝ × ℝ, ‖(p.2 - p.1) ^ 4‖ ∂κ y) =ᵐ[besqKernel δ s.1 x]
            fun y ↦ ∫ z, (z - y) ^ 4 ∂besqKernel δ (t.1 - s.1) y := by
          refine .of_forall fun y ↦ ?_
          have hm_y : Measurable (fun z : ℝ ↦ (y, z)) := measurable_const.prodMk measurable_id
          have hnorm4 : Measurable (fun p : ℝ × ℝ ↦ ‖(p.2 - p.1) ^ 4‖) :=
            ((measurable_snd.sub measurable_fst).pow_const 4).norm
          change ∫ p : ℝ × ℝ, ‖(p.2 - p.1) ^ 4‖
              ∂((besqKernel δ (t.1 - s.1) y).map (fun z ↦ (y, z))) = _
          rw [integral_map hm_y.aemeasurable hnorm4.aestronglyMeasurable]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          have hnn : 0 ≤ (z - y) ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
          simp [Real.norm_of_nonneg hnn]
        rw [integrable_congr hae_norm]
        have hae_bound : ∀ᵐ y ∂besqKernel δ s.1 x,
            ‖∫ z, (z - y) ^ 4 ∂besqKernel δ (t.1 - s.1) y‖ ≤
              (48 * y ^ 2 + 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ) +
                (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) *
                ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2 := by
          filter_upwards [ae_nonneg_besqKernel δ s.1 x] with y hy
          have hnn : 0 ≤ ∫ z, (z - y) ^ 4 ∂besqKernel δ (t.1 - s.1) y :=
            integral_nonneg fun z ↦ by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
          rw [Real.norm_of_nonneg hnn]
          exact integral_sub_pow_four_besqKernel_le hδ hy (t.1 - s.1)
        have hmaj : Integrable (fun y : ℝ ↦
            (48 * y ^ 2 + 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ) +
              (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) *
              ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) (besqKernel δ s.1 x) := by
          have hadd := (((integrable_pow_besqKernel δ x s.1 2).const_mul (48 : ℝ)).add
            (((integrable_pow_besqKernel δ x s.1 1).const_mul
              (24 * (δ + 4) ^ 2)).mul_const ((t.1 - s.1 : ℝ≥0) : ℝ))).add
            (integrable_const ((δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2))
          exact (hadd.mul_const (((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2)).congr
            (.of_forall fun y ↦ by simp [pow_one, mul_assoc])
        have hm_fn : AEStronglyMeasurable (fun y : ℝ ↦ ∫ z, (z - y) ^ 4 ∂besqKernel δ (t.1 - s.1) y)
            (besqKernel δ s.1 x) := by
          let κK : Kernel ℝ (ℝ × ℝ) := ⟨κ, hκ⟩
          have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 4) :=
            ((measurable_snd.sub measurable_fst).pow_const 4).stronglyMeasurable
          have hm_k : StronglyMeasurable (fun y : ℝ ↦ ∫ p : ℝ × ℝ, (p.2 - p.1) ^ 4 ∂κK y) :=
            hsm.integral_kernel
          have hinner_k : (fun y : ℝ ↦ ∫ z, (z - y) ^ 4 ∂besqKernel δ (t.1 - s.1) y) =
              fun y ↦ ∫ p : ℝ × ℝ, (p.2 - p.1) ^ 4 ∂κK y := by
            funext y
            have hm_y : Measurable (fun z : ℝ ↦ (y, z)) := measurable_const.prodMk measurable_id
            have hsub4 : Measurable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 4) :=
              (measurable_snd.sub measurable_fst).pow_const 4
            exact (integral_map hm_y.aemeasurable hsub4.aestronglyMeasurable).symm
          rw [hinner_k]
          exact hm_k.aestronglyMeasurable
        exact hmaj.mono' hm_fn hae_bound
    have hlhs_eq : ∫⁻ ω, ENNReal.ofReal ((ω t.1 - ω s.1) ^ 4) ∂besqRawLaw δ x =
        ENNReal.ofReal (∫ p : ℝ × ℝ, (p.2 - p.1) ^ 4 ∂((besqKernel δ s.1 x).bind κ)) := by
      have hm_pair : Measurable (fun ω : ℝ≥0 → ℝ ↦ (ω s.1, ω t.1)) :=
        (measurable_pi_apply s.1).prodMk (measurable_pi_apply t.1)
      have hm_sub : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.2 - p.1) ^ 4)) :=
        ((measurable_snd.sub measurable_fst).pow_const 4).ennreal_ofReal
      rw [← lintegral_map hm_sub hm_pair, hpair.map_eq]
      refine (ofReal_integral_eq_lintegral_ofReal hbind_int (.of_forall fun p ↦ ?_)).symm
      change 0 ≤ (p.2 - p.1) ^ 4
      have h4 : (p.2 - p.1) ^ 4 = ((p.2 - p.1) ^ 2) ^ 2 := by ring
      rw [h4]
      exact sq_nonneg _
    rw [hlhs_eq]
    let M_nn : ℝ≥0 := ⟨M_real, hM_nn⟩
    have hdist_eq : (M_nn : ℝ≥0∞) * edist s t ^ (2 : ℝ) =
        ENNReal.ofReal (M_real * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) := by
      have hed : edist s t = ENNReal.ofReal ((t.1 - s.1 : ℝ≥0) : ℝ) := by
        change edist s.1 t.1 = ENNReal.ofReal ((t.1 - s.1 : ℝ≥0) : ℝ)
        rw [edist_dist, NNReal.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hlt.le)),
          neg_sub, NNReal.coe_sub hlt.le]
      rw [hed, ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hcoe : (M_nn : ℝ≥0∞) = ENNReal.ofReal M_real := by
        rw [← ENNReal.ofReal_coe_nnreal]
        rfl
      rw [hcoe, ← ENNReal.ofReal_mul hM_nn]
    rw [hdist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Measure.integral_bind hκ.aemeasurable hbind_int]
    have hinner : (fun y : ℝ ↦ ∫ p : ℝ × ℝ, (p.2 - p.1) ^ 4 ∂κ y) =
        fun y ↦ ∫ z, (z - y) ^ 4 ∂besqKernel δ (t.1 - s.1) y := by
      funext y
      have hm_y : Measurable (fun z : ℝ ↦ (y, z)) := measurable_const.prodMk measurable_id
      exact integral_map hm_y.aemeasurable
        ((measurable_snd.sub measurable_fst).pow_const 4).aestronglyMeasurable
    rw [hinner]
    have hae_le : (fun y : ℝ ↦ ∫ z, (z - y) ^ 4 ∂besqKernel δ (t.1 - s.1) y) ≤ᵐ[besqKernel δ s.1 x]
        fun y ↦ (48 * y ^ 2 + 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ) +
          (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2 := by
      filter_upwards [ae_nonneg_besqKernel δ s.1 x] with y hy
      exact integral_sub_pow_four_besqKernel_le hδ hy (t.1 - s.1)
    have hmaj_int : Integrable (fun y : ℝ ↦
        (48 * y ^ 2 + 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ) +
          (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2)
        (besqKernel δ s.1 x) := by
      have hadd := (((integrable_pow_besqKernel δ x s.1 2).const_mul (48 : ℝ)).add
        (((integrable_pow_besqKernel δ x s.1 1).const_mul
          (24 * (δ + 4) ^ 2)).mul_const ((t.1 - s.1 : ℝ≥0) : ℝ))).add
        (integrable_const ((δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2))
      exact (hadd.mul_const (((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2)).congr
        (.of_forall fun y ↦ by simp [pow_one, mul_assoc])
    have hlhs_int : Integrable (fun y : ℝ ↦ ∫ z, (z - y) ^ 4 ∂besqKernel δ (t.1 - s.1) y)
        (besqKernel δ s.1 x) := by
      have hae_int := Measure.integrable_integral_bind hκ hbind_int
      simpa [hinner] using hae_int
    refine (integral_mono_ae hlhs_int hmaj_int hae_le).trans ?_
    have h_s2 : ∫ y, y ^ 2 ∂besqKernel δ s.1 x ≤ C1 := by
      rw [integral_sq_besqKernel hδ hx s.1]
      dsimp [C1]
      have h1 : 2 * (δ + 2) * x * (s.1 : ℝ) ≤ 2 * (δ + 2) * x * (K : ℝ) := by
        gcongr
      have h2 : δ * (δ + 2) * (s.1 : ℝ) ^ 2 ≤ δ * (δ + 2) * (K : ℝ) ^ 2 := by
        gcongr
      linarith
    have h_s1 : ∫ y, y ∂besqKernel δ s.1 x ≤ C1 + 1 := by
      have h_id_le : (fun y : ℝ ↦ y) ≤ᵐ[besqKernel δ s.1 x] fun y ↦ y ^ 2 + 1 := by
        filter_upwards with y
        nlinarith [sq_nonneg (y - 1)]
      have h_i1 : Integrable (fun y : ℝ ↦ y) (besqKernel δ s.1 x) := by
        simpa using integrable_pow_besqKernel δ x s.1 1
      have h_i2 : Integrable (fun y : ℝ ↦ y ^ 2 + 1) (besqKernel δ s.1 x) :=
        (integrable_pow_besqKernel δ x s.1 2).add (integrable_const 1)
      have := isProbabilityMeasure_besqKernel hδ s.1 x
      calc ∫ y, y ∂besqKernel δ s.1 x
          ≤ ∫ y, y ^ 2 + 1 ∂besqKernel δ s.1 x := integral_mono_ae h_i1 h_i2 h_id_le
        _ = (∫ y, y ^ 2 ∂besqKernel δ s.1 x) + 1 := by
            rw [integral_add (integrable_pow_besqKernel δ x s.1 2) (integrable_const 1),
              integral_const, smul_eq_mul]
            simp
        _ ≤ C1 + 1 := add_le_add_left h_s2 1
    have := isProbabilityMeasure_besqKernel hδ s.1 x
    have hi2 := integrable_pow_besqKernel δ x s.1 2
    have hi1 : Integrable (fun y : ℝ ↦ y) (besqKernel δ s.1 x) := by
      simpa using integrable_pow_besqKernel δ x s.1 1
    have hcalc : ∫ y, (48 * y ^ 2 + 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ) +
          (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2
          ∂besqKernel δ s.1 x =
        (48 * (∫ y, y ^ 2 ∂besqKernel δ s.1 x) +
          24 * (δ + 4) ^ 2 * (∫ y, y ∂besqKernel δ s.1 x) * ((t.1 - s.1 : ℝ≥0) : ℝ) +
          (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2 := by
      rw [integral_mul_const]
      congr 1
      have ha1 : Integrable (fun y : ℝ ↦ 48 * y ^ 2) (besqKernel δ s.1 x) := hi2.const_mul 48
      have ha2 : Integrable (fun y : ℝ ↦ 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ))
          (besqKernel δ s.1 x) := (hi1.const_mul (24 * (δ + 4) ^ 2)).mul_const _
      have ha3 : Integrable (fun _ : ℝ ↦ (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2)
          (besqKernel δ s.1 x) := integrable_const _
      have hi12 : Integrable
          (fun y : ℝ ↦ 48 * y ^ 2 + 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ))
          (besqKernel δ s.1 x) := ha1.add ha2
      have hadd1 := integral_add (f := fun y : ℝ ↦
          48 * y ^ 2 + 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ))
        (g := fun _ : ℝ ↦ (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2) hi12 ha3
      have hadd2 := integral_add (f := fun y : ℝ ↦ 48 * y ^ 2)
        (g := fun y : ℝ ↦ 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ)) ha1 ha2
      change ∫ y, (48 * y ^ 2 + 24 * (δ + 4) ^ 2 * y * ((t.1 - s.1 : ℝ≥0) : ℝ)) +
            (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2 ∂besqKernel δ s.1 x = _
      rw [hadd1, hadd2, integral_const_mul, integral_mul_const, integral_const_mul, integral_const,
        smul_eq_mul]
      simp
    rw [hcalc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    dsimp [M_real]
    have _h1 : 48 * (∫ y, y ^ 2 ∂besqKernel δ s.1 x) ≤ 48 * C1 := by linarith
    have h2 : 24 * (δ + 4) ^ 2 * (∫ y, y ∂besqKernel δ s.1 x) * ((t.1 - s.1 : ℝ≥0) : ℝ) ≤
        24 * (δ + 4) ^ 2 * (C1 + 1) * (K : ℝ) := by
      have ha : 0 ≤ 24 * (δ + 4) ^ 2 := by positivity
      have _hb : 0 ≤ ∫ y, y ∂besqKernel δ s.1 x := by
        rw [integral_id_besqKernel hδ hx s.1]; positivity
      have hc : (∫ y, y ∂besqKernel δ s.1 x) * ((t.1 - s.1 : ℝ≥0) : ℝ) ≤ (C1 + 1) * (K : ℝ) :=
        mul_le_mul h_s1 hts_le_K (NNReal.coe_nonneg _) (by linarith)
      rw [mul_assoc (24 * (δ + 4) ^ 2), mul_assoc (24 * (δ + 4) ^ 2)]
      exact mul_le_mul_of_nonneg_left hc ha
    have h3 : (δ + 6) ^ 4 * ((t.1 - s.1 : ℝ≥0) : ℝ) ^ 2 ≤ (δ + 6) ^ 4 * (K : ℝ) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [NNReal.coe_nonneg (t.1 - s.1)]
    linarith

private noncomputable def besqContinuousMod (δ : ℝ) (x : ℝ≥0) :
    ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  if hδ : 0 ≤ δ then
    (exists_locallyHolder_modification_nnreal (p := 4) (q := 2) (by norm_num : (1 : ℝ) < 2)
      (X := fun t ω ↦ ω t) (P := besqRawLaw δ (x : ℝ)) fun K _ ↦
      isAEKolmogorovProcess_besqRawLaw hδ x.coe_nonneg K).choose
  else fun _ _ ↦ (x : ℝ)

private lemma besqContinuousMod_spec {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) :
    IsModification (besqRawLaw δ (x : ℝ)) (fun t ω ↦ ω t) (besqContinuousMod δ x) ∧
      (∀ ω, Continuous (besqContinuousMod δ x · ω)) := by
  have h := (exists_locallyHolder_modification_nnreal (p := 4) (q := 2)
    (by norm_num : (1 : ℝ) < 2) (X := fun t ω ↦ ω t) (P := besqRawLaw δ (x : ℝ)) fun K _ ↦
    isAEKolmogorovProcess_besqRawLaw hδ x.coe_nonneg K).choose_spec
  have hmod : IsModification (besqRawLaw δ (x : ℝ)) (fun t ω ↦ ω t) (besqContinuousMod δ x) := by
    intro t
    have ht := h.1 t
    have hfun : besqContinuousMod δ x t =
        (exists_locallyHolder_modification_nnreal (p := 4) (q := 2)
          (by norm_num : (1 : ℝ) < 2) (X := fun t ω ↦ ω t) (P := besqRawLaw δ (x : ℝ))
          fun K _ ↦ isAEKolmogorovProcess_besqRawLaw hδ x.coe_nonneg K).choose t := by
      funext ω; simp [besqContinuousMod, hδ]
    rw [hfun]
    exact ht
  have hcont : ∀ ω, Continuous (besqContinuousMod δ x · ω) := by
    intro ω
    have hc := h.2.1 ω
    have hfun : (fun t ↦ besqContinuousMod δ x t ω) =
        fun t ↦ (exists_locallyHolder_modification_nnreal (p := 4) (q := 2)
          (by norm_num : (1 : ℝ) < 2) (X := fun t ω ↦ ω t) (P := besqRawLaw δ (x : ℝ))
          fun K _ ↦ isAEKolmogorovProcess_besqRawLaw hδ x.coe_nonneg K).choose t ω := by
      funext t; simp [besqContinuousMod, hδ]
    rw [hfun]
    exact hc
  exact ⟨hmod, hcont⟩

private noncomputable def besqContinuousPathMap (δ : ℝ) (x : ℝ≥0)
    (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ besqContinuousMod δ x t ω, by
    by_cases hδ : 0 ≤ δ
    · exact (besqContinuousMod_spec hδ x).2 ω
    · have heq : (fun t ↦ besqContinuousMod δ x t ω) = fun _ ↦ (x : ℝ) := by
        funext t; simp [besqContinuousMod, hδ]
      rw [heq]
      exact continuous_const⟩

private lemma measurable_besqContinuousPathMap {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) :
    AEMeasurable (besqContinuousPathMap δ x) (besqRawLaw δ (x : ℝ)) := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _
  have hmod := (besqContinuousMod_spec hδ x).1 t
  exact (measurable_pi_apply t).aemeasurable.congr
    (hmod.mono fun ω hω ↦ hω)

/-- Canonical continuous-path probability law of the squared Bessel diffusion $\mathrm{BESQ}^\delta$
starting from $x \in \mathbb{R}_{\ge 0}$, taking values in `C(ℝ≥0, ℝ)` (and defaulting to
`constPathLaw (x : ℝ)` when $\delta < 0$). -/
noncomputable def besqPathLaw (δ : ℝ) (x : ℝ≥0) : Measure C(ℝ≥0, ℝ) :=
  if 0 ≤ δ then (besqRawLaw δ (x : ℝ)).map (besqContinuousPathMap δ x)
  else constPathLaw (x : ℝ)

private lemma besqPathLaw_of_nonneg_priv {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) :
    besqPathLaw δ x = (besqRawLaw δ (x : ℝ)).map (besqContinuousPathMap δ x) := by
  simp [besqPathLaw, hδ]

/-- For every $\delta \ge 0$ and $x \in \mathbb{R}_{\ge 0}$, `besqPathLaw δ x` is a probability
measure on `C(ℝ≥0, ℝ)`. -/
theorem isProbabilityMeasure_besqPathLaw {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) :
    IsProbabilityMeasure (besqPathLaw δ x) := by
  rw [besqPathLaw_of_nonneg_priv hδ x]
  have := isProbabilityMeasure_besqRawLaw hδ (x : ℝ)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_besqContinuousPathMap hδ x)).mpr
    inferInstance

/-- Pushing `besqPathLaw δ x` forward along `ContinuousMap.evalFinset I` recovers
`besqProjectiveFamily δ (x : ℝ) I` for all $\delta \ge 0$. -/
@[simp]
theorem besqPathLaw_map_evalFinset {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) (I : Finset ℝ≥0) :
    (besqPathLaw δ x).map (ContinuousMap.evalFinset I) = besqProjectiveFamily δ (x : ℝ) I := by
  rw [besqPathLaw_of_nonneg_priv hδ x, AEMeasurable.map_map_of_aemeasurable
    (ContinuousMap.measurable_evalFinset I).aemeasurable (measurable_besqContinuousPathMap hδ x)]
  have hae : (ContinuousMap.evalFinset I ∘ besqContinuousPathMap δ x) =ᵐ[besqRawLaw δ (x : ℝ)]
      I.restrict := by
    have hall : ∀ᵐ ω ∂besqRawLaw δ (x : ℝ), ∀ t : I, besqContinuousMod δ x t.1 ω = ω t.1 := by
      rw [ae_all_iff]
      intro t
      exact ((besqContinuousMod_spec hδ x).1 t.1).symm
    filter_upwards [hall] with ω hω
    ext t
    rw [Function.comp_apply, ContinuousMap.evalFinset_apply]
    exact hω t
  rw [Measure.map_congr hae, map_restrict_besqRawLaw hδ (x : ℝ) I]

/-- **Uniqueness of `besqPathLaw`**: any Borel probability measure `μ` on `C(ℝ≥0, ℝ)` whose
finite-dimensional marginals under `ContinuousMap.evalFinset I` agree with
`besqProjectiveFamily δ (x : ℝ) I` equals `besqPathLaw δ x`. -/
theorem besqPathLaw_eq_of_map_evalFinset {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0)
    {μ : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ∀ I : Finset ℝ≥0, μ.map (ContinuousMap.evalFinset I) = besqProjectiveFamily δ (x : ℝ) I) :
    μ = besqPathLaw δ x := by
  have := isProbabilityMeasure_besqPathLaw hδ x
  exact Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦
    (hμ I).trans (besqPathLaw_map_evalFinset hδ x I).symm

/-- Under `besqPathLaw δ x`, coordinate evaluation at time `t` has law `besqKernel δ t (x : ℝ)`. -/
theorem besqPathLaw_hasLaw_eval {δ : ℝ} (hδ : 0 ≤ δ) (x t : ℝ≥0) :
    HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω t) (besqKernel δ t (x : ℝ)) (besqPathLaw δ x) := by
  refine ⟨(ContinuousMap.measurable_eval t).aemeasurable, ?_⟩
  have hcomp : (fun ω : C(ℝ≥0, ℝ) ↦ ω t) =
      (fun v : ({t} : Finset ℝ≥0) → ℝ ↦ v ⟨t, Finset.mem_singleton_self t⟩) ∘
        ContinuousMap.evalFinset {t} := by
    funext ω; simp [ContinuousMap.evalFinset_apply]
  rw [hcomp, ← Measure.map_map (measurable_pi_apply _) (ContinuousMap.measurable_evalFinset {t}),
    besqPathLaw_map_evalFinset hδ x {t},
    besqProjectiveFamily_map_eval hδ (x : ℝ) (Finset.mem_singleton_self t)]

/-- Under `besqPathLaw δ x`, sample paths start at `(x : ℝ)` almost surely. -/
theorem besqPathLaw_ae_eval_zero {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) :
    ∀ᵐ ω ∂besqPathLaw δ x, ω 0 = (x : ℝ) := by
  have hlaw := besqPathLaw_hasLaw_eval hδ x 0
  rw [ae_iff, show {ω : C(ℝ≥0, ℝ) | ¬ ω 0 = (x : ℝ)} =
      (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) ⁻¹' {(x : ℝ)}ᶜ from rfl,
    ← Measure.map_apply (ContinuousMap.measurable_eval 0) (measurableSet_singleton _).compl,
    hlaw.map_eq, besqKernel_zero, max_eq_left x.coe_nonneg,
    Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp

private lemma dense_rat_nnreal :
    Dense {t : ℝ≥0 | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = (t : ℝ)} := by
  rw [Metric.dense_iff]
  intro t ε hε
  obtain ⟨q, hqt1, hqt2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + ε by linarith)
  have hq_nn : 0 ≤ q := by exact_mod_cast (lt_of_le_of_lt t.coe_nonneg hqt1).le
  let q_nn : ℝ≥0 := ⟨(q : ℝ), by exact_mod_cast hq_nn⟩
  refine ⟨q_nn, ?_, ⟨q, hq_nn, rfl⟩⟩
  rw [Metric.mem_ball, NNReal.dist_eq]
  change |(q : ℝ) - (t : ℝ)| < ε
  rw [abs_of_pos (sub_pos.mpr hqt1)]
  linarith

/-- Under `besqPathLaw δ x`, sample paths remain almost surely nonnegative at all times
`t : ℝ≥0`. -/
theorem besqPathLaw_ae_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) :
    ∀ᵐ ω ∂besqPathLaw δ x, ∀ t : ℝ≥0, 0 ≤ ω t := by
  let Q : Set ℝ≥0 := {t : ℝ≥0 | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = (t : ℝ)}
  have hQ_count : Q.Countable := by
    refine (Set.countable_range (fun q : ℚ ↦ (q : ℝ).toNNReal)).mono ?_
    rintro t ⟨q, hq, hqt⟩
    exact ⟨q, NNReal.eq (by rw [Real.coe_toNNReal _ (by exact_mod_cast hq), hqt])⟩
  have hall_Q : ∀ᵐ ω ∂besqPathLaw δ x, ∀ t ∈ Q, 0 ≤ ω t := by
    rw [ae_ball_iff hQ_count]
    intro t _
    have hlaw := besqPathLaw_hasLaw_eval hδ x t
    have hmeas : MeasurableSet {y : ℝ | 0 ≤ y} := measurableSet_Ici
    rw [ae_iff]
    change (besqPathLaw δ x) ((fun ω : C(ℝ≥0, ℝ) ↦ ω t) ⁻¹' {y : ℝ | 0 ≤ y}ᶜ) = 0
    rw [← Measure.map_apply (ContinuousMap.measurable_eval t) hmeas.compl, hlaw.map_eq]
    exact ae_iff.mp (ae_nonneg_besqKernel δ t (x : ℝ))
  filter_upwards [hall_Q] with ω hω t
  exact (dense_rat_nnreal.closure_eq ▸ mem_univ t |> fun hmem ↦
    IsClosed.closure_subset (isClosed_Ici.preimage ω.continuous)
      (closure_mono (fun s hs ↦ hω s hs) hmem))

private lemma map_duplicate_besqChainLaw {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (x : ℝ) (k : Fin (m + 1)),
      (besqChainLaw δ x (m + 1) t).map (fun v : Fin (m + 1) → ℝ ↦
        Fin.insertNth (α := fun _ ↦ ℝ) k.castSucc (v k) v) =
        besqChainLaw δ x (m + 2) (Fin.insertNth (α := fun _ ↦ ℝ≥0) k.castSucc (t k) t)
  | 0, t, x, k => by
      fin_cases k
      rw [besqChainLaw_succ_succ, besqChainLaw_one]
      have hsnoc_eq : (fun v : Fin 1 → ℝ ↦
            Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin 2) (v 0) v) =
          fun v ↦ Fin.snoc (α := fun _ ↦ ℝ) v (v (Fin.last 0)) := by
        funext v; ext i; fin_cases i <;> rfl
      have ht_diff : (Fin.insertNth (α := fun _ ↦ ℝ≥0) (0 : Fin 2) (t 0) t) (Fin.last 1) -
          (Fin.insertNth (α := fun _ ↦ ℝ≥0) (0 : Fin 2) (t 0) t) (Fin.last 0).castSucc = 0 := by
        simp
      have _ht_cast : (Fin.insertNth (α := fun _ ↦ ℝ≥0) (0 : Fin 2) (t 0) t ∘ Fin.castSucc) 0 =
          t 0 := rfl
      change ((besqKernel δ (t 0) x).map (fun y _ ↦ y)).map
          (fun v : Fin 1 → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin 2) (v 0) v) =
        ((besqKernel δ (t 0) x).map (fun y _ ↦ y)).bind (fun v ↦
          (besqKernel δ ((Fin.insertNth (α := fun _ ↦ ℝ≥0) (0 : Fin 2) (t 0) t) (Fin.last 1) -
            (Fin.insertNth (α := fun _ ↦ ℝ≥0) (0 : Fin 2) (t 0) t) (Fin.last 0).castSucc)
            (v (Fin.last 0))).map (Fin.snoc (α := fun _ ↦ ℝ) v))
      rw [hsnoc_eq, ht_diff]
      have hbind : ((besqKernel δ (t 0) x).map (fun y _ ↦ y)).bind (fun v ↦
          (besqKernel δ 0 (v (Fin.last 0))).map (Fin.snoc (α := fun _ ↦ ℝ) v)) =
          ((besqKernel δ (t 0) x).map (fun y _ ↦ y)).bind (fun v ↦
            Measure.dirac (Fin.snoc (α := fun _ ↦ ℝ) v (v (Fin.last 0)))) := by
        refine Measure.bind_congr_right ?_
        have hnn := ae_nonneg_besqChainLaw hδ x 1 (fun _ ↦ t 0)
        rw [besqChainLaw_one] at hnn
        filter_upwards [hnn] with v hv
        rw [besqKernel_zero, max_eq_left (hv (Fin.last 0)), Measure.map_dirac]
      have hsnoc_meas : Measurable (fun v : Fin 1 → ℝ ↦
          Fin.snoc (α := fun _ ↦ ℝ) v (v (Fin.last 0))) :=
        measurable_finSnoc.comp (measurable_id.prodMk (measurable_pi_apply (Fin.last 0)))
      rw [hbind, Measure.bind_dirac_eq_map _ hsnoc_meas]
  | m + 1, t, x, k => by
      refine Fin.lastCases ?_ ?_ k
      · rw [besqChainLaw_succ_succ]
        have hsnoc_eq : (fun v : Fin (m + 2) → ℝ ↦
            Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (m + 1)).castSucc (v (Fin.last (m + 1))) v) =
            fun v ↦ Fin.snoc (α := fun _ ↦ ℝ) v (v (Fin.last (m + 1))) := by
          funext v; ext i
          refine Fin.lastCases ?_ ?_ i
          · have hsa : (Fin.last (m + 1)).castSucc.succAbove (Fin.last (m + 1)) =
                Fin.last (m + 2) := by
              rw [Fin.succAbove_of_le_castSucc] <;> simp
            rw [← hsa, Fin.insertNth_apply_succAbove]
            simp
          · intro r
            rcases lt_or_eq_of_le (Fin.le_last r) with hlt | rfl
            · have hsa : (Fin.last (m + 1)).castSucc.succAbove r = r.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ hlt
              rw [← hsa]
              exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)
                (Fin.last (m + 1)).castSucc (v (Fin.last (m + 1))) v r).trans
                (by rw [hsa, Fin.snoc_castSucc])
            · simp [Fin.insertNth_apply_same]
        have ht_diff : (Fin.insertNth (α := fun _ ↦ ℝ≥0) (Fin.last (m + 1)).castSucc
              (t (Fin.last (m + 1))) t) (Fin.last (m + 2)) -
            (Fin.insertNth (α := fun _ ↦ ℝ≥0) (Fin.last (m + 1)).castSucc
              (t (Fin.last (m + 1))) t) (Fin.last (m + 1)).castSucc = 0 := by
          have hsa : (Fin.last (m + 1)).castSucc.succAbove (Fin.last (m + 1)) =
              Fin.last (m + 2) := by
            rw [Fin.succAbove_of_le_castSucc] <;> simp
          have h1 : (Fin.insertNth (α := fun _ ↦ ℝ≥0) (Fin.last (m + 1)).castSucc
              (t (Fin.last (m + 1))) t) (Fin.last (m + 2)) = t (Fin.last (m + 1)) := by
            rw [← hsa, Fin.insertNth_apply_succAbove]
          have h2 : (Fin.insertNth (α := fun _ ↦ ℝ≥0) (Fin.last (m + 1)).castSucc
              (t (Fin.last (m + 1))) t) (Fin.last (m + 1)).castSucc = t (Fin.last (m + 1)) := by
            rw [Fin.insertNth_apply_same]
          rw [h1, h2, tsub_self]
        have ht_cast : Fin.insertNth (α := fun _ ↦ ℝ≥0) (Fin.last (m + 1)).castSucc
              (t (Fin.last (m + 1))) t ∘ Fin.castSucc = t := by
          funext r
          rcases lt_or_eq_of_le (Fin.le_last r) with hlt | rfl
          · have hsa : (Fin.last (m + 1)).castSucc.succAbove r = r.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ hlt
            rw [Function.comp_apply, ← hsa, Fin.insertNth_apply_succAbove]
          · simp [Fin.insertNth_apply_same]
        change (besqChainLaw δ x (m + 2) t).map
            (fun v : Fin (m + 2) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (m + 1)).castSucc (v (Fin.last (m + 1))) v) =
          (besqChainLaw δ x (m + 2)
              (Fin.insertNth (α := fun _ ↦ ℝ≥0) (Fin.last (m + 1)).castSucc
                (t (Fin.last (m + 1))) t ∘ Fin.castSucc)).bind fun v ↦
            (besqKernel δ ((Fin.insertNth (α := fun _ ↦ ℝ≥0) (Fin.last (m + 1)).castSucc
                (t (Fin.last (m + 1))) t) (Fin.last (m + 2)) -
              (Fin.insertNth (α := fun _ ↦ ℝ≥0) (Fin.last (m + 1)).castSucc
                (t (Fin.last (m + 1))) t) (Fin.last (m + 1)).castSucc)
              (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) v)
        rw [hsnoc_eq, ht_diff, ht_cast]
        have hbind : (besqChainLaw δ x (m + 2) t).bind (fun v ↦
            (besqKernel δ 0 (v (Fin.last (m + 1)))).map (Fin.snoc (α := fun _ ↦ ℝ) v)) =
            (besqChainLaw δ x (m + 2) t).bind (fun v ↦
              Measure.dirac (Fin.snoc (α := fun _ ↦ ℝ) v (v (Fin.last (m + 1))))) := by
          refine Measure.bind_congr_right ?_
          filter_upwards [ae_nonneg_besqChainLaw hδ x (m + 2) t] with v hv
          rw [besqKernel_zero, max_eq_left (hv (Fin.last (m + 1))), Measure.map_dirac]
        have hsnoc_meas : Measurable (fun v : Fin (m + 2) → ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) v (v (Fin.last (m + 1)))) :=
          measurable_finSnoc.comp (measurable_id.prodMk (measurable_pi_apply (Fin.last (m + 1))))
        rw [hbind, Measure.bind_dirac_eq_map _ hsnoc_meas]
      · intro j
        rw [besqChainLaw_succ_succ, besqChainLaw_succ_succ]
        have hins_meas : Measurable (fun v : Fin (m + 2) → ℝ ↦
            Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc.castSucc (v j.castSucc) v) := by
          refine Measurable.of_eval fun i ↦ ?_
          refine Fin.succAboveCases j.castSucc.castSucc ?_ ?_ i
          · change Measurable fun v : Fin (m + 2) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc.castSucc (v j.castSucc) v
                j.castSucc.castSucc
            simp_rw [Fin.insertNth_apply_same]
            exact measurable_pi_apply _
          · intro r
            change Measurable fun v : Fin (m + 2) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc.castSucc (v j.castSucc) v
                (j.castSucc.castSucc.succAbove r)
            simp_rw [Fin.insertNth_apply_succAbove]
            exact measurable_pi_apply _
        have hins_meas' : Measurable (fun u : Fin (m + 1) → ℝ ↦
            Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc (u j) u) := by
          refine Measurable.of_eval fun i ↦ ?_
          refine Fin.succAboveCases j.castSucc ?_ ?_ i
          · change Measurable fun u : Fin (m + 1) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc (u j) u j.castSucc
            simp_rw [Fin.insertNth_apply_same]
            exact measurable_pi_apply _
          · intro r
            change Measurable fun u : Fin (m + 1) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc (u j) u (j.castSucc.succAbove r)
            simp_rw [Fin.insertNth_apply_succAbove]
            exact measurable_pi_apply _
        rw [Measure.map_bind (measurable_besqStepKernel hδ _ m).aemeasurable hins_meas.aemeasurable]
        have hstep : (fun u : Fin (m + 1) → ℝ ↦
            ((besqKernel δ (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)
              (u (Fin.last m))).map (Fin.snoc (α := fun _ ↦ ℝ) u)).map
              (fun v : Fin (m + 2) → ℝ ↦
                Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc.castSucc (v j.castSucc) v)) =
            fun u : Fin (m + 1) → ℝ ↦
              (besqKernel δ ((Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc.castSucc
                  (t j.castSucc) t) (Fin.last (m + 2)) -
                (Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc.castSucc
                  (t j.castSucc) t) (Fin.last (m + 1)).castSucc)
                ((Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc (u j) u) (Fin.last (m + 1)))).map
                  (Fin.snoc (α := fun _ ↦ ℝ)
                    (Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc (u j) u)) := by
          funext u
          have hsnoc_u : Measurable (Fin.snoc (α := fun _ ↦ ℝ) u : ℝ → Fin (m + 2) → ℝ) :=
            measurable_finSnoc.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_map hins_meas hsnoc_u]
          have hsa_last : j.castSucc.castSucc.succAbove (Fin.last (m + 1)) =
              Fin.last (m + 2) := by
            rw [Fin.succAbove_of_le_castSucc]
            · simp
            · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.castSucc)
          have ht_last : (Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc.castSucc (t j.castSucc) t)
              (Fin.last (m + 2)) = t (Fin.last (m + 1)) := by
            rw [← hsa_last, Fin.insertNth_apply_succAbove]
          have hsa_prev : j.castSucc.castSucc.succAbove (Fin.last m).castSucc =
              (Fin.last (m + 1)).castSucc := by
            rw [Fin.succAbove_of_le_castSucc]
            · rfl
            · exact Fin.castSucc_le_castSucc_iff.mpr
                (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
          have ht_prev : (Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc.castSucc (t j.castSucc) t)
              (Fin.last (m + 1)).castSucc = t (Fin.last m).castSucc := by
            rw [← hsa_prev, Fin.insertNth_apply_succAbove]
          have hsa_u : j.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
            rw [Fin.succAbove_of_le_castSucc]
            · rfl
            · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)
          have hu_last : (Fin.insertNth (α := fun _ ↦ ℝ) j.castSucc (u j) u) (Fin.last (m + 1)) =
              u (Fin.last m) := by
            rw [← hsa_u, Fin.insertNth_apply_succAbove]
          rw [ht_last, ht_prev, hu_last]
          congr 1
          funext y
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Function.comp_apply, Fin.snoc_last]
            rw [← hsa_last, Fin.insertNth_apply_succAbove, Fin.snoc_last]
          · intro r
            simp only [Function.comp_apply, Fin.snoc_castSucc]
            refine Fin.succAboveCases j.castSucc ?_ ?_ r
            · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
            · intro q
              have hcast_sa : j.castSucc.castSucc.succAbove q.castSucc =
                  (j.castSucc.succAbove q).castSucc := by
                rcases lt_or_ge q j with hlt | hge
                · have hlt1 : q.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
                  rw [Fin.succAbove_of_castSucc_lt _ _ hlt1,
                    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt1)]
                · have hge1 : j.castSucc ≤ q.castSucc := Fin.castSucc_le_castSucc_iff.mpr hge
                  rw [Fin.succAbove_of_le_castSucc _ _ hge1,
                    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge1)]
                  rfl
              rw [← hcast_sa, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
                Fin.snoc_castSucc]
        rw [hstep, ← Measure.bind_map hins_meas'.aemeasurable
          (measurable_besqStepKernel hδ _ (m + 1)).aemeasurable,
          map_duplicate_besqChainLaw hδ (t ∘ Fin.castSucc) x j]
        have ht_ins : Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc ((t ∘ Fin.castSucc) j)
              (t ∘ Fin.castSucc) =
            Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc.castSucc (t j.castSucc) t ∘
              Fin.castSucc := by
          funext r
          refine Fin.succAboveCases j.castSucc ?_ ?_ r
          · rw [Fin.insertNth_apply_same, Function.comp_apply]
            change t j.castSucc = Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc.castSucc
              (t j.castSucc) t j.castSucc.castSucc
            rw [Fin.insertNth_apply_same]
          · intro q
            have hcast_sa : j.castSucc.castSucc.succAbove q.castSucc =
                (j.castSucc.succAbove q).castSucc := by
              rcases lt_or_ge q j with hlt | hge
              · have hlt1 : q.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt1,
                  Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt1)]
              · have hge1 : j.castSucc ≤ q.castSucc := Fin.castSucc_le_castSucc_iff.mpr hge
                rw [Fin.succAbove_of_le_castSucc _ _ hge1,
                  Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge1)]
                rfl
            change (Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc ((t ∘ Fin.castSucc) j)
                (t ∘ Fin.castSucc)) (j.castSucc.succAbove q) =
              (Fin.insertNth (α := fun _ ↦ ℝ≥0) j.castSucc.castSucc (t j.castSucc) t)
                (j.castSucc.succAbove q).castSucc
            rw [Fin.insertNth_apply_succAbove, ← hcast_sa, Fin.insertNth_apply_succAbove]
            rfl
        rw [ht_ins]

private lemma besqChainLaw_map_monotone {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {n m : ℕ} (t : Fin n → ℝ≥0) (x : ℝ) (f : Fin (m + 1) → Fin n),
      Monotone t → Monotone f →
      (besqChainLaw δ x n t).map (fun v (i : Fin (m + 1)) ↦ v (f i)) =
        besqChainLaw δ x (m + 1) (t ∘ f)
  | n, 0, t, x, f, ht, _ => by
      let f_emb : Fin 1 ↪o Fin n :=
        { toFun := f
          inj' := fun a b _ ↦ Subsingleton.elim a b
          map_rel_iff' := fun {a b} ↦ by
            have ha : a = 0 := Subsingleton.elim a 0
            have hb : b = 0 := Subsingleton.elim b 0
            rw [ha, hb]
            exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ }
      exact map_strictMono_besqChainLaw hδ x t f_emb ht
  | n, m + 1, t, x, f, ht, hf => by
      by_cases hinj : Function.Injective f
      · exact map_strictMono_besqChainLaw hδ x t
          (OrderEmbedding.ofStrictMono f (hf.strictMono_of_injective hinj)) ht
      · have hex : ∃ k : Fin (m + 1), f k.castSucc = f k.succ := by
          by_contra hno
          push Not at hno
          apply hinj
          intro a b hab
          by_contra hne
          have hlt_or_gt : a < b ∨ b < a := lt_or_gt_of_ne hne
          rcases hlt_or_gt with hlt | hlt
          · obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin (m + 1), k.castSucc = a ∧ k.succ ≤ b :=
              ⟨⟨a.1, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp b.isLt)⟩, Fin.ext rfl,
                Fin.mk_le_mk.mpr hlt⟩
            have h1 : f k.castSucc ≤ f k.succ := hf (Fin.castSucc_le_succ k)
            have h2 : f k.succ ≤ f b := hf hk2
            have h3 : f b ≤ f k.castSucc := by rw [hk1, hab]
            exact hno k (le_antisymm h1 (h2.trans h3))
          · obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin (m + 1), k.castSucc = b ∧ k.succ ≤ a :=
              ⟨⟨b.1, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp a.isLt)⟩, Fin.ext rfl,
                Fin.mk_le_mk.mpr hlt⟩
            have h1 : f k.castSucc ≤ f k.succ := hf (Fin.castSucc_le_succ k)
            have h2 : f k.succ ≤ f a := hf hk2
            have h3 : f a ≤ f k.castSucc := by rw [hk1, hab]
            exact hno k (le_antisymm h1 (h2.trans h3))
        obtain ⟨k, hk⟩ := hex
        let f' : Fin (m + 1) → Fin n := fun i ↦ f (k.castSucc.succAbove i)
        have hf'_mono : Monotone f' := hf.comp (Fin.strictMono_succAbove k.castSucc).monotone
        have hcomp : (fun v : Fin n → ℝ ↦ fun i : Fin (m + 2) ↦ v (f i)) =
            (fun u : Fin (m + 1) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) k.castSucc (u k) u) ∘
              fun v (i : Fin (m + 1)) ↦ v (f' i) := by
          funext v i
          refine Fin.succAboveCases k.castSucc ?_ ?_ i
          · rw [Function.comp_apply, Fin.insertNth_apply_same]
            have hsa : k.castSucc.succAbove k = k.succ := by
              rw [Fin.succAbove_of_le_castSucc]; rfl
            change v (f k.castSucc) = v (f (k.castSucc.succAbove k))
            rw [hsa, hk]
          · intro j
            rw [Function.comp_apply, Fin.insertNth_apply_succAbove]
        have hm1 : Measurable (fun v : Fin n → ℝ ↦ fun i : Fin (m + 1) ↦ v (f' i)) :=
          Measurable.of_eval fun _ ↦ measurable_pi_apply _
        have hm2 : Measurable (fun u : Fin (m + 1) → ℝ ↦
            Fin.insertNth (α := fun _ ↦ ℝ) k.castSucc (u k) u) := by
          refine Measurable.of_eval fun i ↦ ?_
          refine Fin.succAboveCases k.castSucc ?_ ?_ i
          · change Measurable fun u : Fin (m + 1) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) k.castSucc (u k) u k.castSucc
            simp_rw [Fin.insertNth_apply_same]
            exact measurable_pi_apply _
          · intro j
            change Measurable fun u : Fin (m + 1) → ℝ ↦
              Fin.insertNth (α := fun _ ↦ ℝ) k.castSucc (u k) u (k.castSucc.succAbove j)
            simp_rw [Fin.insertNth_apply_succAbove]
            exact measurable_pi_apply _
        rw [hcomp, ← Measure.map_map hm2 hm1,
          besqChainLaw_map_monotone hδ t x f' ht hf'_mono,
          map_duplicate_besqChainLaw hδ (t ∘ f') x k]
        congr 1
        funext i
        refine Fin.succAboveCases k.castSucc ?_ ?_ i
        · have hsa : k.castSucc.succAbove k = k.succ := by
            rw [Fin.succAbove_of_le_castSucc]; rfl
          rw [Fin.insertNth_apply_same, Function.comp_apply, Function.comp_apply]
          change t (f (k.castSucc.succAbove k)) = t (f k.castSucc)
          rw [hsa, hk]
        · intro j
          change Fin.insertNth (α := fun _ ↦ ℝ≥0) k.castSucc (t (f (k.castSucc.succAbove k)))
              (t ∘ f') (k.castSucc.succAbove j) = t (f (k.castSucc.succAbove j))
          rw [Fin.insertNth_apply_succAbove]
          rfl

/-- **Iterated kernel `lintegral` on a monotone grid**: for $\delta \ge 0$,
$x \in \mathbb{R}_{\ge 0}$, a monotone time vector `t : Fin (m + 1) → ℝ≥0`, and any measurable
`f : (Fin (m + 1) → ℝ) → ℝ≥0∞`, integrating `ω ↦ f (fun i ↦ ω (t i))` against `besqPathLaw δ x`
equals integrating `f` against `besqChainLaw δ (x : ℝ) (m + 1) t`. -/
theorem besqPathLaw_lintegral_grid {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) {m : ℕ}
    (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t)
    {f : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (fun i ↦ ω (t i)) ∂besqPathLaw δ x =
      ∫⁻ v, f v ∂besqChainLaw δ (x : ℝ) (m + 1) t := by
  have hm_ev : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ fun i : Fin (m + 1) ↦ ω (t i)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
  rw [← lintegral_map hf hm_ev]
  suffices hmap : (besqPathLaw δ x).map (fun ω : C(ℝ≥0, ℝ) ↦ fun i : Fin (m + 1) ↦ ω (t i)) =
      besqChainLaw δ (x : ℝ) (m + 1) t by
    rw [hmap]
  let I : Finset ℝ≥0 := Finset.univ.image t
  have hmem (i : Fin (m + 1)) : t i ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let e : Fin (m + 1) → I := fun i ↦ ⟨t i, hmem i⟩
  have he_mono : Monotone e := fun i j hij ↦ Subtype.mk_le_mk.mpr (ht hij)
  let g : Fin (m + 1) → Fin I.card := fun i ↦ (I.orderIsoOfFin rfl).symm (e i)
  have hg_mono : Monotone g := fun i j hij ↦ by
    rw [← (I.orderIsoOfFin rfl).le_iff_le]
    simpa [g] using he_mono hij
  have hm_e : Measurable (fun v : I → ℝ ↦ fun i : Fin (m + 1) ↦ v (e i)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hm_I : Measurable (fun v : Fin I.card → ℝ ↦
      fun u : I ↦ v ((I.orderIsoOfFin rfl).symm u)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp_eval : (fun ω : C(ℝ≥0, ℝ) ↦ fun i : Fin (m + 1) ↦ ω (t i)) =
      (fun v : I → ℝ ↦ fun i : Fin (m + 1) ↦ v (e i)) ∘ ContinuousMap.evalFinset I := by
    funext ω i; simp [ContinuousMap.evalFinset_apply, e]
  rw [hcomp_eval, ← Measure.map_map hm_e (ContinuousMap.measurable_evalFinset I),
    besqPathLaw_map_evalFinset hδ x I, besqProjectiveFamily_def, Measure.map_map hm_e hm_I]
  change (besqChainLaw δ (x : ℝ) I.card (I.orderEmbOfFin rfl)).map
      (fun v (i : Fin (m + 1)) ↦ v (g i)) = besqChainLaw δ (x : ℝ) (m + 1) t
  rw [besqChainLaw_map_monotone hδ _ (x : ℝ) g (Finset.orderEmbOfFin _ _).monotone hg_mono]
  congr 1
  funext i
  change (I.orderEmbOfFin rfl) ((I.orderIsoOfFin rfl).symm (e i)) = t i
  have := (I.orderIsoOfFin rfl).apply_symm_apply (e i)
  exact congrArg Subtype.val this

/-- Canonical nonnegative-valued path law `besqPathLawNN δ x` on `C(ℝ≥0, ℝ≥0)`, obtained by
clamping paths of `besqPathLaw δ x` via `Real.toNNReal` (which agrees a.s. with the identity). -/
@[expose] def besqPathLawNN (δ : ℝ) (x : ℝ≥0) : Measure C(ℝ≥0, ℝ≥0) :=
  (besqPathLaw δ x).map fun ω ↦
    ⟨fun t ↦ (ω t).toNNReal, continuous_real_toNNReal.comp ω.continuous⟩

/-- Definitional unfolding of `ProbabilityTheory.besqPathLawNN`. -/
theorem besqPathLawNN_def (δ : ℝ) (x : ℝ≥0) :
    besqPathLawNN δ x =
      (besqPathLaw δ x).map fun ω ↦
        ⟨fun t ↦ (ω t).toNNReal, continuous_real_toNNReal.comp ω.continuous⟩ := rfl

private lemma continuous_toNNRealPath :
    Continuous (fun ω : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ (ω t).toNNReal, continuous_real_toNNReal.comp ω.continuous⟩ : C(ℝ≥0, ℝ≥0))) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_real_toNNReal.comp continuous_eval)

private lemma continuous_coeNNRealPath :
    Continuous (fun ω : C(ℝ≥0, ℝ≥0) ↦
      (⟨fun t ↦ (ω t : ℝ), NNReal.continuous_coe.comp ω.continuous⟩ : C(ℝ≥0, ℝ))) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (NNReal.continuous_coe.comp continuous_eval)

/-- For $\delta \ge 0$ and $x \in \mathbb{R}_{\ge 0}$, `besqPathLawNN δ x` is a probability measure
on `C(ℝ≥0, ℝ≥0)`. -/
theorem isProbabilityMeasure_besqPathLawNN {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) :
    IsProbabilityMeasure (besqPathLawNN δ x) := by
  have := isProbabilityMeasure_besqPathLaw hδ x
  rw [besqPathLawNN_def]
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_toNNRealPath.measurable.aemeasurable).mpr inferInstance

/-- Pushing `besqPathLawNN δ x` forward along the subtype embedding `C(ℝ≥0, ℝ≥0) → C(ℝ≥0, ℝ)`
recovers `besqPathLaw δ x` for all $\delta \ge 0$. -/
theorem besqPathLaw_eq_map_coe {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ≥0) :
    besqPathLaw δ x = (besqPathLawNN δ x).map
      (fun ω : C(ℝ≥0, ℝ≥0) ↦
        (⟨fun t ↦ (ω t : ℝ), NNReal.continuous_coe.comp ω.continuous⟩ : C(ℝ≥0, ℝ))) := by
  rw [besqPathLawNN_def, Measure.map_map continuous_coeNNRealPath.measurable
    continuous_toNNRealPath.measurable]
  have hae : ((fun ω : C(ℝ≥0, ℝ≥0) ↦
      (⟨fun t ↦ (ω t : ℝ), NNReal.continuous_coe.comp ω.continuous⟩ : C(ℝ≥0, ℝ))) ∘
      fun ω : C(ℝ≥0, ℝ) ↦ (⟨fun t ↦ (ω t).toNNReal,
        continuous_real_toNNReal.comp ω.continuous⟩ : C(ℝ≥0, ℝ≥0))) =ᵐ[besqPathLaw δ x] id := by
    filter_upwards [besqPathLaw_ae_nonneg hδ x] with ω hω
    ext t
    exact Real.coe_toNNReal (ω t) (hω t)
  rw [Measure.map_congr hae, Measure.map_id]

/-- Canonical Bessel path law `besselPathLaw δ y` on `C(ℝ≥0, ℝ)` starting from `y : ℝ≥0`, defined
as the pushforward of `besqPathLaw δ (y ^ 2)` under `ω ↦ t ↦ Real.sqrt (ω t)`. -/
@[expose] def besselPathLaw (δ : ℝ) (y : ℝ≥0) : Measure C(ℝ≥0, ℝ) :=
  (besqPathLaw δ (y ^ 2)).map
    fun ω : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ Real.sqrt (ω t), Real.continuous_sqrt.comp ω.continuous⟩ : C(ℝ≥0, ℝ))

/-- Definitional unfolding of `ProbabilityTheory.besselPathLaw`. -/
theorem besselPathLaw_def (δ : ℝ) (y : ℝ≥0) :
    besselPathLaw δ y =
      (besqPathLaw δ (y ^ 2)).map
        fun ω : C(ℝ≥0, ℝ) ↦
          (⟨fun t ↦ Real.sqrt (ω t), Real.continuous_sqrt.comp ω.continuous⟩ : C(ℝ≥0, ℝ)) :=
  rfl

private lemma continuous_sqrtPath :
    Continuous (fun ω : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ Real.sqrt (ω t), Real.continuous_sqrt.comp ω.continuous⟩ : C(ℝ≥0, ℝ))) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (Real.continuous_sqrt.comp continuous_eval)

/-- Canonical nonnegative-valued Bessel path law `besselPathLawNN δ y` on `C(ℝ≥0, ℝ≥0)`. -/
@[expose] def besselPathLawNN (δ : ℝ) (y : ℝ≥0) : Measure C(ℝ≥0, ℝ≥0) :=
  (besqPathLawNN δ (y ^ 2)).map
    fun ω : C(ℝ≥0, ℝ≥0) ↦
      (⟨fun t ↦ NNReal.sqrt (ω t), NNReal.continuous_sqrt.comp ω.continuous⟩ : C(ℝ≥0, ℝ≥0))

/-- Definitional unfolding of `ProbabilityTheory.besselPathLawNN`. -/
theorem besselPathLawNN_def (δ : ℝ) (y : ℝ≥0) :
    besselPathLawNN δ y =
      (besqPathLawNN δ (y ^ 2)).map
        fun ω : C(ℝ≥0, ℝ≥0) ↦
          (⟨fun t ↦ NNReal.sqrt (ω t), NNReal.continuous_sqrt.comp ω.continuous⟩ : C(ℝ≥0, ℝ≥0)) :=
  rfl

private lemma continuous_nnrealSqrtPath :
    Continuous (fun ω : C(ℝ≥0, ℝ≥0) ↦
      (⟨fun t ↦ NNReal.sqrt (ω t), NNReal.continuous_sqrt.comp ω.continuous⟩ : C(ℝ≥0, ℝ≥0))) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (NNReal.continuous_sqrt.comp continuous_eval)

/-- For $\delta \ge 0$ and $y \in \mathbb{R}_{\ge 0}$, `besselPathLaw δ y` is a probability
measure on `C(ℝ≥0, ℝ)`. -/
theorem isProbabilityMeasure_besselPathLaw {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ≥0) :
    IsProbabilityMeasure (besselPathLaw δ y) := by
  have := isProbabilityMeasure_besqPathLaw hδ (y ^ 2)
  rw [besselPathLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff continuous_sqrtPath.measurable.aemeasurable).mpr
    inferInstance

/-- For $\delta \ge 0$ and $y \in \mathbb{R}_{\ge 0}$, `besselPathLawNN δ y` is a probability
measure on `C(ℝ≥0, ℝ≥0)`. -/
theorem isProbabilityMeasure_besselPathLawNN {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ≥0) :
    IsProbabilityMeasure (besselPathLawNN δ y) := by
  have := isProbabilityMeasure_besqPathLawNN hδ (y ^ 2)
  rw [besselPathLawNN_def]
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_nnrealSqrtPath.measurable.aemeasurable).mpr inferInstance

/-- Pushing `besselPathLawNN δ y` forward along `C(ℝ≥0, ℝ≥0) → C(ℝ≥0, ℝ)` recovers
`besselPathLaw δ y` for $\delta \ge 0$. -/
theorem besselPathLaw_eq_map_coe {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ≥0) :
    besselPathLaw δ y = (besselPathLawNN δ y).map
      (fun ω : C(ℝ≥0, ℝ≥0) ↦
        (⟨fun t ↦ (ω t : ℝ), NNReal.continuous_coe.comp ω.continuous⟩ : C(ℝ≥0, ℝ))) := by
  rw [besselPathLawNN_def, Measure.map_map continuous_coeNNRealPath.measurable
    continuous_nnrealSqrtPath.measurable, besselPathLaw_def, besqPathLaw_eq_map_coe hδ (y ^ 2),
    Measure.map_map continuous_sqrtPath.measurable continuous_coeNNRealPath.measurable]
  congr 1; funext ω; ext t; simp

/-- Under `besselPathLaw δ y`, sample paths start at `(y : ℝ)` almost surely. -/
theorem besselPathLaw_ae_eval_zero {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ≥0) :
    ∀ᵐ ω ∂besselPathLaw δ y, ω 0 = (y : ℝ) := by
  have hmeas : MeasurableSet {ω : C(ℝ≥0, ℝ) | ω 0 = (y : ℝ)} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  rw [besselPathLaw_def, ae_map_iff continuous_sqrtPath.measurable.aemeasurable hmeas]
  filter_upwards [besqPathLaw_ae_eval_zero hδ (y ^ 2)] with ω hω
  simp [hω]

/-- Under `besselPathLaw δ y`, sample paths remain almost surely nonnegative at all times. -/
theorem besselPathLaw_ae_nonneg {δ : ℝ} (_hδ : 0 ≤ δ) (y : ℝ≥0) :
    ∀ᵐ ω ∂besselPathLaw δ y, ∀ t : ℝ≥0, 0 ≤ ω t := by
  have hset : MeasurableSet {ω : C(ℝ≥0, ℝ) | ∀ t : ℝ≥0, 0 ≤ ω t} := by
    let Q : Set ℝ≥0 := {t : ℝ≥0 | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = (t : ℝ)}
    have hQ_count : Q.Countable := by
      refine (Set.countable_range (fun q : ℚ ↦ (q : ℝ).toNNReal)).mono ?_
      rintro t ⟨q, hq, hqt⟩
      exact ⟨q, NNReal.eq (by rw [Real.coe_toNNReal _ (by exact_mod_cast hq), hqt])⟩
    have heq : {ω : C(ℝ≥0, ℝ) | ∀ t : ℝ≥0, 0 ≤ ω t} = ⋂ t ∈ Q, {ω : C(ℝ≥0, ℝ) | 0 ≤ ω t} := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
      exact dense_rat_nnreal.closure_eq ▸ mem_univ t |> fun hmem ↦
        IsClosed.closure_subset (isClosed_Ici.preimage ω.continuous)
          (closure_mono (fun s hs ↦ h s hs) hmem)
    rw [heq]
    exact MeasurableSet.biInter hQ_count fun t _ ↦
      measurableSet_le measurable_const (ContinuousMap.measurable_eval t)
  rw [besselPathLaw_def, ae_map_iff continuous_sqrtPath.measurable.aemeasurable hset]
  exact .of_forall fun ω t ↦ Real.sqrt_nonneg (ω t)

/-- Squaring the paths of `besselPathLaw δ y` recovers `besqPathLaw δ (y ^ 2)`. -/
theorem besselPathLaw_map_sq {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ≥0) :
    (besselPathLaw δ y).map (fun ω ↦ (⟨fun t ↦ (ω t) ^ 2, ω.continuous.pow 2⟩ : C(ℝ≥0, ℝ))) =
      besqPathLaw δ (y ^ 2) := by
  have hsq_cont : Continuous (fun ω : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ (ω t) ^ 2, ω.continuous.pow 2⟩ : C(ℝ≥0, ℝ))) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.pow 2)
  rw [besselPathLaw_def, Measure.map_map hsq_cont.measurable continuous_sqrtPath.measurable]
  have hae : ((fun ω : C(ℝ≥0, ℝ) ↦ (⟨fun t ↦ (ω t) ^ 2, ω.continuous.pow 2⟩ : C(ℝ≥0, ℝ))) ∘
      fun ω : C(ℝ≥0, ℝ) ↦
        (⟨fun t ↦ Real.sqrt (ω t), Real.continuous_sqrt.comp ω.continuous⟩ : C(ℝ≥0, ℝ))) =ᵐ[
      besqPathLaw δ (y ^ 2)] id := by
    filter_upwards [besqPathLaw_ae_nonneg hδ (y ^ 2)] with ω hω
    ext t
    exact Real.sq_sqrt (hω t)
  rw [Measure.map_congr hae, Measure.map_id]

end CanonicalPathLaws

end ProbabilityTheory
