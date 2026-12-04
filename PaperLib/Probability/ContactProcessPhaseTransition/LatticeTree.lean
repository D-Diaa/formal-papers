module

public import PaperLib.Probability.ContactProcessPhaseTransition.SurvivalEvents
public import Mathlib.Probability.ConditionalProbability
import PaperLib.Probability.ContactProcessPhaseTransition.SubcriticalSharpness
import PaperLib.Probability.ContactProcessPhaseTransition.TreeTwoPhase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Probability.ContactProcessPhaseTransition.BezuidenhoutGrimmett

/-!
# Lattice, Regular-Tree, and Subcritical Bounded-Degree Contact Phase Transitions

This pillar leaf module declares two canonical published phase-transition megatheorems for the
continuous-time contact process with their `@[megatheorem_corollary]` consequences, and proves the
Mourrat–Valesin subcritical logarithmic mean-extinction theorem under standard Lean axioms:

1. **Bezuidenhout–Grimmett (1990) lattice phase-transition megatheorem**
   (`ProbabilityTheory.bezuidenhoutGrimmett_intLattice_phaseTransition`): critical extinction
   $\theta_{\mathbb{Z}^d}^{\mathrm{cp}}(\lambda_c(\mathbb{Z}^d), 0) = 0$ and supercritical
   conditional local survival probability $1$ on `SimpleGraph.intLatticeGraph d` for all $d \ge 1$,
   together with its full phase-transition corollaries on $\mathbb{Z}^d$, $\mathbb{Z}$, and
   $\mathbb{T}^2$ (including coincidence of weak and strong critical rates
   $\lambda_c^{(2)} = \lambda_c^{(1)}$).
2. **Pemantle–Liggett–Stacey–Zhang (1992, 1996) regular-tree two-phase-transition theorem**
   (`ProbabilityTheory.pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions`): strict
   separation $0 < \lambda_c^{(1)}(\mathbb{T}^d) < \lambda_c^{(2)}(\mathbb{T}^d) < \infty$,
   critical weak extinction, intermediate weak-without-local survival phase, and strong
   supercritical conditional local survival probability $1$ on `SimpleGraph.regularTreeGraph d` for
   all $d \ge 3$.
3. **Mourrat–Valesin (2016) subcritical logarithmic mean-extinction theorem**
   (`ProbabilityTheory.mourratValesin_subcritical_extinction`, proved under standard Lean axioms):
   uniform
   $C \log |V|$ expected extinction bound across finite bounded-degree graphs below
   $\lambda_c^{(1)}(\mathbb{T}^d)$, together with its universe-polymorphic `Type*` transport
   corollaries.

Base-case and sharpness witnesses (under standard Lean axioms) live in `SurvivalEvents.lean`,
`PhaseTransition.lean`,
and `RegularTree.lean` (zero `.megatheoremAx` dependencies).

## Main declarations

* `ProbabilityTheory.bezuidenhoutGrimmett_intLattice_phaseTransition`,
  `ProbabilityTheory.intLattice_phaseTransition`,
  `ProbabilityTheory.contactThetaVert_intLatticeGraph_at_crit_eq_zero`,
  `ProbabilityTheory.contactLocalTheta_intLatticeGraph_pos_of_gt`,
  `ProbabilityTheory.contactStrongCritRate_intLatticeGraph_eq`,
  `ProbabilityTheory.intLine_phaseTransition`,
  `ProbabilityTheory.contactStrongCritRate_intLineGraph_eq`,
  `ProbabilityTheory.contactStrongCritRate_regularTreeGraph_two_eq`.
* `ProbabilityTheory.pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions`,
  `ProbabilityTheory.regularTree_twoPhaseTransitions`,
  `ProbabilityTheory.contactCritRate_lt_contactStrongCritRate_regularTreeGraph`,
  `ProbabilityTheory.contactStrongCritRate_regularTreeGraph_lt_top`,
  `ProbabilityTheory.weak_without_local_survival_pos_regularTree`.
* `ProbabilityTheory.mourratValesin_subcritical_extinction`,
  `ProbabilityTheory.contactExpectedExtinctionTime_le_of_lt_regularTree_critRate`,
  `ProbabilityTheory.contactExpectedExtinctionTime_le_of_finset_degree_le`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Bezuidenhout–Grimmett (1990) lattice phase transition -/

section BezuidenhoutGrimmett

/-- **Bezuidenhout–Grimmett (1990) lattice phase-transition theorem**: on the $d$-dimensional
integer lattice `SimpleGraph.intLatticeGraph d` ($d \ge 1$), global survival from $\{0\}$ has
probability $0$ for every $\lambda \le \lambda_c(\mathbb{Z}^d)$ (in particular at criticality), and
for every $\lambda > \lambda_c(\mathbb{Z}^d)$, conditioned on global survival from $\{0\}$, the
origin survives locally with probability $1$.

Reference: C. Bezuidenhout and G. Grimmett, *The critical contact process dies out*, Ann. Probab.
18 (1990), 1462–1482. -/
theorem bezuidenhoutGrimmett_intLattice_phaseTransition {d : ℕ} (hd : 1 ≤ d) :
    (∀ rate : ℝ, ENNReal.ofReal rate ≤ contactCritRate (intLatticeGraph d) 0 →
      (contactGraphicalMeasure (Fin d → ℤ)).real
        (globalSurvivalEvent (intLatticeGraph d) rate {0}) = 0) ∧
    (∀ rate : ℝ, contactCritRate (intLatticeGraph d) 0 < ENNReal.ofReal rate →
      ((contactGraphicalMeasure (Fin d → ℤ))[|
        globalSurvivalEvent (intLatticeGraph d) rate {0}]).real
        (localSurvivalEvent (intLatticeGraph d) rate {0} 0) = 1) :=
  bezuidenhoutGrimmett_intLattice_phaseTransition_proof hd

/-- Full Bezuidenhout–Grimmett phase transition on `SimpleGraph.intLatticeGraph d` ($d \ge 1$) at
the origin $0$, combining our (under standard Lean axioms) critical window $0 <
\lambda_c(\mathbb{Z}^d) < \infty$ with
critical extinction and supercritical conditional local survival probability $1$. -/
theorem intLattice_phaseTransition {d : ℕ} (hd : 1 ≤ d) :
    contactCritRate (intLatticeGraph d) 0 < ⊤ ∧
    0 < (contactCritRate (intLatticeGraph d) 0).toReal ∧
    (∀ rate : ℝ, rate ≤ (contactCritRate (intLatticeGraph d) 0).toReal →
      (contactGraphicalMeasure (Fin d → ℤ)).real
        (globalSurvivalEvent (intLatticeGraph d) rate {0}) = 0) ∧
    (∀ rate : ℝ, (contactCritRate (intLatticeGraph d) 0).toReal < rate →
      0 < (contactGraphicalMeasure (Fin d → ℤ)).real
        (globalSurvivalEvent (intLatticeGraph d) rate {0}) ∧
      ((contactGraphicalMeasure (Fin d → ℤ))[|
        globalSurvivalEvent (intLatticeGraph d) rate {0}]).real
        (localSurvivalEvent (intLatticeGraph d) rate {0} 0) = 1) := by
  have hfin := contactCritRate_intLatticeGraph_lt_top hd 0
  have hbounds := intLatticeGraph_contactCritRate_bounds hd 0
  have hpos_enn : 0 < contactCritRate (intLatticeGraph d) 0 := hbounds.1.trans_le hbounds.2.1
  have hpos : 0 < (contactCritRate (intLatticeGraph d) 0).toReal :=
    ENNReal.toReal_pos hpos_enn.ne' hfin.ne
  obtain ⟨hcrit, hloc⟩ := bezuidenhoutGrimmett_intLattice_phaseTransition hd
  refine ⟨hfin, hpos, fun rate hle ↦ hcrit rate ?_, fun rate hgt ↦ ?_⟩
  · exact ENNReal.ofReal_le_of_le_toReal hle
  · have h0 : 0 ≤ rate := (hpos.trans hgt).le
    have hlt_enn : contactCritRate (intLatticeGraph d) 0 < ENNReal.ofReal rate :=
      (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).mpr hgt
    refine ⟨?_, hloc rate hlt_enn⟩
    rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    exact contactThetaVert_pos_of_contactCritRate_lt (intLatticeGraph d) h0 hlt_enn

/-- Critical extinction of the contact process on $\mathbb{Z}^d$ ($d \ge 1$) at any vertex $x$:
$\theta_{\mathbb{Z}^d}^{\mathrm{cp}}(\lambda_c(\mathbb{Z}^d), x) = 0$. -/
theorem contactThetaVert_intLatticeGraph_at_crit_eq_zero {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    contactThetaVert (intLatticeGraph d) (contactCritRate (intLatticeGraph d) x).toReal x = 0 := by
  rw [contactCritRate_intLatticeGraph_eq x, contactThetaVert_intLatticeGraph_eq _ x,
    ← contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
  exact (intLattice_phaseTransition hd).2.2.1 _ le_rfl

/-- Strict positivity of local survival probability on $\mathbb{Z}^d$ ($d \ge 1$) for every
supercritical infection rate $\lambda > \lambda_c(\mathbb{Z}^d)$. -/
theorem contactLocalTheta_intLatticeGraph_pos_of_gt {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ)
    {rate : ℝ} (hgt : (contactCritRate (intLatticeGraph d) x).toReal < rate) :
    0 < contactLocalTheta (intLatticeGraph d) rate {x} x := by
  rw [contactCritRate_intLatticeGraph_eq x] at hgt
  obtain ⟨_, _, _, hsup⟩ := intLattice_phaseTransition hd
  obtain ⟨hglob_pos, hcond_eq⟩ := hsup rate hgt
  let S_g := globalSurvivalEvent (intLatticeGraph d) rate {0}
  let S_l := localSurvivalEvent (intLatticeGraph d) rate {0} 0
  have hsub : S_l ⊆ S_g := localSurvivalEvent_subset_globalSurvivalEvent _ _ _ _
  have hmg := measurableSet_globalSurvivalEvent (intLatticeGraph d) rate {0}
  have heq_real : contactLocalTheta (intLatticeGraph d) rate {0} 0 =
      (contactGraphicalMeasure (Fin d → ℤ)).real S_g := by
    have hcond : ((contactGraphicalMeasure (Fin d → ℤ))[|S_g]) S_l =
        (contactGraphicalMeasure (Fin d → ℤ) S_g)⁻¹ *
          contactGraphicalMeasure (Fin d → ℤ) (S_g ∩ S_l) :=
      cond_apply hmg (contactGraphicalMeasure (Fin d → ℤ)) S_l
    rw [Set.inter_eq_right.mpr hsub] at hcond
    rw [measureReal_def, hcond, ENNReal.toReal_mul, ENNReal.toReal_inv] at hcond_eq
    rw [contactLocalTheta_def, measureReal_def, measureReal_def]
    have hpos_toReal : (contactGraphicalMeasure (Fin d → ℤ) S_g).toReal ≠ 0 :=
      (measureReal_def _ _ ▸ hglob_pos).ne'
    exact ((inv_mul_eq_one₀ hpos_toReal).mp hcond_eq).symm
  have htrans := (intLatticeTranslateIso x).contactLocalTheta_eq rate {0} 0
  have hx0 : intLatticeTranslateIso x 0 = x := by simp
  rw [Set.image_singleton, hx0] at htrans
  rw [← htrans, heq_real]
  exact hglob_pos

/-- Coincidence of weak and strong critical infection rates on $\mathbb{Z}^d$ ($d \ge 1$):
$\lambda_c^{(2)}(\mathbb{Z}^d, x) = \lambda_c^{\mathrm{cp}}(\mathbb{Z}^d, x)$. -/
theorem contactStrongCritRate_intLatticeGraph_eq {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) :
    contactStrongCritRate (intLatticeGraph d) x = contactCritRate (intLatticeGraph d) x := by
  refine le_antisymm ?_ (contactCritRate_le_contactStrongCritRate (intLatticeGraph d) x)
  have hfin := contactCritRate_intLatticeGraph_lt_top hd x
  have hbounds := intLatticeGraph_contactCritRate_bounds hd x
  have hpos : 0 < (contactCritRate (intLatticeGraph d) x).toReal :=
    ENNReal.toReal_pos (hbounds.1.trans_le hbounds.2.1).ne' hfin.ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let r : ℝ := (contactCritRate (intLatticeGraph d) x).toReal + (ε : ℝ)
  have hr_gt : (contactCritRate (intLatticeGraph d) x).toReal < r := by
    dsimp only [r]; linarith [show (0 : ℝ) < (ε : ℝ) from hε]
  have hr_nn : 0 ≤ r := (hpos.trans hr_gt).le
  have hmem : ENNReal.ofReal r ∈
      ENNReal.ofReal ''
        {rate : ℝ | 0 ≤ rate ∧ 0 < contactLocalTheta (intLatticeGraph d) rate {x} x} :=
    ⟨r, ⟨hr_nn, contactLocalTheta_intLatticeGraph_pos_of_gt hd x hr_gt⟩, rfl⟩
  rw [contactStrongCritRate_def]
  refine (sInf_le hmem).trans_eq ?_
  dsimp only [r]
  rw [ENNReal.ofReal_add hpos.le (NNReal.coe_nonneg ε),
    ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_coe_nnreal]

/-- Full one-dimensional Bezuidenhout–Grimmett phase transition on `SimpleGraph.intLineGraph`,
transferred from $\mathbb{Z}^1$ via `SimpleGraph.intLatticeOneIso`. -/
theorem intLine_phaseTransition :
    contactCritRate intLineGraph 0 < ⊤ ∧
    0 < (contactCritRate intLineGraph 0).toReal ∧
    (∀ rate : ℝ, rate ≤ (contactCritRate intLineGraph 0).toReal →
      (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0}) = 0) ∧
    (∀ rate : ℝ, (contactCritRate intLineGraph 0).toReal < rate →
      0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0}) ∧
      ((contactGraphicalMeasure ℤ)[|globalSurvivalEvent intLineGraph rate {0}]).real
        (localSurvivalEvent intLineGraph rate {0} 0) = 1) := by
  obtain ⟨hfin1, hpos1, hext1, hsup1⟩ := intLattice_phaseTransition (d := 1) le_rfl
  rw [contactCritRate_intLineGraph_eq_intLatticeGraph_one]
  have hmp := measurePreserving_comapGraphicalSample intLatticeOneIso.injective
  have h0 : intLatticeOneIso (0 : Fin 1 → ℤ) = 0 := rfl
  have hmeas_eq (rate : ℝ) :
      (contactGraphicalMeasure (Fin 1 → ℤ))
          (globalSurvivalEvent (intLatticeGraph 1) rate {0}) =
        (contactGraphicalMeasure ℤ) (globalSurvivalEvent intLineGraph rate {0}) ∧
      (contactGraphicalMeasure (Fin 1 → ℤ))
          (globalSurvivalEvent (intLatticeGraph 1) rate {0} ∩
            localSurvivalEvent (intLatticeGraph 1) rate {0} 0) =
        (contactGraphicalMeasure ℤ)
          (globalSurvivalEvent intLineGraph rate {0} ∩
            localSurvivalEvent intLineGraph rate {0} 0) := by
    have hpre_g := preimage_globalSurvivalEvent_comapGraphicalSample_iso intLatticeOneIso rate {0}
    have hpre_l := preimage_localSurvivalEvent_comapGraphicalSample_iso intLatticeOneIso rate {0} 0
    simp only [Set.image_singleton, h0] at hpre_g hpre_l
    have hmg := measurableSet_globalSurvivalEvent (intLatticeGraph 1) rate {0}
    have hml := measurableSet_localSurvivalEvent (intLatticeGraph 1) rate {0} 0
    exact ⟨by rw [← hmp.measure_preimage hmg.nullMeasurableSet, hpre_g],
      by rw [← hmp.measure_preimage (hmg.inter hml).nullMeasurableSet, Set.preimage_inter,
        hpre_g, hpre_l]⟩
  refine ⟨hfin1, hpos1, fun rate hle ↦ ?_, fun rate hgt ↦ ?_⟩
  · rw [Measure.real_def, ← (hmeas_eq rate).1, ← Measure.real_def]
    exact hext1 rate hle
  · obtain ⟨hp, hc⟩ := hsup1 rate hgt
    obtain ⟨hmg_eq, hmgl_eq⟩ := hmeas_eq rate
    refine ⟨by rwa [Measure.real_def, ← hmg_eq, ← Measure.real_def], ?_⟩
    rw [Measure.real_def, cond_apply (measurableSet_globalSurvivalEvent intLineGraph rate {0}),
      ← hmg_eq, ← hmgl_eq,
      ← cond_apply (measurableSet_globalSurvivalEvent (intLatticeGraph 1) rate {0}),
      ← Measure.real_def]
    exact hc

/-- Coincidence of weak and strong critical infection rates on `SimpleGraph.intLineGraph`. -/
theorem contactStrongCritRate_intLineGraph_eq (z : ℤ) :
    contactStrongCritRate intLineGraph z = contactCritRate intLineGraph z := by
  have h1 : contactStrongCritRate intLineGraph 0 = contactCritRate intLineGraph 0 := by
    have h0 : intLatticeOneIso (0 : Fin 1 → ℤ) = 0 := rfl
    rw [contactCritRate_intLineGraph_eq_intLatticeGraph_one, ← h0,
      ← intLatticeOneIso.contactStrongCritRate_eq (0 : Fin 1 → ℤ),
      contactStrongCritRate_intLatticeGraph_eq le_rfl 0]
  have htrans : (intLineTranslateIso z) 0 = z := by simp
  rw [contactCritRate_intLineGraph_eq z, ← htrans,
    ← (intLineTranslateIso z).contactStrongCritRate_eq 0, h1]

/-- Sharpness of `3 ≤ d` for strict separation of weak and strong critical rates on regular trees:
at `d = 2`, $\mathbb{T}^2 \simeq_g \mathbb{Z}$ satisfies
$\lambda_c^{(2)}(\mathbb{T}^2, o) = \lambda_c^{(1)}(\mathbb{T}^2, o)$. -/
theorem contactStrongCritRate_regularTreeGraph_two_eq :
    contactStrongCritRate (regularTreeGraph 2) (regularTreeRoot 2) =
      contactCritRate (regularTreeGraph 2) (regularTreeRoot 2) := by
  rw [contactCritRate_regularTreeGraph_two_eq_intLineGraph, ← regularTreeTwoIsoIntLine_root,
    regularTreeTwoIsoIntLine.contactStrongCritRate_eq (regularTreeRoot 2),
    regularTreeTwoIsoIntLine_root, contactStrongCritRate_intLineGraph_eq 0]

end BezuidenhoutGrimmett

/-! ### Pemantle–Liggett–Stacey–Zhang (1992, 1996) regular-tree two-phase transition -/

section RegularTreeTwoPhaseTransitions

/-- **Pemantle–Liggett–Stacey–Zhang (1992, 1996) regular-tree two-phase-transition theorem**:
on the infinite $d$-regular tree `SimpleGraph.regularTreeGraph d` ($d \ge 3$) with root
`o := regularTreeRoot d`, the weak and strong critical rates satisfy
$\lambda_c^{(1)}(\mathbb{T}^d) < \lambda_c^{(2)}(\mathbb{T}^d) < \infty$, global survival has
probability $0$ for $\lambda \le \lambda_c^{(1)}(\mathbb{T}^d)$, local survival has probability $0$
for $\lambda_c^{(1)}(\mathbb{T}^d) < \lambda \le \lambda_c^{(2)}(\mathbb{T}^d)$, and conditioned on
global survival the root survives locally with probability $1$ for
$\lambda > \lambda_c^{(2)}(\mathbb{T}^d)$.

References: R. Pemantle, *The contact process on trees*, Ann. Probab. 20 (1992), 2089–2116;
T. M. Liggett, *Multiple transition points for the contact process on the binary tree*, Ann.
Probab. 24 (1996), 1675–1682; A. M. Stacey, *The existence of an intermediate phase for the contact
process on trees*, Ann. Probab. 24 (1996), 1711–1726; Y. Zhang, *The complete convergence theorem of
the contact process on trees*, Ann. Probab. 24 (1996), 1408–1443. -/
theorem pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions {d : ℕ} (hd : 3 ≤ d) :
    let o := regularTreeRoot d
    let T := regularTreeGraph d
    contactCritRate T o < contactStrongCritRate T o ∧
    contactStrongCritRate T o < ⊤ ∧
    (∀ rate : ℝ, ENNReal.ofReal rate ≤ contactCritRate T o →
      (contactGraphicalMeasure (RegularTreeVertex d)).real
        (globalSurvivalEvent T rate {o}) = 0) ∧
    (∀ rate : ℝ, contactCritRate T o < ENNReal.ofReal rate →
      ENNReal.ofReal rate ≤ contactStrongCritRate T o →
      contactLocalTheta T rate {o} o = 0) ∧
    (∀ rate : ℝ, contactStrongCritRate T o < ENNReal.ofReal rate →
      ((contactGraphicalMeasure (RegularTreeVertex d))[|globalSurvivalEvent T rate {o}]).real
        (localSurvivalEvent T rate {o} o) = 1) :=
  pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions_proof hd

/-- Full Pemantle–Liggett–Stacey–Zhang three-regime dichotomy on $\mathbb{T}^d$ ($d \ge 3$),
combining (under standard Lean axioms) positivity $0 < \lambda_c^{(1)}(\mathbb{T}^d)$ and
supercritical global survival
with strict separation $\lambda_c^{(1)} < \lambda_c^{(2)} < \infty$ and conditional local survival
probability $1$ above $\lambda_c^{(2)}$. -/
theorem regularTree_twoPhaseTransitions {d : ℕ} (hd : 3 ≤ d) :
    let o := regularTreeRoot d
    let T := regularTreeGraph d
    0 < contactCritRate T o ∧
    contactCritRate T o < contactStrongCritRate T o ∧
    contactStrongCritRate T o < ⊤ ∧
    (∀ rate : ℝ, ENNReal.ofReal rate ≤ contactCritRate T o →
      (contactGraphicalMeasure (RegularTreeVertex d)).real
        (globalSurvivalEvent T rate {o}) = 0) ∧
    (∀ rate : ℝ, contactCritRate T o < ENNReal.ofReal rate →
      ENNReal.ofReal rate ≤ contactStrongCritRate T o →
      0 < (contactGraphicalMeasure (RegularTreeVertex d)).real
        (globalSurvivalEvent T rate {o}) ∧
      contactLocalTheta T rate {o} o = 0) ∧
    (∀ rate : ℝ, contactStrongCritRate T o < ENNReal.ofReal rate →
      0 < (contactGraphicalMeasure (RegularTreeVertex d)).real
        (globalSurvivalEvent T rate {o}) ∧
      ((contactGraphicalMeasure (RegularTreeVertex d))[|globalSurvivalEvent T rate {o}]).real
        (localSurvivalEvent T rate {o} o) = 1) := by
  obtain ⟨hsep, hfin2, hext, hmid, hstrong⟩ :=
    pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions hd
  refine ⟨contactCritRate_regularTreeGraph_pos (by omega) (regularTreeRoot d), hsep, hfin2, hext,
    fun rate h1 h2 ↦ ⟨?_, hmid rate h1 h2⟩, fun rate h2 ↦ ⟨?_, hstrong rate h2⟩⟩
  · have hr0 : 0 ≤ rate :=
      (ENNReal.ofReal_pos.mp (zero_le.trans_lt h1)).le
    rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    exact contactThetaVert_pos_of_contactCritRate_lt (regularTreeGraph d) hr0 h1
  · have hr0 : 0 ≤ rate :=
      (ENNReal.ofReal_pos.mp (zero_le.trans_lt (hsep.trans h2))).le
    rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    exact contactThetaVert_pos_of_contactCritRate_lt (regularTreeGraph d) hr0 (hsep.trans h2)

/-- Strict separation $\lambda_c^{(1)}(\mathbb{T}^d, o) < \lambda_c^{(2)}(\mathbb{T}^d, o)$ for
all $d \ge 3$. -/
theorem contactCritRate_lt_contactStrongCritRate_regularTreeGraph {d : ℕ} (hd : 3 ≤ d) :
    contactCritRate (regularTreeGraph d) (regularTreeRoot d) <
      contactStrongCritRate (regularTreeGraph d) (regularTreeRoot d) :=
  (pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions hd).1

/-- Finiteness $\lambda_c^{(2)}(\mathbb{T}^d, o) < \infty$ for all $d \ge 3$. -/
theorem contactStrongCritRate_regularTreeGraph_lt_top {d : ℕ} (hd : 3 ≤ d) :
    contactStrongCritRate (regularTreeGraph d) (regularTreeRoot d) < ⊤ :=
  (pemantleLiggettStaceyZhang_regularTree_twoPhaseTransitions hd).2.1

/-- Strictly positive probability of weak-without-local survival
$S_{\mathrm{global}} \setminus S_{\mathrm{local}}$ throughout the intermediate phase
$(\lambda_c^{(1)}(\mathbb{T}^d), \lambda_c^{(2)}(\mathbb{T}^d)]$ for every $d \ge 3$. -/
theorem weak_without_local_survival_pos_regularTree {d : ℕ} (hd : 3 ≤ d) {rate : ℝ}
    (h1 : contactCritRate (regularTreeGraph d) (regularTreeRoot d) < ENNReal.ofReal rate)
    (h2 : ENNReal.ofReal rate ≤ contactStrongCritRate (regularTreeGraph d) (regularTreeRoot d)) :
    0 < (contactGraphicalMeasure (RegularTreeVertex d)).real
      (globalSurvivalEvent (regularTreeGraph d) rate {regularTreeRoot d} \
        localSurvivalEvent (regularTreeGraph d) rate {regularTreeRoot d} (regularTreeRoot d)) := by
  obtain ⟨_, _, _, _, hmid, _⟩ := regularTree_twoPhaseTransitions hd
  obtain ⟨hglob_pos, hloc_zero⟩ := hmid rate h1 h2
  let S_g := globalSurvivalEvent (regularTreeGraph d) rate {regularTreeRoot d}
  let S_l := localSurvivalEvent (regularTreeGraph d) rate {regularTreeRoot d} (regularTreeRoot d)
  have hunion : S_g = (S_g \ S_l) ∪ S_l :=
    (Set.sdiff_union_of_subset (localSurvivalEvent_subset_globalSurvivalEvent _ _ _ _)).symm
  have hle : (contactGraphicalMeasure (RegularTreeVertex d)).real S_g ≤
      (contactGraphicalMeasure (RegularTreeVertex d)).real (S_g \ S_l) +
        (contactGraphicalMeasure (RegularTreeVertex d)).real S_l := by
    conv_lhs => rw [hunion]
    exact measureReal_union_le _ _
  rw [contactLocalTheta_def] at hloc_zero
  linarith

end RegularTreeTwoPhaseTransitions

/-! ### Mourrat–Valesin (2016) subcritical logarithmic mean-extinction bound -/

section MourratValesin

/-- **Mourrat–Valesin (2016) subcritical logarithmic extinction theorem**: for every degree
bound $d \in \mathbb{N}$ and infection rate $\lambda$ strictly below the weak critical threshold
$\lambda_c^{(1)}(\mathbb{T}^d)$ of the $d$-regular tree, there exists a uniform constant $C > 0$
such that every finite graph $G = (V, E)$ with $|V| \ge 2$ and maximum degree at most $d$ has
integrable full-occupancy survival tail on $(0, \infty)$ and expected extinction time at most
$C \log |V|$.

Reference: J.-C. Mourrat and D. Valesin, *Phase transition of the contact process on random regular
graphs*, Electron. J. Probab. 21 (2016), no. 31, 1–17. -/
theorem mourratValesin_subcritical_extinction (d : ℕ) (rate : ℝ)
    (hrate : ENNReal.ofReal rate < contactCritRate (regularTreeGraph d) (regularTreeRoot d)) :
    ∃ C > 0, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      2 ≤ Fintype.card V →
      (∀ u : V, (G.neighborSet u).ncard ≤ d) →
      IntegrableOn (fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ)
        (Set.Ioi (0 : ℝ)) volume ∧
      contactExpectedExtinctionTime G rate ≤ C * Real.log (Fintype.card V : ℝ) := by
  cases d with
  | zero =>
    have hsub : max rate 0 * ((0 : ℕ) : ℝ) < 1 := by simp
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨1 / (1 - max rate 0 * ((0 : ℕ) : ℝ)) +
        1 / ((1 - max rate 0 * ((0 : ℕ) : ℝ)) * Real.log 2), ?_, fun V _ G hcard hdeg ↦ ?_⟩
    · have h1 : 0 < 1 - max rate 0 * ((0 : ℕ) : ℝ) := sub_pos.mpr hsub
      positivity
    · exact ⟨integrableOn_contactSemigroup_univ_of_mul_lt_one G rate hdeg hsub,
        contactExpectedExtinctionTime_le_log_of_mul_lt_one G rate hcard hdeg hsub⟩
  | succ k =>
    obtain ⟨lam₀, t₀, _, hrate_le, ht₀_pos, hhalf⟩ :=
      exists_time_infectedMass_le_half_regularTree k rate hrate
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let α : ℝ := Real.log 2 / t₀
    have hα_pos : 0 < α := div_pos hlog2_pos ht₀_pos
    refine ⟨2 / α + 1 / (α * Real.log 2), by positivity, fun V _ G hcard hdeg ↦ ?_⟩
    classical
    have hstep (ξ : Finset V) :
        contactSemigroup G lam₀ t₀ infectedMassObs ξ ≤
          (1 / 2 : ℝ) * infectedMassObs ξ := by
      induction ξ using Finset.induction_on with
      | empty => simp
      | @insert x s hxs ih =>
        have hunion : insert x s = {x} ∪ s := by ext y; simp
        rw [hunion]
        have hsub_u :=
          contactSemigroup_union_le G lam₀ infectedMassObs_union_le ht₀_pos.le {x} s
        have hcard_u : infectedMassObs ({x} ∪ s) = 1 + infectedMassObs s := by
          rw [← hunion, infectedMassObs_apply, Finset.card_insert_of_notMem hxs,
            infectedMassObs_apply]
          push_cast; ring
        have hsing := hhalf V G hdeg x
        linarith
    have hiter (n : ℕ) (ξ : Finset V) :
        contactSemigroup G lam₀ ((n : ℝ) * t₀) infectedMassObs ξ ≤
          (1 / 2 : ℝ) ^ n * infectedMassObs ξ := by
      induction n generalizing ξ with
      | zero => simp
      | succ n ih =>
        have ht_eq : ((n + 1 : ℕ) : ℝ) * t₀ = (n : ℝ) * t₀ + t₀ := by push_cast; ring
        rw [ht_eq, contactSemigroup_add]
        have h1 : contactSemigroup G lam₀ ((n : ℝ) * t₀)
            (contactSemigroup G lam₀ t₀ infectedMassObs) ξ ≤
            contactSemigroup G lam₀ ((n : ℝ) * t₀)
              (fun η ↦ (1 / 2 : ℝ) * infectedMassObs η) ξ :=
          contactSemigroup_mono_fun G lam₀ (by positivity) hstep ξ
        have h2 : contactSemigroup G lam₀ ((n : ℝ) * t₀)
            (fun η ↦ (1 / 2 : ℝ) * infectedMassObs η) ξ =
            (1 / 2 : ℝ) * contactSemigroup G lam₀ ((n : ℝ) * t₀) infectedMassObs ξ := by
          change contactSemigroup G lam₀ ((n : ℝ) * t₀)
            ((1 / 2 : ℝ) • infectedMassObs) ξ = _
          rw [contactSemigroup_def, map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def]
        rw [h2] at h1
        calc contactSemigroup G lam₀ ((n : ℝ) * t₀)
              (contactSemigroup G lam₀ t₀ infectedMassObs) ξ
            ≤ (1 / 2 : ℝ) *
                contactSemigroup G lam₀ ((n : ℝ) * t₀) infectedMassObs ξ := h1
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * infectedMassObs ξ) :=
              mul_le_mul_of_nonneg_left (ih ξ) (by positivity)
          _ = (1 / 2 : ℝ) ^ (n + 1) * infectedMassObs ξ := by rw [pow_succ']; ring
    have hexp_bound {t : ℝ} (ht : 0 ≤ t) :
        contactSemigroup G rate t contactSurvObs Finset.univ ≤
          (2 * (Fintype.card V : ℝ)) * Real.exp (-α * t) := by
      let n : ℕ := ⌊t / t₀⌋₊
      have hn_le : (n : ℝ) * t₀ ≤ t := by
        have h := Nat.floor_le (div_nonneg ht ht₀_pos.le)
        exact (le_div_iff₀ ht₀_pos).mp h
      have hlt_succ : t < ((n + 1 : ℕ) : ℝ) * t₀ := by
        have h := Nat.lt_floor_add_one (t / t₀)
        have h' : t / t₀ < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
        exact (div_lt_iff₀ ht₀_pos).mp h'
      have hsurv_le :
          contactSemigroup G rate t contactSurvObs Finset.univ ≤
            (1 / 2 : ℝ) ^ n * (Fintype.card V : ℝ) := by
        calc contactSemigroup G rate t contactSurvObs Finset.univ
            ≤ contactSemigroup G lam₀ t contactSurvObs Finset.univ :=
              contactSemigroup_le_of_le contactSurvObs_mono le_rfl hrate_le ht Finset.univ
          _ ≤ contactSemigroup G lam₀ ((n : ℝ) * t₀) contactSurvObs Finset.univ :=
              contactSemigroup_contactSurvObs_anti G lam₀ (by positivity) hn_le Finset.univ
          _ ≤ contactSemigroup G lam₀ ((n : ℝ) * t₀) infectedMassObs Finset.univ :=
              contactSemigroup_mono_fun G lam₀ (by positivity)
                contactSurvObs_le_infectedMassObs Finset.univ
          _ ≤ (1 / 2 : ℝ) ^ n * infectedMassObs (Finset.univ : Finset V) :=
              hiter n Finset.univ
          _ = (1 / 2 : ℝ) ^ n * (Fintype.card V : ℝ) := by
              rw [infectedMassObs_apply, Finset.card_univ]
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-α * t) := by
        have harg : -(((n + 1 : ℕ) : ℝ) * Real.log 2) ≤ -α * t := by
          have hmul : α * t ≤ α * (((n + 1 : ℕ) : ℝ) * t₀) :=
            mul_le_mul_of_nonneg_left hlt_succ.le hα_pos.le
          have hsimp :
              α * (((n + 1 : ℕ) : ℝ) * t₀) = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
            dsimp only [α]; field_simp [ht₀_pos.ne']
          linarith
        have hexp_eq :
            Real.exp (-(((n + 1 : ℕ) : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ (n + 1) := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two, ← inv_pow, one_div]
        have hexp_le : (1 / 2 : ℝ) ^ (n + 1) ≤ Real.exp (-α * t) :=
          hexp_eq ▸ Real.exp_le_exp.mpr harg
        rw [pow_succ'] at hexp_le
        linarith
      calc contactSemigroup G rate t contactSurvObs Finset.univ
          ≤ (1 / 2 : ℝ) ^ n * (Fintype.card V : ℝ) := hsurv_le
        _ ≤ (2 * Real.exp (-α * t)) * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
        _ = (2 * (Fintype.card V : ℝ)) * Real.exp (-α * t) := by ring
    let f : ℝ → ℝ := fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ
    have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) 0).const_mul
        (2 * (Fintype.card V : ℝ))).mono' ?_ ?_
      · exact (continuous_jumpSemigroup_eval (contactJumpRate G rate) contactSurvObs
          Finset.univ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (contactSemigroup_contactSurvObs_nonneg G rate ht.le _)]
        exact hexp_bound ht.le
    refine ⟨hf_int, ?_⟩
    have hN_ge : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    have hlogN_ge : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log zero_lt_two hN_ge
    let t_star : ℝ := Real.log (2 * (Fintype.card V : ℝ)) / α
    have h2N_gt1 : (1 : ℝ) < 2 * (Fintype.card V : ℝ) := by linarith
    have ht_star_pos : 0 < t_star := div_pos (Real.log_pos h2N_gt1) hα_pos
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t_star ∪ Set.Ioi t_star :=
      (Set.Ioc_union_Ioi_eq_Ioi ht_star_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) t_star) (Set.Ioi t_star) :=
      Set.Ioc_disjoint_Ioi le_rfl
    have hf_int1 : IntegrableOn f (Set.Ioc 0 t_star) volume :=
      hf_int.mono_set Set.Ioc_subset_Ioi_self
    have hf_int2 : IntegrableOn f (Set.Ioi t_star) volume :=
      hf_int.mono_set (Set.Ioi_subset_Ioi ht_star_pos.le)
    have hpart1 : ∫ t in Set.Ioc 0 t_star, f t ≤ t_star := by
      have h1 : ∫ t in Set.Ioc 0 t_star, f t ≤ ∫ _ in Set.Ioc 0 t_star, (1 : ℝ) :=
        setIntegral_mono_on hf_int1 (integrableOn_const (by simp)) measurableSet_Ioc
          fun t ht ↦ contactSemigroup_contactSurvObs_le_one G rate ht.1.le Finset.univ
      have hconst : ∫ _ in Set.Ioc 0 t_star, (1 : ℝ) = t_star := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht_star_pos.le]
      exact h1.trans_eq hconst
    have htail_int :
        IntegrableOn (fun t : ℝ ↦ (2 * (Fintype.card V : ℝ)) * Real.exp (-α * t))
          (Set.Ioi t_star) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) t_star).const_mul
        (2 * (Fintype.card V : ℝ))
    have hpart2 : ∫ t in Set.Ioi t_star, f t ≤ 1 / α := by
      have hle : ∫ t in Set.Ioi t_star, f t ≤
          ∫ t in Set.Ioi t_star, (2 * (Fintype.card V : ℝ)) * Real.exp (-α * t) :=
        setIntegral_mono_on hf_int2 htail_int measurableSet_Ioi fun t ht ↦
          hexp_bound (ht_star_pos.trans ht).le
      have heval :
          ∫ t in Set.Ioi t_star, (2 * (Fintype.card V : ℝ)) * Real.exp (-α * t) = 1 / α := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) t_star]
        have hexp : Real.exp (-α * t_star) = (2 * (Fintype.card V : ℝ))⁻¹ := by
          have harg : -α * t_star = -Real.log (2 * (Fintype.card V : ℝ)) := by
            dsimp only [t_star]; field_simp [hα_pos.ne']
          rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
        rw [hexp]; field_simp [hα_pos.ne', hN_pos.ne']
      exact hle.trans_eq heval
    have hsum : contactExpectedExtinctionTime G rate ≤ t_star + 1 / α := by
      rw [contactExpectedExtinctionTime_def,
        show (fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ) = f from rfl,
        hsplit, setIntegral_union hdisj measurableSet_Ioi hf_int1 hf_int2]
      exact add_le_add hpart1 hpart2
    have ht_star_le : t_star ≤ (2 / α) * Real.log (Fintype.card V : ℝ) := by
      have hlog_mul : Real.log (2 * (Fintype.card V : ℝ)) =
          Real.log 2 + Real.log (Fintype.card V : ℝ) :=
        Real.log_mul two_ne_zero hN_pos.ne'
      dsimp only [t_star]
      rw [hlog_mul, show (2 / α) * Real.log (Fintype.card V : ℝ) =
        (Real.log (Fintype.card V : ℝ) + Real.log (Fintype.card V : ℝ)) / α by ring]
      exact div_le_div_of_nonneg_right (add_le_add hlogN_ge le_rfl) hα_pos.le
    have htail_le : 1 / α ≤ 1 / (α * Real.log 2) * Real.log (Fintype.card V : ℝ) := by
      rw [show 1 / (α * Real.log 2) * Real.log (Fintype.card V : ℝ) =
          (1 / α) * (Real.log (Fintype.card V : ℝ) / Real.log 2) by
        field_simp [hα_pos.ne', hlog2_pos.ne']]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hlog2_pos).mpr hlogN_ge)
    calc contactExpectedExtinctionTime G rate
        ≤ t_star + 1 / α := hsum
      _ ≤ (2 / α) * Real.log (Fintype.card V : ℝ) +
            1 / (α * Real.log 2) * Real.log (Fintype.card V : ℝ) :=
          add_le_add ht_star_le htail_le
      _ = (2 / α + 1 / (α * Real.log 2)) * Real.log (Fintype.card V : ℝ) := by ring

/-- Universe-polymorphic elimination of `mourratValesin_subcritical_extinction` to arbitrary finite
vertex types `V : Type*` via canonical `Fintype.equivFin` graph transport. -/
theorem contactExpectedExtinctionTime_le_of_lt_regularTree_critRate (d : ℕ) (rate : ℝ)
    (hrate : ENNReal.ofReal rate < contactCritRate (regularTreeGraph d) (regularTreeRoot d)) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      2 ≤ Fintype.card V →
      (∀ u : V, (G.neighborSet u).ncard ≤ d) →
      IntegrableOn (fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ)
        (Set.Ioi (0 : ℝ)) volume ∧
      contactExpectedExtinctionTime G rate ≤ C * Real.log (Fintype.card V : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := mourratValesin_subcritical_extinction d rate hrate
  refine ⟨C, hC, fun {V} _ G hcard hdeg ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have he_iso : G ≃g G₀ :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} ↦ by simp [G₀] }
  have hcard₀ : 2 ≤ Fintype.card (Fin (Fintype.card V)) := by simpa using hcard
  have hdeg₀ (u : Fin (Fintype.card V)) : (G₀.neighborSet u).ncard ≤ d := by
    have himg : G₀.neighborSet u = e '' G.neighborSet (e.symm u) := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image, G₀, SimpleGraph.comap_adj]
      exact ⟨fun h ↦ ⟨e.symm v, h, e.apply_symm_apply v⟩,
        fun ⟨w, hw, hwv⟩ ↦ by subst hwv; simpa using hw⟩
    rw [himg, Set.ncard_image_of_injective _ e.injective]
    exact hdeg (e.symm u)
  obtain ⟨hint₀, hle₀⟩ := hbound (Fin (Fintype.card V)) G₀ hcard₀ hdeg₀
  have hfun_eq : (fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ) =
      fun t ↦ contactSemigroup G₀ rate t contactSurvObs Finset.univ := by
    funext t
    have hmap : Finset.univ.map he_iso.toEquiv.toEmbedding =
        (Finset.univ : Finset (Fin (Fintype.card V))) := by ext v; simp
    have hobs (ξ : Finset V) :
        contactSurvObs (ξ.map he_iso.toEquiv.toEmbedding) = contactSurvObs ξ := by
      by_cases hξ : ξ.Nonempty
      · rw [contactSurvObs_of_nonempty hξ, contactSurvObs_of_nonempty hξ.map]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hξ, Finset.map_empty, contactSurvObs_empty,
          contactSurvObs_empty]
    have heq := he_iso.contactSemigroup_eq rate t contactSurvObs Finset.univ
    rw [hmap] at heq
    rw [← heq]
    exact (congrFun (congrArg (contactSemigroup G rate t) (funext hobs)) Finset.univ).symm
  rw [hfun_eq, he_iso.contactExpectedExtinctionTime_eq rate]
  simpa [Fintype.card_fin] using And.intro hint₀ hle₀

/-- Mourrat–Valesin subcritical logarithmic extinction bound stated with finite neighbor-subset
cardinality bounds `∀ u, ∀ s : Finset V, (∀ v ∈ s, G.Adj u v) → s.card ≤ d`. -/
theorem contactExpectedExtinctionTime_le_of_finset_degree_le (d : ℕ) (rate : ℝ)
    (hrate : ENNReal.ofReal rate < contactCritRate (regularTreeGraph d) (regularTreeRoot d)) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      2 ≤ Fintype.card V →
      (∀ u : V, ∀ s : Finset V, (∀ v ∈ s, G.Adj u v) → s.card ≤ d) →
      IntegrableOn (fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ)
        (Set.Ioi (0 : ℝ)) volume ∧
      contactExpectedExtinctionTime G rate ≤ C * Real.log (Fintype.card V : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := contactExpectedExtinctionTime_le_of_lt_regularTree_critRate d rate hrate
  refine ⟨C, hC, fun {V} _ G hcard hdeg ↦ hbound G hcard fun u ↦ ?_⟩
  classical
  have hfin : (G.neighborSet u).toFinset.card ≤ d :=
    hdeg u (G.neighborSet u).toFinset fun v hv ↦ (Set.mem_toFinset.mp hv)
  rwa [Set.ncard_eq_toFinset_card']

end MourratValesin

end ProbabilityTheory
