module

public import PaperLib.Analysis.PDE.NeumannSemigroup.Regularity

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.Semigroups.Approximation
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

/-!
# The Feller--Neumann $C_0$-Semigroup on $C(\overline{\Omega}, \mathbb{R})$

Constructs the homogeneous Neumann Laplacian $\Delta_{N,C}$ and the Feller--Neumann
$C_0$-contraction semigroup $(S_C(t))_{t \ge 0}$ on the Banach space
$C(\overline{\Omega}, \mathbb{R})$ for nonempty bounded Lipschitz domains
$\Omega \subset \mathbb{R}^d$ ($d \ge 1$), and establishes Markovianity, order preservation, the
positive maximum principle, spatial mass conservation, compatibility with the $L^p$-Neumann
semigroup ($1 \le p < \infty$) and $W^{1,2}(\Omega)$ weak formulation, and concrete 2D unit-disk
witnesses.

## Main declarations

* `TauCeti.PDE.neumannResolventC0`, `TauCeti.PDE.neumannLaplacianC0`,
  `TauCeti.PDE.neumannSemigroupC0`, `TauCeti.PDE.closureIntegralCLM`: continuous Neumann resolvent,
  unbounded Neumann Laplacian, Feller--Neumann contraction semigroup, and spatial mass functional
  on $C(\overline{\Omega}, \mathbb{R})$, together with positivity, Markovianity, the positive
  maximum principle (`neumannLaplacianC0_apply_nonpos_of_isMax`), mass conservation
  (`integral_neumannSemigroupC0`, `integral_neumannLaplacianC0_eq_zero`), and $L^p$ / $W^{1,2}$
  compatibility (`closureContinuousToLp_neumannSemigroupC0`,
  `exists_w1p_of_mem_neumannLaplacianC0_domain`, `mem_neumannLaplacianC0_domain_iff`).
* `TauCeti.PDE.isLipschitzDomain_ball_fin_two`,
  `TauCeti.PDE.exists_unitDisk2D_neumannSemigroupC0_witness`: concrete non-vacuity and sharpness
  witnesses on the 2D unit disk.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric NormedSpace Set TopologicalSpace
open TauCeti.Semigroups
open PaperLib.Analysis.PDE.NeumannSemigroup
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Continuity, Inclusion, and Integration Helpers on $\overline{\Omega}$ -/

section ClosureHelpers

variable {ι : Type*} [Fintype ι]

private theorem continuousMap_le_of_ae_le {Ω : Opens (EuclideanSpace ℝ ι)}
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) {M : ℝ}
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), g ⟨x, hx⟩ ≤ M)
    (x : closure (Ω : Set (EuclideanSpace ℝ ι))) : g x ≤ M := by
  by_contra hlt; push Not at hlt
  obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp (isOpen_lt continuous_const g.continuous)
  have hxW : x.1 ∈ W := show x ∈ Subtype.val ⁻¹' W by rw [hWeq]; exact hlt
  obtain ⟨y, hyW, hyΩ⟩ := _root_.mem_closure_iff.mp x.2 W hWopen hxW
  have hsub : W ∩ (Ω : Set (EuclideanSpace ℝ ι)) ⊆
      (Ω : Set _) ∩ {z | ¬ ∀ hz : z ∈ closure (Ω : Set _), g ⟨z, hz⟩ ≤ M} := by
    rintro z ⟨hzW, hzΩ⟩
    refine ⟨hzΩ, fun hle ↦ (hle (subset_closure hzΩ)).not_gt ?_⟩
    have : (⟨z, subset_closure hzΩ⟩ : closure (Ω : Set _)) ∈ Subtype.val ⁻¹' W := hzW
    rwa [hWeq] at this
  rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet] at hae
  exact ((hWopen.inter Ω.isOpen).measure_pos volume ⟨y, hyW, hyΩ⟩).ne'
    (measure_mono_null hsub (by simpa only [Set.inter_comm] using hae))

private theorem continuousMap_eq_of_ae_eq {Ω : Opens (EuclideanSpace ℝ ι)}
    {g₁ g₂ : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)}
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), g₁ ⟨x, hx⟩ = g₂ ⟨x, hx⟩) :
    g₁ = g₂ := by
  ext x
  have h1 := continuousMap_le_of_ae_le (g₁ - g₂) (M := 0) (hae.mono fun _ hy h ↦ by simp [hy h]) x
  have h2 := continuousMap_le_of_ae_le (g₂ - g₁) (M := 0) (hae.mono fun _ hy h ↦ by simp [hy h]) x
  simp only [ContinuousMap.sub_apply] at h1 h2; linarith

/-- Injectivity of the canonical inclusion `closureContinuousToLp` for `1 ≤ p ≤ ∞`. -/
theorem closureContinuousToLp_injective {Ω : Opens (EuclideanSpace ℝ ι)}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (closureContinuousToLp hbd p) := fun g₁ g₂ h ↦
  continuousMap_eq_of_ae_eq <| by
    have hae : (closureContinuousToLp hbd p g₁ : EuclideanSpace ℝ ι → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] closureContinuousToLp hbd p g₂ := by rw [h]
    filter_upwards [closureContinuousToLp_ae hbd p g₁, closureContinuousToLp_ae hbd p g₂, hae]
      with _ h1 h2 heq hx
    exact (h1 hx).symm.trans (heq.trans (h2 hx))

/-- Zero-extension integral identity over `Ω` for continuous functions on `closure Ω`. -/
@[simp]
theorem integral_extend_closure {Ω : Opens (EuclideanSpace ℝ ι)}
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ ι)), Function.extend Subtype.val g 0 x =
      ∫ x : Ω, g ⟨x.1, subset_closure x.2⟩ ∂(volume.comap Subtype.val) := by
  rw [← integral_subtype_comap Ω.isOpen.measurableSet (Function.extend Subtype.val g 0)]
  exact integral_congr_ae (.of_forall fun x ↦
    Subtype.val_injective.extend_apply g 0 ⟨x.1, subset_closure x.2⟩)

/-- Integrability over `Ω` of any continuous function on `closure Ω` when `Ω` is bounded. -/
theorem integrable_closure_subtype {Ω : Opens (EuclideanSpace ℝ ι)}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    Integrable (fun x : Ω ↦ g ⟨x.1, subset_closure x.2⟩) (volume.comap Subtype.val) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  have hext : Integrable (Function.extend Subtype.val g 0)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    ((Lp.memLp (closureContinuousToLp hbd 1 g)).integrable le_rfl).congr <| by
      filter_upwards [closureContinuousToLp_ae hbd 1 g,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      exact (hx (subset_closure hxΩ)).trans
        (Subtype.val_injective.extend_apply g 0 ⟨x, subset_closure hxΩ⟩).symm
  rw [← map_comap_subtype_coe Ω.isOpen.measurableSet volume] at hext
  exact ((MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).integrable_map_iff.mp hext).congr
    (.of_forall fun x ↦ Subtype.val_injective.extend_apply g 0 ⟨x.1, subset_closure x.2⟩)

/-- Integral over `Ω` of `closureContinuousToLp hbd p g` equals the subtype integral of `g`. -/
@[simp]
theorem integral_closureContinuousToLp {Ω : Opens (EuclideanSpace ℝ ι)}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ ι)), closureContinuousToLp hbd p g x =
      ∫ x : Ω, g ⟨x.1, subset_closure x.2⟩ ∂(volume.comap Subtype.val) := by
  rw [← integral_extend_closure g]
  refine integral_congr_ae ?_
  filter_upwards [closureContinuousToLp_ae hbd p g, ae_restrict_mem Ω.isOpen.measurableSet]
    with x hx hxΩ
  exact (hx (subset_closure hxΩ)).trans
    (Subtype.val_injective.extend_apply g 0 ⟨x, subset_closure hxΩ⟩).symm

/-- Spatial integration over `Ω` as a continuous linear functional on `C(closure Ω, ℝ)`. -/
def closureIntegralCLM {Ω : Opens (EuclideanSpace ℝ ι)}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) :
    C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) →L[ℝ] ℝ :=
  (L1.integralCLM' ℝ).comp (closureContinuousToLp hbd 1)

/-- Evaluation of `closureIntegralCLM` as the Lebesgue integral over `Ω`. -/
@[simp]
theorem closureIntegralCLM_apply {Ω : Opens (EuclideanSpace ℝ ι)}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    closureIntegralCLM hbd g =
      ∫ x : Ω, g ⟨x.1, subset_closure x.2⟩ ∂(volume.comap Subtype.val) := by
  rw [closureIntegralCLM, ContinuousLinearMap.comp_apply, ← L1.integral_eq' ℝ,
    L1.integral_eq_integral, integral_closureContinuousToLp]

end ClosureHelpers

private abbrev neumannC0Exp (ι : Type*) [Fintype ι] : ℝ≥0 := (Fintype.card ι : ℝ≥0) + 1

private instance instFactOneLeNeumannC0Exp {ι : Type*} [Fintype ι] :
    Fact (1 ≤ ((neumannC0Exp ι : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by exact_mod_cast (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ Fintype.card ι) :
    (1 : ℝ≥0) ≤ neumannC0Exp ι)⟩

private theorem card_lt_two_mul_neumannC0Exp {ι : Type*} [Fintype ι] :
    (Fintype.card ι : ℝ) < 2 * (neumannC0Exp ι : ℝ) := by
  push_cast [neumannC0Exp]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

private theorem one_lt_neumannC0Exp {ι : Type*} [Fintype ι] [Nonempty ι] :
    1 < neumannC0Exp ι :=
  lt_add_of_pos_of_le (Nat.cast_pos.mpr Fintype.card_pos) le_rfl

/-! ### Section 2: Continuous Neumann Resolvent on $C(\overline{\Omega}, \mathbb{R})$ -/

section ContinuousResolvent

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (EuclideanSpace ℝ ι)}
  (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
  (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
  (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)

/-- **Continuous Neumann resolvent on $C(\overline{\Omega}, \mathbb{R})$**: maps each
$g \in C(\overline{\Omega}, \mathbb{R})$ to the unique continuous representative on
$\overline{\Omega}$ of the weak Neumann resolvent applied to $g|_\Omega$ at $\lambda > 0$. -/
def neumannResolventC0 {lam : ℝ} (hlam : 0 < lam) :
    C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) →L[ℝ]
      C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) :=
  (neumannResolventToContinuous hne hbd hlip one_lt_neumannC0Exp
    card_lt_two_mul_neumannC0Exp hlam).comp
    (closureContinuousToLp hbd (neumannC0Exp ι : ℝ≥0∞))

/-- Definitional unfolding of `neumannResolventC0` at the canonical exponent `card ι + 1`. -/
theorem neumannResolventC0_def {lam : ℝ} (hlam : 0 < lam) :
    let q : ℝ≥0 := (Fintype.card ι : ℝ≥0) + 1
    have : Fact (1 ≤ (q : ℝ≥0∞)) :=
      ⟨by exact_mod_cast le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ Fintype.card ι)⟩
    neumannResolventC0 hne hbd hlip hlam =
      (neumannResolventToContinuous hne hbd hlip
        (lt_add_of_pos_of_le (Nat.cast_pos.mpr Fintype.card_pos) le_rfl)
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) hlam).comp
        (closureContinuousToLp hbd (q : ℝ≥0∞)) :=
  (rfl)

private theorem neumannResolventLpToW1p_closureContinuousToLp_eq {q : ℝ≥0}
    [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q) (hdq : (Fintype.card ι : ℝ) < 2 * q)
    {lam : ℝ} (hlam : 0 < lam) (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    neumannResolventLpToW1p hne hbd hlip hq1
        (by have : (1 : ℝ) < q := by exact_mod_cast hq1
            nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])
        hlam (closureContinuousToLp hbd (q : ℝ≥0∞) g) =
      neumannResolventW1p Ω hlam (closureContinuousToLp hbd 2 g) := by
  refine eq_neumannResolventW1p Ω hlam fun v ↦ ?_
  rw [neumannForm_neumannResolventLpToW1p, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [closureContinuousToLp_ae hbd (q : ℝ≥0∞) g, closureContinuousToLp_ae hbd 2 g,
    ae_restrict_mem Ω.isOpen.measurableSet] with _ hq h2 hxΩ
  simp only [RCLike.inner_apply, conj_trivial, hq (subset_closure hxΩ),
    h2 (subset_closure hxΩ), mul_comm]

/-- Almost-everywhere agreement of `neumannResolventC0` with the weak `L²`-Neumann resolvent
`neumannResolventL2` on `Ω`. -/
theorem neumannResolventC0_ae_l2 {lam : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
        neumannResolventC0 hne hbd hlip hlam g ⟨x, hx⟩ =
          neumannResolventL2 Ω hlam (closureContinuousToLp hbd 2 g) x := by
  have hW := neumannResolventLpToW1p_closureContinuousToLp_eq hne hbd hlip one_lt_neumannC0Exp
    card_lt_two_mul_neumannC0Exp hlam g
  filter_upwards [neumannResolventToContinuous_ae_w1p hne hbd hlip one_lt_neumannC0Exp
    card_lt_two_mul_neumannC0Exp hlam (closureContinuousToLp hbd (neumannC0Exp ι : ℝ≥0∞) g)]
    with x hx hcl
  exact (hx hcl).trans (by rw [hW, neumannResolventL2_apply])

/-- Independence of the auxiliary Sobolev exponent: `neumannResolventC0` agrees with
`(neumannResolventToContinuous ...).comp (closureContinuousToLp hbd q)` for every `1 < q < ∞`
satisfying `Fintype.card ι < 2 * q`. -/
theorem neumannResolventC0_eq_of_lt {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq1 : 1 < q) (hdq : (Fintype.card ι : ℝ) < 2 * q) {lam : ℝ} (hlam : 0 < lam) :
    neumannResolventC0 hne hbd hlip hlam =
      (neumannResolventToContinuous hne hbd hlip hq1 hdq hlam).comp
        (closureContinuousToLp hbd (q : ℝ≥0∞)) := by
  ext g : 1
  have hW := neumannResolventLpToW1p_closureContinuousToLp_eq hne hbd hlip hq1 hdq hlam g
  refine continuousMap_eq_of_ae_eq ?_
  filter_upwards [neumannResolventC0_ae_l2 hne hbd hlip hlam g,
    neumannResolventToContinuous_ae_w1p hne hbd hlip hq1 hdq hlam
      (closureContinuousToLp hbd (q : ℝ≥0∞) g)] with y h1 h2 hy
  rw [ContinuousLinearMap.comp_apply, h1 hy, h2 hy, hW, neumannResolventL2_apply]

/-- Almost-everywhere agreement of `neumannResolventC0` with the `L^p`-semigroup resolvent on `Ω`
for every `1 ≤ p < ∞`. -/
theorem neumannResolventC0_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {lam : ℝ} (hlam : 0 < lam) (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)),
        neumannResolventC0 hne hbd hlip hlam g ⟨x, hx⟩ =
          (neumannSemigroupLp Ω hbd.measure_lt_top.ne p hp).resolvent lam hlam
            (closureContinuousToLp hbd p g) x := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι))
  set g2 := closureContinuousToLp hbd 2 g
  set gp := closureContinuousToLp hbd p g
  have hg_ae : (g2 : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ] gp := by
    filter_upwards [closureContinuousToLp_ae hbd 2 g, closureContinuousToLp_ae hbd p g,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h2 hp' hxΩ
    exact (h2 (subset_closure hxΩ)).trans (hp' (subset_closure hxΩ)).symm
  have hg2p : MemLp g2 p μ := (Lp.memLp gp).ae_eq hg_ae.symm
  have htoLp : hg2p.toLp g2 = gp := Lp.ext (hg2p.coeFn_toLp.trans hg_ae)
  have hcons := neumannSemigroupLp_resolvent_apply_of_memLp Ω hbd.measure_lt_top.ne p hp hlam
    g2 hg2p
  rw [htoLp] at hcons
  filter_upwards [neumannResolventC0_ae_l2 hne hbd hlip hlam g, hcons] with x h1 h2 hx
  exact (h1 hx).trans h2.symm

/-- Intertwining of `closureContinuousToLp` with `neumannResolventC0` and the `L^p`-Neumann
resolvent (`1 ≤ p < ∞`). -/
@[simp]
theorem closureContinuousToLp_neumannResolventC0 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {lam : ℝ} (hlam : 0 < lam) (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    closureContinuousToLp hbd p (neumannResolventC0 hne hbd hlip hlam g) =
      (neumannSemigroupLp Ω hbd.measure_lt_top.ne p hp).resolvent lam hlam
        (closureContinuousToLp hbd p g) := by
  refine Lp.ext ?_
  filter_upwards [closureContinuousToLp_ae hbd p (neumannResolventC0 hne hbd hlip hlam g),
    neumannResolventC0_ae hne hbd hlip p hp hlam g,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
  exact (h1 (subset_closure hxΩ)).trans (h2 (subset_closure hxΩ))

/-- **Sub-Markovian upper bound for `neumannResolventC0`**: for `c ≥ 0`, if `g x ≤ c` for all
`x ∈ closure Ω`, then `λ * neumannResolventC0 ... g x ≤ c` for all `x ∈ closure Ω`. -/
theorem smul_neumannResolventC0_le_const {lam : ℝ} (hlam : 0 < lam) {c : ℝ} (hc : 0 ≤ c)
    {g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)}
    (hg : ∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)), g x ≤ c)
    (x : closure (Ω : Set (EuclideanSpace ℝ ι))) :
    lam * neumannResolventC0 hne hbd hlip hlam g x ≤ c := by
  have hg2 : ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      closureContinuousToLp hbd 2 g y ≤ c := by
    filter_upwards [closureContinuousToLp_ae hbd 2 g,
      ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    rw [hy (subset_closure hyΩ)]; exact hg ⟨y, subset_closure hyΩ⟩
  change (lam • neumannResolventC0 hne hbd hlip hlam g) x ≤ c
  refine continuousMap_le_of_ae_le _ ?_ x
  filter_upwards [neumannResolventC0_ae_l2 hne hbd hlip hlam g,
    smul_neumannResolventL2_le_const Ω hlam hc hg2] with y h1 h2 hy
  rw [ContinuousMap.smul_apply, smul_eq_mul, h1 hy]; exact h2

/-- **Positivity of `neumannResolventC0`**: if `0 ≤ g`, then `0 ≤ neumannResolventC0 ... g`. -/
theorem neumannResolventC0_nonneg {lam : ℝ} (hlam : 0 < lam)
    {g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)} (hg : 0 ≤ g) :
    0 ≤ neumannResolventC0 hne hbd hlip hlam g := fun x ↦ by
  have hneg := smul_neumannResolventC0_le_const hne hbd hlip hlam le_rfl (g := -g)
    (fun y ↦ neg_nonpos.mpr (ContinuousMap.le_def.mp hg y)) x
  rw [map_neg, ContinuousMap.neg_apply, mul_neg] at hneg
  exact nonneg_of_mul_nonneg_right (neg_nonpos.mp hneg) hlam

/-- **Markovianity of `neumannResolventC0`**: normalized resolvents fix constant functions on
`closure Ω`. -/
@[simp]
theorem smul_neumannResolventC0_const {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    lam • neumannResolventC0 hne hbd hlip hlam (ContinuousMap.const _ c) =
      ContinuousMap.const _ c :=
  smul_neumannResolventToContinuous_const hne hbd hlip one_lt_neumannC0Exp
    card_lt_two_mul_neumannC0Exp hlam c

/-- **Mass conservation for `neumannResolventC0`**: for every `λ > 0` and
`g ∈ C(closure Ω, ℝ)`, `λ ∫_Ω (J_λ g) = ∫_Ω g`. -/
theorem integral_smul_neumannResolventC0 {lam : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    lam * ∫ x : Ω, neumannResolventC0 hne hbd hlip hlam g ⟨x.1, subset_closure x.2⟩
        ∂(volume.comap Subtype.val) =
      ∫ x : Ω, g ⟨x.1, subset_closure x.2⟩ ∂(volume.comap Subtype.val) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  set g2 := closureContinuousToLp hbd 2 g
  have hform := neumannForm_neumannResolventW1p Ω hlam g2 (W1p.const 1)
  rw [neumannForm_apply, W1p.gradient_const, inner_zero_right, zero_add,
    ← neumannResolventL2_apply, W1p.value_const] at hform
  have hinner (f : Lp ℝ 2 μ) : ⟪f, Lp.const 2 μ (1 : ℝ)⟫_ℝ = ∫ x in (Ω : Set _), f x := by
    rw [L2.inner_def]
    refine integral_congr_ae ((Lp.coeFn_const 2 μ (1 : ℝ)).mono fun x hx ↦ ?_)
    change (Lp.const 2 μ (1 : ℝ) : EuclideanSpace ℝ ι → ℝ) x * f x = f x
    rw [hx, Function.const_apply, one_mul]
  rw [hinner, hinner] at hform
  have hres_int : ∫ x in (Ω : Set _), neumannResolventL2 Ω hlam g2 x =
      ∫ x : Ω, neumannResolventC0 hne hbd hlip hlam g ⟨x.1, subset_closure x.2⟩
        ∂(volume.comap Subtype.val) := by
    rw [← integral_closureContinuousToLp hbd 2]
    refine integral_congr_ae ?_
    filter_upwards [neumannResolventC0_ae_l2 hne hbd hlip hlam g,
      closureContinuousToLp_ae hbd 2 (neumannResolventC0 hne hbd hlip hlam g),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
    exact (h1 (subset_closure hxΩ)).symm.trans (h2 (subset_closure hxΩ)).symm
  rw [← hres_int, ← integral_closureContinuousToLp hbd 2 g]
  exact hform

/-- **Injectivity of `neumannResolventC0`** for every `λ > 0`. -/
theorem neumannResolventC0_injective {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (neumannResolventC0 hne hbd hlip hlam) :=
  (neumannResolventToContinuous_injective hne hbd hlip one_lt_neumannC0Exp
    card_lt_two_mul_neumannC0Exp hlam).comp
    (closureContinuousToLp_injective hbd (neumannC0Exp ι : ℝ≥0∞))

/-- **Resolvent identity for `neumannResolventC0`**:
`R(λ) - R(μ) = (μ - λ) • (R(λ) ∘L R(μ))` for all `λ, μ > 0`. -/
theorem neumannResolventC0_sub_neumannResolventC0 {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    neumannResolventC0 hne hbd hlip hlam - neumannResolventC0 hne hbd hlip hmu =
      (mu - lam) •
        (neumannResolventC0 hne hbd hlip hlam ∘L neumannResolventC0 hne hbd hlip hmu) := by
  ext g : 1
  set g2 := closureContinuousToLp hbd 2 g
  have hmu_eq : closureContinuousToLp hbd 2 (neumannResolventC0 hne hbd hlip hmu g) =
      neumannResolventL2 Ω hmu g2 := by
    rw [closureContinuousToLp_neumannResolventC0 hne hbd hlip 2 ENNReal.ofNat_ne_top hmu g]
    refine Lp.ext ?_
    have h2 := neumannSemigroupLp_resolvent_apply_of_memLp Ω hbd.measure_lt_top.ne 2
      ENNReal.ofNat_ne_top hmu g2 (Lp.memLp g2)
    rwa [show (Lp.memLp g2).toLp g2 = g2 from Lp.ext (Lp.memLp g2).coeFn_toLp] at h2
  have hresL2 := (neumannSemigroupL2 Ω).resolvent_sub_resolvent_apply lam mu hlam hmu g2
  rw [neumannSemigroupL2_resolvent, neumannSemigroupL2_resolvent] at hresL2
  refine continuousMap_eq_of_ae_eq ?_
  filter_upwards [neumannResolventC0_ae_l2 hne hbd hlip hlam g,
    neumannResolventC0_ae_l2 hne hbd hlip hmu g,
    neumannResolventC0_ae_l2 hne hbd hlip hlam (neumannResolventC0 hne hbd hlip hmu g),
    Lp.coeFn_sub (neumannResolventL2 Ω hlam g2) (neumannResolventL2 Ω hmu g2),
    Lp.coeFn_smul (mu - lam) (neumannResolventL2 Ω hlam (neumannResolventL2 Ω hmu g2))]
    with y h1 h2 h12 hsub hsmul hy
  simp only [sub_apply, ContinuousMap.sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousMap.smul_apply, smul_eq_mul, h1 hy, h2 hy, h12 hy, hmu_eq]
  have hpt := congrArg (fun f : Lp ℝ 2 _ ↦ f y) hresL2
  rwa [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul] at hpt

/-- **Uniform resolvent approximation for `neumannResolventC0`**: for every
`g ∈ C(closure Ω, ℝ)`, `λ • neumannResolventC0 ... g → g` in `C(closure Ω, ℝ)` as
`λ → +∞`. -/
theorem tendsto_smul_neumannResolventC0
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    Tendsto (fun lam : ℝ ↦
      if h : 0 < lam then lam • neumannResolventC0 hne hbd hlip h g else 0)
      atTop (𝓝 g) :=
  tendsto_smul_neumannResolventToContinuous hne hbd hlip one_lt_neumannC0Exp
    card_lt_two_mul_neumannC0Exp g

end ContinuousResolvent

/-! ### Section 3: The Unbounded Neumann Laplacian on $C(\overline{\Omega}, \mathbb{R})$ -/

section ContinuousLaplacian

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (EuclideanSpace ℝ ι)}
  (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
  (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
  (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)

/-- **The homogeneous Neumann Laplacian $\Delta_{N,C}$ on $C(\overline{\Omega}, \mathbb{R})$**:
defined as a densely defined unbounded linear operator with domain
`range (neumannResolventC0 ... one_pos)` and action `J₁ g ↦ J₁ g - g`. -/
def neumannLaplacianC0 :
    C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) →ₗ.[ℝ]
      C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) where
  domain := LinearMap.range (neumannResolventC0 hne hbd hlip one_pos).toLinearMap
  toFun :=
    { toFun := fun u ↦ (u : C(closure (Ω : Set _), ℝ)) - Classical.choose u.2
      map_add' := fun u v ↦ by
        have hch : Classical.choose (u + v).2 = Classical.choose u.2 + Classical.choose v.2 :=
          neumannResolventC0_injective hne hbd hlip one_pos <| by
            rw [map_add]; exact (Classical.choose_spec (u + v).2).trans
              (congrArg₂ (· + ·) (Classical.choose_spec u.2).symm (Classical.choose_spec v.2).symm)
        rw [hch, Submodule.coe_add]; abel
      map_smul' := fun c u ↦ by
        have hch : Classical.choose (c • u).2 = c • Classical.choose u.2 :=
          neumannResolventC0_injective hne hbd hlip one_pos <| by
            rw [map_smul]; exact (Classical.choose_spec (c • u).2).trans
              (congrArg (c • ·) (Classical.choose_spec u.2).symm)
        rw [hch, Submodule.coe_smul, RingHom.id_apply, smul_sub] }

/-- Every unit-resolvent image lies in `(neumannLaplacianC0 hne hbd hlip).domain`. -/
theorem neumannResolventC0_mem_domain
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    neumannResolventC0 hne hbd hlip one_pos g ∈ (neumannLaplacianC0 hne hbd hlip).domain :=
  ⟨g, rfl⟩

/-- Action of `neumannLaplacianC0` on `neumannResolventC0 ... one_pos g`. -/
@[simp]
theorem neumannLaplacianC0_apply_resolvent_one
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    neumannLaplacianC0 hne hbd hlip
        ⟨neumannResolventC0 hne hbd hlip one_pos g,
          neumannResolventC0_mem_domain hne hbd hlip g⟩ =
      neumannResolventC0 hne hbd hlip one_pos g - g := by
  have hg : neumannResolventC0 hne hbd hlip one_pos g ∈
      LinearMap.range (neumannResolventC0 hne hbd hlip one_pos).toLinearMap := ⟨g, rfl⟩
  change neumannResolventC0 hne hbd hlip one_pos g - Classical.choose hg = _
  rw [neumannResolventC0_injective hne hbd hlip one_pos (Classical.choose_spec hg)]

private theorem closureContinuousToLp_two_neumannResolventC0 {lam : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    closureContinuousToLp hbd 2 (neumannResolventC0 hne hbd hlip hlam g) =
      neumannResolventL2 Ω hlam (closureContinuousToLp hbd 2 g) := by
  refine Lp.ext ?_
  filter_upwards [closureContinuousToLp_ae hbd 2 (neumannResolventC0 hne hbd hlip hlam g),
    neumannResolventC0_ae_l2 hne hbd hlip hlam g,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hxΩ
  exact (h1 (subset_closure hxΩ)).trans (h2 (subset_closure hxΩ))

/-- **Weak $W^{1,2}(\Omega)$ compatibility for `neumannLaplacianC0`**: every
`u : (neumannLaplacianC0 hne hbd hlip).domain` admits a Sobolev lift `uW : W1p volume Ω 2` with
`W1p.value uW = u|_Ω` satisfying `⟪∇uW, ∇v⟫_{L²} = -⟪(Δ_{N,C} u)|_Ω, v⟫_{L²}` for all
`v ∈ W^{1,2}(Ω)`. -/
theorem exists_w1p_of_mem_neumannLaplacianC0_domain
    (u : (neumannLaplacianC0 hne hbd hlip).domain) :
    ∃ uW : W1p volume Ω 2,
      W1p.value uW =
        closureContinuousToLp hbd 2 (u : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) ∧
      ∀ v : W1p volume Ω 2,
        ⟪W1p.gradient uW, W1p.gradient v⟫_ℝ =
          -⟪closureContinuousToLp hbd 2 (neumannLaplacianC0 hne hbd hlip u),
            W1p.value v⟫_ℝ := by
  rcases u with ⟨u, hu⟩
  obtain ⟨g, rfl⟩ : ∃ g, neumannResolventC0 hne hbd hlip one_pos g = u := hu
  refine ⟨neumannResolventW1p Ω one_pos (closureContinuousToLp hbd 2 g),
    (neumannResolventL2_apply Ω one_pos _).symm.trans
      (closureContinuousToLp_two_neumannResolventC0 hne hbd hlip one_pos g).symm, fun v ↦ ?_⟩
  rw [neumannLaplacianC0_apply_resolvent_one, map_sub, inner_sub_left,
    closureContinuousToLp_two_neumannResolventC0, neumannResolventL2_apply]
  have h := neumannForm_neumannResolventW1p Ω one_pos (closureContinuousToLp hbd 2 g) v
  rw [neumannForm_apply, one_mul] at h; linarith

/-- **Variational characterization of `(neumannLaplacianC0 hne hbd hlip).domain`**: a continuous
function `u ∈ C(closure Ω, ℝ)` belongs to `dom(Δ_{N,C})` if and only if it lifts to `W^{1,2}(Ω)`
with weak Neumann Laplacian represented by some `f ∈ C(closure Ω, ℝ)`. -/
theorem mem_neumannLaplacianC0_domain_iff
    (u : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    u ∈ (neumannLaplacianC0 hne hbd hlip).domain ↔
      ∃ uW : W1p volume Ω 2, W1p.value uW = closureContinuousToLp hbd 2 u ∧
        ∃ f : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ),
          ∀ v : W1p volume Ω 2,
            ⟪W1p.gradient uW, W1p.gradient v⟫_ℝ =
              -⟪closureContinuousToLp hbd 2 f, W1p.value v⟫_ℝ := by
  refine ⟨fun hu ↦ ?_, fun ⟨uW, huW, f, hf⟩ ↦ ?_⟩
  · obtain ⟨uW, huW, hweak⟩ := exists_w1p_of_mem_neumannLaplacianC0_domain hne hbd hlip ⟨u, hu⟩
    exact ⟨uW, huW, neumannLaplacianC0 hne hbd hlip ⟨u, hu⟩, hweak⟩
  · have huW_eq : uW = neumannResolventW1p Ω one_pos (closureContinuousToLp hbd 2 (u - f)) :=
      eq_neumannResolventW1p Ω one_pos fun v ↦ by
        rw [neumannForm_apply, one_mul, huW, hf v, map_sub, inner_sub_left]; ring
    have hL2 : closureContinuousToLp hbd 2 u =
        closureContinuousToLp hbd 2 (neumannResolventC0 hne hbd hlip one_pos (u - f)) := by
      rw [closureContinuousToLp_two_neumannResolventC0, neumannResolventL2_apply, ← huW_eq, huW]
    exact ⟨u - f, (closureContinuousToLp_injective hbd 2 hL2).symm⟩

private theorem isResolventAt_neumannResolventC0 {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (neumannLaplacianC0 hne hbd hlip) lam
      (neumannResolventC0 hne hbd hlip hlam) := by
  have hmem (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
      neumannResolventC0 hne hbd hlip hlam g ∈ (neumannLaplacianC0 hne hbd hlip).domain := by
    have hid := congrArg (fun T : _ →L[ℝ] _ ↦ T g)
      (neumannResolventC0_sub_neumannResolventC0 hne hbd hlip one_pos hlam)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hid
    refine ⟨g + (1 - lam) • neumannResolventC0 hne hbd hlip hlam g, ?_⟩
    change neumannResolventC0 hne hbd hlip one_pos _ = _
    rw [map_add, map_smul, ← neg_sub lam 1, neg_smul, ← hid]; abel
  refine ⟨hmem, fun g ↦ ?_, fun x ↦ ?_⟩
  · set h := g + (1 - lam) • neumannResolventC0 hne hbd hlip hlam g
    have hJ : neumannResolventC0 hne hbd hlip one_pos h =
        neumannResolventC0 hne hbd hlip hlam g := by
      have hid := congrArg (fun T : _ →L[ℝ] _ ↦ T g)
        (neumannResolventC0_sub_neumannResolventC0 hne hbd hlip one_pos hlam)
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hid
      rw [map_add, map_smul, ← neg_sub lam 1, neg_smul, ← hid]; abel
    have hsub : (⟨neumannResolventC0 hne hbd hlip hlam g, hmem g⟩ :
        (neumannLaplacianC0 hne hbd hlip).domain) =
        ⟨neumannResolventC0 hne hbd hlip one_pos h,
          neumannResolventC0_mem_domain hne hbd hlip h⟩ := Subtype.ext hJ.symm
    rw [hsub, neumannLaplacianC0_apply_resolvent_one, hJ]
    dsimp only [h]; module
  · rcases x with ⟨u, g, rfl⟩
    change neumannResolventC0 hne hbd hlip hlam
      (lam • neumannResolventC0 hne hbd hlip one_pos g -
        neumannLaplacianC0 hne hbd hlip ⟨neumannResolventC0 hne hbd hlip one_pos g, _⟩) =
      neumannResolventC0 hne hbd hlip one_pos g
    rw [neumannLaplacianC0_apply_resolvent_one]
    have harg : lam • neumannResolventC0 hne hbd hlip one_pos g -
        (neumannResolventC0 hne hbd hlip one_pos g - g) =
        g + (lam - 1) • neumannResolventC0 hne hbd hlip one_pos g := by module
    have hid := congrArg (fun T : _ →L[ℝ] _ ↦ T g)
      (neumannResolventC0_sub_neumannResolventC0 hne hbd hlip hlam one_pos)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hid
    rw [harg, map_add, map_smul, ← neg_sub (1 : ℝ) lam, neg_smul, ← hid]; abel

/-- Every `λ > 0` has `LinearPMap.resolvent (neumannLaplacianC0 ...) λ = neumannResolventC0`. -/
theorem neumannLaplacianC0_resolvent_eq {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.resolvent (neumannLaplacianC0 hne hbd hlip) lam =
      neumannResolventC0 hne hbd hlip hlam :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_neumannResolventC0 hne hbd hlip hlam)

/-- **Dense domain of `neumannLaplacianC0`** in $C(\overline{\Omega}, \mathbb{R})$. -/
theorem dense_neumannLaplacianC0_domain :
    Dense ((neumannLaplacianC0 hne hbd hlip).domain :
      Set C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) := fun g ↦
  mem_closure_of_tendsto (tendsto_smul_neumannResolventC0 hne hbd hlip g) <|
    (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
      simp only [hlam, ↓reduceDIte, ← map_smul]
      exact (isResolventAt_neumannResolventC0 hne hbd hlip hlam).mem_domain (lam • g)

/-- **Zero spatial mean of `neumannLaplacianC0`**: for every
`u : (neumannLaplacianC0 hne hbd hlip).domain`, `∫_Ω (Δ_{N,C} u) = 0`. -/
theorem integral_neumannLaplacianC0_eq_zero
    (u : (neumannLaplacianC0 hne hbd hlip).domain) :
    ∫ x : Ω, (neumannLaplacianC0 hne hbd hlip u) ⟨x.1, subset_closure x.2⟩
      ∂(volume.comap Subtype.val) = 0 := by
  rcases u with ⟨u, g, rfl⟩
  change ∫ x : Ω, (neumannLaplacianC0 hne hbd hlip
    ⟨neumannResolventC0 hne hbd hlip one_pos g, _⟩) ⟨x.1, subset_closure x.2⟩
    ∂(volume.comap Subtype.val) = 0
  rw [← closureIntegralCLM_apply hbd, neumannLaplacianC0_apply_resolvent_one, map_sub,
    closureIntegralCLM_apply hbd, closureIntegralCLM_apply hbd]
  have h1 := integral_smul_neumannResolventC0 hne hbd hlip one_pos g
  rw [one_mul] at h1; linarith

end ContinuousLaplacian

/-! ### Section 4: The Feller--Neumann $C_0$-Semigroup, Maximum Principle, and Compatibility -/

section ContinuousSemigroup

private theorem clm_contractionSemigroup_intertwine
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (S₁ : ContractionSemigroup X) (S₂ : ContractionSemigroup Y) (J : X →L[ℝ] Y)
    (hres : ∀ (mu : ℝ) (hmu : 0 < mu) (x : X),
      J (S₁.resolvent mu hmu x) = S₂.resolvent mu hmu (J x))
    (t : ℝ≥0) (x : X) :
    J (S₁ t x) = S₂ t (J x) := by
  refine tendsto_nhds_unique
    ((J.continuous.tendsto _).comp
      (S₁.toStronglyContinuousSemigroup.tendsto_exp_yosidaApproximation_generator t x))
    ((S₂.toStronglyContinuousSemigroup.tendsto_exp_yosidaApproximation_generator t (J x)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu
  let A₁ := (t : ℝ) • LinearPMap.yosidaApproximation S₁.toStronglyContinuousSemigroup.generator mu
  let A₂ := (t : ℝ) • LinearPMap.yosidaApproximation S₂.toStronglyContinuousSemigroup.generator mu
  have hJA : ∀ z : X, J (A₁ z) = A₂ (J z) := fun z ↦ by
    simp only [A₁, A₂, LinearPMap.yosidaApproximation_def, smul_apply, sub_apply,
      one_apply_eq_self, map_smul, map_sub, S₁.generator_resolvent_eq hmu,
      S₂.generator_resolvent_eq hmu, hres mu hmu z]
  have hpow : ∀ n : ℕ, J ((A₁ ^ n) x) = (A₂ ^ n) (J x) := fun n ↦ by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih => simp only [pow_succ', mul_apply_eq_comp, hJA, ih]
  have hsum₁ := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A₁).mapL
    (ContinuousLinearMap.apply ℝ X x)).mapL J
  have hsum₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A₂).mapL
    (ContinuousLinearMap.apply ℝ Y (J x))
  dsimp only [Function.comp_apply]
  change NormedSpace.exp A₂ (J x) = J (NormedSpace.exp A₁ x)
  exact hsum₂.unique (hsum₁.congr_fun fun n ↦ by
    simp only [ContinuousLinearMap.apply_apply, map_smul, hpow n])

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (EuclideanSpace ℝ ι)}
  [CompactSpace (closure (Ω : Set (EuclideanSpace ℝ ι)))]
  (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
  (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
  (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)

/-- Supremum-norm contraction bound `‖λ • neumannResolventC0 ... g‖ ≤ ‖g‖` for `λ > 0`. -/
theorem norm_smul_neumannResolventC0_le {lam : ℝ} (hlam : 0 < lam)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ‖lam • neumannResolventC0 hne hbd hlip hlam g‖ ≤ ‖g‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ by
    rw [ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have h1 := smul_neumannResolventC0_le_const hne hbd hlip hlam (norm_nonneg g)
      (fun y ↦ g.apply_le_norm y) x
    have h2 := smul_neumannResolventC0_le_const hne hbd hlip hlam (norm_nonneg g) (g := -g)
      (fun y ↦ by simpa [ContinuousMap.neg_apply] using neg_le.mp (g.neg_norm_le_apply y)) x
    rw [map_neg, ContinuousMap.neg_apply, mul_neg] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩

/-- Operator-norm bound `‖neumannResolventC0 ...‖ ≤ λ⁻¹` on `C(closure Ω, ℝ)` for `λ > 0`. -/
theorem norm_neumannResolventC0_le {lam : ℝ} (hlam : 0 < lam) :
    ‖neumannResolventC0 hne hbd hlip hlam‖ ≤ lam⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun g ↦ by
    rw [inv_mul_eq_div, le_div_iff₀' hlam]
    simpa [norm_smul, Real.norm_of_nonneg hlam.le] using
      norm_smul_neumannResolventC0_le hne hbd hlip hlam g

/-- **Maximal dissipativity of `neumannLaplacianC0`** on `C(closure Ω, ℝ)`. -/
theorem isMDissipative_neumannLaplacianC0 :
    IsMDissipative (neumannLaplacianC0 hne hbd hlip) :=
  isMDissipative_of_forall_norm_resolvent_le
    (fun _ hlam ↦ (isResolventAt_neumannResolventC0 hne hbd hlip hlam).mem_resolventSet)
    (fun _ hlam ↦ by
      rw [neumannLaplacianC0_resolvent_eq hne hbd hlip hlam]
      exact norm_neumannResolventC0_le hne hbd hlip hlam)

/-- **The Feller--Neumann $C_0$-contraction semigroup on $C(\overline{\Omega}, \mathbb{R})$**:
generated via the Lumer--Phillips Yosida limit construction by `neumannLaplacianC0`. -/
def neumannSemigroupC0 :
    ContractionSemigroup C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) :=
  (isMDissipative_neumannLaplacianC0 hne hbd hlip).yosidaLimitSemigroup
    (dense_neumannLaplacianC0_domain hne hbd hlip)

/-- The infinitesimal generator of `neumannSemigroupC0` is `neumannLaplacianC0`. -/
@[simp]
theorem neumannSemigroupC0_generator :
    (neumannSemigroupC0 hne hbd hlip).toStronglyContinuousSemigroup.generator =
      neumannLaplacianC0 hne hbd hlip :=
  (isMDissipative_neumannLaplacianC0 hne hbd hlip).yosidaLimitSemigroup_generator
    (dense_neumannLaplacianC0_domain hne hbd hlip)

/-- The semigroup resolvent of `neumannSemigroupC0` at `λ > 0` equals `neumannResolventC0`. -/
@[simp]
theorem neumannSemigroupC0_resolvent {lam : ℝ} (hlam : 0 < lam) :
    (neumannSemigroupC0 hne hbd hlip).resolvent lam hlam =
      neumannResolventC0 hne hbd hlip hlam := by
  rw [← (neumannSemigroupC0 hne hbd hlip).generator_resolvent_eq hlam,
    neumannSemigroupC0_generator, neumannLaplacianC0_resolvent_eq hne hbd hlip hlam]

/-- **Positivity of `neumannSemigroupC0`**: if `0 ≤ g`, then `0 ≤ neumannSemigroupC0 ... t g`
for every `t ≥ 0`. -/
theorem neumannSemigroupC0_nonneg (t : ℝ≥0)
    {g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)} (hg : 0 ≤ g) :
    0 ≤ neumannSemigroupC0 hne hbd hlip t g := by
  let K : Set C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) := {f | 0 ≤ f}
  have hKc : IsClosed K := by
    have : K = ⋂ x : closure (Ω : Set (EuclideanSpace ℝ ι)), {f | 0 ≤ f x} := by
      ext f; simp [K, ContinuousMap.le_def]
    rw [this]
    exact isClosed_iInter fun x ↦
      isClosed_le continuous_const (ContinuousMap.evalCLM ℝ x).continuous
  have hKconv : Convex ℝ K := fun f₁ hf₁ f₂ hf₂ a b ha hb _ ↦
    ContinuousMap.le_def.mpr fun x ↦ add_nonneg
      (mul_nonneg ha (ContinuousMap.le_def.mp hf₁ x))
      (mul_nonneg hb (ContinuousMap.le_def.mp hf₂ x))
  refine (neumannSemigroupC0
    hne hbd hlip).toStronglyContinuousSemigroup.mapsTo_of_eventually_mapsTo_smul_resolvent
    hKc hKconv ?_ t hg
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu f hf
  refine ContinuousMap.le_def.mpr fun x ↦ ?_
  rw [neumannSemigroupC0_generator, neumannLaplacianC0_resolvent_eq hne hbd hlip hmu,
    smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_nonneg hmu.le
    (ContinuousMap.le_def.mp (neumannResolventC0_nonneg hne hbd hlip hmu hf) x)

/-- **Markovianity of `neumannSemigroupC0`**: constant functions are fixed at all times `t ≥ 0`. -/
@[simp]
theorem neumannSemigroupC0_const (t : ℝ≥0) (c : ℝ) :
    neumannSemigroupC0 hne hbd hlip t (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  have hmem := (neumannSemigroupC0
    hne hbd hlip).toStronglyContinuousSemigroup.mapsTo_of_eventually_mapsTo_smul_resolvent
      (C := {ContinuousMap.const _ c}) isClosed_singleton (convex_singleton _) ?_ t rfl
  · exact mem_singleton_iff.mp hmem
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu f hf
    rw [mem_singleton_iff.mp hf, mem_singleton_iff, neumannSemigroupC0_generator,
      neumannLaplacianC0_resolvent_eq hne hbd hlip hmu, smul_apply,
      smul_neumannResolventC0_const hne hbd hlip hmu c]

/-- **Upper constant preservation for `neumannSemigroupC0`**: for any `c ∈ ℝ` (of arbitrary sign),
if `g x ≤ c` for all `x ∈ closure Ω`, then `neumannSemigroupC0 ... t g x ≤ c` for all `x`. -/
theorem neumannSemigroupC0_le_const (t : ℝ≥0) {c : ℝ}
    {g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)}
    (hg : ∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)), g x ≤ c)
    (x : closure (Ω : Set (EuclideanSpace ℝ ι))) :
    neumannSemigroupC0 hne hbd hlip t g x ≤ c := by
  have hdiff : 0 ≤ ContinuousMap.const _ c - g :=
    ContinuousMap.le_def.mpr fun y ↦ sub_nonneg.mpr (hg y)
  have hpos := ContinuousMap.le_def.mp (neumannSemigroupC0_nonneg hne hbd hlip t hdiff) x
  rw [ContinuousMap.zero_apply, map_sub, neumannSemigroupC0_const, ContinuousMap.sub_apply,
    ContinuousMap.const_apply] at hpos
  linarith

/-- **Lower constant preservation for `neumannSemigroupC0`**: for any `c ∈ ℝ` (of arbitrary sign),
if `c ≤ g x` for all `x ∈ closure Ω`, then `c ≤ neumannSemigroupC0 ... t g x` for all `x`. -/
theorem const_le_neumannSemigroupC0 (t : ℝ≥0) {c : ℝ}
    {g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)}
    (hg : ∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)), c ≤ g x)
    (x : closure (Ω : Set (EuclideanSpace ℝ ι))) :
    c ≤ neumannSemigroupC0 hne hbd hlip t g x := by
  have hdiff : 0 ≤ g - ContinuousMap.const _ c :=
    ContinuousMap.le_def.mpr fun y ↦ sub_nonneg.mpr (hg y)
  have hpos := ContinuousMap.le_def.mp (neumannSemigroupC0_nonneg hne hbd hlip t hdiff) x
  rw [ContinuousMap.zero_apply, map_sub, neumannSemigroupC0_const, ContinuousMap.sub_apply,
    ContinuousMap.const_apply] at hpos
  linarith

/-- **Maximum bound preservation on `[-1, 1]`**: if `|g x| ≤ 1` for all `x ∈ closure Ω`, then
`|neumannSemigroupC0 ... t g x| ≤ 1` for all `x ∈ closure Ω` and `t ≥ 0`. -/
theorem abs_neumannSemigroupC0_le_one (t : ℝ≥0)
    {g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)}
    (hg : ∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)), |g x| ≤ 1)
    (x : closure (Ω : Set (EuclideanSpace ℝ ι))) :
    |neumannSemigroupC0 hne hbd hlip t g x| ≤ 1 :=
  abs_le.mpr
    ⟨const_le_neumannSemigroupC0 hne hbd hlip t (fun y ↦ (abs_le.mp (hg y)).1) x,
      neumannSemigroupC0_le_const hne hbd hlip t (fun y ↦ (abs_le.mp (hg y)).2) x⟩

/-- **Positive (and conservative) Maximum Principle for `neumannLaplacianC0`**: if
`u : (neumannLaplacianC0 hne hbd hlip).domain` attains its global maximum over `closure Ω` at
`x₀`, then `(neumannLaplacianC0 hne hbd hlip u) x₀ ≤ 0`. -/
theorem neumannLaplacianC0_apply_nonpos_of_isMax
    (u : (neumannLaplacianC0 hne hbd hlip).domain)
    {x₀ : closure (Ω : Set (EuclideanSpace ℝ ι))}
    (hmax : ∀ x : closure (Ω : Set (EuclideanSpace ℝ ι)),
      (u : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) x ≤
        (u : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) x₀) :
    (neumannLaplacianC0 hne hbd hlip u) x₀ ≤ 0 := by
  let X := C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)
  let S := (neumannSemigroupC0 hne hbd hlip).toStronglyContinuousSemigroup
  have huS : (u : X) ∈ S.domain := by
    rw [← S.generator_domain, neumannSemigroupC0_generator]; exact u.2
  let ev : X →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x₀
  have hlim := (ev.continuous.tendsto _).comp (S.generator_tendsto ⟨u.1, huS⟩)
  have hgen_eq : ev (S.generator ⟨u.1, by rw [S.generator_domain]; exact huS⟩) =
      (neumannLaplacianC0 hne hbd hlip u) x₀ := by
    have hcongr : ∀ {A B : X →ₗ.[ℝ] X}
        (hAB : A = B) (ha : u.1 ∈ A.domain), A ⟨u.1, ha⟩ = B ⟨u.1, hAB ▸ ha⟩ := by
      rintro A _ rfl _; rfl
    change (S.generator ⟨u.1, _⟩) x₀ = _
    rw [hcongr (neumannSemigroupC0_generator hne hbd hlip)]
  rw [hgen_eq] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Function.comp_apply, ev]
  rw [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    smul_eq_mul, S.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr ht.le)
    (sub_nonpos.mpr (neumannSemigroupC0_le_const hne hbd hlip t.toNNReal hmax x₀))

/-- **Mass conservation for `neumannSemigroupC0`**: for every `t ≥ 0` and
`g ∈ C(closure Ω, ℝ)`, `∫_Ω S_C(t) g = ∫_Ω g`. -/
theorem integral_neumannSemigroupC0 (t : ℝ≥0)
    (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    ∫ x : Ω, neumannSemigroupC0 hne hbd hlip t g ⟨x.1, subset_closure x.2⟩
        ∂(volume.comap Subtype.val) =
      ∫ x : Ω, g ⟨x.1, subset_closure x.2⟩ ∂(volume.comap Subtype.val) := by
  let M := closureIntegralCLM hbd
  rw [← closureIntegralCLM_apply hbd, ← closureIntegralCLM_apply hbd]
  let H : Set C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ) := {f | M f = M g}
  have hHc : IsClosed H := isClosed_eq M.continuous continuous_const
  have hHconv : Convex ℝ H := fun f₁ hf₁ f₂ hf₂ a b _ _ hab ↦ by
    change M (a • f₁ + b • f₂) = M g
    rw [map_add, map_smul, map_smul, show M f₁ = M g from hf₁, show M f₂ = M g from hf₂,
      smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  exact (neumannSemigroupC0
    hne hbd hlip).toStronglyContinuousSemigroup.mapsTo_of_eventually_mapsTo_smul_resolvent
    hHc hHconv (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with mu hmu f hf
      change M ((mu • LinearPMap.resolvent _ mu) f) = M g
      rw [neumannSemigroupC0_generator, neumannLaplacianC0_resolvent_eq hne hbd hlip hmu,
        smul_apply, map_smul, smul_eq_mul,
        closureIntegralCLM_apply hbd, integral_smul_neumannResolventC0 hne hbd hlip hmu f,
        ← closureIntegralCLM_apply hbd, show M f = M g from hf]) t rfl

/-- **Compatibility of `neumannSemigroupC0` with `neumannSemigroupLp`** for all `1 ≤ p < ∞` and
`t ≥ 0`. -/
theorem closureContinuousToLp_neumannSemigroupC0 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (t : ℝ≥0) (g : C(closure (Ω : Set (EuclideanSpace ℝ ι)), ℝ)) :
    closureContinuousToLp hbd p (neumannSemigroupC0 hne hbd hlip t g) =
      neumannSemigroupLp Ω hbd.measure_lt_top.ne p hp t (closureContinuousToLp hbd p g) :=
  clm_contractionSemigroup_intertwine (neumannSemigroupC0 hne hbd hlip)
    (neumannSemigroupLp Ω hbd.measure_lt_top.ne p hp) (closureContinuousToLp hbd p)
    (fun mu hmu f ↦ by
      rw [neumannSemigroupC0_resolvent, closureContinuousToLp_neumannResolventC0]) t g

end ContinuousSemigroup

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses on the 2D Unit Disk -/

section UnitDiskWitness

private def euclidFin2Split : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  map_add' x y := (WithLp.ext_iff 2).mpr <| Prod.ext (by simp) (by simp)
  map_smul' c x := (WithLp.ext_iff 2).mpr <| Prod.ext (by simp) (by simp)
  invFun p := !₂[p.fst, p.snd]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := (WithLp.ext_iff 2).mpr <| Prod.ext (by simp) (by simp)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl

/-- **Lipschitz-domain regularity of the 2D open unit disk**
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`, modeled on `ℝ × ℝ`. -/
theorem isLipschitzDomain_ball_fin_two :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).IsLipschitzDomain ℝ :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isLipschitzDomain_of_affineIsometryEquiv
    Metric.isOpen_ball euclidFin2Split.toAffineIsometryEquiv

/-- **Concrete 2D unit-disk non-vacuity and sharpness witness**: on the open unit disk
`Ω = ball (0 : EuclideanSpace ℝ (Fin 2)) 1`, `neumannSemigroupC0` and `neumannLaplacianC0` are
inhabited and admit a nonnegative, non-constant domain element `u = J₁ g ∈ dom(Δ_{N,C})` with
`Δ_{N,C} u ≠ 0`, nonnegative semigroup orbit `0 ≤ S_C(t) u`, a global maximum `x_max` where
`(Δ_{N,C} u) x_max ≤ 0`, and a point `x_pos` where `0 < (Δ_{N,C} u) x_pos` (witnessing sharpness
of the maximum hypothesis in `neumannLaplacianC0_apply_nonpos_of_isMax`). -/
theorem exists_unitDisk2D_neumannSemigroupC0_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isCompact_iff_compactSpace.mp Metric.isBounded_ball.isCompact_closure
    let hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
    let hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
    let hlip : (Ω : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain ℝ :=
      isLipschitzDomain_ball_fin_two
    let X := C(closure (Ω : Set (EuclideanSpace ℝ (Fin 2))), ℝ)
    let A := neumannLaplacianC0 hne hbd hlip
    let S := neumannSemigroupC0 hne hbd hlip
    ∃ u : A.domain,
      0 ≤ (u : X) ∧
      (∀ t : ℝ≥0, 0 ≤ S t (u : X)) ∧
      (∀ c : ℝ, (u : X) ≠ ContinuousMap.const _ c) ∧
      A u ≠ 0 ∧
      (∃ x_max : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (∀ x, (u : X) x ≤ (u : X) x_max) ∧ (A u) x_max ≤ 0) ∧
      (∃ x_pos : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < (A u) x_pos) := by
  intro Ω _ hne hbd hlip X A S
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let g₀ : X := ⟨fun x ↦ ℓ x.1, ℓ.continuous.comp continuous_subtype_val⟩
  let g : X := g₀ + ContinuousMap.const _ 1
  have hg_nn : 0 ≤ g := ContinuousMap.le_def.mpr fun x ↦ by
    have hx_cb : x.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      closure_ball_subset_closedBall x.2
    have h0 : |x.1 0| ≤ 1 := by
      have hle : ‖x.1 0‖ ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 0
      rw [Real.norm_eq_abs] at hle
      exact hle.trans (mem_closedBall_zero_iff.mp hx_cb)
    change 0 ≤ x.1 0 + 1; linarith [(abs_le.mp h0).1]
  let u₀ : X := neumannResolventC0 hne hbd hlip one_pos g
  let u : A.domain := ⟨u₀, neumannResolventC0_mem_domain hne hbd hlip g⟩
  have hu_nn : 0 ≤ (u : X) := neumannResolventC0_nonneg hne hbd hlip one_pos hg_nn
  have hg_nonconst : ∀ c : ℝ, g ≠ ContinuousMap.const _ c := fun c hc ↦ by
    have hp0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_closure (Metric.mem_ball_self one_pos)
    let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
    have hp₁ : p₁ ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := subset_closure <|
      show p₁ ∈ Metric.ball 0 1 by
        rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        norm_num [p₁]
    have h1 := congrArg (fun f : X ↦ f ⟨0, hp0⟩) hc
    have h2 := congrArg (fun f : X ↦ f ⟨p₁, hp₁⟩) hc
    change (0 : EuclideanSpace ℝ (Fin 2)) 0 + 1 = c at h1
    change p₁ 0 + 1 = c at h2
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hp₁0 : p₁ 0 = 1 / 2 := by simp [p₁]
    rw [h00] at h1; rw [hp₁0] at h2; linarith
  have hu_nonconst : ∀ c : ℝ, (u : X) ≠ ContinuousMap.const _ c :=
    fun c hc ↦ hg_nonconst c <| neumannResolventC0_injective hne hbd hlip one_pos <| by
      have hc1 := smul_neumannResolventC0_const hne hbd hlip one_pos c
      rw [one_smul] at hc1; exact hc.trans hc1.symm
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  have hAu_ne : A u ≠ 0 := fun hAu0 ↦ by
    have hug : u₀ = g := sub_eq_zero.mp <| by
      simpa [A, u, u₀, neumannLaplacianC0_apply_resolvent_one] using hAu0
    obtain ⟨uW, huW, hweak⟩ := exists_w1p_of_mem_neumannLaplacianC0_domain hne hbd hlip u
    have hweak_u := hweak uW
    rw [show neumannLaplacianC0 hne hbd hlip u = 0 from hAu0, map_zero, inner_zero_left,
      neg_zero] at hweak_u
    have hgrad_uW : W1p.gradient uW = 0 := inner_self_eq_zero.mp hweak_u
    obtain ⟨vW, hvW_val, hvW_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hbd ℓ
    have hval_eq : W1p.value uW = W1p.value (vW + W1p.const 1) := by
      refine Lp.ext ?_
      filter_upwards [closureContinuousToLp_ae hbd 2 g, hvW_val, W1p.value_add_const_ae vW 1,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hxg hxv hxadd hxΩ
      rw [huW, show (u : X) = g from hug, hxg (subset_closure hxΩ), hxadd, hxv]
      rfl
    have huW_eq : uW = vW + W1p.const 1 := W1p.ext_value hval_eq
    have hgrad_vW : W1p.gradient vW = 0 := by
      have h := congrArg W1p.gradient huW_eq
      rwa [hgrad_uW, W1p.gradient_add_const, eq_comm] at h
    have hae0 : ∀ᵐ _ ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ = 0 := by
      filter_upwards [hvW_grad, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x h1 h2
      rw [hgrad_vW, h2, Pi.zero_apply] at h1
      exact h1.symm
    have hdual0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ = 0 := by
      by_contra hne0
      rw [ae_iff, show {a : EuclideanSpace ℝ (Fin 2) |
          ¬(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ = 0} = univ by
        ext; simp [hne0], Measure.restrict_apply_univ] at hae0
      exact (Ω.isOpen.measure_pos volume hne).ne' hae0
    have hℓ0 : ℓ = 0 := (InnerProductSpace.toDual ℝ _).symm.injective
      (hdual0.trans (map_zero _).symm)
    have h1 : ℓ (!₂[1, 0]) = 1 := by simp [ℓ]
    rw [hℓ0, zero_apply] at h1; norm_num at h1
  have : Nonempty (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨⟨0, subset_closure (Metric.mem_ball_self one_pos)⟩⟩
  obtain ⟨x_max, -, hxmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (u : X).continuous.continuousOn
  have hmax_all : ∀ x, (u : X) x ≤ (u : X) x_max := fun x ↦ hxmax (mem_univ x)
  have hpos_ex : ∃ x_pos : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < (A u) x_pos := by
    by_contra hall; push Not at hall
    refine hAu_ne (neg_eq_zero.mp (closureContinuousToLp_injective hbd 1 ?_))
    rw [map_zero]
    have hf_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        closureContinuousToLp hbd 1 (-(A u)) := by
      filter_upwards [closureContinuousToLp_ae hbd 1 (-(A u)),
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [Pi.zero_apply, hx (subset_closure hxΩ), ContinuousMap.neg_apply]
      exact neg_nonneg.mpr (hall ⟨x, subset_closure hxΩ⟩)
    have hint0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        closureContinuousToLp hbd 1 (-(A u)) x = 0 := by
      rw [integral_closureContinuousToLp, ← closureIntegralCLM_apply hbd, map_neg,
        closureIntegralCLM_apply hbd, integral_neumannLaplacianC0_eq_zero hne hbd hlip u, neg_zero]
    exact Lp.ext (((integral_eq_zero_iff_of_nonneg_ae hf_nn
      ((Lp.memLp _).integrable le_rfl)).mp hint0).trans
      (Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).symm)
  exact ⟨u, hu_nn, fun t ↦ neumannSemigroupC0_nonneg hne hbd hlip t hu_nn,
    hu_nonconst, hAu_ne,
    ⟨x_max, hmax_all, neumannLaplacianC0_apply_nonpos_of_isMax hne hbd hlip u hmax_all⟩,
    hpos_ex⟩

end UnitDiskWitness

end TauCeti.PDE
end
