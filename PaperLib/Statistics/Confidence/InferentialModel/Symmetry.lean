/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Statistics.InferentialModel.Basic

import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Group Equivariance, Balanced Predictive Random Sets, and Hunt–Stein Maximin Optimality

This module develops the group-symmetry and Hunt–Stein maximin optimality theory of Inferential
Models (IMs) and invariant hypothesis testing following Martin and Liu and Lehmann and Romano under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Equivariant focal maps, $a$-events, and sampling families**: $G$-equivariance of focal maps
   (`IsEquivariantFocal`), commuting associations and pivotal maps,
   $\mathrm{Stab}_G(A)$-equivariance of $a$-events (`aEvent_smul_of_mem_stabilizer`),
   $H$-equivariant sampling families (`IsEquivariantSamplingFamily`), and the
   containment-probability transport identity (`measureReal_subset_aEvent_smul`).
2. **Balanced focal sets, balanced predictive random sets, and focal cores**: $H$-balanced auxiliary
   subsets (`IsBalancedFocalSet`, `isBalancedFocalSet_iff_le_stabilizer`) and predictive random sets
   (`IsBalancedPRS`), $\mathrm{Stab}_G(A)$-invariance of belief and plausibility, orbit constancy of
   containment probabilities, and interior-operator laws of $S^\circ = \bigcap_{g \in H} g \cdot S$
   (`focalCore`).
3. **Invariant tests, orbit averaging, and the Hunt–Stein theorem**: $H$-invariant tests
   (`IsInvariantTest`), measure-theoretic (`orbitAverageTest`) and finite-subgroup
   (`finiteOrbitAverageTest`) orbit averages, level preservation on $A^c$, orbit power dominance,
   and orbit-wise/global Hunt–Stein maximin theorems (`sInf_testPower_orbit_le_of_hunt_stein`,
   `sInf_testPower_le_of_hunt_stein`, and finite-subgroup specializations).
4. **Maximin optimality of balanced IM focal families**: orbit-risk maximin optimality over an
   arbitrary index type $\iota$ (`IsMaximinOptimalFocalFamily`), bridged to translated focal-set
   containments (`isMaximinOptimalFocalFamily_iff_smul_aux`) and deduced from Hunt–Stein optimality
   (`isMaximinOptimalFocalFamily_of_hunt_stein`,
   `isMaximinOptimalFocalFamily_of_hunt_stein_finite`).

## Main definitions

- `IsEquivariantFocal`, `IsEquivariantSamplingFamily`
- `IsBalancedFocalSet`, `IsBalancedPRS`, `focalCore`
- `IsInvariantTest`, `orbitAverageTest`, `finiteOrbitAverageTest`
- `IsMaximinOptimalFocalFamily`

## Main results

- `assocFocalSet_smul_of_commutes`, `isEquivariantFocal_assocFocalSet_of_commutes`,
  `isEquivariantFocal_pivotalFocalSet_of_commutes`, `IsEquivariantFocal.combinedFocalSet_smul`,
  `aEvent_smul_of_mem_stabilizer`, `measureReal_subset_aEvent_smul`
- `isBalancedFocalSet_iff_le_stabilizer`, `belief_smul_eq_of_isBalancedPRS`,
  `plausibility_smul_eq_of_isBalancedPRS`,
  `measureReal_subset_aEvent_smul_eq_of_isBalancedFocalSet`,
  `isBalancedFocalSet_focalCore`, `IsBalancedFocalSet.subset_focalCore_iff`,
  `measureReal_subset_aEvent_le_focalCore`
- `sInf_testPower_orbit_le_of_hunt_stein`, `sInf_testPower_le_of_hunt_stein`,
  `sInf_testPower_orbit_le_of_hunt_stein_finite`, `sInf_testPower_le_of_hunt_stein_finite`,
  `isMaximinOptimalFocalFamily_iff_smul_aux`, `isMaximinOptimalFocalFamily_of_hunt_stein`,
  `isMaximinOptimalFocalFamily_of_hunt_stein_finite`

## References

- Ryan Martin and Chuanhai Liu, *Inferential Models: Reasoning with Uncertainty* (2016),
  Chapman & Hall/CRC, Boca Raton, FL.
- Ryan Martin and Chuanhai Liu, *Inferential models: a framework for prior-free posterior
  probabilistic inference* (2013), Journal of the American Statistical Association,
  doi:10.1080/01621459.2012.747960.
- Erich L. Lehmann and Joseph P. Romano, *Testing Statistical Hypotheses* (2005), 3rd ed.,
  Springer, New York, doi:10.1007/0-387-27605-X.
- [O. Kallenberg, *Random Measures, Theory and Applications*][kallenberg2017] (2017),
  Probability Theory and Stochastic Modelling 77, Springer, doi:10.1007/978-3-319-41598-7.
- [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

inferential models, group equivariance, stabilizer, predictive random sets, focal core,
Hunt–Stein theorem, maximin optimality
-/

public section

namespace PaperLib.Statistics.Confidence.InferentialModel

open _root_.ProbabilityTheory

/-! ### 1. Group-Equivariant Focal Maps, Assertion Events, and Sampling Families -/

section Equivariance

open MeasureTheory Set
open scoped Pointwise

/-- A set-valued focal map
$\Theta : \mathrm{Sample} \to \mathrm{Aux} \to \mathcal{P}(\mathrm{Param})$ is $G$-equivariant
if $\Theta_{g \cdot x}(g \cdot u) = g \cdot \Theta_x(u)$ for all $g \in G$, $x \in \mathrm{Sample}$,
and $u \in \mathrm{Aux}$. -/
@[expose]
def IsEquivariantFocal (G : Type*) {Sample Param Aux : Type*} [SMul G Sample] [SMul G Param]
    [SMul G Aux] (Θ : Sample → Aux → Set Param) : Prop :=
  ∀ (g : G) (x : Sample) (u : Aux), Θ (g • x) (g • u) = g • Θ x u

/-- Pointwise equivariance characterization of
`PaperLib.Statistics.Confidence.InferentialModel.IsEquivariantFocal`. -/
lemma isEquivariantFocal_iff {G Sample Param Aux : Type*} [SMul G Sample] [SMul G Param]
    [SMul G Aux] {Θ : Sample → Aux → Set Param} :
    IsEquivariantFocal G Θ ↔ ∀ (g : G) (x : Sample) (u : Aux), Θ (g • x) (g • u) = g • Θ x u :=
  Iff.rfl

/-- Pointwise application of a $G$-equivariant focal map. -/
lemma IsEquivariantFocal.smul_apply {G Sample Param Aux : Type*} [SMul G Sample] [SMul G Param]
    [SMul G Aux] {Θ : Sample → Aux → Set Param} (hequiv : IsEquivariantFocal G Θ)
    (g : G) (x : Sample) (u : Aux) :
    Θ (g • x) (g • u) = g • Θ x u :=
  hequiv g x u

/-- A $G$-equivariant focal map commutes with taking combined focal sets over $g \cdot S$. -/
theorem IsEquivariantFocal.combinedFocalSet_smul {G Sample Param Aux : Type*} [SMul G Sample]
    [SMul G Param] [SMul G Aux] {Θ : Sample → Aux → Set Param} (hequiv : IsEquivariantFocal G Θ)
    (g : G) (x : Sample) (S : Set Aux) :
    combinedFocalSet Θ (g • x) (g • S) = g • combinedFocalSet Θ x S := by
  ext θ
  simp only [mem_combinedFocalSet_iff, mem_smul_set]
  constructor
  · rintro ⟨u', ⟨u, hu, rfl⟩, hθ⟩
    rw [hequiv.smul_apply] at hθ
    obtain ⟨θ₀, hθ₀, rfl⟩ := mem_smul_set.mp hθ
    exact ⟨θ₀, ⟨u, hu, hθ₀⟩, rfl⟩
  · rintro ⟨θ₀, ⟨u, hu, hθ₀⟩, rfl⟩
    refine ⟨g • u, ⟨u, hu, rfl⟩, ?_⟩
    rw [hequiv.smul_apply]
    exact smul_mem_smul_set hθ₀

/-- If a group $G$ acts on `Sample`, `Param`, and `Aux` commuting with a functional association
$a : \mathrm{Param} \to \mathrm{Aux} \to \mathrm{Sample}$ ($g \cdot a(\theta, u) =
a(g \cdot \theta, g \cdot u)$ for all $g$, $\theta$, $u$), then the induced focal map
`assocFocalSet a` satisfies $\Theta_{g \cdot x}(g \cdot u) = g \cdot \Theta_x(u)$. -/
theorem assocFocalSet_smul_of_commutes {G Sample Param Aux : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MulAction G Aux]
    {a : Param → Aux → Sample} (hcomm : ∀ (g : G) (θ : Param) (u : Aux),
      g • a θ u = a (g • θ) (g • u))
    (g : G) (x : Sample) (u : Aux) :
    assocFocalSet a (g • x) (g • u) = g • assocFocalSet a x u := by
  ext θ
  simp only [mem_assocFocalSet_iff, mem_smul_set_iff_inv_smul_mem]
  constructor <;> intro h
  · calc a (g⁻¹ • θ) u = a (g⁻¹ • θ) (g⁻¹ • (g • u)) := by rw [inv_smul_smul]
      _ = g⁻¹ • a θ (g • u) := (hcomm g⁻¹ θ (g • u)).symm
      _ = g⁻¹ • (g • x) := by rw [h]
      _ = x := inv_smul_smul g x
  · calc a θ (g • u) = a (g • (g⁻¹ • θ)) (g • u) := by rw [smul_inv_smul]
      _ = g • a (g⁻¹ • θ) u := (hcomm g (g⁻¹ • θ) u).symm
      _ = g • x := by rw [h]

/-- A functional association $a : \mathrm{Param} \to \mathrm{Aux} \to \mathrm{Sample}$ commuting
with the actions of a group $G$ induces a $G$-equivariant focal map `assocFocalSet a`. -/
theorem isEquivariantFocal_assocFocalSet_of_commutes {G Sample Param Aux : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MulAction G Aux]
    {a : Param → Aux → Sample} (hcomm : ∀ (g : G) (θ : Param) (u : Aux),
      g • a θ u = a (g • θ) (g • u)) :
    IsEquivariantFocal G (assocFocalSet a) :=
  assocFocalSet_smul_of_commutes hcomm

/-- If a pivotal map $\mathrm{piv} : \mathrm{Sample} \to \mathrm{Aux} \to \mathrm{Param}$ commutes
with scalar multiplication by $G$, then `pivotalFocalSet piv` is $G$-equivariant. -/
lemma isEquivariantFocal_pivotalFocalSet_of_commutes {G Sample Param Aux : Type*}
    [SMul G Sample] [SMul G Param] [SMul G Aux] {piv : Sample → Aux → Param}
    (hcomm : ∀ (g : G) (x : Sample) (u : Aux), piv (g • x) (g • u) = g • piv x u) :
    IsEquivariantFocal G (pivotalFocalSet piv) := by
  intro g x u
  ext θ
  simp only [mem_pivotalFocalSet_iff, mem_smul_set, hcomm, exists_eq_left, eq_comm]

/-- **$a$-Event Equivariance**: for any $G$-equivariant focal map $\Theta$ and any element
$g \in \mathrm{Stab}_G(A)$ in the stabilizer `MulAction.stabilizer G A` of an assertion
$A \subseteq \mathrm{Param}$, the $a$-event satisfies $U_A(g \cdot x) = g \cdot U_A(x)$. -/
theorem aEvent_smul_of_mem_stabilizer {G Sample Param Aux : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MulAction G Aux]
    {Θ : Sample → Aux → Set Param} (hequiv : IsEquivariantFocal G Θ)
    {A : Set Param} {g : G} (hg : g ∈ MulAction.stabilizer G A) (x : Sample) :
    aEvent Θ A (g • x) = g • aEvent Θ A x := by
  ext u
  simp only [mem_aEvent_iff, mem_smul_set_iff_inv_smul_mem]
  have hu_eq : Θ (g • x) u = g • Θ x (g⁻¹ • u) := by
    conv_lhs => rw [← smul_inv_smul g u]
    exact hequiv.smul_apply g x (g⁻¹ • u)
  rw [hu_eq]
  refine ⟨fun h θ hθ ↦ ?_, fun h ↦ ?_⟩
  · have hgθ : g • θ ∈ A := h (smul_mem_smul_set hθ)
    have hinv : g⁻¹ • A = A :=
      MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer G A).inv_mem hg)
    rw [← hinv]
    exact ⟨g • θ, hgθ, inv_smul_smul g θ⟩
  · intro θ' hθ'
    obtain ⟨θ, hθ, rfl⟩ := mem_smul_set.mp hθ'
    rw [← MulAction.mem_stabilizer_iff.mp hg]
    exact smul_mem_smul_set (h hθ)

/-- A parametric sampling family $P_X : \mathrm{Param} \to \mathrm{Measure}\ \mathrm{Sample}$ is
$H$-equivariant with respect to a subgroup $H \le G$ if pushing $P_X(\theta)$ forward along
$x \mapsto g \cdot x$ produces $P_X(g \cdot \theta)$ for every $g \in H$ and $\theta$. -/
@[expose]
def IsEquivariantSamplingFamily {G Sample Param : Type*} [Group G] [MulAction G Sample]
    [MulAction G Param] [MeasurableSpace Sample] (H : Subgroup G)
    (P_X : Param → Measure Sample) : Prop :=
  ∀ g ∈ H, ∀ θ : Param, (P_X θ).map (fun x ↦ g • x) = P_X (g • θ)

/-- Characterization of `IsEquivariantSamplingFamily` by pushforward along $x \mapsto g \cdot x$. -/
lemma isEquivariantSamplingFamily_iff {G Sample Param : Type*} [Group G] [MulAction G Sample]
    [MulAction G Param] [MeasurableSpace Sample] {H : Subgroup G}
    {P_X : Param → Measure Sample} :
    IsEquivariantSamplingFamily H P_X ↔
      ∀ g ∈ H, ∀ θ : Param, (P_X θ).map (fun x ↦ g • x) = P_X (g • θ) :=
  Iff.rfl

/-- Pushforward evaluation of an $H$-equivariant sampling family. -/
lemma IsEquivariantSamplingFamily.map_smul {G Sample Param : Type*} [Group G] [MulAction G Sample]
    [MulAction G Param] [MeasurableSpace Sample] {H : Subgroup G}
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    {g : G} (hg : g ∈ H) (θ : Param) :
    (P_X θ).map (fun x ↦ g • x) = P_X (g • θ) :=
  hP g hg θ

/-- Helper constructing the measurable equivalence `x ↦ g • x` on `Sample` for `g ∈ H`. -/
private def smulMeasurableEquiv {G Sample : Type*} [Group G] [MulAction G Sample]
    [MeasurableSpace Sample] {H : Subgroup G}
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {g : G} (hg : g ∈ H) : Sample ≃ᵐ Sample where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  measurable_toFun := hmeas g hg
  measurable_invFun := hmeas g⁻¹ (H.inv_mem hg)

/-- **Containment-Probability Transport Bridge**: under a $G$-equivariant focal map $\Theta$, an
$H$-equivariant sampling family $P_X$ for $H \le \mathrm{Stab}_G(A)$ with measurable sample action,
evaluating containment probability of $S$ under $P_X(g \cdot \theta)$ equals evaluating containment
probability of the translated focal set $g^{-1} \cdot S$ under $P_X(\theta)$. -/
theorem measureReal_subset_aEvent_smul {G Sample Param Aux : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MulAction G Aux] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param} {H : Subgroup G}
    (hequiv : IsEquivariantFocal G Θ) (hP : IsEquivariantSamplingFamily H P_X)
    (hH : H ≤ MulAction.stabilizer G A)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {g : G} (hg : g ∈ H) (θ : Param) (S : Set Aux) :
    (P_X (g • θ)).real {x : Sample | S ⊆ aEvent Θ A x} =
      (P_X θ).real {x : Sample | g⁻¹ • S ⊆ aEvent Θ A x} := by
  let e : Sample ≃ᵐ Sample := smulMeasurableEquiv hmeas hg
  have hmap : P_X (g • θ) = (P_X θ).map e := (hP.map_smul hg θ).symm
  rw [hmap, measureReal_def, measureReal_def, MeasurableEquiv.map_apply]
  congr 2
  ext x
  simp only [mem_preimage, mem_ofPred_eq, e, smulMeasurableEquiv, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk]
  rw [aEvent_smul_of_mem_stabilizer hequiv (hH hg) x]
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · calc g⁻¹ • S ⊆ g⁻¹ • (g • aEvent Θ A x) := smul_set_mono hsub
      _ = aEvent Θ A x := inv_smul_smul g _
  · calc S = g • (g⁻¹ • S) := (smul_inv_smul g S).symm
      _ ⊆ g • aEvent Θ A x := smul_set_mono hsub

end Equivariance

/-! ### 2. Balanced Focal Sets, Balanced Predictive Random Sets, and Focal Cores -/

section BalanceAndCore

open MeasureTheory Set
open scoped Pointwise

/-- An auxiliary subset $S \subseteq \mathrm{Aux}$ is $H$-balanced with respect to a subgroup
$H \le G$ if $g \cdot S = S$ for every $g \in H$. -/
@[expose]
def IsBalancedFocalSet {G Aux : Type*} [Group G] [MulAction G Aux] (H : Subgroup G)
    (S : Set Aux) : Prop :=
  ∀ g ∈ H, g • S = S

/-- Subgroup-invariance characterization of
`PaperLib.Statistics.Confidence.InferentialModel.IsBalancedFocalSet`. -/
lemma isBalancedFocalSet_iff {G Aux : Type*} [Group G] [MulAction G Aux]
    {H : Subgroup G} {S : Set Aux} :
    IsBalancedFocalSet H S ↔ ∀ g ∈ H, g • S = S := Iff.rfl

/-- An auxiliary subset $S$ is $H$-balanced if and only if $H$ is contained in the setwise
stabilizer `MulAction.stabilizer G S`. -/
lemma isBalancedFocalSet_iff_le_stabilizer {G Aux : Type*} [Group G] [MulAction G Aux]
    {H : Subgroup G} {S : Set Aux} :
    IsBalancedFocalSet H S ↔ H ≤ MulAction.stabilizer G S :=
  Iff.rfl

/-- Translation invariance along an element $g \in H$ for an $H$-balanced auxiliary subset. -/
lemma IsBalancedFocalSet.smul_eq {G Aux : Type*} [Group G] [MulAction G Aux] {H : Subgroup G}
    {S : Set Aux} (h : IsBalancedFocalSet H S) {g : G} (hg : g ∈ H) :
    g • S = S :=
  h g hg

/-- Inverse translation invariance along an element $g \in H$ for an $H$-balanced auxiliary
subset. -/
lemma IsBalancedFocalSet.inv_smul_eq {G Aux : Type*} [Group G] [MulAction G Aux] {H : Subgroup G}
    {S : Set Aux} (h : IsBalancedFocalSet H S) {g : G} (hg : g ∈ H) :
    g⁻¹ • S = S :=
  h g⁻¹ (H.inv_mem hg)

/-- The empty auxiliary subset is $H$-balanced for every subgroup $H \le G$. -/
@[simp]
lemma isBalancedFocalSet_empty {G Aux : Type*} [Group G] [MulAction G Aux]
    (H : Subgroup G) : IsBalancedFocalSet H (∅ : Set Aux) :=
  fun _ _ ↦ smul_set_empty

/-- The full auxiliary space is $H$-balanced for every subgroup $H \le G$. -/
@[simp]
lemma isBalancedFocalSet_univ {G Aux : Type*} [Group G] [MulAction G Aux]
    (H : Subgroup G) : IsBalancedFocalSet H (univ : Set Aux) :=
  fun _ _ ↦ smul_set_univ

/-- Binary intersections of $H$-balanced auxiliary subsets are $H$-balanced. -/
lemma IsBalancedFocalSet.inter {G Aux : Type*} [Group G] [MulAction G Aux] {H : Subgroup G}
    {S₁ S₂ : Set Aux} (h₁ : IsBalancedFocalSet H S₁) (h₂ : IsBalancedFocalSet H S₂) :
    IsBalancedFocalSet H (S₁ ∩ S₂) := by
  intro g hg
  rw [smul_set_inter, h₁.smul_eq hg, h₂.smul_eq hg]

/-- Binary unions of $H$-balanced auxiliary subsets are $H$-balanced. -/
lemma IsBalancedFocalSet.union {G Aux : Type*} [Group G] [MulAction G Aux] {H : Subgroup G}
    {S₁ S₂ : Set Aux} (h₁ : IsBalancedFocalSet H S₁) (h₂ : IsBalancedFocalSet H S₂) :
    IsBalancedFocalSet H (S₁ ∪ S₂) := by
  intro g hg
  rw [smul_set_union, h₁.smul_eq hg, h₂.smul_eq hg]

/-- Complements of $H$-balanced auxiliary subsets are $H$-balanced. -/
lemma IsBalancedFocalSet.compl {G Aux : Type*} [Group G] [MulAction G Aux] {H : Subgroup G}
    {S : Set Aux} (h : IsBalancedFocalSet H S) : IsBalancedFocalSet H Sᶜ := by
  intro g hg
  rw [smul_set_compl, h.smul_eq hg]

/-- A predictive random set $\mathcal{S}$ on $(\Omega, \mathrm{Aux})$ is $H$-balanced with respect
to a subgroup $H \le G$ if every focal element $F \in \mathcal{S}.\mathrm{support}$ is
$H$-balanced. -/
@[expose]
def IsBalancedPRS {G Ω Aux : Type*} [Group G] [MulAction G Aux] (H : Subgroup G)
    (S : PredictiveRandomSet Ω Aux) : Prop :=
  ∀ F ∈ S.support, IsBalancedFocalSet H F

/-- Support-wise balance characterization of
`PaperLib.Statistics.Confidence.InferentialModel.IsBalancedPRS`. -/
lemma isBalancedPRS_iff {G Ω Aux : Type*} [Group G] [MulAction G Aux]
    {H : Subgroup G} {S : PredictiveRandomSet Ω Aux} :
    IsBalancedPRS H S ↔ ∀ F ∈ S.support, IsBalancedFocalSet H F := Iff.rfl

/-- Every focal element in the support of an $H$-balanced predictive random set is $H$-balanced. -/
lemma IsBalancedPRS.isBalancedFocalSet {G Ω Aux : Type*} [Group G] [MulAction G Aux]
    {H : Subgroup G} {S : PredictiveRandomSet Ω Aux} (h : IsBalancedPRS H S)
    {F : Set Aux} (hF : F ∈ S.support) : IsBalancedFocalSet H F :=
  h F hF

/-- **Belief Invariance under Balanced PRS**: if an admissible predictive random set $\mathcal{S}$
is balanced with respect to the assertion stabilizer `MulAction.stabilizer G A` under a
$G$-equivariant focal map $\Theta$, then $\mathrm{bel}_{g \cdot x}(A; \mathcal{S}) =
\mathrm{bel}_x(A; \mathcal{S})$ for every $g \in \mathrm{Stab}_G(A)$ and $x \in \mathrm{Sample}$. -/
theorem belief_smul_eq_of_isBalancedPRS {G Ω Sample Param Aux : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MulAction G Aux]
    [MeasurableSpace Ω] [MeasurableSpace Aux]
    {P_Ω : Measure Ω} {P_U : Measure Aux}
    {Θ : Sample → Aux → Set Param} (hequiv : IsEquivariantFocal G Θ)
    {A : Set Param} {S : PredictiveRandomSet Ω Aux}
    (hS : IsAdmissiblePRS P_Ω P_U S)
    (hbal : IsBalancedPRS (MulAction.stabilizer G A) S)
    {g : G} (hg : g ∈ MulAction.stabilizer G A) (x : Sample) :
    belief P_Ω Θ S A (g • x) = belief P_Ω Θ S A x := by
  rw [hS.belief_eq_sSup, hS.belief_eq_sSup, aEvent_smul_of_mem_stabilizer hequiv hg x]
  congr 1; congr 1; ext F
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro hF
  have hinv_F : g⁻¹ • F = F := (hbal.isBalancedFocalSet hF).inv_smul_eq hg
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · calc F = g⁻¹ • F := hinv_F.symm
      _ ⊆ g⁻¹ • (g • aEvent Θ A x) := smul_set_mono hsub
      _ = aEvent Θ A x := inv_smul_smul g _
  · calc F = g • (g⁻¹ • F) := (smul_inv_smul g F).symm
      _ = g • F := by rw [hinv_F]
      _ ⊆ g • aEvent Θ A x := smul_set_mono hsub

/-- **Plausibility Invariance under Balanced PRS**: if an admissible predictive random set
$\mathcal{S}$ is balanced with respect to the assertion stabilizer `MulAction.stabilizer G A` under
a $G$-equivariant focal map $\Theta$, then $\mathrm{pl}_{g \cdot x}(A; \mathcal{S}) =
\mathrm{pl}_x(A; \mathcal{S})$ for every $g \in \mathrm{Stab}_G(A)$ and $x \in \mathrm{Sample}$. -/
theorem plausibility_smul_eq_of_isBalancedPRS {G Ω Sample Param Aux : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MulAction G Aux]
    [MeasurableSpace Ω] [MeasurableSpace Aux]
    {P_Ω : Measure Ω} {P_U : Measure Aux}
    {Θ : Sample → Aux → Set Param} (hequiv : IsEquivariantFocal G Θ)
    {A : Set Param} {S : PredictiveRandomSet Ω Aux}
    (hS : IsAdmissiblePRS P_Ω P_U S)
    (hbal : IsBalancedPRS (MulAction.stabilizer G A) S)
    {g : G} (hg : g ∈ MulAction.stabilizer G A) (x : Sample) :
    plausibility P_Ω Θ S A (g • x) = plausibility P_Ω Θ S A x := by
  have hg_compl : g ∈ MulAction.stabilizer G Aᶜ := by rwa [stabilizer_compl]
  have hbal_compl : IsBalancedPRS (MulAction.stabilizer G Aᶜ) S := by
    rwa [stabilizer_compl]
  rw [plausibility_def, plausibility_def,
    belief_smul_eq_of_isBalancedPRS hequiv hS hbal_compl hg_compl x]

/-- For a $G$-equivariant focal map $\Theta$, a subgroup $H \le \mathrm{Stab}_G(A)$, and an
$H$-balanced focal set $S$, the containment condition $S \subseteq U_A(x)$ is $H$-invariant in
the observation $x$. -/
theorem smul_mem_setOf_subset_aEvent_iff_of_isBalancedFocalSet {G Sample Param Aux : Type*}
    [Group G] [MulAction G Sample] [MulAction G Param] [MulAction G Aux]
    {Θ : Sample → Aux → Set Param} {A : Set Param} {H : Subgroup G} {S : Set Aux}
    (hequiv : IsEquivariantFocal G Θ) (hH : H ≤ MulAction.stabilizer G A)
    (hbal : IsBalancedFocalSet H S) {g : G} (hg : g ∈ H) (x : Sample) :
    S ⊆ aEvent Θ A (g • x) ↔ S ⊆ aEvent Θ A x := by
  rw [aEvent_smul_of_mem_stabilizer hequiv (hH hg) x]
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · calc S = g⁻¹ • S := (hbal.inv_smul_eq hg).symm
      _ ⊆ g⁻¹ • (g • aEvent Θ A x) := smul_set_mono hsub
      _ = aEvent Θ A x := inv_smul_smul g _
  · calc S = g • S := (hbal.smul_eq hg).symm
      _ ⊆ g • aEvent Θ A x := smul_set_mono hsub

/-- For an $H$-balanced focal set $S$ under a $G$-equivariant focal map and a measurable
$H$-equivariant sampling family ($H \le \mathrm{Stab}_G(A)$), the containment probability
$(P_X(g \cdot \theta))^{\mathrm{r}}(\{x \mid S \subseteq U_A(x)\})$ is constant along the
$H$-orbit of $\theta$. -/
theorem measureReal_subset_aEvent_smul_eq_of_isBalancedFocalSet {G Sample Param Aux : Type*}
    [Group G] [MulAction G Sample] [MulAction G Param] [MulAction G Aux] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param} {H : Subgroup G}
    {S : Set Aux} (hequiv : IsEquivariantFocal G Θ) (hP : IsEquivariantSamplingFamily H P_X)
    (hH : H ≤ MulAction.stabilizer G A)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    (hbal : IsBalancedFocalSet H S) {g : G} (hg : g ∈ H) (θ : Param) :
    (P_X (g • θ)).real {x : Sample | S ⊆ aEvent Θ A x} =
      (P_X θ).real {x : Sample | S ⊆ aEvent Θ A x} := by
  rw [measureReal_subset_aEvent_smul hequiv hP hH hmeas hg θ S, hbal.inv_smul_eq hg]

/-- The $H$-invariant focal core $S^\circ = \bigcap_{g \in H} g \cdot S$ of an auxiliary subset
$S \subseteq \mathrm{Aux}$ with respect to a subgroup $H \le G$. -/
@[expose]
def focalCore {G Aux : Type*} [Group G] [MulAction G Aux] (H : Subgroup G) (S : Set Aux) :
    Set Aux :=
  ⋂ g ∈ H, g • S

/-- Definitional unfolding of `PaperLib.Statistics.Confidence.InferentialModel.focalCore`. -/
lemma focalCore_def {G Aux : Type*} [Group G] [MulAction G Aux] (H : Subgroup G) (S : Set Aux) :
    focalCore H S = ⋂ g ∈ H, g • S := rfl

/-- Membership characterization for `PaperLib.Statistics.Confidence.InferentialModel.focalCore`. -/
lemma mem_focalCore_iff {G Aux : Type*} [Group G] [MulAction G Aux]
    {H : Subgroup G} {S : Set Aux} {u : Aux} :
    u ∈ focalCore H S ↔ ∀ g ∈ H, u ∈ g • S := by
  simp [focalCore_def]

/-- The $H$-invariant focal core $S^\circ = \bigcap_{g \in H} g \cdot S$ is $H$-balanced. -/
theorem isBalancedFocalSet_focalCore {G Aux : Type*} [Group G] [MulAction G Aux]
    (H : Subgroup G) (S : Set Aux) : IsBalancedFocalSet H (focalCore H S) := by
  intro g₀ hg₀
  ext u
  simp only [mem_focalCore_iff, mem_smul_set_iff_inv_smul_mem]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · have hmem := h (g₀⁻¹ * g) (H.mul_mem (H.inv_mem hg₀) hg)
    rwa [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul] at hmem
  · have hmem := h (g₀ * g) (H.mul_mem hg₀ hg)
    rwa [mul_inv_rev, mul_smul] at hmem

/-- The $H$-invariant focal core $S^\circ$ is contained in $g \cdot S$ for every $g \in H$. -/
theorem focalCore_subset_smul {G Aux : Type*} [Group G] [MulAction G Aux] {H : Subgroup G}
    (S : Set Aux) {g : G} (hg : g ∈ H) : focalCore H S ⊆ g • S :=
  fun _ hu ↦ mem_focalCore_iff.mp hu g hg

/-- The $H$-invariant focal core $S^\circ$ of any subset $S \subseteq \mathrm{Aux}$ is contained in
$S$. -/
theorem focalCore_subset_self {G Aux : Type*} [Group G] [MulAction G Aux] (H : Subgroup G)
    (S : Set Aux) : focalCore H S ⊆ S := by
  simpa using focalCore_subset_smul S H.one_mem

/-- When $S \subseteq \mathrm{Aux}$ is $H$-balanced, its $H$-invariant focal core $S^\circ$ equals
$S$. -/
theorem focalCore_eq_self_of_isBalancedFocalSet {G Aux : Type*} [Group G]
    [MulAction G Aux] {H : Subgroup G} {S : Set Aux} (hbal : IsBalancedFocalSet H S) :
    focalCore H S = S := by
  refine Subset.antisymm (focalCore_subset_self H S) fun u hu ↦ mem_focalCore_iff.mpr fun g hg ↦ ?_
  rw [hbal.smul_eq hg]
  exact hu

/-- The $H$-invariant focal core of the empty set is empty. -/
@[simp, grind =] lemma focalCore_empty {G Aux : Type*} [Group G] [MulAction G Aux]
    (H : Subgroup G) : focalCore H (∅ : Set Aux) = ∅ :=
  subset_empty_iff.mp (focalCore_subset_self H ∅)

/-- The $H$-invariant focal core of the full auxiliary space is the full auxiliary space. -/
@[simp, grind =] lemma focalCore_univ {G Aux : Type*} [Group G] [MulAction G Aux]
    (H : Subgroup G) : focalCore H (univ : Set Aux) = univ :=
  eq_univ_of_forall fun _ ↦ mem_focalCore_iff.mpr fun _ _ ↦ by simp

/-- Taking the $H$-invariant focal core is idempotent: $(S^\circ)^\circ = S^\circ$. -/
@[simp, grind =] lemma focalCore_idem {G Aux : Type*} [Group G] [MulAction G Aux]
    (H : Subgroup G) (S : Set Aux) : focalCore H (focalCore H S) = focalCore H S :=
  focalCore_eq_self_of_isBalancedFocalSet (isBalancedFocalSet_focalCore H S)

/-- Monotonicity of the $H$-invariant focal core with respect to set inclusion. -/
@[gcongr]
lemma focalCore_mono {G Aux : Type*} [Group G] [MulAction G Aux] (H : Subgroup G)
    {S₁ S₂ : Set Aux} (h : S₁ ⊆ S₂) : focalCore H S₁ ⊆ focalCore H S₂ :=
  fun _ hu ↦ mem_focalCore_iff.mpr fun g hg ↦ smul_set_mono h (mem_focalCore_iff.mp hu g hg)

/-- The $H$-invariant focal core preserves binary intersections. -/
@[simp, grind =]
lemma focalCore_inter {G Aux : Type*} [Group G] [MulAction G Aux] (H : Subgroup G)
    (S₁ S₂ : Set Aux) : focalCore H (S₁ ∩ S₂) = focalCore H S₁ ∩ focalCore H S₂ := by
  ext u
  simp only [mem_focalCore_iff, mem_inter_iff, smul_set_inter]
  exact forall₂_and

/-- Universal interior-operator property: an $H$-balanced subset $T$ is contained in $S^\circ$ if
and only if $T \subseteq S$. -/
lemma IsBalancedFocalSet.subset_focalCore_iff {G Aux : Type*} [Group G] [MulAction G Aux]
    {H : Subgroup G} {T S : Set Aux} (hT : IsBalancedFocalSet H T) :
    T ⊆ focalCore H S ↔ T ⊆ S :=
  ⟨fun h ↦ h.trans (focalCore_subset_self H S), fun h _ hu ↦
    mem_focalCore_iff.mpr fun g hg ↦ smul_set_mono h (by rw [hT.smul_eq hg]; exact hu)⟩

/-- **Focal-Core Inclusion Monotonicity**: for every finite sampling measure $P_X(\theta)$, focal
map $\Theta$, assertion $A$, subgroup $H \le G$, auxiliary subset $S$, and $g \in H$, shrinking
$g^{-1} \cdot S$ to the focal core $S^\circ$ increases the containment probability
$(P_X(\theta))^{\mathrm{r}}(\{x \mid S^\circ \subseteq U_A(x)\})$. -/
theorem measureReal_subset_aEvent_le_focalCore {G Sample Param Aux : Type*}
    [Group G] [MulAction G Aux] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ : Sample → Aux → Set Param) (A : Set Param)
    (H : Subgroup G) (S : Set Aux) (θ : Param) [IsFiniteMeasure (P_X θ)]
    {g : G} (hg : g ∈ H) :
    (P_X θ).real {x : Sample | g⁻¹ • S ⊆ aEvent Θ A x} ≤
      (P_X θ).real {x : Sample | focalCore H S ⊆ aEvent Θ A x} :=
  measureReal_mono fun _ hx ↦ (focalCore_subset_smul S (H.inv_mem hg)).trans hx

end BalanceAndCore

/-! ### 3. Invariant Tests, Orbit Averaging, Hunt–Stein Theorem, and Maximin Optimality -/

section HuntSteinAndMaximin

open MeasureTheory Set
open scoped BigOperators Pointwise

/-- A real-valued test function $\varphi : \mathrm{Sample} \to \mathbb{R}$ is $H$-invariant with
respect to a subgroup $H \le G$ if $\varphi(g \cdot x) = \varphi(x)$ for every $g \in H$ and
$x \in \mathrm{Sample}$. -/
@[expose]
def IsInvariantTest {G Sample : Type*} [Group G] [MulAction G Sample] (H : Subgroup G)
    (φ : Sample → ℝ) : Prop :=
  ∀ g ∈ H, ∀ x : Sample, φ (g • x) = φ x

/-- Pointwise invariance characterization of
`PaperLib.Statistics.Confidence.InferentialModel.IsInvariantTest`. -/
lemma isInvariantTest_iff {G Sample : Type*} [Group G] [MulAction G Sample]
    {H : Subgroup G} {φ : Sample → ℝ} :
    IsInvariantTest H φ ↔ ∀ g ∈ H, ∀ x : Sample, φ (g • x) = φ x :=
  Iff.rfl

/-- Pointwise evaluation of an $H$-invariant test function. -/
lemma IsInvariantTest.smul_apply {G Sample : Type*} [Group G] [MulAction G Sample]
    {H : Subgroup G} {φ : Sample → ℝ} (hinv : IsInvariantTest H φ)
    {g : G} (hg : g ∈ H) (x : Sample) :
    φ (g • x) = φ x :=
  hinv g hg x

/-- An $H$-invariant measurable test function has constant power along every $H$-orbit of an
$H$-equivariant sampling family. -/
theorem IsInvariantTest.testPower_smul_eq {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} {P_X : Param → Measure Sample} {φ : Sample → ℝ}
    (hinv : IsInvariantTest H φ) (hφ : Measurable φ) (hP : IsEquivariantSamplingFamily H P_X)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {g : G} (hg : g ∈ H) (θ : Param) :
    testPower φ (P_X (g • θ)) = testPower φ (P_X θ) := by
  rw [testPower_def, testPower_def, ← hP.map_smul hg θ,
    integral_map (hmeas g hg).aemeasurable hφ.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ hinv.smul_apply hg x)

/-- For a $G$-equivariant focal map $\Theta$, subgroup $H \le \mathrm{Stab}_G(A)$, and $H$-balanced
focal set $S$, the indicator test $\mathbf{1}_{\{x \mid S \subseteq U_A(x)\}}$ is $H$-invariant. -/
theorem isInvariantTest_indicator_subset_aEvent_of_isBalancedFocalSet {G Sample Param Aux : Type*}
    [Group G] [MulAction G Sample] [MulAction G Param] [MulAction G Aux]
    {Θ : Sample → Aux → Set Param} {A : Set Param} {H : Subgroup G} {S : Set Aux}
    (hequiv : IsEquivariantFocal G Θ) (hH : H ≤ MulAction.stabilizer G A)
    (hbal : IsBalancedFocalSet H S) :
    IsInvariantTest H ({x : Sample | S ⊆ aEvent Θ A x}.indicator (1 : Sample → ℝ)) := by
  intro g hg x
  by_cases hx : S ⊆ aEvent Θ A x
  · have hgx : S ⊆ aEvent Θ A (g • x) :=
      (smul_mem_setOf_subset_aEvent_iff_of_isBalancedFocalSet hequiv hH hbal hg x).mpr hx
    simp [Set.indicator_of_mem, hx, hgx]
  · have hgx : ¬ S ⊆ aEvent Θ A (g • x) :=
      mt (smul_mem_setOf_subset_aEvent_iff_of_isBalancedFocalSet hequiv hH hbal hg x).mp hx
    simp [Set.indicator_of_notMem, hx, hgx]

private lemma smul_notMem_of_mem_stabilizer {G Param : Type*} [Group G] [MulAction G Param]
    {A : Set Param} {g : G} (hg : g ∈ MulAction.stabilizer G A) {θ : Param} (hθ : θ ∉ A) :
    g • θ ∉ A := by
  intro hmem
  have hinv : g⁻¹ • A = A :=
    MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer G A).inv_mem hg)
  apply hθ
  rw [← hinv]
  exact ⟨g • θ, hmem, inv_smul_smul g θ⟩

private lemma smul_mem_of_mem_stabilizer {G Param : Type*} [Group G] [MulAction G Param]
    {A : Set Param} {g : G} (hg : g ∈ MulAction.stabilizer G A) {θ : Param} (hθ : θ ∈ A) :
    g • θ ∈ A := by
  rw [← MulAction.mem_stabilizer_iff.mp hg]
  exact smul_mem_smul_set hθ

private lemma sInf_image_univ_const {α : Type*} [Nonempty α] (f : α → ℝ) (c : ℝ)
    (hf : ∀ a, f a = c) : sInf (f '' univ) = c := by
  have heq : f '' univ = {c} := by
    ext v
    simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ hf a, fun hv ↦ ⟨Classical.arbitrary α, (hf _).trans hv.symm⟩⟩
  rw [heq, csInf_singleton]

/-! #### Measure-Theoretic Orbit Averaging and Hunt–Stein Theorem -/

/-- The $\nu$-orbit average $\bar{\varphi}_\nu(x) = \int_H \varphi(g \cdot x)\,d\nu(g)$ of a test
function $\varphi : \mathrm{Sample} \to \mathbb{R}$ with respect to a measure $\nu$ on a subgroup
$H \le G$. -/
@[expose]
noncomputable def orbitAverageTest {G Sample : Type*} [Group G] [MulAction G Sample]
    {H : Subgroup G} [MeasurableSpace H] (ν : Measure H) (φ : Sample → ℝ) (x : Sample) : ℝ :=
  ∫ g : H, φ ((g : G) • x) ∂ν

/-- Definitional unfolding of `PaperLib.Statistics.Confidence.InferentialModel.orbitAverageTest`. -/
lemma orbitAverageTest_def {G Sample : Type*} [Group G] [MulAction G Sample]
    {H : Subgroup G} [MeasurableSpace H] (ν : Measure H) (φ : Sample → ℝ) :
    orbitAverageTest ν φ = fun x ↦ ∫ g : H, φ ((g : G) • x) ∂ν :=
  rfl

/-- Pointwise evaluation of `PaperLib.Statistics.Confidence.InferentialModel.orbitAverageTest`. -/
lemma orbitAverageTest_apply {G Sample : Type*} [Group G] [MulAction G Sample]
    {H : Subgroup G} [MeasurableSpace H] (ν : Measure H) (φ : Sample → ℝ) (x : Sample) :
    orbitAverageTest ν φ x = ∫ g : H, φ ((g : G) • x) ∂ν :=
  rfl

/-- Averaging a randomized test against a probability measure $\nu$ on $H$ along a jointly
measurable action yields a randomized test. -/
theorem isRandomizedTest_orbitAverageTest {G Sample : Type*} [Group G] [MulAction G Sample]
    [MeasurableSpace Sample] {H : Subgroup G} [MeasurableSpace H]
    (ν : Measure H) [IsProbabilityMeasure ν]
    (hact : Measurable (fun p : H × Sample ↦ (p.1 : G) • p.2))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) :
    IsRandomizedTest (orbitAverageTest ν φ) := by
  have hjoint : Measurable (fun p : H × Sample ↦ φ ((p.1 : G) • p.2)) := hφ.measurable.comp hact
  rw [isRandomizedTest_iff]
  refine ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
  · exact hjoint.stronglyMeasurable.integral_prod_left.measurable
  · exact integral_nonneg fun g ↦ hφ.nonneg ((g : G) • x)
  · have hmeas_x : Measurable (fun g : H ↦ φ ((g : G) • x)) :=
      hjoint.comp (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun g : H ↦ φ ((g : G) • x)) ν :=
      Integrable.of_mem_Icc 0 1 hmeas_x.aemeasurable (ae_of_all _ fun g ↦ hφ.mem_Icc _)
    exact (integral_mono hint (integrable_const 1) fun g ↦ hφ.le_one _).trans_eq (by simp)

/-- Orbit averaging against a right-invariant measure on $H$ produces an $H$-invariant test. -/
theorem isInvariantTest_orbitAverageTest {G Sample : Type*} [Group G] [MulAction G Sample]
    {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    (ν : Measure H) [ν.IsMulRightInvariant] (φ : Sample → ℝ) :
    IsInvariantTest H (orbitAverageTest ν φ) := by
  intro h hh x
  rw [orbitAverageTest_apply, orbitAverageTest_apply]
  have hrewrite : (fun g : H ↦ φ ((g : G) • (h • x))) =
      fun g : H ↦ φ (((g * (⟨h, hh⟩ : H) : H) : G) • x) := by
    funext g
    simp [mul_smul]
  rw [hrewrite]
  exact MeasureTheory.integral_mul_right_eq_self (fun g : H ↦ φ ((g : G) • x)) ⟨h, hh⟩

/-- **Fubini Power Identity for Orbit-Averaged Tests**: under an $H$-equivariant sampling family
$P_X$ of finite measures and a jointly measurable action, the power of $\bar{\varphi}_\nu$ at
$\theta$ equals the $\nu$-average of the orbit powers $\beta_\varphi(P_X(g \cdot \theta))$. -/
theorem testPower_orbitAverageTest {G Sample Param : Type*} [Group G] [MulAction G Sample]
    [MulAction G Param] [MeasurableSpace Sample] {H : Subgroup G} [MeasurableSpace H]
    (ν : Measure H) [IsProbabilityMeasure ν]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hact : Measurable (fun p : H × Sample ↦ (p.1 : G) • p.2))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (θ : Param) [IsFiniteMeasure (P_X θ)] :
    testPower (orbitAverageTest ν φ) (P_X θ) =
      ∫ g : H, testPower φ (P_X ((g : G) • θ)) ∂ν := by
  have hjoint : Measurable (fun p : H × Sample ↦ φ ((p.1 : G) • p.2)) := hφ.measurable.comp hact
  have hint : Integrable (Function.uncurry fun (g : H) (x : Sample) ↦ φ ((g : G) • x))
      (ν.prod (P_X θ)) :=
    Integrable.of_mem_Icc 0 1 hjoint.aemeasurable (ae_of_all _ fun p ↦ hφ.mem_Icc _)
  rw [testPower_def]
  change ∫ x, (∫ g : H, φ ((g : G) • x) ∂ν) ∂(P_X θ) = _
  rw [← integral_integral_swap hint]
  refine congrArg (integral ν) (funext fun g ↦ ?_)
  have hmeas_g : Measurable (fun x : Sample ↦ (g : G) • x) :=
    hact.comp (measurable_const.prodMk measurable_id)
  rw [testPower_def, ← hP.map_smul g.2 θ,
    integral_map hmeas_g.aemeasurable hφ.measurable.aestronglyMeasurable]

private lemma integrable_testPower_smul {G Sample Param : Type*} [Group G] [MulAction G Sample]
    [MulAction G Param] [MeasurableSpace Sample] {H : Subgroup G} [MeasurableSpace H]
    (ν : Measure H) [IsProbabilityMeasure ν]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hact : Measurable (fun p : H × Sample ↦ (p.1 : G) • p.2))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (θ : Param) [IsFiniteMeasure (P_X θ)] :
    Integrable (fun g : H ↦ testPower φ (P_X ((g : G) • θ))) ν := by
  have hjoint : Measurable (fun p : H × Sample ↦ φ ((p.1 : G) • p.2)) := hφ.measurable.comp hact
  have hint : Integrable (Function.uncurry fun (g : H) (x : Sample) ↦ φ ((g : G) • x))
      (ν.prod (P_X θ)) :=
    Integrable.of_mem_Icc 0 1 hjoint.aemeasurable (ae_of_all _ fun p ↦ hφ.mem_Icc _)
  refine hint.integral_prod_left.congr (ae_of_all _ fun g ↦ ?_)
  have hmeas_g : Measurable (fun x : Sample ↦ (g : G) • x) :=
    hact.comp (measurable_const.prodMk measurable_id)
  have htest : testPower φ (P_X ((g : G) • θ)) = ∫ x : Sample, φ ((g : G) • x) ∂(P_X θ) := by
    rw [testPower_def, ← hP.map_smul g.2 θ,
      integral_map hmeas_g.aemeasurable hφ.measurable.aestronglyMeasurable]
  exact htest.symm

/-- **Size Preservation under Orbit Averaging**: when $H \le \mathrm{Stab}_G(A)$, if a randomized
test $\varphi$ has level $\le \alpha$ for all $\theta \notin A$, so does $\bar{\varphi}_\nu$. -/
theorem testPower_orbitAverageTest_le_of_le {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} [MeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    {A : Set Param} (hH : H ≤ MulAction.stabilizer G A)
    (hact : Measurable (fun p : H × Sample ↦ (p.1 : G) • p.2))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) {α : ℝ}
    (hlevel : ∀ θ ∉ A, testPower φ (P_X θ) ≤ α)
    {θ : Param} (hθ : θ ∉ A) [IsFiniteMeasure (P_X θ)] :
    testPower (orbitAverageTest ν φ) (P_X θ) ≤ α := by
  rw [testPower_orbitAverageTest ν hP hact hφ θ]
  exact (integral_mono (integrable_testPower_smul ν hP hact hφ θ) (integrable_const α) fun g ↦
    hlevel ((g : G) • θ) (smul_notMem_of_mem_stabilizer (hH g.2) hθ)).trans_eq (by simp)

/-- **Orbit Worst-Case Power Dominance of Orbit Averaging**: for any randomized test $\varphi$ and
parameter $\theta$, the power of $\bar{\varphi}_\nu$ at $\theta$ is at least the worst-case power
of $\varphi$ over the $H$-orbit of $\theta$. -/
theorem sInf_testPower_le_testPower_orbitAverageTest {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} [MeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hact : Measurable (fun p : H × Sample ↦ (p.1 : G) • p.2))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (θ : Param) [IsFiniteMeasure (P_X θ)] :
    sInf ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ) ≤
      testPower (orbitAverageTest ν φ) (P_X θ) := by
  have hbdd : BddBelow ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ) :=
    ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hφ.testPower_nonneg _⟩
  rw [testPower_orbitAverageTest ν hP hact hφ θ]
  refine (by simp : sInf ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ) =
    ∫ _ : H, sInf ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ) ∂ν).trans_le ?_
  exact integral_mono (integrable_const _) (integrable_testPower_smul ν hP hact hφ θ)
    fun g ↦ csInf_le hbdd ⟨g, mem_univ g, rfl⟩

/-- **Hunt–Stein Maximin Theorem (Orbit-Wise Form)**: let $H \le \mathrm{Stab}_G(A)$ carry a
right-invariant probability measure $\nu$, let $(P_X(\theta))$ be an $H$-equivariant family of
finite measures with jointly measurable action on `Sample`, and let $\varphi^\star$ be an
$H$-invariant randomized test dominating every $H$-invariant level-$\alpha$ randomized test at
$\theta$. Then for every level-$\alpha$ randomized test $\varphi$ (not assumed $H$-invariant),
$\inf_{g \in H} \beta_\varphi(P_X(g \cdot \theta)) \le
\inf_{g \in H} \beta_{\varphi^\star}(P_X(g \cdot \theta))$. -/
theorem sInf_testPower_orbit_le_of_hunt_stein {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hfin : ∀ θ, IsFiniteMeasure (P_X θ))
    {A : Set Param} (hH : H ≤ MulAction.stabilizer G A)
    (hact : Measurable (fun p : H × Sample ↦ (p.1 : G) • p.2))
    {α : ℝ} {φ_star : Sample → ℝ}
    (hstar_test : IsRandomizedTest φ_star) (hstar_inv : IsInvariantTest H φ_star)
    (θ : Param)
    (hstar_opt : ∀ ψ : Sample → ℝ, IsRandomizedTest ψ → IsInvariantTest H ψ →
      (∀ θ' ∉ A, testPower ψ (P_X θ') ≤ α) → testPower ψ (P_X θ) ≤ testPower φ_star (P_X θ))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (hφ_level : ∀ θ' ∉ A, testPower φ (P_X θ') ≤ α) :
    sInf ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ) ≤
      sInf ((fun g : H ↦ testPower φ_star (P_X ((g : G) • θ))) '' univ) := by
  have := hfin θ
  have hmeas_g : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x) :=
    fun g hg ↦ hact.comp (measurable_const (a := (⟨g, hg⟩ : H)) |>.prodMk measurable_id)
  have hstar_sInf :
      sInf ((fun g : H ↦ testPower φ_star (P_X ((g : G) • θ))) '' univ) =
        testPower φ_star (P_X θ) :=
    sInf_image_univ_const _ _ fun g ↦ hstar_inv.testPower_smul_eq hstar_test.measurable hP hmeas_g
      g.2 θ
  rw [hstar_sInf]
  exact (sInf_testPower_le_testPower_orbitAverageTest ν hP hact hφ θ).trans
    (hstar_opt (orbitAverageTest ν φ)
      (isRandomizedTest_orbitAverageTest ν hact hφ)
      (isInvariantTest_orbitAverageTest ν φ)
      fun θ' hθ' ↦ by
        have := hfin θ'
        exact testPower_orbitAverageTest_le_of_le ν hP hH hact hφ hφ_level hθ')

/-- **Hunt–Stein Maximin Theorem (Global Form on $A$)**: under the same hypotheses as
`sInf_testPower_orbit_le_of_hunt_stein`, if $A$ is nonempty and $\varphi^\star$ maximizes
$\inf_{\theta \in A} \beta_\psi(P_X(\theta))$ over all $H$-invariant level-$\alpha$ randomized
tests $\psi$, then $\varphi^\star$ maximizes $\inf_{\theta \in A} \beta_\varphi(P_X(\theta))$ over
all level-$\alpha$ randomized tests $\varphi$. -/
theorem sInf_testPower_le_of_hunt_stein {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hfin : ∀ θ, IsFiniteMeasure (P_X θ))
    {A : Set Param} (hA : A.Nonempty) (hH : H ≤ MulAction.stabilizer G A)
    (hact : Measurable (fun p : H × Sample ↦ (p.1 : G) • p.2))
    {α : ℝ} {φ_star : Sample → ℝ}
    (hstar_opt : ∀ ψ : Sample → ℝ, IsRandomizedTest ψ → IsInvariantTest H ψ →
      (∀ θ' ∉ A, testPower ψ (P_X θ') ≤ α) →
      sInf ((fun θ : A ↦ testPower ψ (P_X θ)) '' univ) ≤
        sInf ((fun θ : A ↦ testPower φ_star (P_X θ)) '' univ))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (hφ_level : ∀ θ' ∉ A, testPower φ (P_X θ') ≤ α) :
    sInf ((fun θ : A ↦ testPower φ (P_X θ)) '' univ) ≤
      sInf ((fun θ : A ↦ testPower φ_star (P_X θ)) '' univ) := by
  have : Nonempty A := hA.to_subtype
  have hbar_test : IsRandomizedTest (orbitAverageTest ν φ) :=
    isRandomizedTest_orbitAverageTest ν hact hφ
  have hbar_inv : IsInvariantTest H (orbitAverageTest ν φ) :=
    isInvariantTest_orbitAverageTest ν φ
  have hbar_level : ∀ θ' ∉ A, testPower (orbitAverageTest ν φ) (P_X θ') ≤ α := fun θ' hθ' ↦ by
    have := hfin θ'
    exact testPower_orbitAverageTest_le_of_le ν hP hH hact hφ hφ_level hθ'
  have hbdd_A : BddBelow ((fun θ : A ↦ testPower φ (P_X θ)) '' univ) :=
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact hφ.testPower_nonneg _⟩
  have hle_bar :
      sInf ((fun θ : A ↦ testPower φ (P_X θ)) '' univ) ≤
        sInf ((fun θ : A ↦ testPower (orbitAverageTest ν φ) (P_X θ)) '' univ) := by
    refine le_csInf (image_nonempty.mpr univ_nonempty) ?_
    rintro _ ⟨θ, _, rfl⟩
    have := hfin θ.1
    refine le_trans ?_ (sInf_testPower_le_testPower_orbitAverageTest ν hP hact hφ θ.1)
    refine le_csInf (image_nonempty.mpr univ_nonempty) ?_
    rintro _ ⟨g, _, rfl⟩
    exact csInf_le hbdd_A ⟨⟨(g : G) • θ.1, smul_mem_of_mem_stabilizer (hH g.2) θ.2⟩,
      mem_univ _, rfl⟩
  exact hle_bar.trans (hstar_opt _ hbar_test hbar_inv hbar_level)

/-! #### Finite-Subgroup Orbit Averaging and Hunt–Stein Theorem -/

/-- The finite-subgroup orbit average
$\bar{\varphi}_H(x) = |H|^{-1} \sum_{g \in H} \varphi(g \cdot x)$ of a test function
$\varphi : \mathrm{Sample} \to \mathbb{R}$ over a finite subgroup $H \le G$. -/
@[expose]
noncomputable def finiteOrbitAverageTest {G Sample : Type*} [Group G] [MulAction G Sample]
    (H : Subgroup G) [Fintype H] (φ : Sample → ℝ) (x : Sample) : ℝ :=
  (Fintype.card H : ℝ)⁻¹ * ∑ g : H, φ ((g : G) • x)

/-- Definitional unfolding of
`PaperLib.Statistics.Confidence.InferentialModel.finiteOrbitAverageTest`. -/
lemma finiteOrbitAverageTest_def {G Sample : Type*} [Group G] [MulAction G Sample]
    (H : Subgroup G) [Fintype H] (φ : Sample → ℝ) :
    finiteOrbitAverageTest H φ = fun x ↦ (Fintype.card H : ℝ)⁻¹ * ∑ g : H, φ ((g : G) • x) :=
  rfl

/-- Pointwise evaluation of
`PaperLib.Statistics.Confidence.InferentialModel.finiteOrbitAverageTest`. -/
lemma finiteOrbitAverageTest_apply {G Sample : Type*} [Group G] [MulAction G Sample]
    (H : Subgroup G) [Fintype H] (φ : Sample → ℝ) (x : Sample) :
    finiteOrbitAverageTest H φ x = (Fintype.card H : ℝ)⁻¹ * ∑ g : H, φ ((g : G) • x) :=
  rfl

/-- Averaging a randomized test over a finite subgroup $H \le G$ with measurable sample action
produces a randomized test. -/
theorem isRandomizedTest_finiteOrbitAverageTest {G Sample : Type*} [Group G] [MulAction G Sample]
    [MeasurableSpace Sample] {H : Subgroup G} [Fintype H]
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) :
    IsRandomizedTest (finiteOrbitAverageTest H φ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isRandomizedTest_iff]
  refine ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (Finset.measurable_sum Finset.univ
      fun g _ ↦ hφ.measurable.comp (hmeas g.1 g.2)).const_mul _
  · exact mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      (Finset.sum_nonneg fun g _ ↦ hφ.nonneg _)
  · calc (Fintype.card H : ℝ)⁻¹ * ∑ g : H, φ ((g : G) • x)
        ≤ (Fintype.card H : ℝ)⁻¹ * ∑ _g : H, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hφ.le_one _)
            (inv_nonneg.mpr hcard_pos.le)
      _ = (Fintype.card H : ℝ)⁻¹ * (Fintype.card H : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

/-- The finite-subgroup orbit average $\bar{\varphi}_H$ is $H$-invariant. -/
theorem isInvariantTest_finiteOrbitAverageTest {G Sample : Type*} [Group G] [MulAction G Sample]
    (H : Subgroup G) [Fintype H] (φ : Sample → ℝ) :
    IsInvariantTest H (finiteOrbitAverageTest H φ) := by
  intro h hh x
  rw [finiteOrbitAverageTest_apply, finiteOrbitAverageTest_apply]
  congr 1
  have hrewrite : (∑ g : H, φ ((g : G) • (h • x))) =
      ∑ g : H, φ (((g * (⟨h, hh⟩ : H) : H) : G) • x) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [mul_smul]
  rw [hrewrite]
  exact Fintype.sum_equiv (Equiv.mulRight (⟨h, hh⟩ : H)) _ _ fun _ ↦ rfl

/-- **Finite-Subgroup Power Identity**: under an $H$-equivariant sampling family $P_X$ of finite
measures, the power of $\bar{\varphi}_H$ at $\theta$ equals the uniform average of the orbit powers
$\beta_\varphi(P_X(g \cdot \theta))$ over $g \in H$. -/
theorem testPower_finiteOrbitAverageTest {G Sample Param : Type*} [Group G] [MulAction G Sample]
    [MulAction G Param] [MeasurableSpace Sample] {H : Subgroup G} [Fintype H]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (θ : Param) [IsFiniteMeasure (P_X θ)] :
    testPower (finiteOrbitAverageTest H φ) (P_X θ) =
      (Fintype.card H : ℝ)⁻¹ * ∑ g : H, testPower φ (P_X ((g : G) • θ)) := by
  classical
  rw [testPower_def]
  change ∫ x, ((Fintype.card H : ℝ)⁻¹ * ∑ g : H, φ ((g : G) • x)) ∂(P_X θ) = _
  rw [integral_const_mul]
  congr 1
  have hint : ∀ g : H, Integrable (fun x : Sample ↦ φ ((g : G) • x)) (P_X θ) := fun g ↦
    Integrable.of_mem_Icc 0 1 (hφ.measurable.comp (hmeas g.1 g.2)).aemeasurable
      (ae_of_all _ fun x ↦ hφ.mem_Icc _)
  have hsum : ∀ s : Finset H,
      Integrable (fun x : Sample ↦ ∑ g ∈ s, φ ((g : G) • x)) (P_X θ) ∧
        ∫ x, (∑ g ∈ s, φ ((g : G) • x)) ∂(P_X θ) =
          ∑ g ∈ s, ∫ x, φ ((g : G) • x) ∂(P_X θ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  rw [(hsum Finset.univ).2]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [testPower_def, ← hP.map_smul g.2 θ,
    integral_map (hmeas g.1 g.2).aemeasurable hφ.measurable.aestronglyMeasurable]

/-- **Size Preservation under Finite Orbit Averaging**: when $H \le \mathrm{Stab}_G(A)$ is finite,
if a randomized test $\varphi$ has level $\le \alpha$ on $A^c$, then so does $\bar{\varphi}_H$. -/
theorem testPower_finiteOrbitAverageTest_le_of_le {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} [Fintype H]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    {A : Set Param} (hH : H ≤ MulAction.stabilizer G A)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) {α : ℝ}
    (hlevel : ∀ θ ∉ A, testPower φ (P_X θ) ≤ α)
    {θ : Param} (hθ : θ ∉ A) [IsFiniteMeasure (P_X θ)] :
    testPower (finiteOrbitAverageTest H φ) (P_X θ) ≤ α := by
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [testPower_finiteOrbitAverageTest hP hmeas hφ θ]
  calc (Fintype.card H : ℝ)⁻¹ * ∑ g : H, testPower φ (P_X ((g : G) • θ))
      ≤ (Fintype.card H : ℝ)⁻¹ * ∑ _g : H, α :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun g _ ↦ hlevel _ (smul_notMem_of_mem_stabilizer (hH g.2) hθ))
          (inv_nonneg.mpr hcard_pos.le)
    _ = (Fintype.card H : ℝ)⁻¹ * ((Fintype.card H : ℝ) * α) := by simp
    _ = α := by rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- **Orbit Worst-Case Power Dominance under Finite Orbit Averaging**: for any finite subgroup $H$,
randomized test $\varphi$, and parameter $\theta$, the power of $\bar{\varphi}_H$ at $\theta$ is at
least the worst-case power of $\varphi$ over the $H$-orbit of $\theta$. -/
theorem sInf_testPower_le_testPower_finiteOrbitAverageTest {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} [Fintype H]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (θ : Param) [IsFiniteMeasure (P_X θ)] :
    sInf ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ) ≤
      testPower (finiteOrbitAverageTest H φ) (P_X θ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbdd : BddBelow ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ) :=
    ⟨0, by rintro _ ⟨g, _, rfl⟩; exact hφ.testPower_nonneg _⟩
  rw [testPower_finiteOrbitAverageTest hP hmeas hφ θ]
  set m := sInf ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ)
  calc m = (Fintype.card H : ℝ)⁻¹ * ((Fintype.card H : ℝ) * m) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    _ = (Fintype.card H : ℝ)⁻¹ * ∑ _g : H, m := by simp
    _ ≤ (Fintype.card H : ℝ)⁻¹ * ∑ g : H, testPower φ (P_X ((g : G) • θ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun g _ ↦ csInf_le hbdd ⟨g, mem_univ g, rfl⟩)
          (inv_nonneg.mpr hcard_pos.le)

/-- **Finite-Subgroup Hunt–Stein Maximin Theorem (Orbit-Wise Form)**: for any finite subgroup
$H \le \mathrm{Stab}_G(A)$ with measurable sample action on an $H$-equivariant family of finite
measures, any $H$-invariant randomized test $\varphi^\star$ dominating all $H$-invariant
level-$\alpha$ randomized tests at $\theta$ achieves maximin orbit power at $\theta$ over all
level-$\alpha$ randomized tests. -/
theorem sInf_testPower_orbit_le_of_hunt_stein_finite {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} [Finite H]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hfin : ∀ θ, IsFiniteMeasure (P_X θ))
    {A : Set Param} (hH : H ≤ MulAction.stabilizer G A)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {α : ℝ} {φ_star : Sample → ℝ}
    (hstar_test : IsRandomizedTest φ_star) (hstar_inv : IsInvariantTest H φ_star)
    (θ : Param)
    (hstar_opt : ∀ ψ : Sample → ℝ, IsRandomizedTest ψ → IsInvariantTest H ψ →
      (∀ θ' ∉ A, testPower ψ (P_X θ') ≤ α) → testPower ψ (P_X θ) ≤ testPower φ_star (P_X θ))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (hφ_level : ∀ θ' ∉ A, testPower φ (P_X θ') ≤ α) :
    sInf ((fun g : H ↦ testPower φ (P_X ((g : G) • θ))) '' univ) ≤
      sInf ((fun g : H ↦ testPower φ_star (P_X ((g : G) • θ))) '' univ) := by
  let _ : Fintype H := Fintype.ofFinite H
  have := hfin θ
  have hstar_sInf :
      sInf ((fun g : H ↦ testPower φ_star (P_X ((g : G) • θ))) '' univ) =
        testPower φ_star (P_X θ) :=
    sInf_image_univ_const _ _ fun g ↦ hstar_inv.testPower_smul_eq hstar_test.measurable hP hmeas
      g.2 θ
  rw [hstar_sInf]
  exact (sInf_testPower_le_testPower_finiteOrbitAverageTest hP hmeas hφ θ).trans
    (hstar_opt (finiteOrbitAverageTest H φ)
      (isRandomizedTest_finiteOrbitAverageTest hmeas hφ)
      (isInvariantTest_finiteOrbitAverageTest H φ)
      fun θ' hθ' ↦ by
        have := hfin θ'
        exact testPower_finiteOrbitAverageTest_le_of_le hP hH hmeas hφ hφ_level hθ')

/-- **Finite-Subgroup Hunt–Stein Maximin Theorem (Global Form on $A$)**: for a finite subgroup
$H \le \mathrm{Stab}_G(A)$ and nonempty $A$, any test $\varphi^\star$ maximizing
$\inf_{\theta \in A} \beta_\psi(P_X(\theta))$ over all $H$-invariant level-$\alpha$ randomized
tests $\psi$ maximizes $\inf_{\theta \in A} \beta_\varphi(P_X(\theta))$ over all level-$\alpha$
randomized tests $\varphi$. -/
theorem sInf_testPower_le_of_hunt_stein_finite {G Sample Param : Type*} [Group G]
    [MulAction G Sample] [MulAction G Param] [MeasurableSpace Sample]
    {H : Subgroup G} [Finite H]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hfin : ∀ θ, IsFiniteMeasure (P_X θ))
    {A : Set Param} (hA : A.Nonempty) (hH : H ≤ MulAction.stabilizer G A)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {α : ℝ} {φ_star : Sample → ℝ}
    (hstar_opt : ∀ ψ : Sample → ℝ, IsRandomizedTest ψ → IsInvariantTest H ψ →
      (∀ θ' ∉ A, testPower ψ (P_X θ') ≤ α) →
      sInf ((fun θ : A ↦ testPower ψ (P_X θ)) '' univ) ≤
        sInf ((fun θ : A ↦ testPower φ_star (P_X θ)) '' univ))
    {φ : Sample → ℝ} (hφ : IsRandomizedTest φ) (hφ_level : ∀ θ' ∉ A, testPower φ (P_X θ') ≤ α) :
    sInf ((fun θ : A ↦ testPower φ (P_X θ)) '' univ) ≤
      sInf ((fun θ : A ↦ testPower φ_star (P_X θ)) '' univ) := by
  let _ : Fintype H := Fintype.ofFinite H
  have : Nonempty A := hA.to_subtype
  have hbar_test : IsRandomizedTest (finiteOrbitAverageTest H φ) :=
    isRandomizedTest_finiteOrbitAverageTest hmeas hφ
  have hbar_inv : IsInvariantTest H (finiteOrbitAverageTest H φ) :=
    isInvariantTest_finiteOrbitAverageTest H φ
  have hbar_level : ∀ θ' ∉ A, testPower (finiteOrbitAverageTest H φ) (P_X θ') ≤ α := fun θ' hθ' ↦ by
    have := hfin θ'
    exact testPower_finiteOrbitAverageTest_le_of_le hP hH hmeas hφ hφ_level hθ'
  have hbdd_A : BddBelow ((fun θ : A ↦ testPower φ (P_X θ)) '' univ) :=
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact hφ.testPower_nonneg _⟩
  have hle_bar :
      sInf ((fun θ : A ↦ testPower φ (P_X θ)) '' univ) ≤
        sInf ((fun θ : A ↦ testPower (finiteOrbitAverageTest H φ) (P_X θ)) '' univ) := by
    refine le_csInf (image_nonempty.mpr univ_nonempty) ?_
    rintro _ ⟨θ, _, rfl⟩
    have := hfin θ.1
    refine le_trans ?_ (sInf_testPower_le_testPower_finiteOrbitAverageTest hP hmeas hφ θ.1)
    refine le_csInf (image_nonempty.mpr univ_nonempty) ?_
    rintro _ ⟨g, _, rfl⟩
    exact csInf_le hbdd_A ⟨⟨(g : G) • θ.1, smul_mem_of_mem_stabilizer (hH g.2) θ.2⟩,
      mem_univ _, rfl⟩
  exact hle_bar.trans (hstar_opt _ hbar_test hbar_inv hbar_level)

/-! #### Maximin Optimal Focal Families for Inferential Models -/

/-- An $\iota$-indexed focal family $S^\star : \iota \to \mathcal{P}(\mathrm{Aux})$ is maximin
optimal over a competitor class $\mathcal{C} \subseteq (\iota \to \mathcal{P}(\mathrm{Aux}))$ with
respect to an assertion $A \subseteq \mathrm{Param}$ and subgroup $H \le G$ under sampling measures
$P_X$ if $S^\star \in \mathcal{C}$ and for every competitor $S \in \mathcal{C}$, every
$\theta \in A$, and every index $i \in \iota$, the worst-case orbit containment probability
$\inf_{g \in H} (P_X(g \cdot \theta))^{\mathrm{r}}(\{x \mid S_i \subseteq U_A(x)\})$ is maximized
by $S^\star_i$. -/
@[expose]
def IsMaximinOptimalFocalFamily {G Sample Param Aux ι : Type*}
    [Group G] [MulAction G Param] [MeasurableSpace Sample]
    (P_X : Param → Measure Sample) (Θ : Sample → Aux → Set Param) (A : Set Param)
    (H : Subgroup G) (𝒞 : Set (ι → Set Aux)) (S_star : ι → Set Aux) : Prop :=
  S_star ∈ 𝒞 ∧ ∀ S ∈ 𝒞, ∀ θ ∈ A, ∀ i : ι,
    sInf ((fun g : H ↦ (P_X ((g : G) • θ)).real {x : Sample | S i ⊆ aEvent Θ A x}) '' univ) ≤
      sInf ((fun g : H ↦ (P_X ((g : G) • θ)).real
        {x : Sample | S_star i ⊆ aEvent Θ A x}) '' univ)

/-- Characterization of
`PaperLib.Statistics.Confidence.InferentialModel.IsMaximinOptimalFocalFamily`. -/
lemma isMaximinOptimalFocalFamily_iff {G Sample Param Aux ι : Type*}
    [Group G] [MulAction G Param] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {H : Subgroup G} {𝒞 : Set (ι → Set Aux)} {S_star : ι → Set Aux} :
    IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_star ↔
      S_star ∈ 𝒞 ∧ ∀ S ∈ 𝒞, ∀ θ ∈ A, ∀ i : ι,
        sInf ((fun g : H ↦ (P_X ((g : G) • θ)).real {x : Sample | S i ⊆ aEvent Θ A x}) '' univ) ≤
          sInf ((fun g : H ↦ (P_X ((g : G) • θ)).real
            {x : Sample | S_star i ⊆ aEvent Θ A x}) '' univ) :=
  Iff.rfl

/-- Competitor-class membership projection for `IsMaximinOptimalFocalFamily`. -/
lemma IsMaximinOptimalFocalFamily.mem_class {G Sample Param Aux ι : Type*}
    [Group G] [MulAction G Param] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {H : Subgroup G} {𝒞 : Set (ι → Set Aux)} {S_star : ι → Set Aux}
    (h : IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_star) : S_star ∈ 𝒞 :=
  h.1

/-- Worst-case orbit containment probability dominance projection for
`IsMaximinOptimalFocalFamily`. -/
lemma IsMaximinOptimalFocalFamily.sInf_le {G Sample Param Aux ι : Type*}
    [Group G] [MulAction G Param] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {H : Subgroup G} {𝒞 : Set (ι → Set Aux)} {S_star : ι → Set Aux}
    (h : IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_star)
    (S : ι → Set Aux) (hS : S ∈ 𝒞) (θ : Param) (hθ : θ ∈ A) (i : ι) :
    sInf ((fun g : H ↦ (P_X ((g : G) • θ)).real {x : Sample | S i ⊆ aEvent Θ A x}) '' univ) ≤
      sInf ((fun g : H ↦ (P_X ((g : G) • θ)).real
        {x : Sample | S_star i ⊆ aEvent Θ A x}) '' univ) :=
  h.2 S hS θ hθ i

/-- **Equivariant Orbit-Risk Bridge**: under a $G$-equivariant focal map $\Theta$ and a measurable
$H$-equivariant sampling family $P_X$ ($H \le \mathrm{Stab}_G(A)$), maximin optimality formulated
via $P_X(g \cdot \theta)$ is equivalent to maximin optimality formulated via translated focal sets
$g^{-1} \cdot S_i \subseteq U_A(x)$ under $P_X(\theta)$. -/
theorem isMaximinOptimalFocalFamily_iff_smul_aux {G Sample Param Aux ι : Type*}
    [Group G] [MulAction G Sample] [MulAction G Param] [MulAction G Aux] [MeasurableSpace Sample]
    {P_X : Param → Measure Sample} {Θ : Sample → Aux → Set Param} {A : Set Param}
    {H : Subgroup G} {𝒞 : Set (ι → Set Aux)} {S_star : ι → Set Aux}
    (hequiv : IsEquivariantFocal G Θ) (hP : IsEquivariantSamplingFamily H P_X)
    (hH : H ≤ MulAction.stabilizer G A)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x)) :
    IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_star ↔
      S_star ∈ 𝒞 ∧ ∀ S ∈ 𝒞, ∀ θ ∈ A, ∀ i : ι,
        sInf ((fun g : H ↦ (P_X θ).real
            {x : Sample | (g : G)⁻¹ • S i ⊆ aEvent Θ A x}) '' univ) ≤
          sInf ((fun g : H ↦ (P_X θ).real
            {x : Sample | (g : G)⁻¹ • S_star i ⊆ aEvent Θ A x}) '' univ) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun S _ ↦ forall₂_congr fun θ _ ↦
    forall_congr' fun i ↦ ?_
  have h1 : (fun g : H ↦ (P_X ((g : G) • θ)).real {x : Sample | S i ⊆ aEvent Θ A x}) =
      fun g : H ↦ (P_X θ).real {x : Sample | (g : G)⁻¹ • S i ⊆ aEvent Θ A x} :=
    funext fun g ↦ measureReal_subset_aEvent_smul hequiv hP hH hmeas g.2 θ (S i)
  have h2 : (fun g : H ↦ (P_X ((g : G) • θ)).real {x : Sample | S_star i ⊆ aEvent Θ A x}) =
      fun g : H ↦ (P_X θ).real {x : Sample | (g : G)⁻¹ • S_star i ⊆ aEvent Θ A x} :=
    funext fun g ↦ measureReal_subset_aEvent_smul hequiv hP hH hmeas g.2 θ (S_star i)
  rw [h1, h2]

/-- **Hunt–Stein Maximin Optimality for Balanced IM Focal Families**: let $H \le \mathrm{Stab}_G(A)$
carry a right-invariant probability measure $\nu$, let $\Theta$ be $G$-equivariant, let $P_X$ be an
$H$-equivariant family of finite measures with jointly measurable action on `Sample`, and let
$S^\star \in \mathcal{C}$ be an $H$-balanced focal family. If every competitor $S \in \mathcal{C}$
has measurable containment events calibrated at level $\alpha_i$ on $A^c$, and at each $(i, \theta)$
with $\theta \in A$ the $H$-invariant containment test $\mathbf{1}_{\{S^\star_i \subseteq U_A\}}$
dominates every $H$-invariant level-$\alpha_i$ randomized test, then $S^\star$ is maximin optimal
over $\mathcal{C}$. -/
theorem isMaximinOptimalFocalFamily_of_hunt_stein {G Sample Param Aux ι : Type*}
    [Group G] [MulAction G Sample] [MulAction G Param] [MulAction G Aux] [MeasurableSpace Sample]
    {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    (ν : Measure H) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hfin : ∀ θ, IsFiniteMeasure (P_X θ))
    {Θ : Sample → Aux → Set Param} (hequiv : IsEquivariantFocal G Θ)
    {A : Set Param} (hH : H ≤ MulAction.stabilizer G A)
    (hact : Measurable (fun p : H × Sample ↦ (p.1 : G) • p.2))
    {𝒞 : Set (ι → Set Aux)} {S_star : ι → Set Aux} (α : ι → ℝ)
    (hmem : S_star ∈ 𝒞)
    (hbal : ∀ i : ι, IsBalancedFocalSet H (S_star i))
    (hmeas_set : ∀ S ∈ 𝒞, ∀ i : ι, MeasurableSet {x : Sample | S i ⊆ aEvent Θ A x})
    (hcal : ∀ S ∈ 𝒞, ∀ i : ι, ∀ θ ∉ A, (P_X θ).real {x : Sample | S i ⊆ aEvent Θ A x} ≤ α i)
    (hopt : ∀ i : ι, ∀ θ ∈ A, ∀ ψ : Sample → ℝ,
      IsRandomizedTest ψ → IsInvariantTest H ψ →
      (∀ θ' ∉ A, testPower ψ (P_X θ') ≤ α i) →
      testPower ψ (P_X θ) ≤ (P_X θ).real {x : Sample | S_star i ⊆ aEvent Θ A x}) :
    IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_star := by
  refine ⟨hmem, fun S hS θ hθ i ↦ ?_⟩
  have hmS : MeasurableSet {x : Sample | S i ⊆ aEvent Θ A x} := hmeas_set S hS i
  have hmStar : MeasurableSet {x : Sample | S_star i ⊆ aEvent Θ A x} := hmeas_set S_star hmem i
  have hpowS : ∀ ϑ : Param,
      testPower ({x : Sample | S i ⊆ aEvent Θ A x}.indicator (1 : Sample → ℝ)) (P_X ϑ) =
        (P_X ϑ).real {x : Sample | S i ⊆ aEvent Θ A x} :=
    fun ϑ ↦ testPower_indicator_one hmS (P_X ϑ)
  have hpowStar : ∀ ϑ : Param,
      testPower ({x : Sample | S_star i ⊆ aEvent Θ A x}.indicator (1 : Sample → ℝ)) (P_X ϑ) =
        (P_X ϑ).real {x : Sample | S_star i ⊆ aEvent Θ A x} :=
    fun ϑ ↦ testPower_indicator_one hmStar (P_X ϑ)
  have hhs := sInf_testPower_orbit_le_of_hunt_stein ν hP hfin hH hact
    (isRandomizedTest_indicator_one hmStar)
    (isInvariantTest_indicator_subset_aEvent_of_isBalancedFocalSet hequiv hH (hbal i))
    θ
    (fun ψ hψ hψ_inv hψ_lvl ↦ (hopt i θ hθ ψ hψ hψ_inv hψ_lvl).trans_eq (hpowStar θ).symm)
    (isRandomizedTest_indicator_one hmS)
    (fun θ' hθ' ↦ (hpowS θ').trans_le (hcal S hS i θ' hθ'))
  simpa only [hpowS, hpowStar] using hhs

/-- **Finite-Subgroup Hunt–Stein Maximin Optimality for Balanced IM Focal Families**:
finite-subgroup specialization of `isMaximinOptimalFocalFamily_of_hunt_stein` requiring no
measurable-group structure on $H$. -/
theorem isMaximinOptimalFocalFamily_of_hunt_stein_finite {G Sample Param Aux ι : Type*}
    [Group G] [MulAction G Sample] [MulAction G Param] [MulAction G Aux] [MeasurableSpace Sample]
    {H : Subgroup G} [Finite H]
    {P_X : Param → Measure Sample} (hP : IsEquivariantSamplingFamily H P_X)
    (hfin : ∀ θ, IsFiniteMeasure (P_X θ))
    {Θ : Sample → Aux → Set Param} (hequiv : IsEquivariantFocal G Θ)
    {A : Set Param} (hH : H ≤ MulAction.stabilizer G A)
    (hmeas : ∀ g ∈ H, Measurable (fun x : Sample ↦ g • x))
    {𝒞 : Set (ι → Set Aux)} {S_star : ι → Set Aux} (α : ι → ℝ)
    (hmem : S_star ∈ 𝒞)
    (hbal : ∀ i : ι, IsBalancedFocalSet H (S_star i))
    (hmeas_set : ∀ S ∈ 𝒞, ∀ i : ι, MeasurableSet {x : Sample | S i ⊆ aEvent Θ A x})
    (hcal : ∀ S ∈ 𝒞, ∀ i : ι, ∀ θ ∉ A, (P_X θ).real {x : Sample | S i ⊆ aEvent Θ A x} ≤ α i)
    (hopt : ∀ i : ι, ∀ θ ∈ A, ∀ ψ : Sample → ℝ,
      IsRandomizedTest ψ → IsInvariantTest H ψ →
      (∀ θ' ∉ A, testPower ψ (P_X θ') ≤ α i) →
      testPower ψ (P_X θ) ≤ (P_X θ).real {x : Sample | S_star i ⊆ aEvent Θ A x}) :
    IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_star := by
  refine ⟨hmem, fun S hS θ hθ i ↦ ?_⟩
  have hmS : MeasurableSet {x : Sample | S i ⊆ aEvent Θ A x} := hmeas_set S hS i
  have hmStar : MeasurableSet {x : Sample | S_star i ⊆ aEvent Θ A x} := hmeas_set S_star hmem i
  have hpowS : ∀ ϑ : Param,
      testPower ({x : Sample | S i ⊆ aEvent Θ A x}.indicator (1 : Sample → ℝ)) (P_X ϑ) =
        (P_X ϑ).real {x : Sample | S i ⊆ aEvent Θ A x} :=
    fun ϑ ↦ testPower_indicator_one hmS (P_X ϑ)
  have hpowStar : ∀ ϑ : Param,
      testPower ({x : Sample | S_star i ⊆ aEvent Θ A x}.indicator (1 : Sample → ℝ)) (P_X ϑ) =
        (P_X ϑ).real {x : Sample | S_star i ⊆ aEvent Θ A x} :=
    fun ϑ ↦ testPower_indicator_one hmStar (P_X ϑ)
  have hhs := sInf_testPower_orbit_le_of_hunt_stein_finite hP hfin hH hmeas
    (isRandomizedTest_indicator_one hmStar)
    (isInvariantTest_indicator_subset_aEvent_of_isBalancedFocalSet hequiv hH (hbal i))
    θ
    (fun ψ hψ hψ_inv hψ_lvl ↦ (hopt i θ hθ ψ hψ hψ_inv hψ_lvl).trans_eq (hpowStar θ).symm)
    (isRandomizedTest_indicator_one hmS)
    (fun θ' hθ' ↦ (hpowS θ').trans_le (hcal S hS i θ' hθ'))
  simpa only [hpowS, hpowStar] using hhs

end HuntSteinAndMaximin

/-! ### 4. Non-Vacuity and Sharpness Realizations -/

section Examples

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- Non-vacuity and sharpness for `IsEquivariantFocal` on `ℝ` under `ℝˣ`. -/
example :
    (∃ Θ : ℝ → ℝ → Set ℝ, IsEquivariantFocal ℝˣ Θ) ∧
    (∃ Θ : ℝ → ℝ → Set ℝ, ¬ IsEquivariantFocal ℝˣ Θ) := by
  refine ⟨⟨pivotalFocalSet (fun x u ↦ x - u),
      isEquivariantFocal_pivotalFocalSet_of_commutes fun g x u ↦ by
        simp [Units.smul_def, mul_sub]⟩,
    ⟨pivotalFocalSet (fun _ _ ↦ 1), fun h ↦ ?_⟩⟩
  have hmem : (1 : ℝ) ∈
      pivotalFocalSet (fun _ _ : ℝ ↦ (1 : ℝ)) ((-1 : ℝˣ) • 0) ((-1 : ℝˣ) • 0) :=
    mem_pivotalFocalSet_iff.mpr rfl
  rw [h (-1) 0 0] at hmem
  obtain ⟨θ, hθ, h1⟩ := mem_smul_set.mp hmem
  rw [mem_pivotalFocalSet_iff.mp hθ] at h1
  simp only [Units.smul_def, smul_eq_mul, Units.val_neg, Units.val_one, neg_mul, one_mul] at h1
  linarith

/-- Non-vacuity and sharpness for `IsBalancedFocalSet` and `IsBalancedPRS` on `ℝ` under `ℝˣ`. -/
example :
    (∃ S : Set ℝ, S.Nonempty ∧ S ≠ univ ∧ IsBalancedFocalSet (⊤ : Subgroup ℝˣ) S) ∧
    (∃ S : Set ℝ, ¬ IsBalancedFocalSet (⊤ : Subgroup ℝˣ) S) ∧
    (∃ S : PredictiveRandomSet ℝ ℝ, IsBalancedPRS (⊤ : Subgroup ℝˣ) S) ∧
    (∃ S : PredictiveRandomSet ℝ ℝ, ¬ IsBalancedPRS (⊤ : Subgroup ℝˣ) S) := by
  refine ⟨⟨{0}, ⟨0, rfl⟩, fun heq ↦ one_ne_zero (mem_singleton_iff.mp (heq.symm ▸ mem_univ 1)),
      fun g _ ↦ by ext x; simp⟩,
    ⟨Ici 1, fun h ↦ ?_⟩,
    ⟨⟨fun _ ↦ {0}, {∅, {0}, univ}⟩, fun F hF g _ ↦ by
      rcases hF with rfl | rfl | rfl <;> [simp; (ext x; simp); simp]⟩,
    ⟨sublevelPRS id, fun h ↦ ?_⟩⟩
  · have hmem : ((-1 : ℝˣ) • (1 : ℝ)) ∈ Ici (1 : ℝ) :=
      h (-1) (Subgroup.mem_top (-1)) ▸ smul_mem_smul_set (mem_Ici.mpr le_rfl)
    simp only [Units.smul_def, smul_eq_mul, Units.val_neg, Units.val_one, neg_mul, one_mul,
      mem_Ici] at hmem
    linarith
  · have hbal := h (sublevelSet id 0) (by simp) (-1) (Subgroup.mem_top (-1))
    have hmem : ((-1 : ℝˣ) • (-1 : ℝ)) ∈ sublevelSet id 0 :=
      hbal ▸ smul_mem_smul_set (by simp)
    simp only [Units.smul_def, smul_eq_mul, Units.val_neg, Units.val_one, neg_mul, one_mul,
      neg_neg, mem_sublevelSet_iff, id_eq] at hmem
    linarith

/-- Genuine non-degenerate Hunt–Stein maximin realization under sign symmetry $H = \{1, -1\} \le
\mathbb{R}^\times$ on $\mathbb{R}$: for testing $H_0 : \theta = 0$ against $A = \{0\}^c$ at level
$\alpha = 1/2$, the balanced focal set $S^\star = \{-1, 1\}$ (rejecting on $\{-2, 2\}$) has
constant power $3/4$, while the unbalanced calibrated competitor $S_{\mathrm{unbal}} = \{-2, -1\}$
(rejecting on $\{1, 2\}$) has the same null size $1/2$, strictly higher power $1 > 3/4$ at
$\theta = 1$, and strictly lower power $0$ at $\theta = -1$. Hunt–Stein certifies
`IsMaximinOptimalFocalFamily` for $S^\star$ and refutes it for $S_{\mathrm{unbal}}$. -/
example :
    ∃ (H : Subgroup ℝˣ) (P_X : ℝ → Measure ℝ) (Θ : ℝ → ℝ → Set ℝ) (A : Set ℝ)
      (𝒞 : Set (Unit → Set ℝ)) (S_star S_unbal : Unit → Set ℝ),
      A.Nonempty ∧ S_unbal ∈ 𝒞 ∧ S_unbal ≠ S_star ∧
      (∀ θ, IsProbabilityMeasure (P_X θ)) ∧
      (P_X 1).real {x : ℝ | S_star () ⊆ aEvent Θ A x} <
        (P_X 1).real {x : ℝ | S_unbal () ⊆ aEvent Θ A x} ∧
      IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_star ∧
      ¬ IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_unbal := by
  let H : Subgroup ℝˣ :=
    { carrier := {1, -1}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      inv_mem' := by rintro a (rfl | rfl) <;> simp }
  have : Finite H := Set.Finite.to_subtype (Set.toFinite ({1, -1} : Set ℝˣ))
  let q₁ : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
  let q₃ : ℝ≥0∞ := ENNReal.ofReal (3 / 4)
  let P₀ : Measure ℝ := q₁ • Measure.dirac (-2 : ℝ) + q₁ • Measure.dirac (-1 : ℝ) +
    q₁ • Measure.dirac (1 : ℝ) + q₁ • Measure.dirac (2 : ℝ)
  let P_pos : Measure ℝ := q₁ • Measure.dirac (1 : ℝ) + q₃ • Measure.dirac (2 : ℝ)
  let P_neg : Measure ℝ := q₁ • Measure.dirac (-1 : ℝ) + q₃ • Measure.dirac (-2 : ℝ)
  let P_X : ℝ → Measure ℝ := fun θ ↦ if 0 < θ then P_pos else if θ < 0 then P_neg else P₀
  let Θ : ℝ → ℝ → Set ℝ := fun x u ↦ if u = x then {0} else {x}
  let A : Set ℝ := ({0} : Set ℝ)ᶜ
  let S_star : Unit → Set ℝ := fun _ ↦ {-1, 1}
  let S_unbal : Unit → Set ℝ := fun _ ↦ {-2, -1}
  let 𝒞 : Set (Unit → Set ℝ) := {S_star, S_unbal}
  have hneg_smul : ∀ x : ℝ, (-1 : ℝˣ) • x = -x := fun x ↦ by simp [Units.smul_def]
  have hprob_dirac : ∀ (a b : ℝ) (c d : ℝ≥0∞), c + d = 1 →
      IsProbabilityMeasure (c • Measure.dirac a + d • Measure.dirac b) := fun a b c d hcd ↦ ⟨by
    simpa [FunLike.coe_add, FunLike.coe_smul, Measure.dirac_apply_of_mem (mem_univ _)] using hcd⟩
  have hP₀_prob : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, q₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hPpos_prob : IsProbabilityMeasure P_pos := hprob_dirac 1 2 q₁ q₃ (by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hPneg_prob : IsProbabilityMeasure P_neg := hprob_dirac (-1) (-2) q₁ q₃ (by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hP_prob : ∀ θ, IsProbabilityMeasure (P_X θ) := fun θ ↦ by
    dsimp only [P_X]; split_ifs <;> assumption
  have hP_fin : ∀ θ, IsFiniteMeasure (P_X θ) := fun θ ↦ have := hP_prob θ; inferInstance
  have hmeas_act : ∀ g ∈ H, Measurable (fun x : ℝ ↦ g • x) := by
    rintro g (rfl | rfl)
    · simp only [one_smul]; exact measurable_id
    · simpa [hneg_smul] using measurable_neg
  have hP_equiv : IsEquivariantSamplingFamily H P_X := by
    rintro g (rfl | rfl) θ
    · simp
    · have hmn : Measurable (fun x : ℝ ↦ (-1 : ℝˣ) • x) := hmeas_act (-1) (Or.inr rfl)
      have hneg_map : ∀ (c : ℝ≥0∞) (a : ℝ), (c • Measure.dirac a).map (fun x : ℝ ↦ (-1 : ℝˣ) • x) =
          c • Measure.dirac (-a) := fun c a ↦ by
        rw [Measure.map_smul c hmn.aemeasurable, Measure.map_dirac' hmn]; simp [hneg_smul]
      have hneg_P₀ : P₀.map (fun x : ℝ ↦ (-1 : ℝˣ) • x) = P₀ := by
        dsimp only [P₀]
        rw [Measure.map_add _ _ hmn, Measure.map_add _ _ hmn, Measure.map_add _ _ hmn,
          hneg_map q₁ (-2), hneg_map q₁ (-1), hneg_map q₁ 1, hneg_map q₁ 2]
        norm_num; abel
      have hneg_Ppos : P_pos.map (fun x : ℝ ↦ (-1 : ℝˣ) • x) = P_neg := by
        dsimp only [P_pos, P_neg]; rw [Measure.map_add _ _ hmn, hneg_map q₁ 1, hneg_map q₃ 2]
      have hneg_Pneg : P_neg.map (fun x : ℝ ↦ (-1 : ℝˣ) • x) = P_pos := by
        dsimp only [P_pos, P_neg]
        rw [Measure.map_add _ _ hmn, hneg_map q₁ (-1), hneg_map q₃ (-2)]; norm_num
      rw [hneg_smul]; dsimp only [P_X]
      rcases lt_trichotomy θ 0 with hlt | rfl | hgt
      · simp only [not_lt.mpr hlt.le, hlt, neg_pos.mpr hlt, ↓reduceIte]; exact hneg_Pneg
      · simpa using hneg_P₀
      · simp only [hgt, not_lt.mpr (neg_neg_of_pos hgt).le, neg_neg_of_pos hgt, ↓reduceIte]
        exact hneg_Ppos
  have hΘ_equiv : IsEquivariantFocal ℝˣ Θ := by
    intro g x u; dsimp only [Θ]
    by_cases hux : u = x
    · subst hux; simp only [↓reduceIte]; ext y; simp
    · have hne : g • u ≠ g • x := fun h ↦ hux (MulAction.injective g h)
      simp only [hne, hux, ↓reduceIte, smul_set_singleton]
  have hH_stab : H ≤ MulAction.stabilizer ℝˣ A := by
    rintro g (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [MulAction.mem_stabilizer_iff]; ext θ
      simp [A, mem_smul_set_iff_inv_smul_mem, hneg_smul]
  have hbal_star : IsBalancedFocalSet H (S_star ()) := by
    rintro g (rfl | rfl)
    · simp
    · ext u; simp only [S_star, mem_smul_set_iff_inv_smul_mem, inv_neg, inv_one, hneg_smul,
        mem_insert_iff, mem_singleton_iff]
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have hset_pair : ∀ (a b : ℝ), a ≠ 0 → b ≠ 0 →
      {x : ℝ | ({a, b} : Set ℝ) ⊆ aEvent Θ A x} = ({0, a, b} : Set ℝ)ᶜ := fun a b ha hb ↦ by
    ext x
    simp only [mem_ofPred_eq, subset_def, mem_aEvent_iff, Θ, A, mem_compl_iff,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro h (hx | hx | hx)
      · exact h a (Or.inl rfl) 0 (by simp [hx, ha]) rfl
      · exact h a (Or.inl rfl) 0 (by simp [hx]) rfl
      · exact h b (Or.inr rfl) 0 (by simp [hx]) rfl
    · intro hx u hu θ hθ
      have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
      have hux : u ≠ x := by
        rcases hu with rfl | rfl
        · exact fun h ↦ hx (Or.inr (Or.inl h.symm))
        · exact fun h ↦ hx (Or.inr (Or.inr h.symm))
      simp only [hux, ↓reduceIte, mem_singleton_iff] at hθ
      exact hθ ▸ hx0
  have hset_star : {x : ℝ | S_star () ⊆ aEvent Θ A x} = ({0, -1, 1} : Set ℝ)ᶜ :=
    hset_pair (-1) 1 (by norm_num) (by norm_num)
  have hset_unbal : {x : ℝ | S_unbal () ⊆ aEvent Θ A x} = ({0, -2, -1} : Set ℝ)ᶜ :=
    hset_pair (-2) (-1) (by norm_num) (by norm_num)
  have hm_star : MeasurableSet {x : ℝ | S_star () ⊆ aEvent Θ A x} :=
    hset_star ▸ (Set.toFinite ({0, -1, 1} : Set ℝ)).measurableSet.compl
  have hm_unbal : MeasurableSet {x : ℝ | S_unbal () ⊆ aEvent Θ A x} :=
    hset_unbal ▸ (Set.toFinite ({0, -2, -1} : Set ℝ)).measurableSet.compl
  have hint_smul : ∀ {ψ : ℝ → ℝ}, IsRandomizedTest ψ → ∀ (c : ℝ) (hc : 0 ≤ c) (a : ℝ),
      Integrable ψ (ENNReal.ofReal c • Measure.dirac a) ∧
        ∫ x, ψ x ∂(ENNReal.ofReal c • Measure.dirac a) = c * ψ a := fun {ψ} hψ c hc a ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac a) := ⟨by simp⟩
    refine ⟨Integrable.of_mem_Icc 0 1 hψ.measurable.aemeasurable (ae_of_all _ hψ.mem_Icc), ?_⟩
    rw [integral_smul_measure, integral_dirac' _ _ hψ.measurable.stronglyMeasurable,
      ENNReal.toReal_ofReal hc, smul_eq_mul]
  have hP₀_int : ∀ {ψ : ℝ → ℝ}, IsRandomizedTest ψ →
      testPower ψ P₀ = (1 / 4) * ψ (-2) + (1 / 4) * ψ (-1) + (1 / 4) * ψ 1 + (1 / 4) * ψ 2 := by
    intro ψ hψ
    have hq : ∀ a : ℝ, Integrable ψ (q₁ • Measure.dirac a) ∧
        ∫ x, ψ x ∂(q₁ • Measure.dirac a) = (1 / 4) * ψ a :=
      fun a ↦ hint_smul hψ (1 / 4) (by norm_num) a
    rw [testPower_def]; dsimp only [P₀]
    rw [integral_add_measure (((hq (-2)).1.add_measure (hq (-1)).1).add_measure (hq 1).1) (hq 2).1,
      integral_add_measure ((hq (-2)).1.add_measure (hq (-1)).1) (hq 1).1,
      integral_add_measure (hq (-2)).1 (hq (-1)).1,
      (hq (-2)).2, (hq (-1)).2, (hq 1).2, (hq 2).2]
  have hPpos_int : ∀ {ψ : ℝ → ℝ}, IsRandomizedTest ψ →
      testPower ψ P_pos = (1 / 4) * ψ 1 + (3 / 4) * ψ 2 := fun {ψ} hψ ↦ by
    have h1 := hint_smul hψ (1 / 4) (by norm_num) 1
    have h2 := hint_smul hψ (3 / 4) (by norm_num) 2
    rw [testPower_def]; dsimp only [P_pos]; rw [integral_add_measure h1.1 h2.1, h1.2, h2.2]
  have hPneg_int : ∀ {ψ : ℝ → ℝ}, IsRandomizedTest ψ →
      testPower ψ P_neg = (1 / 4) * ψ (-1) + (3 / 4) * ψ (-2) := fun {ψ} hψ ↦ by
    have h1 := hint_smul hψ (1 / 4) (by norm_num) (-1)
    have h2 := hint_smul hψ (3 / 4) (by norm_num) (-2)
    rw [testPower_def]; dsimp only [P_neg]; rw [integral_add_measure h1.1 h2.1, h1.2, h2.2]
  have hP₀_star : P₀.real {x : ℝ | S_star () ⊆ aEvent Θ A x} = 1 / 2 := by
    rw [← testPower_indicator_one hm_star, hP₀_int (isRandomizedTest_indicator_one hm_star),
      hset_star]; norm_num [indicator_apply]
  have hPpos_star : P_pos.real {x : ℝ | S_star () ⊆ aEvent Θ A x} = 3 / 4 := by
    rw [← testPower_indicator_one hm_star, hPpos_int (isRandomizedTest_indicator_one hm_star),
      hset_star]; norm_num [indicator_apply]
  have hPneg_star : P_neg.real {x : ℝ | S_star () ⊆ aEvent Θ A x} = 3 / 4 := by
    rw [← testPower_indicator_one hm_star, hPneg_int (isRandomizedTest_indicator_one hm_star),
      hset_star]; norm_num [indicator_apply]
  have hP₀_unbal : P₀.real {x : ℝ | S_unbal () ⊆ aEvent Θ A x} = 1 / 2 := by
    rw [← testPower_indicator_one hm_unbal, hP₀_int (isRandomizedTest_indicator_one hm_unbal),
      hset_unbal]; norm_num [indicator_apply]
  have hPpos_unbal : P_pos.real {x : ℝ | S_unbal () ⊆ aEvent Θ A x} = 1 := by
    rw [← testPower_indicator_one hm_unbal, hPpos_int (isRandomizedTest_indicator_one hm_unbal),
      hset_unbal]; norm_num [indicator_apply]
  have hPneg_unbal : P_neg.real {x : ℝ | S_unbal () ⊆ aEvent Θ A x} = 0 := by
    rw [← testPower_indicator_one hm_unbal, hPneg_int (isRandomizedTest_indicator_one hm_unbal),
      hset_unbal]; norm_num [indicator_apply]
  have hstar_maximin : IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_star := by
    refine isMaximinOptimalFocalFamily_of_hunt_stein_finite hP_equiv hP_fin hΘ_equiv hH_stab
      hmeas_act (fun _ ↦ (1 / 2 : ℝ)) (by simp [𝒞]) (fun _ ↦ hbal_star)
      (fun S hS _ ↦ by rcases hS with rfl | rfl <;> assumption)
      (fun S hS _ θ hθ ↦ ?_) (fun _ θ hθ ψ hψ hψ_inv hψ_lvl ↦ ?_)
    · have hθ0 : θ = 0 := by simpa [A] using hθ
      subst hθ0
      have hP0 : P_X 0 = P₀ := by simp [P_X]
      rw [hP0]; rcases hS with rfl | rfl <;> [exact hP₀_star.le; exact hP₀_unbal.le]
    · have hlvl0 : testPower ψ P₀ ≤ 1 / 2 := by simpa [P_X] using hψ_lvl 0 (by simp [A])
      rw [hP₀_int hψ] at hlvl0
      have heq1 : ψ (-1) = ψ 1 := by simpa [hneg_smul] using hψ_inv.smul_apply (Or.inr rfl) 1
      have heq2 : ψ (-2) = ψ 2 := by simpa [hneg_smul] using hψ_inv.smul_apply (Or.inr rfl) 2
      have hle1 : ψ 2 ≤ 1 := hψ.le_one 2
      rcases lt_or_gt_of_ne (by simpa [A] using hθ : θ ≠ 0) with hlt | hgt
      · have hPX : P_X θ = P_neg := by simp [P_X, not_lt.mpr hlt.le, hlt]
        rw [hPX, hPneg_star, hPneg_int hψ, heq1, heq2]; linarith
      · have hPX : P_X θ = P_pos := by simp [P_X, hgt]
        rw [hPX, hPpos_star, hPpos_int hψ]; linarith
  have hunbal_not : ¬ IsMaximinOptimalFocalFamily P_X Θ A H 𝒞 S_unbal := by
    intro h
    have hle := h.sInf_le S_star (by simp [𝒞]) 1 (by simp [A]) ()
    have hstar_inf : sInf ((fun g : H ↦
        (P_X ((g : ℝˣ) • (1 : ℝ))).real {x : ℝ | S_star () ⊆ aEvent Θ A x}) '' univ) = 3 / 4 := by
      refine sInf_image_univ_const _ (3 / 4) fun g ↦ ?_
      rcases g.2 with h1 | hm1
      · simp [h1, P_X, hPpos_star]
      · have hPX : P_X (-1 : ℝ) = P_neg := by simp [P_X]
        rw [hm1, hneg_smul, hPX, hPneg_star]
    have hbdd : BddBelow ((fun g : H ↦
        (P_X ((g : ℝˣ) • (1 : ℝ))).real {x : ℝ | S_unbal () ⊆ aEvent Θ A x}) '' univ) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
    have hunbal_le0 : sInf ((fun g : H ↦
        (P_X ((g : ℝˣ) • (1 : ℝ))).real {x : ℝ | S_unbal () ⊆ aEvent Θ A x}) '' univ) ≤ 0 := by
      refine (csInf_le hbdd ⟨⟨-1, Or.inr rfl⟩, mem_univ _, rfl⟩).trans ?_
      have hPX : P_X (-1 : ℝ) = P_neg := by simp [P_X]
      dsimp only; rw [hneg_smul, hPX, hPneg_unbal]
    linarith
  have hne : S_unbal ≠ S_star := fun heq ↦ by
    rcases (congrFun heq () ▸ (Or.inl rfl : (-2 : ℝ) ∈ S_unbal ()) : (-2 : ℝ) ∈ S_star ()) with
      h | h <;> norm_num at h
  have hstrict : (P_X 1).real {x : ℝ | S_star () ⊆ aEvent Θ A x} <
      (P_X 1).real {x : ℝ | S_unbal () ⊆ aEvent Θ A x} := by
    have hPX1 : P_X 1 = P_pos := by simp [P_X]
    rw [hPX1, hPpos_star, hPpos_unbal]; norm_num
  exact ⟨H, P_X, Θ, A, 𝒞, S_star, S_unbal, ⟨1, by simp [A]⟩, by simp [𝒞], hne, hP_prob,
    hstrict, hstar_maximin, hunbal_not⟩

end Examples

end PaperLib.Statistics.Confidence.InferentialModel
