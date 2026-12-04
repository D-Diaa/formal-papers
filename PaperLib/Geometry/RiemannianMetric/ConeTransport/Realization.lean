module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.StepRealization

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global WFR–Cone Orbit Isometry and Surjectivity of Pushforward

Establishes the full WFR–cone orbit correspondence on oriented manifolds with corners of
dimension $\ge 2$:

1. **Open-interior and general cone-step realization**
   (`exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep`,
   `iInf_coneL2Dist_coneAct_eq_wfrDist_of_coneStep`).
2. **Global WFR–cone orbit isometry**
   (`exists_diffeomorph_coneL2Dist_coneAct_lt`, `iInf_coneL2Dist_coneAct_eq_wfrDist`):
   for all $q_1, q_2 \in L^2(M, \mathcal{C}(N); \mu_M)$,
   $$\inf_{\gamma \in \Gamma(M)} d_{L^2, \delta}(q_1, q_2 \cdot \gamma) =
     \mathrm{WFR}_\delta(\mu_{q_1}, \mu_{q_2}),$$
   already approached arbitrarily closely over smooth orientation-preserving diffeomorphisms
   $\Phi \in \mathrm{Diff}^+(M)$.
3. **Second-countable Dirac density & pushforward surjectivity**
   (`exists_finset_dirac_wfrDist_lt_of_secondCountable`,
   `exists_coneL2_conePushforwardMeasure_eq_of_finset_dirac`,
   `exists_coneL2_conePushforwardMeasure_eq`):
   every finite Borel measure on a complete second-countable metric space $N$ arises as
   $\mu_q = \mathrm{conePushforwardMeasure}\ q\ u_0$ for some $q \in L^2(M, \mathcal{C}(N); \mu_M)$.
4. **Non-vacuity witnesses** (`exists_finset_dirac_realization_witness`,
   `exists_coneIso_realization_witness`).

## Main declarations

- `Manifold.exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep`
- `Manifold.iInf_coneL2Dist_coneAct_eq_wfrDist_of_coneStep`
- `Manifold.exists_diffeomorph_coneL2Dist_coneAct_lt`
- `Manifold.iInf_coneL2Dist_coneAct_eq_wfrDist`
- `MeasureTheory.exists_finset_dirac_wfrDist_lt_of_secondCountable`
- `Manifold.exists_coneL2_conePushforwardMeasure_eq_of_finset_dirac`
- `Manifold.exists_coneL2_conePushforwardMeasure_eq`
- `Manifold.exists_finset_dirac_realization_witness`,
  `Manifold.exists_coneIso_realization_witness`
-/

@[expose] public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Manifold

section OrbitIsometry

private lemma exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep_open
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι)
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} (hδ : 0 < δ) {n₁ n₂ : ℕ}
    {U : Fin n₁ → Set M} (hUo : ∀ i, IsOpen (U i)) (hUd : Pairwise (Disjoint on U))
    (hUfin : ∀ i, TauCeti.riemannianVolume I M (U i) < ⊤)
    (hUint : ∀ i, U i ⊆ I.interior M)
    {V : Fin n₂ → Set M} (hVo : ∀ j, IsOpen (V j)) (hVd : Pairwise (Disjoint on V))
    (hVfin : ∀ j, TauCeti.riemannianVolume I M (V j) < ⊤)
    (hVint : ∀ j, V j ⊆ I.interior M)
    (u : Fin n₁ → N) (r₁ : Fin n₁ → ℝ) (hr₁ : ∀ i, 0 < r₁ i)
    (v : Fin n₂ → N) (r₂ : Fin n₂ → ℝ) (hr₂ : ∀ j, 0 < r₂ j)
    (u₀ : N) {ε : ℝ} (hε : 0 < ε) :
    let m := TauCeti.riemannianVolume I M
    let q₁ := coneStep m U (fun i ↦ (hUo i).measurableSet) hUd hUfin u r₁ hr₁
    let q₂ := coneStep m V (fun j ↦ (hVo j).measurableSet) hVd hVfin v r₂ hr₂
    ∃ (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o),
      coneL2Dist δ q₁ (coneAct q₂ (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo)) <
        wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) + ε := by
  classical
  intro m q₁ q₂
  let s₁ : Finset (Fin n₁) := Finset.univ.filter fun i ↦ (U i).Nonempty
  let s₂ : Finset (Fin n₂) := Finset.univ.filter fun j ↦ (V j).Nonempty
  by_cases hs : s₁ = ∅ ∨ s₂ = ∅
  · have hemp : (∀ i, U i = ∅) ∨ (∀ j, V j = ∅) := by
      rcases hs with h1 | h2
      · left; intro i
        have hi : i ∉ s₁ := h1 ▸ Finset.notMem_empty i
        exact Set.not_nonempty_iff_eq_empty.1 fun hne ↦
          hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
      · right; intro j
        have hj : j ∉ s₂ := h2 ▸ Finset.notMem_empty j
        exact Set.not_nonempty_iff_eq_empty.1 fun hne ↦
          hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
    exact coneStep_empty_case_lt o hδ u₀ hε hemp
  · push Not at hs
    have hs₁ : 0 < s₁.card := Finset.card_pos.2 hs.1
    have hs₂ : 0 < s₂.card := Finset.card_pos.2 hs.2
    let e₁ : Fin s₁.card ≃ s₁ := s₁.equivFin.symm
    let e₂ : Fin s₂.card ≃ s₂ := s₂.equivFin.symm
    let U' : Fin s₁.card → Set M := fun i ↦ U (e₁ i).1
    let V' : Fin s₂.card → Set M := fun j ↦ V (e₂ j).1
    have hUo' : ∀ i, IsOpen (U' i) := fun i ↦ hUo (e₁ i).1
    have hVo' : ∀ j, IsOpen (V' j) := fun j ↦ hVo (e₂ j).1
    have hUd' : Pairwise (Disjoint on U') := fun a b hab ↦
      hUd (Subtype.val_injective.comp e₁.injective |>.ne hab)
    have hVd' : Pairwise (Disjoint on V') := fun a b hab ↦
      hVd (Subtype.val_injective.comp e₂.injective |>.ne hab)
    have hUfin' : ∀ i, m (U' i) < ⊤ := fun i ↦ hUfin (e₁ i).1
    have hVfin' : ∀ j, m (V' j) < ⊤ := fun j ↦ hVfin (e₂ j).1
    have hUint' : ∀ i, U' i ⊆ I.interior M := fun i ↦ hUint (e₁ i).1
    have hVint' : ∀ j, V' j ⊆ I.interior M := fun j ↦ hVint (e₂ j).1
    have hUpos' : ∀ i, 0 < m.real (U' i) := fun i ↦
      ENNReal.toReal_pos
        ((hUo' i).measure_pos m (Finset.mem_filter.1 (e₁ i).2).2).ne' (hUfin' i).ne
    have hVpos' : ∀ j, 0 < m.real (V' j) := fun j ↦
      ENNReal.toReal_pos
        ((hVo' j).measure_pos m (Finset.mem_filter.1 (e₂ j).2).2).ne' (hVfin' j).ne
    let u' : Fin s₁.card → N := fun i ↦ u (e₁ i).1
    let r₁' : Fin s₁.card → ℝ := fun i ↦ r₁ (e₁ i).1
    let hr₁' : ∀ i, 0 < r₁' i := fun i ↦ hr₁ (e₁ i).1
    let v' : Fin s₂.card → N := fun j ↦ v (e₂ j).1
    let r₂' : Fin s₂.card → ℝ := fun j ↦ r₂ (e₂ j).1
    let hr₂' : ∀ j, 0 < r₂' j := fun j ↦ hr₂ (e₂ j).1
    let q₁' := coneStep m U' (fun i ↦ (hUo' i).measurableSet) hUd' hUfin' u' r₁' hr₁'
    let q₂' := coneStep m V' (fun j ↦ (hVo' j).measurableSet) hVd' hVfin' v' r₂' hr₂'
    have hq₁_eq : q₁' = q₁ := ConeL2.ext fun x ↦ by
      by_cases hex : ∃ i : Fin s₁.card, x ∈ U' i
      · obtain ⟨i, hxi⟩ := hex
        rw [coneStep_apply_of_mem hxi, coneStep_apply_of_mem (i := (e₁ i).1) hxi]
      · push Not at hex
        have hex0 : ∀ i : Fin n₁, x ∉ U i := fun i hxi ↦ by
          have hi : i ∈ s₁ := Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨x, hxi⟩⟩
          exact hex (s₁.equivFin ⟨i, hi⟩) (by simpa [U', e₁] using hxi)
        rw [coneStep_apply_of_notMem hex, coneStep_apply_of_notMem hex0]
    have hq₂_eq : q₂' = q₂ := ConeL2.ext fun x ↦ by
      by_cases hex : ∃ j : Fin s₂.card, x ∈ V' j
      · obtain ⟨j, hxj⟩ := hex
        rw [coneStep_apply_of_mem hxj, coneStep_apply_of_mem (i := (e₂ j).1) hxj]
      · push Not at hex
        have hex0 : ∀ j : Fin n₂, x ∉ V j := fun j hxj ↦ by
          have hj : j ∈ s₂ := Finset.mem_filter.2 ⟨Finset.mem_univ j, ⟨x, hxj⟩⟩
          exact hex (s₂.equivFin ⟨j, hj⟩) (by simpa [V', e₂] using hxj)
        rw [coneStep_apply_of_notMem hex, coneStep_apply_of_notMem hex0]
    obtain ⟨Φ, hΦo, hlt⟩ := exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep_nonempty
      hdim o hδ hs₁ hs₂ hUo' hUd' hUfin' hUint' hUpos' hVo' hVd' hVfin' hVint' hVpos'
      u' r₁' hr₁' v' r₂' hr₂' u₀ hε
    have hlt' :
        coneL2Dist δ q₁' (coneAct q₂' (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo)) <
          wfrDist δ (conePushforwardMeasure q₁' u₀) (conePushforwardMeasure q₂' u₀) + ε :=
      hlt
    rw [hq₁_eq, hq₂_eq] at hlt'
    exact ⟨Φ, hΦo, hlt'⟩

/-- **Smooth diffeomorphism realization in $L^2(M, \mathcal{C}(N))$ (`thm:cone_iso`)**:
for any $q_1, q_2 \in L^2(M, \mathcal{C}(N); \mu_M)$ and tolerance $\varepsilon > 0$, there exists
a smooth orientation-preserving diffeomorphism $\Phi \in \mathrm{Diff}^+(M)$ such that
$d_{L^2, \delta}(q_1, q_2 \cdot \Phi) < \mathrm{WFR}_\delta(\mu_{q_1}, \mu_{q_2}) + \varepsilon$. -/
theorem exists_diffeomorph_coneL2Dist_coneAct_lt
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι)
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] [StandardBorelSpace N]
    {δ : ℝ} (hδ : 0 < δ)
    (q₁ q₂ : ConeL2 (N := N) (TauCeti.riemannianVolume I M))
    (u₀ : N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o),
      coneL2Dist δ q₁ (coneAct q₂ (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo)) <
        wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) + ε := by
  have hε5 : 0 < ε / 5 := by linarith
  obtain ⟨n₁, U, hUo, hUd, hUfin, hUint, u, r₁, hr₁, hp₁⟩ :=
    exists_coneStep_isOpen_interior_coneL2Dist_lt hδ q₁ hε5
  obtain ⟨n₂, V, hVo, hVd, hVfin, hVint, v, r₂, hr₂, hp₂⟩ :=
    exists_coneStep_isOpen_interior_coneL2Dist_lt hδ q₂ hε5
  let m := TauCeti.riemannianVolume I M
  let p₁ := coneStep m U (fun i ↦ (hUo i).measurableSet) hUd hUfin u r₁ hr₁
  let p₂ := coneStep m V (fun j ↦ (hVo j).measurableSet) hVd hVfin v r₂ hr₂
  obtain ⟨Φ, hΦo, hΦlt⟩ := exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep_open
    hdim o hδ hUo hUd hUfin hUint hVo hVd hVfin hVint u r₁ hr₁ v r₂ hr₂ u₀ hε5
  let γ := OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo
  refine ⟨Φ, hΦo, ?_⟩
  have hw₁ :
      wfrDist δ (conePushforwardMeasure p₁ u₀) (conePushforwardMeasure q₁ u₀) < ε / 5 :=
    (wfrDist_conePushforwardMeasure_le_coneL2Dist hδ p₁ q₁ u₀).trans_lt
      (by rw [coneL2Dist_comm]; exact hp₁)
  have hw₂ :
      wfrDist δ (conePushforwardMeasure q₂ u₀) (conePushforwardMeasure p₂ u₀) < ε / 5 :=
    (wfrDist_conePushforwardMeasure_le_coneL2Dist hδ q₂ p₂ u₀).trans_lt hp₂
  have hw_tri : wfrDist δ (conePushforwardMeasure p₁ u₀) (conePushforwardMeasure p₂ u₀) ≤
      wfrDist δ (conePushforwardMeasure p₁ u₀) (conePushforwardMeasure q₁ u₀) +
        (wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) +
          wfrDist δ (conePushforwardMeasure q₂ u₀) (conePushforwardMeasure p₂ u₀)) :=
    (wfrDist_triangle hδ _ (conePushforwardMeasure q₁ u₀) _).trans
      (add_le_add le_rfl (wfrDist_triangle hδ _ (conePushforwardMeasure q₂ u₀) _))
  have hp₂γ : coneL2Dist δ (coneAct p₂ γ) (coneAct q₂ γ) < ε / 5 := by
    rw [coneL2Dist_coneAct_right, coneL2Dist_comm]; exact hp₂
  have hl_tri : coneL2Dist δ q₁ (coneAct q₂ γ) ≤
      coneL2Dist δ q₁ p₁ + (coneL2Dist δ p₁ (coneAct p₂ γ) +
        coneL2Dist δ (coneAct p₂ γ) (coneAct q₂ γ)) :=
    (coneL2Dist_triangle hδ.le q₁ p₁ (coneAct q₂ γ)).trans
      (add_le_add le_rfl (coneL2Dist_triangle hδ.le p₁ (coneAct p₂ γ) (coneAct q₂ γ)))
  linarith

/-- **Smooth realization for finite cone-step maps (`lem:cone_iso_dense`)**. -/
theorem exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι)
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] [StandardBorelSpace N]
    {δ : ℝ} (hδ : 0 < δ) {n₁ n₂ : ℕ}
    {S : Fin n₁ → Set M} (hSm : ∀ i, MeasurableSet (S i)) (hSd : Pairwise (Disjoint on S))
    (hSfin : ∀ i, TauCeti.riemannianVolume I M (S i) < ⊤)
    {T : Fin n₂ → Set M} (hTm : ∀ j, MeasurableSet (T j)) (hTd : Pairwise (Disjoint on T))
    (hTfin : ∀ j, TauCeti.riemannianVolume I M (T j) < ⊤)
    (u : Fin n₁ → N) (r₁ : Fin n₁ → ℝ) (hr₁ : ∀ i, 0 < r₁ i)
    (v : Fin n₂ → N) (r₂ : Fin n₂ → ℝ) (hr₂ : ∀ j, 0 < r₂ j)
    (u₀ : N) {ε : ℝ} (hε : 0 < ε) :
    let m := TauCeti.riemannianVolume I M
    let q₁ := coneStep m S hSm hSd hSfin u r₁ hr₁
    let q₂ := coneStep m T hTm hTd hTfin v r₂ hr₂
    ∃ (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o),
      coneL2Dist δ q₁ (coneAct q₂ (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo)) <
        wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) + ε :=
  exists_diffeomorph_coneL2Dist_coneAct_lt hdim o hδ _ _ u₀ hε

/-- **Global WFR–cone orbit isometry (`thm:cone_iso`, part (a))**:
$$\inf_{\gamma \in \Gamma(M)} d_{L^2, \delta}(q_1, q_2 \cdot \gamma) =
  \mathrm{WFR}_\delta(\mu_{q_1}, \mu_{q_2}).$$ -/
theorem iInf_coneL2Dist_coneAct_eq_wfrDist
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι)
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] [StandardBorelSpace N]
    {δ : ℝ} (hδ : 0 < δ)
    (q₁ q₂ : ConeL2 (N := N) (TauCeti.riemannianVolume I M)) (u₀ : N) :
    (⨅ γ : OrientedBiLipDiffeo o, coneL2Dist δ q₁ (coneAct q₂ γ)) =
      wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_ciInf fun γ ↦ wfrDist_conePushforwardMeasure_le_coneL2Dist_coneAct hδ q₁ q₂ γ u₀)
  obtain ⟨Φ, hΦo, hlt⟩ :=
    exists_diffeomorph_coneL2Dist_coneAct_lt hdim o hδ q₁ q₂ u₀ hε
  have hle : (⨅ γ : OrientedBiLipDiffeo o, coneL2Dist δ q₁ (coneAct q₂ γ)) ≤
      coneL2Dist δ q₁ (coneAct q₂ (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo)) :=
    ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ coneL2Dist_nonneg _ _ _⟩
      (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo)
  exact hle.trans hlt.le

/-- **WFR–cone orbit isometry for finite cone-step maps (`lem:cone_iso_dense`)**. -/
theorem iInf_coneL2Dist_coneAct_eq_wfrDist_of_coneStep
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι)
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] [StandardBorelSpace N]
    {δ : ℝ} (hδ : 0 < δ) {n₁ n₂ : ℕ}
    {S : Fin n₁ → Set M} (hSm : ∀ i, MeasurableSet (S i)) (hSd : Pairwise (Disjoint on S))
    (hSfin : ∀ i, TauCeti.riemannianVolume I M (S i) < ⊤)
    {T : Fin n₂ → Set M} (hTm : ∀ j, MeasurableSet (T j)) (hTd : Pairwise (Disjoint on T))
    (hTfin : ∀ j, TauCeti.riemannianVolume I M (T j) < ⊤)
    (u : Fin n₁ → N) (r₁ : Fin n₁ → ℝ) (hr₁ : ∀ i, 0 < r₁ i)
    (v : Fin n₂ → N) (r₂ : Fin n₂ → ℝ) (hr₂ : ∀ j, 0 < r₂ j)
    (u₀ : N) :
    let m := TauCeti.riemannianVolume I M
    let q₁ := coneStep m S hSm hSd hSfin u r₁ hr₁
    let q₂ := coneStep m T hTm hTd hTfin v r₂ hr₂
    (⨅ γ : OrientedBiLipDiffeo o, coneL2Dist δ q₁ (coneAct q₂ γ)) =
      wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) :=
  iInf_coneL2Dist_coneAct_eq_wfrDist hdim o hδ _ _ u₀

end OrbitIsometry

end Manifold

/-! ### 2. Second-Countable Dirac Density & Pushforward Surjectivity (`thm:cone_iso`, part (b)) -/

namespace MeasureTheory

section FinsetDiracDensity

private lemma exists_finset_ball_union_measureReal_compl_lt {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    (μ : Measure N) [IsFiniteMeasure μ] {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ (n : ℕ) (y : Fin n → N),
      μ.real (⋃ i : Fin n, Metric.ball (y i) r)ᶜ < η := by
  by_cases hN : IsEmpty N
  · refine ⟨0, Fin.elim0, ?_⟩
    have hμ0 : μ = 0 := Measure.ext fun s _ ↦ by
      rw [Set.eq_empty_of_isEmpty s, measure_empty, FunLike.coe_zero, Pi.zero_apply]
    simpa [hμ0] using hη
  · rw [not_isEmpty_iff] at hN
    obtain ⟨y, hy_dense⟩ := TopologicalSpace.exists_dense_seq N
    have hcov : (⋃ k : ℕ, Metric.ball (y k) r) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      exact Metric.denseRange_iff.1 hy_dense x r hr
    let U_seq : ℕ → Set N := fun n ↦ ⋃ i : Fin n, Metric.ball (y i) r
    have hU_mono : Monotone U_seq := fun a b hab ↦
      iUnion_subset fun i ↦ subset_iUnion_of_subset (Fin.castLE hab i) subset_rfl
    have hU_iUnion : (⋃ n : ℕ, U_seq n) = Set.univ := by
      rw [← hcov]; ext x; simp only [U_seq, mem_iUnion]
      exact ⟨fun ⟨_, i, hx⟩ ↦ ⟨i, hx⟩,
        fun ⟨k, hx⟩ ↦ ⟨k + 1, ⟨k, Nat.lt_succ_self k⟩, hx⟩⟩
    have hU_lim : Tendsto (fun n ↦ μ (U_seq n)) atTop (𝓝 (μ univ)) :=
      (tendsto_measure_iUnion_atTop hU_mono).trans_eq (by rw [hU_iUnion])
    have hR_lim : Tendsto (fun n ↦ μ (U_seq n)ᶜ) atTop (𝓝 0) := by
      have hmeas (n : ℕ) : MeasurableSet (U_seq n) :=
        MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
      have hsub (n : ℕ) : μ (U_seq n)ᶜ = μ univ - μ (U_seq n) := by
        rw [measure_compl (hmeas n) (measure_ne_top μ _)]
      simp_rw [hsub]
      have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ univ)) hU_lim
        (Or.inr (measure_ne_top μ univ))
      simpa [tsub_self] using h
    have hR_real : Tendsto (fun n ↦ μ.real (U_seq n)ᶜ) atTop (𝓝 0) := by
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hR_lim
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hR_real η hη
    refine ⟨n, fun i ↦ y i, ?_⟩
    simpa [U_seq, Real.dist_eq, abs_of_nonneg (measureReal_nonneg (μ := μ))] using hn n le_rfl

private lemma exists_measurable_proj_ball_union {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [Nonempty N]
    (μ : Measure N) [IsFiniteMeasure μ] {r : ℝ} {n : ℕ} (y : Fin n → N) :
    let U := ⋃ i : Fin n, Metric.ball (y i) r
    ∃ (T : N → N) (a : Fin n → ℝ),
      Measurable T ∧ (∀ i, 0 ≤ a i) ∧ (∀ x ∈ U, dist x (T x) < r) ∧
      (μ.restrict U).map T = ∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (y i) := by
  classical
  intro U
  let B : Fin n → Set N := fun i ↦
    Metric.ball (y i) r \ ⋃ (j : Fin n) (_ : j < i), Metric.ball (y j) r
  have hBm : ∀ i, MeasurableSet (B i) := fun i ↦
    Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        Metric.isOpen_ball.measurableSet)
  have hBd : Pairwise (Disjoint on B) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine disjoint_left.2 fun x hxi hxj ↦ hxj.2 (mem_iUnion₂.2 ⟨i, hlt, hxi.1⟩)
    · refine disjoint_left.2 fun x hxi hxj ↦ hxi.2 (mem_iUnion₂.2 ⟨j, hgt, hxj.1⟩)
  have hBU : (⋃ i : Fin n, B i) = U := by
    ext x; constructor
    · rintro ⟨_, ⟨i, rfl⟩, hxB⟩; exact mem_iUnion.2 ⟨i, hxB.1⟩
    · intro hxU
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
      let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x ∈ Metric.ball (y j) r
      have hSne : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi⟩⟩
      let i₀ := S.min' hSne
      have hi₀_ball : x ∈ Metric.ball (y i₀) r := (Finset.mem_filter.1 (S.min'_mem hSne)).2
      refine mem_iUnion.2 ⟨i₀, hi₀_ball, fun hx_prev ↦ ?_⟩
      obtain ⟨j, hji₀, hxj⟩ := mem_iUnion₂.1 hx_prev
      have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hxj⟩
      exact (Finset.min'_le S j hjS).not_gt hji₀
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
  let x₀ : N := Classical.arbitrary N
  let T : N → N := fun x ↦ if h : ∃ i : Fin n, x ∈ B i then y h.choose else x₀
  have hT_eq : ∀ i x, x ∈ B i → T x = y i := fun i x hx ↦ by
    have hex : ∃ j, x ∈ B j := ⟨i, hx⟩
    simp only [T, hex, ↓reduceDIte]
    have heq : hex.choose = i := by
      by_contra hne; exact (hBd hne).notMem_of_mem_left hex.choose_spec hx
    rw [heq]
  have hT_dist : ∀ x ∈ U, dist x (T x) < r := fun x hx ↦ by
    rw [← hBU] at hx
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    rw [hT_eq i x hxi]
    exact Metric.mem_ball.1 hxi.1
  have hT_meas : Measurable T := fun s hs ↦ by
    have hpre : T ⁻¹' s =
        (⋃ (i : Fin n) (_ : y i ∈ s), B i) ∪ (if x₀ ∈ s then Uᶜ else ∅) := by
      ext x; constructor
      · intro hxs
        by_cases hxU : x ∈ U
        · rw [← hBU] at hxU
          obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
          have hyi : y i ∈ s := by simpa [hT_eq i x hxi] using hxs
          exact Or.inl (mem_iUnion₂.2 ⟨i, hyi, hxi⟩)
        · have hnot : ¬ ∃ i, x ∈ B i := fun ⟨i, hxi⟩ ↦
            hxU (hBU ▸ mem_iUnion.2 ⟨i, hxi⟩)
          have hT0 : T x = x₀ := by simp [T, hnot]
          exact Or.inr (by simpa [hT0, show x₀ ∈ s from hT0 ▸ hxs] using hxU)
      · rintro (hx | hx)
        · obtain ⟨i, hyi, hxi⟩ := mem_iUnion₂.1 hx
          change T x ∈ s; rwa [hT_eq i x hxi]
        · split_ifs at hx with hx0
          · have hnot : ¬ ∃ i, x ∈ B i := fun ⟨i, hxi⟩ ↦
              hx (hBU ▸ mem_iUnion.2 ⟨i, hxi⟩)
            change T x ∈ s; simpa [T, hnot] using hx0
          · exact False.elim hx
    rw [hpre]
    refine (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hBm i).union ?_
    split_ifs
    · exact hUm.compl
    · exact MeasurableSet.empty
  let a : Fin n → ℝ := fun i ↦ μ.real (B i)
  refine ⟨T, a, hT_meas, fun _ ↦ measureReal_nonneg, hT_dist, ?_⟩
  ext s hs
  rw [Measure.map_apply hT_meas hs, Measure.restrict_apply (hT_meas hs),
    FunLike.coe_sum, Finset.sum_apply]
  have hinter : T ⁻¹' s ∩ U =
      ⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ y i ∈ s), B i := by
    ext x; constructor
    · rintro ⟨hxs, hxU⟩
      rw [← hBU] at hxU
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
      have hyi : y i ∈ s := by simpa [hT_eq i x hxi] using hxs
      exact mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hyi⟩, hxi⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      have hyi : y i ∈ s := (Finset.mem_filter.1 hi).2
      exact ⟨by change T x ∈ s; rwa [hT_eq i x hxi],
        hBU ▸ mem_iUnion.2 ⟨i, hxi⟩⟩
  rw [hinter, measure_biUnion_finset (fun i _ j _ hij ↦ hBd hij) (fun i _ ↦ hBm i),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ y i ∈ s)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ y i ∈ s),
      (ENNReal.ofReal (a i) • Measure.dirac (y i)) s = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [Measure.dirac_apply' _ hs, indicator_of_notMem (Finset.mem_filter.1 hi).2]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [smul_apply, Measure.dirac_apply' _ hs, indicator_of_mem (Finset.mem_filter.1 hi).2,
    a, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]

private lemma wfrDist_map_restrict_le_of_dist_lt {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] {δ : ℝ} (hδ : 0 < δ)
    (μ : Measure N) [IsFiniteMeasure μ] {U : Set N} (hUm : MeasurableSet U)
    {T : N → N} (hT_meas : Measurable T) {r : ℝ} (hT_dist : ∀ x ∈ U, dist x (T x) < r) :
    wfrDist δ μ ((μ.restrict U).map T) ≤
      Real.sqrt (4 * δ ^ 2 * μ.real Uᶜ + r ^ 2 * μ.real U) := by
  let G : N → N × N := fun x ↦ (x, T x)
  let D : N → N × N := fun x ↦ (x, x)
  have hG : Measurable G := measurable_id.prodMk hT_meas
  have hD : Measurable D := measurable_id.prodMk measurable_id
  let γU : Measure (N × N) := (μ.restrict U).map G
  let γR : Measure (N × N) := (μ.restrict Uᶜ).map D
  let γ₀ : Measure (N × N) := γU + γR
  let γ₁ : Measure (N × N) := γU
  have : IsFiniteMeasure (μ.restrict U) := inferInstance
  have : IsFiniteMeasure (μ.restrict Uᶜ) := inferInstance
  have : IsFiniteMeasure γU := Measure.isFiniteMeasure_map _ G
  have : IsFiniteMeasure γR := Measure.isFiniteMeasure_map _ D
  have : IsFiniteMeasure γ₀ := inferInstance
  have : IsFiniteMeasure ((μ.restrict U).map T) := Measure.isFiniteMeasure_map _ T
  have hsc : IsSemiCoupling γ₀ γ₁ μ ((μ.restrict U).map T) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst,
        Measure.map_map measurable_fst hG, Measure.map_map measurable_fst hD]
      change (μ.restrict U).map id + (μ.restrict Uᶜ).map id = μ
      rw [Measure.map_id, Measure.map_id, Measure.restrict_add_restrict_compl hUm]
    · rw [Measure.map_map measurable_snd hG]
      rfl
  have hU_prod : MeasurableSet (U ×ˢ (univ : Set N)) := hUm.prod MeasurableSet.univ
  have hγU_self : γU.restrict (U ×ˢ univ) = γU := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ?_)
    change γU (U ×ˢ univ)ᶜ = 0
    rw [Measure.map_apply hG hU_prod.compl]
    have hpre : G ⁻¹' (U ×ˢ univ)ᶜ = Uᶜ := by ext x; simp [G]
    rw [hpre, Measure.restrict_apply hUm.compl, compl_inter_self, measure_empty]
  have hγR_zero : γR.restrict (U ×ˢ univ) = 0 := by
    rw [Measure.restrict_eq_zero, Measure.map_apply hD hU_prod]
    have hpre : D ⁻¹' (U ×ˢ univ) = U := by ext x; simp [D]
    rw [hpre, Measure.restrict_apply hUm, inter_compl_self, measure_empty]
  have hγ₁_eq : γ₁ = γ₀.restrict (U ×ˢ univ) := by
    rw [show γ₀ = γU + γR from rfl, Measure.restrict_add, hγU_self, hγR_zero, add_zero]
  have hfunc : wfrFunctional δ γ₀ γ₁ ≤ 4 * δ ^ 2 * μ.real Uᶜ + r ^ 2 * μ.real U := by
    rw [← wfrFunctionalWith_eq_wfrFunctional δ Measure.AbsolutelyContinuous.rfl
      (hγ₁_eq ▸ Measure.restrict_le_self.absolutelyContinuous), wfrFunctionalWith_def]
    have hm0 : γ₀.real univ = μ.real univ := by
      rw [← hsc.1, Measure.real, Measure.real, Measure.map_apply measurable_fst .univ,
        preimage_univ]
    have hm1 : γ₁.real univ = μ.real U := by
      simp [γ₁, γU, Measure.real, Measure.map_apply hG .univ]
    have hm_sum : μ U + μ Uᶜ = μ univ := by
      rw [measure_compl hUm (measure_ne_top μ U),
        add_tsub_cancel_of_le (measure_mono (subset_univ U))]
    have hm_tot : μ.real univ = μ.real U + μ.real Uᶜ := by
      rw [Measure.real, Measure.real, Measure.real, ← hm_sum,
        ENNReal.toReal_add (measure_ne_top μ U) (measure_ne_top μ Uᶜ)]
    have hrn0 : γ₀.rnDeriv γ₀ =ᵐ[γ₀] 1 := Measure.rnDeriv_self γ₀
    have hrn1 : γ₁.rnDeriv γ₀ =ᵐ[γ₀] (U ×ˢ univ).indicator 1 := by
      rw [hγ₁_eq]; exact Measure.rnDeriv_restrict_self γ₀ hU_prod
    have hae_ker : (fun z ↦ Real.sqrt (γ₀.rnDeriv γ₀ z).toReal *
          Real.sqrt (γ₁.rnDeriv γ₀ z).toReal * wfrKernel δ z.1 z.2) =ᵐ[γ₀]
        (U ×ˢ univ).indicator (fun z ↦ wfrKernel δ z.1 z.2) := by
      filter_upwards [hrn0, hrn1] with z hz0 hz1
      rw [hz0, hz1]; by_cases hz : z ∈ U ×ˢ univ <;> simp [hz]
    have hint_U : ∫ z, (U ×ˢ univ).indicator (fun z ↦ wfrKernel δ z.1 z.2) z ∂γ₀ =
        ∫ x in U, wfrKernel δ x (T x) ∂μ := by
      rw [integral_indicator hU_prod, ← hγ₁_eq, integral_map hG.aemeasurable
        (measurable_wfrKernel δ).aestronglyMeasurable]
    have hker_ge : ∀ x ∈ U, 1 - (r / (2 * δ)) ^ 2 / 2 ≤ wfrKernel δ x (T x) :=
      fun x hx ↦ by
        set θ := min (dist x (T x) / (2 * δ)) Real.pi
        have hθ0 : 0 ≤ θ := le_min (div_nonneg dist_nonneg (by positivity)) Real.pi_nonneg
        have hθr : θ ≤ r / (2 * δ) :=
          (min_le_left _ _).trans (div_le_div_of_nonneg_right (hT_dist x hx).le (by positivity))
        have hsin := Real.sin_le (by linarith : 0 ≤ θ / 2)
        have hsin0 : 0 ≤ Real.sin (θ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            ((div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans
              (by linarith [Real.pi_pos]))
        have hcos := Real.cos_two_mul' (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at hcos
        have hsq : Real.sin (θ / 2) ^ 2 ≤ (r / (2 * δ) / 2) ^ 2 := by nlinarith
        rw [wfrKernel_def]; change 1 - (r / (2 * δ)) ^ 2 / 2 ≤ Real.cos θ
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hint_ker : IntegrableOn (fun x ↦ wfrKernel δ x (T x)) U μ := by
      refine (integrable_const (1 : ℝ)).integrableOn.mono'
        ((measurable_wfrKernel δ).comp hG).aestronglyMeasurable ?_
      filter_upwards with x
      simpa [Real.norm_eq_abs] using abs_wfrKernel_le_one δ x (T x)
    have hge :
        (1 - (r / (2 * δ)) ^ 2 / 2) * μ.real U ≤ ∫ x in U, wfrKernel δ x (T x) ∂μ := by
      have hc : (1 - (r / (2 * δ)) ^ 2 / 2) * μ.real U =
          ∫ _ in U, (1 - (r / (2 * δ)) ^ 2 / 2) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hc]
      exact setIntegral_mono_on (integrable_const _).integrableOn hint_ker hUm hker_ge
    rw [hm0, hm1, integral_congr_ae hae_ker, hint_U]
    have hcalc : 4 * δ ^ 2 * (μ.real U + μ.real Uᶜ + μ.real U -
        2 * ((1 - (r / (2 * δ)) ^ 2 / 2) * μ.real U)) =
        4 * δ ^ 2 * μ.real Uᶜ + r ^ 2 * μ.real U := by
      field_simp [hδ.ne']; ring
    have h4 : (0 : ℝ) ≤ 4 * δ ^ 2 := by positivity
    nlinarith [hm_tot, hge, hcalc]
  exact (wfrDist_le_sqrt_wfrFunctional δ hsc).trans (Real.sqrt_le_sqrt hfunc)

/-- **$\mathrm{WFR}_\delta$-density of finitely supported measures (`lem:wfr-finset-density`)**:
on any second-countable Borel pseudometric space (without requiring compactness), every finite
Borel measure can be approximated arbitrarily closely in `wfrDist δ` (`0 < δ`) by a finite
nonnegative combination of Dirac masses. -/
theorem exists_finset_dirac_wfrDist_lt_of_secondCountable {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} (hδ : 0 < δ) (μ : Measure N) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (u : Fin n → N),
      (∀ i, 0 ≤ a i) ∧
      wfrDist δ μ (∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (u i)) < ε := by
  by_cases hN : IsEmpty N
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    have hμ0 : μ = 0 := Measure.ext fun s _ ↦ by
      rw [Set.eq_empty_of_isEmpty s, measure_empty, FunLike.coe_zero, Pi.zero_apply]
    simpa [hμ0, wfrDist_self] using hε
  · rw [not_isEmpty_iff] at hN
    let r : ℝ := ε / (2 * Real.sqrt (μ.real univ) + 1)
    have hr : 0 < r := by positivity [Real.sqrt_nonneg (μ.real univ)]
    obtain ⟨n, y, hcompl_lt⟩ := exists_finset_ball_union_measureReal_compl_lt μ hr
      (by positivity : 0 < ε ^ 2 / (8 * δ ^ 2 + 1))
    let U : Set N := ⋃ i : Fin n, Metric.ball (y i) r
    have hUm : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
    obtain ⟨T, a, hT_meas, ha, hT_dist, hmap_eq⟩ := exists_measurable_proj_ball_union μ y
    refine ⟨n, a, y, ha, ?_⟩
    rw [← hmap_eq]
    have hw_le := wfrDist_map_restrict_le_of_dist_lt hδ μ hUm hT_meas hT_dist
    have hR_lt : 4 * δ ^ 2 * μ.real Uᶜ < ε ^ 2 / 2 := by
      calc 4 * δ ^ 2 * μ.real Uᶜ
          ≤ 4 * δ ^ 2 * (ε ^ 2 / (8 * δ ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hcompl_lt.le (by positivity)
        _ < ε ^ 2 / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
            nlinarith [sq_pos_of_pos hε]
    have hr_sq : r ^ 2 * μ.real U < ε ^ 2 / 2 := by
      have hU_le : μ.real U ≤ μ.real univ := measureReal_mono (subset_univ U)
      have hmul : r * Real.sqrt (μ.real univ) < ε / 2 := by
        dsimp only [r]
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [Real.sqrt_nonneg (μ.real univ)]
      have hsq : r ^ 2 * μ.real univ < ε ^ 2 / 4 := by
        calc r ^ 2 * μ.real univ = (r * Real.sqrt (μ.real univ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
          _ < (ε / 2) ^ 2 := pow_lt_pow_left₀ hmul (by positivity) two_ne_zero
          _ = ε ^ 2 / 4 := by ring
      calc r ^ 2 * μ.real U ≤ r ^ 2 * μ.real univ :=
            mul_le_mul_of_nonneg_left hU_le (sq_nonneg r)
        _ < ε ^ 2 / 4 := hsq
        _ < ε ^ 2 / 2 := by linarith [sq_pos_of_pos hε]
    refine hw_le.trans_lt ?_
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

end FinsetDiracDensity

end MeasureTheory

namespace Manifold

section PushforwardSurjectivity

private lemma nonempty_intrinsic_interior
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    (I.interior M).Nonempty := by
  let m := TauCeti.riemannianVolume I M
  have hpos : 0 < m Set.univ := isOpen_univ.measure_pos m Set.univ_nonempty
  have hbnd : m (I.boundary M) = 0 := TauCeti.riemannianVolume_boundary_eq_zero
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have huniv : (Set.univ : Set M) = I.boundary M := by
    ext x; simp only [mem_univ, true_iff]
    by_contra hnb
    have hxi : x ∈ I.interior M := by
      rw [← ModelWithCorners.compl_boundary]; exact hnb
    rw [hemp] at hxi; exact hxi
  rw [huniv, hbnd] at hpos
  exact hpos.false

/-- **Finitely supported pushforward realization (`thm:cone_iso`, part (b))**:
on any nonempty manifold with corners of dimension $\ge 2$, every finite nonnegative combination
of Dirac masses on `N` is realized as `conePushforwardMeasure q u₀` for some finite-step
`q : ConeL2 (TauCeti.riemannianVolume I M)`. -/
theorem exists_coneL2_conePushforwardMeasure_eq_of_finset_dirac
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 < Module.rank ℝ E)
    [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]
    {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (u : Fin k → N) (u₀ : N) :
    ∃ q : ConeL2 (N := N) (TauCeti.riemannianVolume I M),
      conePushforwardMeasure q u₀ =
        ∑ i : Fin k, ENNReal.ofReal (a i) • Measure.dirac (u i) := by
  classical
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hdim)
  let m := TauCeti.riemannianVolume I M
  let s : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < a i
  by_cases hs : s = ∅
  · refine ⟨ConeL2.constVertex m, ?_⟩
    rw [conePushforwardMeasure_constVertex]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hi : i ∉ s := hs ▸ Finset.notMem_empty i
    have ha0 : a i ≤ 0 := not_lt.1 fun hp ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hp⟩)
    simp [le_antisymm ha0 (ha i)]
  · obtain ⟨x₀, hx₀⟩ := nonempty_intrinsic_interior (I := I) (M := M)
    let e : Fin s.card ≃ s := s.equivFin.symm
    obtain ⟨c, r, hr, hball_t, _, hball_disj⟩ :=
      TauCeti.exists_pairwise_disjoint_chartBalls_in_interior
        isOpen_univ (mem_univ x₀) hx₀ s.card
    let U : Fin s.card → Set M := fun i ↦ (extChartAt I x₀).symm '' Metric.ball (c i) r
    have hUo (i : Fin s.card) : IsOpen (U i) := by
      have hbt : Metric.ball (c i) r ⊆ (extChartAt I x₀).target :=
        Metric.ball_subset_closedBall.trans ((hball_t i).trans interior_subset)
      have heq :
          U i = (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' Metric.ball (c i) r := by
        ext x; constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(extChartAt I x₀).map_target (hbt hp), by
            rwa [mem_preimage, (extChartAt I x₀).right_inv (hbt hp)]⟩
        · rintro ⟨hxs, hxp⟩
          exact ⟨extChartAt I x₀ x, hxp, (extChartAt I x₀).left_inv hxs⟩
      rw [heq]
      exact (continuousOn_extChartAt x₀).isOpen_inter_preimage
        (isOpen_extChartAt_source x₀) Metric.isOpen_ball
    have hUm (i : Fin s.card) : MeasurableSet (U i) := (hUo i).measurableSet
    have hUd : Pairwise (Disjoint on U) := fun i j hij ↦ by
      refine disjoint_left.2 fun x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ ↦ ?_
      have hpt : p ∈ (extChartAt I x₀).target :=
        interior_subset ((hball_t i) (Metric.ball_subset_closedBall hp))
      have hqt : q ∈ (extChartAt I x₀).target :=
        interior_subset ((hball_t j) (Metric.ball_subset_closedBall hq))
      have hpq : p = q := by
        have h := congrArg (extChartAt I x₀) (hpx.trans hqx.symm)
        rwa [(extChartAt I x₀).right_inv hpt, (extChartAt I x₀).right_inv hqt] at h
      exact (hball_disj hij).notMem_of_mem_left
        (Metric.ball_subset_closedBall hp) (hpq ▸ Metric.ball_subset_closedBall hq)
    have hUfin (i : Fin s.card) : m (U i) < ⊤ := by
      have hcp : IsCompact ((extChartAt I x₀).symm '' closedBall (c i) r) :=
        (isCompact_closedBall (c i) r).image_of_continuousOn
          ((continuousOn_extChartAt_symm x₀).mono ((hball_t i).trans interior_subset))
      exact (measure_mono (image_mono Metric.ball_subset_closedBall)).trans_lt hcp.measure_lt_top
    have hUpos (i : Fin s.card) : 0 < m.real (U i) := by
      have hne : (U i).Nonempty := ⟨(extChartAt I x₀).symm (c i), c i, mem_ball_self hr, rfl⟩
      exact ENNReal.toReal_pos ((hUo i).measure_pos m hne).ne' (hUfin i).ne
    let rad : Fin s.card → ℝ := fun i ↦ Real.sqrt (a (e i).1 / m.real (U i))
    have hrad (i : Fin s.card) : 0 < rad i :=
      Real.sqrt_pos.2 (div_pos (Finset.mem_filter.1 (e i).2).2 (hUpos i))
    let q := coneStep m U hUm hUd hUfin (fun i ↦ u (e i).1) rad hrad
    refine ⟨q, ?_⟩
    rw [conePushforwardMeasure_coneStep]
    have hterm (i : Fin s.card) : rad i ^ 2 * m.real (U i) = a (e i).1 := by
      rw [Real.sq_sqrt (div_nonneg (Finset.mem_filter.1 (e i).2).2.le (hUpos i).le),
        div_mul_cancel₀ _ (hUpos i).ne']
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]]
    rw [e.sum_comp (fun x : s ↦ ENNReal.ofReal (a x.1) • Measure.dirac (u x.1)),
      Finset.sum_coe_sort s (fun i ↦ ENNReal.ofReal (a i) • Measure.dirac (u i))]
    exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ by
      have ha0 : a i ≤ 0 :=
        not_lt.1 fun hp ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hp⟩)
      simp [le_antisymm ha0 (ha i), ENNReal.ofReal_zero]

/-- **Global surjectivity of the cone pushforward (`thm:cone_iso`, part (b))**:
when $M$ is connected of dimension $\ge 2$ and $(N, d_N)$ is a complete second-countable metric
space, for every finite Borel measure $\mu \in \mathcal{M}(N)$ there exists
$q \in L^2(M, \mathcal{C}(N); \mu_M)$ with $\mu_q = \mu$. -/
theorem exists_coneL2_conePushforwardMeasure_eq
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι)
    [MetricSpace N] [CompleteSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N]
    (μ : Measure N) [IsFiniteMeasure μ] (u₀ : N) :
    ∃ q : ConeL2 (N := N) (TauCeti.riemannianVolume I M),
      conePushforwardMeasure q u₀ = μ := by
  let m := TauCeti.riemannianVolume I M
  have hδ : (0 : ℝ) < 1 := zero_lt_one
  have hex_seq : ∀ k : ℕ, ∃ q : ConeL2 (N := N) m,
      wfrDist 1 μ (conePushforwardMeasure q u₀) < (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    obtain ⟨n, a, u, ha, hwfr⟩ := exists_finset_dirac_wfrDist_lt_of_secondCountable hδ μ
      (by positivity : (0 : ℝ) < (1 / 2) ^ (k + 2))
    obtain ⟨q, hq⟩ :=
      exists_coneL2_conePushforwardMeasure_eq_of_finset_dirac (E := E) (I := I) (M := M)
        hdim a ha u u₀
    exact ⟨q, hq ▸ hwfr⟩
  let q_seq : ℕ → ConeL2 (N := N) m := fun k ↦ (hex_seq k).choose
  have hq_dist (k : ℕ) :
      wfrDist 1 μ (conePushforwardMeasure (q_seq k) u₀) < (1 / 2 : ℝ) ^ (k + 2) :=
    (hex_seq k).choose_spec
  have hstep_wfr (k : ℕ) :
      wfrDist 1 (conePushforwardMeasure (q_seq k) u₀)
        (conePushforwardMeasure (q_seq (k + 1)) u₀) < (1 / 2 : ℝ) ^ (k + 1) := by
    have htri := wfrDist_triangle hδ (conePushforwardMeasure (q_seq k) u₀) μ
      (conePushforwardMeasure (q_seq (k + 1)) u₀)
    rw [wfrDist_comm 1 (conePushforwardMeasure (q_seq k) u₀) μ] at htri
    have h1 := hq_dist k
    have h2 := hq_dist (k + 1)
    have hgeom :
        (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1 + 2) < (1 / 2 : ℝ) ^ (k + 1) := by
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      linarith [show (1 / 2 : ℝ) ^ (k + 2) = (1 / 4) * (1 / 2 : ℝ) ^ k by ring,
        show (1 / 2 : ℝ) ^ (k + 1 + 2) = (1 / 8) * (1 / 2 : ℝ) ^ k by ring,
        show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2 : ℝ) ^ k by ring]
    linarith
  have hnext : ∀ (q_prev : ConeL2 (N := N) m) (k : ℕ),
      conePushforwardMeasure q_prev u₀ = conePushforwardMeasure (q_seq k) u₀ →
      ∃ q_next : ConeL2 (N := N) m,
        conePushforwardMeasure q_next u₀ = conePushforwardMeasure (q_seq (k + 1)) u₀ ∧
        coneL2Dist 1 q_prev q_next < (1 / 2 : ℝ) ^ k := by
    intro q_prev k hprev
    have htol : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    obtain ⟨Φ, hΦo, hlt⟩ :=
      exists_diffeomorph_coneL2Dist_coneAct_lt hdim o hδ q_prev (q_seq (k + 1)) u₀ htol
    let γ := OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo
    refine ⟨coneAct (q_seq (k + 1)) γ, conePushforwardMeasure_coneAct _ γ u₀, ?_⟩
    rw [hprev] at hlt
    have heq2 : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by ring
    linarith [hstep_wfr k]
  let qStar : ∀ k : ℕ, { q : ConeL2 (N := N) m //
      conePushforwardMeasure q u₀ = conePushforwardMeasure (q_seq k) u₀ } :=
    Nat.rec (motive := fun k ↦ { q : ConeL2 (N := N) m //
        conePushforwardMeasure q u₀ = conePushforwardMeasure (q_seq k) u₀ })
      ⟨q_seq 0, rfl⟩
      fun k prev ↦ ⟨(hnext prev.1 k prev.2).choose, (hnext prev.1 k prev.2).choose_spec.1⟩
  have hqStar_step (k : ℕ) :
      coneL2Dist 1 (qStar k).1 (qStar (k + 1)).1 < (1 / 2 : ℝ) ^ k :=
    (hnext (qStar k).1 k (qStar k).2).choose_spec.2
  have hsum : Summable (fun k ↦ coneL2Dist 1 (qStar k).1 (qStar (k + 1)).1) :=
    Summable.of_nonneg_of_le (fun _ ↦ coneL2Dist_nonneg _ _ _)
      (fun k ↦ (hqStar_step k).le) summable_geometric_two
  obtain ⟨q, hq_tend⟩ := exists_tendsto_coneL2Dist_of_summable hδ hsum
  refine ⟨q, ?_⟩
  rw [← wfrDist_eq_zero_iff hδ]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (wfrDist_nonneg _ _ _)
  rw [zero_add]
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hq_tend (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    (ε / 2) (half_pos hε)
  let k := max K₁ K₂
  have hk₁ : coneL2Dist 1 (qStar k).1 q < ε / 2 := by
    have h := hK₁ k (le_max_left K₁ K₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (coneL2Dist_nonneg _ _ _)] at h
  have hk₂ : (1 / 2 : ℝ) ^ (k + 2) < ε / 2 := by
    have h := hK₂ (k + 2) ((le_max_right K₁ K₂).trans (Nat.le_add_right k 2))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hw₁ : wfrDist 1 (conePushforwardMeasure q u₀) (conePushforwardMeasure (q_seq k) u₀) <
      ε / 2 := by
    rw [← (qStar k).2, wfrDist_comm]
    exact (wfrDist_conePushforwardMeasure_le_coneL2Dist hδ (qStar k).1 q u₀).trans_lt hk₁
  have hw₂ : wfrDist 1 (conePushforwardMeasure (q_seq k) u₀) μ < ε / 2 := by
    rw [wfrDist_comm]; exact (hq_dist k).trans hk₂
  have htri := wfrDist_triangle hδ (conePushforwardMeasure q u₀)
    (conePushforwardMeasure (q_seq k) u₀) μ
  linarith

end PushforwardSurjectivity

section Witnesses

/-- Non-vacuity witness on $M = \mathbb{R}^2$: realizing the Dirac mass `2 • δ₃` as a
pushforward measure `conePushforwardMeasure q 0` for `q : ConeL2`. -/
theorem exists_finset_dirac_realization_witness :
    let _ : RiemannianBundle
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      ⟨(riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω)
    ∃ q : ConeL2 (N := ℝ) (TauCeti.riemannianVolume
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      conePushforwardMeasure q 0 = ENNReal.ofReal 2 • Measure.dirac (3 : ℝ) ∧
        (conePushforwardMeasure q 0).real Set.univ = 2 := by
  intro _ _
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank (R := ℝ), finrank_euclideanSpace_fin]; norm_num
  obtain ⟨q, hq⟩ := exists_coneL2_conePushforwardMeasure_eq_of_finset_dirac
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) hdim
    (k := 1) ![2] (fun _ ↦ by norm_num) ![3] (0 : ℝ)
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hq
  refine ⟨q, hq, ?_⟩
  rw [hq, Measure.real, smul_apply, Measure.dirac_apply_of_mem (mem_univ 3), smul_eq_mul,
    mul_one, ENNReal.toReal_ofReal (by norm_num)]

/-- Non-vacuity witness for global orbit isometry and pushforward surjectivity on
$M = \mathbb{R}^2$ and $N = \mathbb{R}$. -/
theorem exists_coneIso_realization_witness :
    let _ : RiemannianBundle
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      ⟨(riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω)
    let o₂ : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
      TauCeti.Manifold.Orientation.model
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)
    ∃ q₁ q₂ : ConeL2 (N := ℝ) (TauCeti.riemannianVolume
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      conePushforwardMeasure q₁ 0 = Measure.dirac (0 : ℝ) ∧
        conePushforwardMeasure q₂ 0 = 0 ∧
        (⨅ γ : OrientedBiLipDiffeo o₂, coneL2Dist 1 q₁ (coneAct q₂ γ)) = 2 := by
  intro _ _ o₂
  let m := TauCeti.riemannianVolume
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank (R := ℝ), finrank_euclideanSpace_fin]; norm_num
  obtain ⟨q₁, hq₁⟩ := exists_coneL2_conePushforwardMeasure_eq hdim o₂
    (Measure.dirac (0 : ℝ)) (0 : ℝ)
  let q₂ : ConeL2 (N := ℝ) m := ConeL2.constVertex m
  have hq₂ : conePushforwardMeasure q₂ 0 = 0 := conePushforwardMeasure_constVertex m 0
  refine ⟨q₁, q₂, hq₁, hq₂, ?_⟩
  rw [iInf_coneL2Dist_coneAct_eq_wfrDist hdim o₂ zero_lt_one q₁ q₂ 0, hq₁, hq₂,
    wfrDist_zero_right, abs_of_pos zero_lt_one]
  simp [Measure.real]

end Witnesses

end Manifold

end
