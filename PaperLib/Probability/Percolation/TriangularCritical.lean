module

public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Probability.Percolation.GraphPercolation

import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PivotalRusso
import PaperLib.Probability.SpinGlassConformalKPZ.TriangularArm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Kesten's Critical Probability Theorem for Site Percolation on the Triangular Lattice

Proves $p_c^{\mathrm{site}}(\mathbb{T}, v) = 1 / 2$ on `SimpleGraph.triangularLatticeGraph`
under standard Lean axioms, combining site-percolation Duminil-Copin–Tassion (2016) sharpness
with triangular RSW self-duality and multiscale arm decay.

## Main declarations

- `SimpleGraph.triangularExtBoundary`, `SimpleGraph.triangularSiteInduceBoundaryEvent`,
  `SimpleGraph.triangularSiteDctPhi`, `SimpleGraph.triangularReachOutsideEvent`.
- `SimpleGraph.siteMeasure_real_triangularReachOutside_le_dctPhi_pow`,
  `SimpleGraph.triangularLatticeGraph_siteTheta_eq_zero_of_lt_sixth`.
- `SimpleGraph.half_div_le_siteMeasure_real_triangularReachOutside`,
  `SimpleGraph.one_le_triangularSiteDctPhi_half`.
- `SimpleGraph.triBallCrossEvent`, `SimpleGraph.triBoundaryCluster`,
  `SimpleGraph.triBallDisconnectedSet`,
  `SimpleGraph.two_mul_sub_one_le_siteTheta_triangularLatticeGraph`,
  `SimpleGraph.siteTheta_triangularLatticeGraph_pos_of_half_lt`.
- `SimpleGraph.triangularLatticeGraph_siteTheta_half`,
  `SimpleGraph.triangularLatticeGraph_siteCritProb_eq_half`,
  `SimpleGraph.triangularLatticeGraph_siteTheta_pos_iff`,
  `SimpleGraph.siteMeasure_real_siteGlobalInfEvent_triangularLatticeGraph_eq_zero_of_le_half`,
  `SimpleGraph.siteMeasure_real_siteGlobalInfEvent_triangularLatticeGraph_eq_one_of_half_lt`.
-/

@[expose] public section

namespace SimpleGraph

open Combinatorics.Grid MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Exterior boundary, induced boundary event, and site-DCT functional -/

section SiteDctDefinitions

/-- Exterior vertex boundary $\partial_{\mathrm{ext}} S$: vertices $y \notin S$ adjacent to some
$x \in S$ in `SimpleGraph.triangularLatticeGraph`. -/
def triangularExtBoundary (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S.biUnion triangularNeighbors).filter (· ∉ S)

/-- Definitional expansion of `triangularExtBoundary`. -/
theorem triangularExtBoundary_def (S : Finset (ℤ × ℤ)) :
    triangularExtBoundary S = (S.biUnion triangularNeighbors).filter (· ∉ S) := rfl

/-- Membership characterization of `triangularExtBoundary S`. -/
@[simp, grind =] theorem mem_triangularExtBoundary {S : Finset (ℤ × ℤ)} {y : ℤ × ℤ} :
    y ∈ triangularExtBoundary S ↔ y ∉ S ∧ ∃ x ∈ S, triangularLatticeGraph.Adj x y := by
  simp only [triangularExtBoundary_def, Finset.mem_filter, Finset.mem_biUnion,
    mem_triangularNeighbors]; exact and_comm

/-- The exterior boundary of `{0}` equals `triangularNeighbors 0`. -/
@[simp] theorem triangularExtBoundary_singleton_zero :
    triangularExtBoundary {(0 : ℤ × ℤ)} = triangularNeighbors 0 := by
  ext y; simp only [mem_triangularExtBoundary, Finset.mem_singleton, exists_eq_left,
    mem_triangularNeighbors, and_iff_right_iff_imp]
  rintro hadj rfl; exact triangularLatticeGraph.loopless.irrefl 0 hadj

/-- Event that $0$ is connected within $S$ by open sites to some $x \in S$ adjacent to $y$. -/
def triangularSiteInduceBoundaryEvent (S : Finset (ℤ × ℤ)) (y : ℤ × ℤ) : Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ x ∈ S, triangularLatticeGraph.Adj x y ∧
    ∃ w : triangularLatticeGraph.Walk 0 x, ∀ z ∈ w.support, z ∈ S ∧ σ z = true}

/-- Definitional expansion of `triangularSiteInduceBoundaryEvent`. -/
theorem triangularSiteInduceBoundaryEvent_def (S : Finset (ℤ × ℤ)) (y : ℤ × ℤ) :
    triangularSiteInduceBoundaryEvent S y = {σ | ∃ x ∈ S, triangularLatticeGraph.Adj x y ∧
      ∃ w : triangularLatticeGraph.Walk 0 x, ∀ z ∈ w.support, z ∈ S ∧ σ z = true} := rfl

/-- Membership characterization of `triangularSiteInduceBoundaryEvent S y`. -/
@[simp, grind =] theorem mem_triangularSiteInduceBoundaryEvent {S : Finset (ℤ × ℤ)} {y : ℤ × ℤ}
    {σ : (ℤ × ℤ) → Bool} : σ ∈ triangularSiteInduceBoundaryEvent S y ↔
      ∃ x ∈ S, triangularLatticeGraph.Adj x y ∧
        ∃ w : triangularLatticeGraph.Walk 0 x, ∀ z ∈ w.support, z ∈ S ∧ σ z = true := Iff.rfl

/-- `triangularSiteInduceBoundaryEvent S y` is an upper-set event. -/
theorem isUpperSet_triangularSiteInduceBoundaryEvent (S : Finset (ℤ × ℤ)) (y : ℤ × ℤ) :
    IsUpperSet (triangularSiteInduceBoundaryEvent S y) :=
  fun _ _ hle ⟨x, hx, hadj, w, hw⟩ ↦
    ⟨x, hx, hadj, w, fun z hz ↦ ⟨(hw z hz).1, Bool.eq_true_of_true_le ((hw z hz).2 ▸ hle z)⟩⟩

/-- On `{0}` and $y \in \mathrm{triangularNeighbors}(0)$, `triangularSiteInduceBoundaryEvent`
reduces to $\{\sigma \mid \sigma(0) = \mathrm{true}\}$. -/
theorem triangularSiteInduceBoundaryEvent_singleton_zero {y : ℤ × ℤ}
    (hy : y ∈ triangularNeighbors 0) :
    triangularSiteInduceBoundaryEvent {(0 : ℤ × ℤ)} y = {σ | σ 0 = true} := by
  ext σ; simp only [mem_triangularSiteInduceBoundaryEvent, Finset.mem_singleton, exists_eq_left,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, w, hw⟩ ↦ (hw 0 w.start_mem_support).2, fun h0 ↦
    ⟨mem_triangularNeighbors.mp hy, Walk.nil, fun z hz ↦ by
      rw [List.mem_singleton.mp hz]; exact ⟨rfl, h0⟩⟩⟩

private lemma measurableSet_comap_of_dependsOnlyOn {T : Finset (ℤ × ℤ)} {U : Set (ℤ × ℤ)}
    (hTU : (T : Set (ℤ × ℤ)) ⊆ U) {E : Set ((ℤ × ℤ) → Bool)}
    (hdep : ∀ σ₁ σ₂ : (ℤ × ℤ) → Bool, (∀ z ∈ T, σ₁ z = σ₂ z) → (σ₁ ∈ E ↔ σ₂ ∈ E)) :
    MeasurableSet[MeasurableSpace.comap U.domRestrict MeasurableSpace.pi] E := by
  classical
  let extT : (↥(T : Set (ℤ × ℤ)) → Bool) → ((ℤ × ℤ) → Bool) :=
    fun η z ↦ if hz : z ∈ T then η ⟨z, hz⟩ else false
  let proj : (U → Bool) → (↥(T : Set (ℤ × ℤ)) → Bool) := fun η z ↦ η ⟨z.1, hTU z.2⟩
  have hpre : E = (proj ∘ U.domRestrict) ⁻¹' (extT ⁻¹' E) := by
    ext σ; exact hdep σ (extT (proj (U.domRestrict σ))) fun z hz ↦ by simp [extT, proj, hz]
  have hm_top : MeasurableSet (extT ⁻¹' E) := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hm_proj : Measurable proj :=
    Measurable.of_eval fun z : ↥(T : Set (ℤ × ℤ)) ↦ measurable_pi_apply (⟨z.1, hTU z.2⟩ : U)
  rw [hpre]; exact hm_top.preimage (hm_proj.comp (Measurable.of_comap_le le_rfl))

private lemma measurableSet_of_comap {U : Set (ℤ × ℤ)} {E : Set ((ℤ × ℤ) → Bool)}
    (hE : MeasurableSet[MeasurableSpace.comap U.domRestrict MeasurableSpace.pi] E) :
    MeasurableSet E := (Measurable.of_eval fun z : U ↦ measurable_pi_apply z.1).comap_le _ hE

/-- `triangularSiteInduceBoundaryEvent S y` is measurable on $S$. -/
theorem measurableSet_comap_triangularSiteInduceBoundaryEvent (S : Finset (ℤ × ℤ)) (y : ℤ × ℤ) :
    MeasurableSet[MeasurableSpace.comap (S : Set (ℤ × ℤ)).domRestrict MeasurableSpace.pi]
      (triangularSiteInduceBoundaryEvent S y) :=
  measurableSet_comap_of_dependsOnlyOn Set.Subset.rfl fun _ _ heq ↦ by
    simp only [mem_triangularSiteInduceBoundaryEvent]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_congr fun _ ↦ forall₂_congr fun z _ ↦ and_congr_right fun hzS ↦ by rw [heq z hzS]

/-- `triangularSiteInduceBoundaryEvent S y` is measurable in the product $\sigma$-algebra. -/
theorem measurableSet_triangularSiteInduceBoundaryEvent (S : Finset (ℤ × ℤ)) (y : ℤ × ℤ) :
    MeasurableSet (triangularSiteInduceBoundaryEvent S y) :=
  measurableSet_of_comap (measurableSet_comap_triangularSiteInduceBoundaryEvent S y)

/-- Site-percolation Duminil-Copin–Tassion functional $\varphi_p^{\mathrm{site}}(S)$. -/
noncomputable def triangularSiteDctPhi (p : unitInterval) (S : Finset (ℤ × ℤ)) : ℝ :=
  ∑ y ∈ triangularExtBoundary S,
    (triangularLatticeGraph.siteMeasure p).real (triangularSiteInduceBoundaryEvent S y)

/-- Definitional expansion of `triangularSiteDctPhi`. -/
theorem triangularSiteDctPhi_def (p : unitInterval) (S : Finset (ℤ × ℤ)) :
    triangularSiteDctPhi p S = ∑ y ∈ triangularExtBoundary S,
      (triangularLatticeGraph.siteMeasure p).real (triangularSiteInduceBoundaryEvent S y) := rfl

/-- `triangularSiteDctPhi p S` is nonnegative. -/
theorem triangularSiteDctPhi_nonneg (p : unitInterval) (S : Finset (ℤ × ℤ)) :
    0 ≤ triangularSiteDctPhi p S := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- `triangularSiteDctPhi · S` is monotone in $p \in [0, 1]$. -/
theorem triangularSiteDctPhi_mono (S : Finset (ℤ × ℤ)) {p q : unitInterval} (hpq : p ≤ q) :
    triangularSiteDctPhi p S ≤ triangularSiteDctPhi q S :=
  Finset.sum_le_sum fun y _ ↦ bernoulliHomMeasure_real_mono_of_isUpperSet hpq
    (isUpperSet_triangularSiteInduceBoundaryEvent S y)
    (measurableSet_triangularSiteInduceBoundaryEvent S y)

/-- Exact singleton evaluation $\varphi_p^{\mathrm{site}}(\{0\}) = 6p$. -/
@[simp] theorem triangularSiteDctPhi_singleton_zero (p : unitInterval) :
    triangularSiteDctPhi p {(0 : ℤ × ℤ)} = 6 * (p : ℝ) := by
  rw [triangularSiteDctPhi_def, triangularExtBoundary_singleton_zero]
  have hterm : ∀ y ∈ triangularNeighbors 0, (triangularLatticeGraph.siteMeasure p).real
      (triangularSiteInduceBoundaryEvent {(0 : ℤ × ℤ)} y) = (p : ℝ) := fun y hy ↦ by
    rw [triangularSiteInduceBoundaryEvent_singleton_zero hy, siteMeasure_def,
      bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_triangularNeighbors, nsmul_eq_mul]
  norm_num

end SiteDctDefinitions

/-! ### Subcritical site-DCT exponential decay -/

section SubcriticalSiteDctDecay

/-- Event that the open site cluster of $0$ reaches some vertex at distance at least $L$. -/
def triangularReachOutsideEvent (L : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ v : ℤ × ℤ, L ≤ triangularDist 0 v ∧ v ∈ triangularLatticeGraph.siteCluster σ 0}

/-- Definitional expansion of `triangularReachOutsideEvent`. -/
theorem triangularReachOutsideEvent_def (L : ℕ) : triangularReachOutsideEvent L =
    {σ | ∃ v : ℤ × ℤ, L ≤ triangularDist 0 v ∧ v ∈ triangularLatticeGraph.siteCluster σ 0} := rfl

/-- Membership characterization of `triangularReachOutsideEvent L`. -/
@[simp, grind =] theorem mem_triangularReachOutsideEvent {L : ℕ} {σ : (ℤ × ℤ) → Bool} :
    σ ∈ triangularReachOutsideEvent L ↔
      ∃ v : ℤ × ℤ, L ≤ triangularDist 0 v ∧ v ∈ triangularLatticeGraph.siteCluster σ 0 := Iff.rfl

/-- At radius $0$, `triangularReachOutsideEvent 0` reduces to $\{\sigma \mid \sigma(0) =
\mathrm{true}\}$. -/
@[simp] theorem triangularReachOutsideEvent_zero :
    triangularReachOutsideEvent 0 = {σ : (ℤ × ℤ) → Bool | σ 0 = true} := by
  ext σ; simp only [mem_triangularReachOutsideEvent, Nat.zero_le, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hv⟩ ↦ hv.1, fun h0 ↦ ⟨0, h0, Reachable.refl 0⟩⟩

/-- `triangularReachOutsideEvent L` is an upper set. -/
theorem isUpperSet_triangularReachOutsideEvent (L : ℕ) :
    IsUpperSet (triangularReachOutsideEvent L) :=
  fun _ _ hle ⟨v, hv, hcl⟩ ↦ ⟨v, hv, triangularLatticeGraph.siteCluster_mono 0 hle hcl⟩

/-- `triangularReachOutsideEvent L` is measurable. -/
theorem measurableSet_triangularReachOutsideEvent (L : ℕ) :
    MeasurableSet (triangularReachOutsideEvent L) := by
  rw [show triangularReachOutsideEvent L =
      ⋃ (v : ℤ × ℤ) (_ : L ≤ triangularDist 0 v), triangularLatticeGraph.siteConnEvent 0 v by
    ext σ; simp only [mem_triangularReachOutsideEvent, Set.mem_iUnion, mem_siteConnEvent,
      mem_siteCluster, exists_prop]]
  exact .iUnion fun v ↦ .iUnion fun _ ↦ triangularLatticeGraph.measurableSet_siteConnEvent 0 v

private lemma exists_first_exit_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S →
      ∃ (x : S) (y : (Sᶜ : Set V)) (hxy : G.Adj x.1 y.1) (p₁ : G.Walk u x.1) (p₂ : G.Walk y.1 v),
        (∀ z ∈ p₁.support, z ∈ S) ∧ p = p₁.append (Walk.cons hxy p₂)
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h q, hu, hv => by
    by_cases hw : w ∈ S
    · obtain ⟨x, y, hxy, q₁, p₂, hq₁S, rfl⟩ := exists_first_exit_walk q hw hv
      refine ⟨x, y, hxy, Walk.cons h q₁, p₂, fun z hz ↦ ?_, rfl⟩
      rcases List.mem_cons.mp (Walk.support_cons h q₁ ▸ hz) with rfl | hz'
      exacts [hu, hq₁S z hz']
    · exact ⟨⟨u, hu⟩, ⟨w, hw⟩, h, Walk.nil, q, fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu, rfl⟩

private noncomputable def siteClusterIn (S : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool) :
    Finset (ℤ × ℤ) := @Finset.filter (ℤ × ℤ) (fun x ↦ ∃ w : triangularLatticeGraph.Walk 0 x,
  ∀ z ∈ w.support, z ∈ S ∧ σ z = true) (Classical.decPred _) S

private lemma mem_siteClusterIn {S : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} {x : ℤ × ℤ} :
    x ∈ siteClusterIn S σ ↔ x ∈ S ∧ ∃ w : triangularLatticeGraph.Walk 0 x,
      ∀ z ∈ w.support, z ∈ S ∧ σ z = true := by simp only [siteClusterIn, Finset.mem_filter]

private noncomputable def siteClusterClosure (S C : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  C ∪ @Finset.filter (ℤ × ℤ) (fun z ↦ ∃ u ∈ C, triangularLatticeGraph.Adj u z)
    (Classical.decPred _) S

private lemma mem_siteClusterClosure {S C : Finset (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ siteClusterClosure S C ↔ z ∈ C ∨ (z ∈ S ∧ ∃ u ∈ C, triangularLatticeGraph.Adj u z) := by
  simp only [siteClusterClosure, Finset.mem_union, Finset.mem_filter]

private lemma siteClusterIn_closed_compl {S : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool}
    {z : ℤ × ℤ} (hz : z ∈ siteClusterClosure S (siteClusterIn S σ) \ siteClusterIn S σ) :
    σ z = false := by
  rcases Finset.mem_sdiff.mp hz with ⟨hzCl, hzC⟩
  rcases mem_siteClusterClosure.mp hzCl with hzC' | ⟨hzS, u, huC, hadj⟩
  · exact False.elim (hzC hzC')
  · cases hσz : σ z
    · rfl
    · obtain ⟨_, w, hw⟩ := mem_siteClusterIn.mp huC
      refine False.elim (hzC (mem_siteClusterIn.mpr
        ⟨hzS, w.append (.cons hadj .nil), fun a ha ↦ ?_⟩))
      rw [Walk.support_append] at ha; rcases List.mem_append.mp ha with h1 | h2
      · exact hw a h1
      · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
        rw [h2]; exact ⟨hzS, hσz⟩

private lemma measurableSet_comap_siteClusterIn_eq {S C : Finset (ℤ × ℤ)}
    (hCS : C ⊆ S) (h0C : (0 : ℤ × ℤ) ∈ C) :
    MeasurableSet[MeasurableSpace.comap
        (siteClusterClosure S C : Set (ℤ × ℤ)).domRestrict MeasurableSpace.pi]
      {σ : (ℤ × ℤ) → Bool | siteClusterIn S σ = C} := by
  refine measurableSet_comap_of_dependsOnlyOn Set.Subset.rfl fun σ₁ σ₂ heq ↦ ?_
  have hdir : ∀ {τ₁ τ₂ : (ℤ × ℤ) → Bool}, (∀ z ∈ siteClusterClosure S C, τ₁ z = τ₂ z) →
      siteClusterIn S τ₁ = C → siteClusterIn S τ₂ = C := fun {τ₁ τ₂} hAg hEq ↦ by
    ext x; rw [mem_siteClusterIn]; refine ⟨fun ⟨hxS, w, hw⟩ ↦ ?_, fun hxC ↦ ?_⟩
    · by_contra hxNotC
      obtain ⟨⟨u, huC⟩, ⟨z, hzNotC⟩, hadj, _, _, _, hw_eq⟩ := exists_first_exit_walk w h0C hxNotC
      dsimp only at huC hzNotC hadj hw_eq
      have hz_supp : z ∈ w.support := by
        rw [hw_eq, Walk.support_append]; exact List.mem_append_right _ (by simp)
      have hzCl : z ∈ siteClusterClosure S C :=
        mem_siteClusterClosure.mpr (Or.inr ⟨(hw z hz_supp).1, u, huC, hadj⟩)
      have hfalse := siteClusterIn_closed_compl (S := S) (σ := τ₁)
        (Finset.mem_sdiff.mpr ⟨hEq.symm ▸ hzCl, hEq.symm ▸ hzNotC⟩)
      exact Bool.false_ne_true (hfalse.symm.trans ((hAg z hzCl).trans (hw z hz_supp).2))
    · obtain ⟨_, w, hw⟩ := mem_siteClusterIn.mp (hEq.symm ▸ hxC)
      refine ⟨hCS hxC, w, fun z hz ↦ ⟨(hw z hz).1, ?_⟩⟩
      have hzC : z ∈ C := by
        rw [← hEq]; exact mem_siteClusterIn.mpr ⟨(hw z hz).1, w.takeUntil z hz, fun a ha ↦
          hw a (w.support_takeUntil_subset_support hz ha)⟩
      rw [← hAg z (mem_siteClusterClosure.mpr (Or.inl hzC))]; exact (hw z hz).2
  exact ⟨hdir heq, hdir fun z hz ↦ (heq z hz).symm⟩

private def reachOutsideComplEvent (U : Set (ℤ × ℤ)) (R : ℕ) (y : ℤ × ℤ) :
    Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ v : ℤ × ℤ, R ≤ triangularDist y v ∧
    ∃ w : triangularLatticeGraph.Walk y v, ∀ z ∈ w.support, z ∉ U ∧ σ z = true}

private lemma reachable_induce_of_walk {V' : Set (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} :
    ∀ {a b : ℤ × ℤ} (w : triangularLatticeGraph.Walk a b) (ha : a ∈ V') (hb : b ∈ V'),
      (∀ z ∈ w.support, z ∈ V' ∧ σ z = true) →
      ((triangularLatticeGraph.induce V').siteOpenGraph (V'.domRestrict σ)).Reachable
        ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => Reachable.refl _
  | a, b, @Walk.cons _ _ _ c _ hadj q, ha, hb, h => by
    have hc : c ∈ V' := (h c (List.mem_cons_of_mem a q.start_mem_support)).1
    have hstep : ((triangularLatticeGraph.induce V').siteOpenGraph (V'.domRestrict σ)).Adj
        ⟨a, ha⟩ ⟨c, hc⟩ :=
      ⟨hadj, (h a (List.mem_cons_self ..)).2,
        (h c (List.mem_cons_of_mem a q.start_mem_support)).2⟩
    exact (Adj.reachable hstep).trans
      (reachable_induce_of_walk q hc hb fun z hz ↦ h z (List.mem_cons_of_mem a hz))

private lemma measurableSet_comap_compl_reachOutsideComplEvent (U : Set (ℤ × ℤ)) (R : ℕ)
    (y : ℤ × ℤ) :
    MeasurableSet[MeasurableSpace.comap (Uᶜ : Set (ℤ × ℤ)).domRestrict MeasurableSpace.pi]
      (reachOutsideComplEvent U R y) := by
  by_cases hy : y ∈ U
  · rw [show reachOutsideComplEvent U R y = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, w, hw⟩ ↦ (hw y w.start_mem_support).1 hy]
    exact @MeasurableSet.empty _
      (MeasurableSpace.comap (Uᶜ : Set (ℤ × ℤ)).domRestrict MeasurableSpace.pi)
  · have hpre : reachOutsideComplEvent U R y = (Uᶜ : Set (ℤ × ℤ)).domRestrict ⁻¹'
        ⋃ (v : (Uᶜ : Set (ℤ × ℤ))) (_ : R ≤ triangularDist y v.1),
          (triangularLatticeGraph.induce (Uᶜ : Set (ℤ × ℤ))).siteConnEvent ⟨y, hy⟩ v := by
      ext σ; simp only [Set.mem_preimage, Set.mem_iUnion, mem_siteConnEvent, Set.domRestrict_apply,
        reachOutsideComplEvent, Set.mem_ofPred_eq, Subtype.exists]
      refine ⟨fun ⟨v, hv, w, hw⟩ ↦ ⟨v, (hw v w.end_mem_support).1, hv,
          (hw y w.start_mem_support).2, reachable_induce_of_walk w hy _ hw⟩,
        fun ⟨v, hv, hR, hyσ, hreach⟩ ↦ ?_⟩
      obtain ⟨p, hp⟩ :=
        ((triangularLatticeGraph.induce (Uᶜ : Set (ℤ × ℤ))).mem_siteCluster_iff_exists_walk
          ((Uᶜ : Set (ℤ × ℤ)).domRestrict σ) ⟨y, hy⟩ ⟨v, hv⟩).mp ⟨hyσ, hreach⟩
      refine ⟨v, hR, p.map (Embedding.induce (Uᶜ : Set (ℤ × ℤ))).toHom, fun z hz ↦ ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Walk.support_map _ p ▸ hz); exact ⟨q.2, hp q hq⟩
    rw [hpre]
    have hm : MeasurableSet (⋃ (v : (Uᶜ : Set (ℤ × ℤ))) (_ : R ≤ triangularDist y v.1),
        (triangularLatticeGraph.induce (Uᶜ : Set (ℤ × ℤ))).siteConnEvent ⟨y, hy⟩ v) :=
      .iUnion fun v ↦ .iUnion fun _ ↦
        (triangularLatticeGraph.induce (Uᶜ : Set (ℤ × ℤ))).measurableSet_siteConnEvent ⟨y, hy⟩ v
    exact hm.preimage (Measurable.of_comap_le le_rfl)

private lemma siteMeasure_real_triangularReachOutsideFrom_eq (p : unitInterval) (R : ℕ)
    (y : ℤ × ℤ) : (triangularLatticeGraph.siteMeasure p).real
      {σ | ∃ v : ℤ × ℤ, R ≤ triangularDist y v ∧ v ∈ triangularLatticeGraph.siteCluster σ y} =
      (triangularLatticeGraph.siteMeasure p).real (triangularReachOutsideEvent R) := by
  have hm : Measurable (fun σ : (ℤ × ℤ) → Bool ↦ fun z ↦ σ (z + y)) :=
    Measurable.of_eval fun z ↦ measurable_pi_apply (z + y)
  have htr : ∀ σ (a b : ℤ × ℤ), b ∈ triangularLatticeGraph.siteCluster σ a ↔
      (b - y) ∈ triangularLatticeGraph.siteCluster (fun z ↦ σ (z + y)) (a - y) := fun σ a b ↦ by
    simp only [mem_siteCluster, sub_add_cancel]
    let f₁ : triangularLatticeGraph.siteOpenGraph σ →g
        triangularLatticeGraph.siteOpenGraph (fun z ↦ σ (z + y)) :=
      ⟨fun z ↦ z - y, fun {u v} h ↦ ⟨(triangularTranslateIso (-y)).map_rel_iff'.mpr h.1,
        by simpa using h.2.1, by simpa using h.2.2⟩⟩
    let f₂ : triangularLatticeGraph.siteOpenGraph (fun z ↦ σ (z + y)) →g
        triangularLatticeGraph.siteOpenGraph σ :=
      ⟨fun z ↦ z + y, fun {u v} h ↦ ⟨(triangularTranslateIso y).map_rel_iff'.mpr h.1, h.2.1, h.2.2⟩⟩
    refine and_congr_right fun _ ↦ ⟨fun ⟨w⟩ ↦ ⟨w.map f₁⟩, fun ⟨w⟩ ↦ ?_⟩
    nth_rw 1 [← sub_add_cancel a y]; nth_rw 1 [← sub_add_cancel b y]; exact ⟨w.map f₂⟩
  have hpre : {σ | ∃ v : ℤ × ℤ, R ≤ triangularDist y v ∧
        v ∈ triangularLatticeGraph.siteCluster σ y} =
      (fun σ : (ℤ × ℤ) → Bool ↦ fun z ↦ σ (z + y)) ⁻¹' triangularReachOutsideEvent R := by
    ext σ; simp only [Set.mem_preimage, mem_triangularReachOutsideEvent, Set.mem_ofPred_eq]
    refine ⟨fun ⟨v, hv, hcl⟩ ↦ ⟨v - y, ?_, ?_⟩, fun ⟨v, hv, hcl⟩ ↦ ⟨v + y, ?_, ?_⟩⟩
    · rwa [triangularDist_zero_left, ← triangularNorm_neg, neg_sub, ← triangularDist_def]
    · have h := (htr σ y v).mp hcl; rwa [sub_self] at h
    · rwa [show triangularDist y (v + y) = triangularDist 0 v by
        rw [triangularDist_def, triangularDist_def, zero_sub, sub_add_cancel_right,
          triangularNorm_neg]]
    · exact (htr σ y (v + y)).mpr (by simpa [sub_self] using hcl)
  rw [hpre, siteMeasure_def,
    ← map_measureReal_apply hm (measurableSet_triangularReachOutsideEvent R),
    map_precomp_bernoulliHomMeasure (add_left_injective y) p]

/-- **Duminil-Copin–Tassion Subcritical Site Decay Inequality**: for any finite
$S \subseteq \mathbb{Z} \times \mathbb{Z}$ containing $0$ with
$\max_{x \in S} d_{\mathbb{T}}(0, x) < L$, and every $k \in \mathbb{N}$,
$\mathbb{P}_{\mathbb{T}, p}^{\mathrm{site}}(\mathcal{R}_{kL}) \le
\varphi_p^{\mathrm{site}}(S)^k$. -/
theorem siteMeasure_real_triangularReachOutside_le_dctPhi_pow (p : unitInterval)
    (S : Finset (ℤ × ℤ)) {L : ℕ} (h0 : (0 : ℤ × ℤ) ∈ S)
    (hS : ∀ x ∈ S, triangularDist 0 x < L) (k : ℕ) :
    (triangularLatticeGraph.siteMeasure p).real (triangularReachOutsideEvent (k * L)) ≤
      (triangularSiteDctPhi p S) ^ k := by
  classical
  let P := (triangularLatticeGraph.siteMeasure p).real
  induction k with
  | zero =>
    rw [zero_mul, triangularReachOutsideEvent_zero, pow_zero]
    change P {σ : (ℤ × ℤ) → Bool | σ 0 = true} ≤ 1
    rw [show P {σ | σ 0 = true} = (p : ℝ) by
      rw [show P = (bernoulliHomMeasure (ℤ × ℤ) p).real from rfl, bernoulliHomMeasure_def,
        bernoulliProdMeasure_real_eval_true]]
    exact p.2.2
  | succ k ih =>
    let cand : Finset (Finset (ℤ × ℤ)) := S.powerset.filter fun C ↦ (0 : ℤ × ℤ) ∈ C
    let A : Finset (ℤ × ℤ) → Set ((ℤ × ℤ) → Bool) := fun C ↦ {σ | siteClusterIn S σ = C}
    let B : Finset (ℤ × ℤ) → (ℤ × ℤ) → Set ((ℤ × ℤ) → Bool) := fun C y ↦
      reachOutsideComplEvent (siteClusterClosure S C : Set (ℤ × ℤ)) (k * L) y
    have hcov : triangularReachOutsideEvent ((k + 1) * L) ⊆ ⋃ C ∈ cand,
        ⋃ y ∈ (triangularExtBoundary S).filter (fun y ↦ ∃ x ∈ C, triangularLatticeGraph.Adj x y),
          A C ∩ B C y := by
      intro σ ⟨v, hv_dist, hv_cl⟩
      obtain ⟨w, hw⟩ := (triangularLatticeGraph.mem_siteCluster_iff_exists_walk σ 0 v).mp hv_cl
      let C := siteClusterIn S σ; have hCS : C ⊆ S := Finset.filter_subset _ _
      have h0C : (0 : ℤ × ℤ) ∈ C := mem_siteClusterIn.mpr ⟨h0, Walk.nil, fun z hz ↦ by
        rw [List.mem_singleton.mp hz]; exact ⟨h0, hw 0 w.start_mem_support⟩⟩
      have hv_notS : v ∉ S := fun hvS ↦ by
        have hlt := hS v hvS; have hle := Nat.le_mul_of_pos_left L (Nat.succ_pos k)
        change L ≤ (k + 1) * L at hle; omega
      have hv_notCl : v ∉ (siteClusterClosure S C : Set (ℤ × ℤ)) := fun hvCl ↦
        hv_notS (mem_siteClusterClosure.mp (Finset.mem_coe.mp hvCl) |>.elim (fun h ↦ hCS h)
          fun h ↦ h.1)
      have h0Cl : (0 : ℤ × ℤ) ∉ ((siteClusterClosure S C : Set (ℤ × ℤ))ᶜ) :=
        fun hnot ↦ hnot (Finset.mem_coe.mpr (mem_siteClusterClosure.mpr (Or.inl h0C)))
      obtain ⟨⟨y, hyCl⟩, ⟨x, hxCl⟩, hyx, p₁, _, hp₁, hw_rev⟩ :=
        exists_first_exit_walk w.reverse hv_notCl h0Cl
      dsimp only at hyCl hxCl hyx p₁ hp₁ hw_rev
      have hx_supp : x ∈ w.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hw_rev, Walk.support_append]
        exact List.mem_append_right _ (by simp)
      have hxC : x ∈ C := by
        by_contra hxNotC
        have hxCl' : x ∈ siteClusterClosure S C := Finset.mem_coe.mp (Set.notMem_compl_iff.mp hxCl)
        exact Bool.false_ne_true ((siteClusterIn_closed_compl
          (Finset.mem_sdiff.mpr ⟨hxCl', hxNotC⟩)).symm.trans (hw x hx_supp))
      have hy_notS : y ∉ S := fun hyS ↦
        hyCl (Finset.mem_coe.mpr (mem_siteClusterClosure.mpr (Or.inr ⟨hyS, x, hxC, hyx.symm⟩)))
      have hyv_dist : k * L ≤ triangularDist y v := by
        have h1 := triangularDist_le_add_one_of_adj 0 hyx; have h2 := hS x (hCS hxC)
        have htri := triangularDist_triangle 0 y v; have hmul : (k + 1) * L = k * L + L := by ring
        omega
      refine Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCS, h0C⟩,
        Set.mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨mem_triangularExtBoundary.mpr
          ⟨hy_notS, x, hCS hxC, hyx.symm⟩, x, hxC, hyx.symm⟩, rfl, v, hyv_dist, p₁.reverse,
          fun z hz ↦ ?_⟩⟩
      rw [Walk.support_reverse, List.mem_reverse] at hz; refine ⟨hp₁ z hz, hw z ?_⟩
      rw [← List.mem_reverse, ← Walk.support_reverse, hw_rev, Walk.support_append]
      exact List.mem_append_left _ hz
    have hind : ∀ C ∈ cand, ∀ y : ℤ × ℤ,
        IndepSet (A C) (B C y) (triangularLatticeGraph.siteMeasure p) := fun C hC y ↦ by
      rw [siteMeasure_def, bernoulliHomMeasure_def]
      exact (indep_comap_domRestrict_bernoulliProdMeasure _
        (disjoint_compl_right : Disjoint (siteClusterClosure S C : Set (ℤ × ℤ))
          (siteClusterClosure S C : Set (ℤ × ℤ))ᶜ)).indepSet_of_measurableSet
        (measurableSet_comap_siteClusterIn_eq
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) (Finset.mem_filter.mp hC).2)
        (measurableSet_comap_compl_reachOutsideComplEvent _ _ y)
    have hdisj : Set.PairwiseDisjoint (cand : Set (Finset (ℤ × ℤ))) A :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hmeas_A : ∀ C ∈ cand, MeasurableSet (A C) := fun C hC ↦
      measurableSet_of_comap (measurableSet_comap_siteClusterIn_eq
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) (Finset.mem_filter.mp hC).2)
    have hB_le : ∀ C y, P (B C y) ≤ P (triangularReachOutsideEvent (k * L)) := fun C y ↦ by
      have hsub : B C y ⊆ {σ | ∃ v : ℤ × ℤ, k * L ≤ triangularDist y v ∧
          v ∈ triangularLatticeGraph.siteCluster σ y} := fun σ ⟨v, hv, w, hw⟩ ↦
        ⟨v, hv, (triangularLatticeGraph.mem_siteCluster_iff_exists_walk σ y v).mpr
          ⟨w, fun z hz ↦ (hw z hz).2⟩⟩
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans_eq
        (siteMeasure_real_triangularReachOutsideFrom_eq p (k * L) y)
    have hphi_eq : ∀ y ∈ triangularExtBoundary S,
        ∑ C ∈ cand.filter (fun C ↦ ∃ x ∈ C, triangularLatticeGraph.Adj x y), P (A C) =
        P (triangularSiteInduceBoundaryEvent S y) := fun y _ ↦ by
      rw [← measureReal_biUnion_finset
        (fun C₁ h₁ C₂ h₂ hne ↦ hdisj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)
        (fun C hC ↦ hmeas_A C (Finset.mem_filter.mp hC).1)]
      congr 1; ext σ; simp only [Set.mem_iUnion, Finset.mem_filter, cand, A,
        mem_triangularSiteInduceBoundaryEvent, Set.mem_ofPred_eq]
      refine ⟨fun ⟨C, ⟨⟨hCS, _⟩, x, hxC, hadj⟩, hEq⟩ ↦ ?_, fun ⟨x, hxS, hadj, w, hw⟩ ↦ ?_⟩
      · obtain ⟨_, w, hw⟩ := mem_siteClusterIn.mp (hEq.symm ▸ hxC)
        exact ⟨x, Finset.mem_powerset.mp hCS hxC, hadj, w, hw⟩
      · exact ⟨siteClusterIn S σ, ⟨⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          mem_siteClusterIn.mpr ⟨h0, Walk.nil, fun z hz ↦ by
            rw [List.mem_singleton.mp hz]; exact ⟨h0, (hw 0 w.start_mem_support).2⟩⟩⟩,
          x, mem_siteClusterIn.mpr ⟨hxS, w, hw⟩, hadj⟩, rfl⟩
    calc P (triangularReachOutsideEvent ((k + 1) * L))
        ≤ P (⋃ C ∈ cand, ⋃ y ∈ (triangularExtBoundary S).filter
              (fun y ↦ ∃ x ∈ C, triangularLatticeGraph.Adj x y), A C ∩ B C y) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ C ∈ cand, ∑ y ∈ (triangularExtBoundary S).filter
              (fun y ↦ ∃ x ∈ C, triangularLatticeGraph.Adj x y), P (A C ∩ B C y) :=
          (measureReal_biUnion_finset_le cand _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ C ∈ cand, ∑ y ∈ (triangularExtBoundary S).filter
              (fun y ↦ ∃ x ∈ C, triangularLatticeGraph.Adj x y),
            P (A C) * P (triangularReachOutsideEvent (k * L)) := by
          refine Finset.sum_le_sum fun C hC ↦ Finset.sum_le_sum fun y _ ↦ ?_
          rw [show P (A C ∩ B C y) = P (A C) * P (B C y) by
            simp only [P, measureReal_def, (hind C hC y).measure_inter_eq_mul, ENNReal.toReal_mul]]
          exact mul_le_mul_of_nonneg_left (hB_le C y) measureReal_nonneg
      _ = triangularSiteDctPhi p S * P (triangularReachOutsideEvent (k * L)) := by
          simp_rw [← Finset.sum_mul, Finset.sum_filter]; rw [Finset.sum_comm]
          simp_rw [← Finset.sum_filter]; rw [triangularSiteDctPhi_def]
          congr 1; exact Finset.sum_congr rfl hphi_eq
      _ ≤ triangularSiteDctPhi p S * (triangularSiteDctPhi p S) ^ k :=
          mul_le_mul_of_nonneg_left ih (triangularSiteDctPhi_nonneg p S)
      _ = (triangularSiteDctPhi p S) ^ (k + 1) := (pow_succ' _ _).symm

/-- Translation invariance of `siteTheta` on `SimpleGraph.triangularLatticeGraph`. -/
theorem siteTheta_triangularLatticeGraph_eq (p : unitInterval) (v : ℤ × ℤ) :
    triangularLatticeGraph.siteTheta p v = triangularLatticeGraph.siteTheta p 0 := by
  simpa using (triangularTranslateIso v).siteTheta_eq p 0

/-- Translation invariance of `siteCritProb` on `SimpleGraph.triangularLatticeGraph`. -/
theorem siteCritProb_triangularLatticeGraph_eq (v : ℤ × ℤ) :
    triangularLatticeGraph.siteCritProb v = triangularLatticeGraph.siteCritProb 0 := by
  simpa using (triangularTranslateIso v).siteCritProb_eq 0

/-- **Subcritical regime below $1 / 6$**: for every $p < 1 / 6$ and $v \in \mathbb{Z} \times
\mathbb{Z}$, $\theta_{\mathbb{T}}^{\mathrm{site}}(p, v) = 0$. -/
theorem triangularLatticeGraph_siteTheta_eq_zero_of_lt_sixth {p : unitInterval}
    (hp : (p : ℝ) < 1 / 6) (v : ℤ × ℤ) : triangularLatticeGraph.siteTheta p v = 0 := by
  rw [siteTheta_triangularLatticeGraph_eq p v]
  have hle : ∀ k : ℕ, triangularLatticeGraph.siteTheta p 0 ≤ (6 * (p : ℝ)) ^ k := fun k ↦ by
    have hsub : triangularLatticeGraph.siteInfClusterEvent 0 ⊆
        triangularReachOutsideEvent (k * 1) := fun σ hinf ↦ by
      obtain ⟨u, hu_cl, hu_not⟩ := Set.not_subset.mp fun hs ↦
        hinf ((triangularBall 0 k).finite_toSet.subset hs)
      rw [Finset.mem_coe, mem_triangularBall, not_le] at hu_not
      exact ⟨u, by simpa only [mul_one] using hu_not.le, hu_cl⟩
    have h2 := siteMeasure_real_triangularReachOutside_le_dctPhi_pow p {(0 : ℤ × ℤ)} (L := 1)
      (Finset.mem_singleton_self 0) (fun x hx ↦ by simp [Finset.mem_singleton.mp hx]) k
    rw [triangularSiteDctPhi_singleton_zero] at h2
    exact (measureReal_mono (μ := triangularLatticeGraph.siteMeasure p) hsub).trans h2
  exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (by norm_num) p.2.1) (by linarith)) (Filter.Eventually.of_forall hle))
    measureReal_nonneg

end SubcriticalSiteDctDecay

/-! ### Critical one-arm lower bound at $p = 1 / 2$ -/

section CriticalOneArmLowerBound

/-- **Critical one-arm lower bound on the triangular lattice**: for every $n \in \mathbb{N}$,
$\frac{1}{2(n + 1)} \le \mathbb{P}_{\mathbb{T}, 1/2}^{\mathrm{site}}(\mathcal{R}_n)$. -/
theorem half_div_le_siteMeasure_real_triangularReachOutside (n : ℕ) :
    (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤
      (triangularLatticeGraph.siteMeasure ⟨1 / 2, by norm_num⟩).real
        (triangularReachOutsideEvent n) := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let A : (ℤ × ℤ) → Set ((ℤ × ℤ) → Bool) := fun u ↦
    {σ | ∃ v : ℤ × ℤ, n ≤ triangularDist u v ∧ v ∈ triangularLatticeGraph.siteCluster σ u}
  have hcov : walkEvent (hexRhombus n) (rhombusLeft n) (rhombusRight n) true ⊆
      ⋃ u ∈ rhombusLeft n, A u := by
    intro σ hσ; obtain ⟨u, huL, v, hvR, w, hw⟩ := mem_walkEvent_iff.mp hσ
    have huL' := mem_rhombusLeft_iff.mp huL; have hvR' := mem_rhombusRight_iff.mp hvR
    have hdist : n ≤ triangularDist u v := by
      have h1 : n = (u.1 - v.1).natAbs := by omega
      have h2 : (u.1 - v.1).natAbs ≤ triangularNorm (u - v) := by
        rw [triangularNorm_def, Prod.fst_sub, Prod.snd_sub]
        exact (le_max_left _ _).trans (le_max_left _ _)
      rw [triangularDist_def]; omega
    exact Set.mem_iUnion₂.mpr ⟨u, huL, v, hdist,
      (triangularLatticeGraph.mem_siteCluster_iff_exists_walk σ u v).mpr
        ⟨w, fun z hz ↦ (hw z hz).2⟩⟩
  have hcard : (rhombusLeft n).card = n + 1 := by
    have himg : rhombusLeft n =
        (Finset.range (n + 1)).image (fun k : ℕ ↦ ((0 : ℤ), (k : ℤ))) := by
      ext ⟨a, b⟩; simp only [mem_rhombusLeft_iff, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      exact ⟨fun ⟨ha0, hb0, hbn⟩ ↦ ⟨b.toNat, by omega, ha0.symm, Int.toNat_of_nonneg hb0⟩,
        fun ⟨k, hk, ha, hb⟩ ↦ ⟨ha.symm, by omega, by omega⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), Finset.card_range]
  have hcrit : (1 : ℝ) / 2 ≤ ((n : ℝ) + 1) *
      (triangularLatticeGraph.siteMeasure half).real (triangularReachOutsideEvent n) := by
    calc (1 : ℝ) / 2
        = (triangularLatticeGraph.siteMeasure half).real
            (walkEvent (hexRhombus n) (rhombusLeft n) (rhombusRight n) true) :=
          (critProb_hexRhombus_eq_half n).symm
      _ ≤ (triangularLatticeGraph.siteMeasure half).real (⋃ u ∈ rhombusLeft n, A u) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ u ∈ rhombusLeft n, (triangularLatticeGraph.siteMeasure half).real (A u) :=
          measureReal_biUnion_finset_le (rhombusLeft n) _
      _ = ((n : ℝ) + 1) * (triangularLatticeGraph.siteMeasure half).real
            (triangularReachOutsideEvent n) := by
          have hcongr : ∀ u ∈ rhombusLeft n, (triangularLatticeGraph.siteMeasure half).real (A u) =
              (triangularLatticeGraph.siteMeasure half).real (triangularReachOutsideEvent n) :=
            fun u _ ↦ siteMeasure_real_triangularReachOutsideFrom_eq half n u
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **Critical surface lower bound on the triangular lattice**: for every finite
$S \subseteq \mathbb{Z} \times \mathbb{Z}$ containing $0$,
$\varphi_{1/2}^{\mathrm{site}}(S) \ge 1$. -/
theorem one_le_triangularSiteDctPhi_half (S : Finset (ℤ × ℤ)) (h0 : (0 : ℤ × ℤ) ∈ S) :
    (1 : ℝ) ≤ triangularSiteDctPhi ⟨1 / 2, by norm_num⟩ S := by
  by_contra hlt; push Not at hlt
  set half : unitInterval := ⟨1 / 2, by norm_num⟩
  set r : ℝ := triangularSiteDctPhi half S
  set L : ℕ := S.sup' ⟨0, h0⟩ (fun x ↦ triangularDist 0 x) + 1
  have hS : ∀ x ∈ S, triangularDist 0 x < L := fun x hx ↦
    Nat.lt_succ_of_le (Finset.le_sup' (fun x ↦ triangularDist 0 x) hx)
  have hbound : ∀ k : ℕ, (1 : ℝ) / 2 ≤ (L : ℝ) * ((k : ℝ) * r ^ k) + r ^ k := fun k ↦ by
    have hlow := half_div_le_siteMeasure_real_triangularReachOutside (k * L)
    have hhigh := siteMeasure_real_triangularReachOutside_le_dctPhi_pow half S h0 hS k
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (((k * L : ℕ) : ℝ) + 1))] at hlow
    have hmul : (((k * L : ℕ) : ℝ) + 1) *
        (triangularLatticeGraph.siteMeasure half).real (triangularReachOutsideEvent (k * L)) ≤
        (L : ℝ) * ((k : ℝ) * r ^ k) + r ^ k :=
      (mul_le_mul_of_nonneg_left hhigh (by positivity)).trans_eq (by push_cast; ring)
    linarith
  have hr_nn : 0 ≤ r := triangularSiteDctPhi_nonneg half S
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
  have htend1 : Filter.Tendsto (fun k : ℕ ↦ (L : ℝ) * ((k : ℝ) * r ^ k)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.tendsto_atTop_zero).const_mul
        (L : ℝ)
  have htend := htend1.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hlt)
  rw [add_zero] at htend; linarith [ge_of_tendsto htend (Filter.Eventually.of_forall hbound)]

end CriticalOneArmLowerBound

/-! ### Supercritical site-DCT mean-field bound -/

section SupercriticalMeanFieldBound

/-- Finite-ball crossing event $\mathcal{A}_n$: there exists $u \in S^{\mathrm{tri}}_n(0)$
connected to $0$ by an open site walk remaining inside $B^{\mathrm{tri}}_n(0)$. -/
def triBallCrossEvent (n : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ u ∈ triangularSphere 0 n, ∃ w : triangularLatticeGraph.Walk 0 u,
    ∀ z ∈ w.support, z ∈ triangularBall 0 n ∧ σ z = true}

/-- Definitional expansion of `triBallCrossEvent`. -/
theorem triBallCrossEvent_def (n : ℕ) : triBallCrossEvent n =
    {σ | ∃ u ∈ triangularSphere 0 n, ∃ w : triangularLatticeGraph.Walk 0 u,
      ∀ z ∈ w.support, z ∈ triangularBall 0 n ∧ σ z = true} := rfl

/-- Membership characterization of `triBallCrossEvent n`. -/
@[simp, grind =] theorem mem_triBallCrossEvent {n : ℕ} {σ : (ℤ × ℤ) → Bool} :
    σ ∈ triBallCrossEvent n ↔ ∃ u ∈ triangularSphere 0 n, ∃ w : triangularLatticeGraph.Walk 0 u,
      ∀ z ∈ w.support, z ∈ triangularBall 0 n ∧ σ z = true := Iff.rfl

/-- `triBallCrossEvent n` is an upper set. -/
theorem isUpperSet_triBallCrossEvent (n : ℕ) : IsUpperSet (triBallCrossEvent n) :=
  fun _ _ hle ⟨u, hu, w, hw⟩ ↦
    ⟨u, hu, w, fun z hz ↦ ⟨(hw z hz).1, Bool.eq_true_of_true_le ((hw z hz).2 ▸ hle z)⟩⟩

/-- `triBallCrossEvent n` is measurable. -/
theorem measurableSet_triBallCrossEvent (n : ℕ) : MeasurableSet (triBallCrossEvent n) :=
  measurableSet_of_comap <| measurableSet_comap_of_dependsOnlyOn Set.Subset.rfl fun _ _ heq ↦ by
    simp only [mem_triBallCrossEvent]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
      forall₂_congr fun z _ ↦ and_congr_right fun hzB ↦ by rw [heq z hzB]

private lemma triBallCrossEvent_of_walk_exit {n : ℕ} {σ : (ℤ × ℤ) → Bool} {u : ℤ × ℤ}
    (w : triangularLatticeGraph.Walk 0 u) (hw : ∀ z ∈ w.support, σ z = true)
    (hn : n ≠ 0) (hu : u ∉ (triangularBall 0 (n - 1) : Set (ℤ × ℤ))) :
    σ ∈ triBallCrossEvent n := by
  have h0in : (0 : ℤ × ℤ) ∈ (triangularBall 0 (n - 1) : Set (ℤ × ℤ)) := by simp
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, p₁, _, hp₁, hw_eq⟩ := exists_first_exit_walk w h0in hu
  dsimp only at hx hy hxy p₁ hp₁ hw_eq
  have hxn : triangularDist 0 x ≤ n - 1 := by simpa using hx
  have hyn : n - 1 < triangularDist 0 y := by
    simpa only [Set.mem_compl_iff, Finset.mem_coe, mem_triangularBall, not_le] using hy
  have hstep := triangularDist_le_add_one_of_adj 0 hxy.symm
  have hy_eq : triangularDist 0 y = n := by omega
  refine ⟨y, mem_triangularSphere.mpr hy_eq, p₁.append (.cons hxy .nil), fun z hz ↦ ⟨?_, hw z ?_⟩⟩
  · rw [Walk.support_append] at hz; rcases List.mem_append.mp hz with h1 | h2
    · have := hp₁ z h1; simp only [Finset.mem_coe, mem_triangularBall] at this
      exact mem_triangularBall.mpr (by omega)
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      exact h2 ▸ mem_triangularBall.mpr hy_eq.le
  · rw [hw_eq, Walk.support_append]; rw [Walk.support_append] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact List.mem_append_left _ h1
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      rcases h2 with rfl; exact List.mem_append_right _ (by simp)

/-- `triBallCrossEvent` is antitone in radius $n$. -/
theorem triBallCrossEvent_anti : Antitone triBallCrossEvent := by
  intro n m hnm σ ⟨u, huS, w, hw⟩
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨0, by simp, Walk.nil, fun z hz ↦ by
      rw [List.mem_singleton.mp hz]; exact ⟨by simp, (hw 0 w.start_mem_support).2⟩⟩
  · have hu_dist : triangularDist 0 u = m := mem_triangularSphere.mp huS
    exact triBallCrossEvent_of_walk_exit w (fun z hz ↦ (hw z hz).2) hn0
      (by simp only [Finset.mem_coe, mem_triangularBall, not_le]; omega)

/-- Intersection characterization: $\bigcap_{n \in \mathbb{N}} \mathcal{A}_n$ equals
`triangularLatticeGraph.siteInfClusterEvent 0`. -/
theorem iInter_triBallCrossEvent_eq_siteInfClusterEvent :
    (⋂ n : ℕ, triBallCrossEvent n) = triangularLatticeGraph.siteInfClusterEvent 0 := by
  ext σ; simp only [Set.mem_iInter, mem_siteInfClusterEvent]
  refine ⟨fun hAll hfin ↦ ?_, fun hinf n ↦ ?_⟩
  · let M : ℕ := hfin.toFinset.sup (triangularDist 0)
    obtain ⟨u, huS, w, hw⟩ := hAll (M + 1)
    have hle : triangularDist 0 u ≤ M := Finset.le_sup (f := triangularDist 0)
      ((Set.Finite.mem_toFinset hfin).mpr ((triangularLatticeGraph.mem_siteCluster_iff_exists_walk
        σ 0 u).mpr ⟨w, fun z hz ↦ (hw z hz).2⟩))
    have heq : triangularDist 0 u = M + 1 := mem_triangularSphere.mp huS; omega
  · by_cases hn0 : n = 0
    · subst hn0; cases h0 : σ 0
      · exact False.elim (hinf (by simp [triangularLatticeGraph.siteCluster_of_false h0]))
      · exact ⟨0, by simp, Walk.nil, fun z hz ↦ by
          rw [List.mem_singleton.mp hz]; exact ⟨by simp, h0⟩⟩
    · obtain ⟨u, hu_cl, hu_not⟩ := Set.not_subset.mp fun hs ↦
        hinf ((triangularBall 0 (n - 1)).finite_toSet.subset hs)
      obtain ⟨w, hw⟩ := (triangularLatticeGraph.mem_siteCluster_iff_exists_walk σ 0 u).mp hu_cl
      exact triBallCrossEvent_of_walk_exit w hw hn0 hu_not

/-- Boundary open cluster inside $B^{\mathrm{tri}}_n(0)$. -/
noncomputable def triBoundaryCluster (n : ℕ) (σ : (ℤ × ℤ) → Bool) : Finset (ℤ × ℤ) :=
  @Finset.filter (ℤ × ℤ) (fun x ↦ ∃ u ∈ triangularSphere 0 n,
    ∃ w : triangularLatticeGraph.Walk x u, ∀ z ∈ w.support, z ∈ triangularBall 0 n ∧ σ z = true)
    (Classical.decPred _) (triangularBall 0 n)

/-- Definitional expansion of `triBoundaryCluster`. -/
theorem triBoundaryCluster_def (n : ℕ) (σ : (ℤ × ℤ) → Bool) :
    triBoundaryCluster n σ = @Finset.filter (ℤ × ℤ) (fun x ↦ ∃ u ∈ triangularSphere 0 n,
      ∃ w : triangularLatticeGraph.Walk x u, ∀ z ∈ w.support, z ∈ triangularBall 0 n ∧ σ z = true)
      (Classical.decPred _) (triangularBall 0 n) := rfl

/-- Membership characterization of `triBoundaryCluster n σ`. -/
@[simp, grind =] theorem mem_triBoundaryCluster {n : ℕ} {σ : (ℤ × ℤ) → Bool} {x : ℤ × ℤ} :
    x ∈ triBoundaryCluster n σ ↔ x ∈ triangularBall 0 n ∧
      ∃ u ∈ triangularSphere 0 n, ∃ w : triangularLatticeGraph.Walk x u,
        ∀ z ∈ w.support, z ∈ triangularBall 0 n ∧ σ z = true := by
  simp only [triBoundaryCluster_def, Finset.mem_filter]

/-- Strictly interior vertices in $B^{\mathrm{tri}}_n(0)$ disconnected from (and not adjacent to)
`triBoundaryCluster n σ`. -/
noncomputable def triBallDisconnectedSet (n : ℕ) (σ : (ℤ × ℤ) → Bool) : Finset (ℤ × ℤ) :=
  @Finset.filter (ℤ × ℤ) (fun x ↦ triangularDist 0 x < n ∧ x ∉ triBoundaryCluster n σ ∧
    ∀ u ∈ triBoundaryCluster n σ, ¬ triangularLatticeGraph.Adj u x)
    (Classical.decPred _) (triangularBall 0 n)

/-- Definitional expansion of `triBallDisconnectedSet`. -/
theorem triBallDisconnectedSet_def (n : ℕ) (σ : (ℤ × ℤ) → Bool) :
    triBallDisconnectedSet n σ = @Finset.filter (ℤ × ℤ)
      (fun x ↦ triangularDist 0 x < n ∧ x ∉ triBoundaryCluster n σ ∧
        ∀ u ∈ triBoundaryCluster n σ, ¬ triangularLatticeGraph.Adj u x)
      (Classical.decPred _) (triangularBall 0 n) := rfl

/-- Membership characterization of `triBallDisconnectedSet n σ`. -/
@[simp, grind =] theorem mem_triBallDisconnectedSet {n : ℕ} {σ : (ℤ × ℤ) → Bool} {x : ℤ × ℤ} :
    x ∈ triBallDisconnectedSet n σ ↔ triangularDist 0 x < n ∧ x ∉ triBoundaryCluster n σ ∧
      ∀ u ∈ triBoundaryCluster n σ, ¬ triangularLatticeGraph.Adj u x := by
  simp only [triBallDisconnectedSet_def, Finset.mem_filter, mem_triangularBall]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1.le, h⟩⟩

/-- Every element of `triBallDisconnectedSet n σ` lies in `triangularBall 0 n`. -/
theorem triBallDisconnectedSet_subset_ball (n : ℕ) (σ : (ℤ × ℤ) → Bool) :
    triBallDisconnectedSet n σ ⊆ triangularBall 0 n :=
  @Finset.filter_subset _ _ (Classical.decPred _) _

private lemma exists_adj_triBoundaryCluster_of_notMem {n : ℕ} {σ : (ℤ × ℤ) → Bool} {y : ℤ × ℤ}
    (hy_lt : triangularDist 0 y < n) (hy_not : y ∉ triBallDisconnectedSet n σ) :
    y ∈ triBoundaryCluster n σ ∨
      ∃ u ∈ triBoundaryCluster n σ, triangularLatticeGraph.Adj u y := by
  have hnot_y : ¬ (y ∉ triBoundaryCluster n σ ∧
      ∀ u ∈ triBoundaryCluster n σ, ¬ triangularLatticeGraph.Adj u y) :=
    fun h ↦ hy_not (mem_triBallDisconnectedSet.mpr ⟨hy_lt, h.1, h.2⟩)
  push Not at hnot_y; by_cases hy_cl : y ∈ triBoundaryCluster n σ
  · exact Or.inl hy_cl
  · exact Or.inr (hnot_y hy_cl)

private lemma triBallDisconnectedSet_extBoundary_false {n : ℕ} {S : Finset (ℤ × ℤ)}
    {σ : (ℤ × ℤ) → Bool} (hS : triBallDisconnectedSet n σ = S)
    {y : ℤ × ℤ} (hy : y ∈ triangularExtBoundary S) : y ∈ triangularBall 0 n ∧ σ y = false := by
  rcases mem_triangularExtBoundary.mp hy with ⟨hyNot, x, hxS, hxy⟩
  have hxD := mem_triBallDisconnectedSet.mp (hS ▸ hxS)
  have hstep := triangularDist_le_add_one_of_adj 0 hxy.symm; have hx_lt := hxD.1
  have hy_le : triangularDist 0 y ≤ n := by omega
  refine ⟨mem_triangularBall.mpr hy_le, ?_⟩; cases hσy : σ y
  · rfl
  · exfalso; by_cases hyS : y ∈ triangularSphere 0 n
    · exact hxD.2.2 y (mem_triBoundaryCluster.mpr ⟨mem_triangularBall.mpr hy_le, y, hyS, Walk.nil,
        fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact ⟨mem_triangularBall.mpr hy_le, hσy⟩⟩)
        hxy.symm
    · have hy_lt : triangularDist 0 y < n :=
        lt_of_le_of_ne hy_le fun h ↦ hyS (mem_triangularSphere.mpr h)
      rcases exists_adj_triBoundaryCluster_of_notMem hy_lt (hS.symm ▸ hyNot) with
          hy_cl | ⟨u, hu_cl, huy⟩
      · exact hxD.2.2 y hy_cl hxy.symm
      · obtain ⟨_, v, hvS, w, hw⟩ := mem_triBoundaryCluster.mp hu_cl
        exact hxD.2.2 y (mem_triBoundaryCluster.mpr
          ⟨mem_triangularBall.mpr hy_le, v, hvS, Walk.cons huy.symm w, fun z hz ↦
            (List.mem_cons.mp hz).elim (fun h ↦ h ▸ ⟨mem_triangularBall.mpr hy_le, hσy⟩)
              (hw z)⟩) hxy.symm

private lemma triBoundaryCluster_eq_of_eqOn_sdiff {n : ℕ} {S : Finset (ℤ × ℤ)}
    {σ₁ σ₂ : (ℤ × ℤ) → Bool} (hSlt : ∀ x ∈ S, triangularDist 0 x < n)
    (hBdry₁ : ∀ y ∈ triangularExtBoundary S, σ₁ y = false)
    (heq : ∀ z ∈ triangularBall 0 n \ S, σ₁ z = σ₂ z) :
    triBoundaryCluster n σ₁ = triBoundaryCluster n σ₂ := by
  have hBdry₂ : ∀ y ∈ triangularExtBoundary S, σ₂ y = false := fun y hy ↦ by
    rcases mem_triangularExtBoundary.mp hy with ⟨hyNotS, x, hxS, hxy⟩
    have := triangularDist_le_add_one_of_adj 0 hxy.symm; have := hSlt x hxS
    rw [← heq y (Finset.mem_sdiff.mpr ⟨mem_triangularBall.mpr (by omega), hyNotS⟩)]
    exact hBdry₁ y hy
  have hsub : ∀ {τ₁ τ₂ : (ℤ × ℤ) → Bool}, (∀ y ∈ triangularExtBoundary S, τ₁ y = false) →
      (∀ z ∈ triangularBall 0 n \ S, τ₁ z = τ₂ z) →
      triBoundaryCluster n τ₁ ⊆ triBoundaryCluster n τ₂ := fun {τ₁ τ₂} hB hAg x hx ↦ by
    obtain ⟨hxB, v, hvS, w, hw⟩ := mem_triBoundaryCluster.mp hx
    refine mem_triBoundaryCluster.mpr ⟨hxB, v, hvS, w, fun z hz ↦ ⟨(hw z hz).1, ?_⟩⟩
    have hzNotS : z ∉ S := fun hzS ↦ by
      have hvNotS : v ∉ S := fun hv' ↦ by
        have := hSlt v hv'; have := mem_triangularSphere.mp hvS; omega
      obtain ⟨⟨a, haS⟩, ⟨b, hbS⟩, hab, _, _, _, hw_eq⟩ :=
        exists_first_exit_walk (w.dropUntil z hz) (Finset.mem_coe.mpr hzS) hvNotS
      dsimp only at haS hbS hab hw_eq
      have hb_supp : b ∈ (w.dropUntil z hz).support := by
        rw [hw_eq, Walk.support_append]; exact List.mem_append_right _ (by simp)
      exact Bool.false_ne_true
        ((hB b (mem_triangularExtBoundary.mpr ⟨by simpa using hbS, a, haS, hab⟩)).symm.trans
          (hw b (w.support_dropUntil_subset_support hz hb_supp)).2)
    rw [← hAg z (Finset.mem_sdiff.mpr ⟨(hw z hz).1, hzNotS⟩)]; exact (hw z hz).2
  exact le_antisymm (hsub hBdry₁ heq) (hsub hBdry₂ fun z hz ↦ (heq z hz).symm)

private lemma measurableSet_comap_compl_triBallDisconnectedSet (n : ℕ) (S : Finset (ℤ × ℤ)) :
    MeasurableSet[MeasurableSpace.comap (Sᶜ : Set (ℤ × ℤ)).domRestrict MeasurableSpace.pi]
      {σ : (ℤ × ℤ) → Bool | triBallDisconnectedSet n σ = S} := by
  by_cases hS : S ⊆ triangularBall 0 n ∧ ∀ x ∈ S, triangularDist 0 x < n
  · refine measurableSet_comap_of_dependsOnlyOn (T := triangularBall 0 n \ S)
      (U := (S : Set (ℤ × ℤ))ᶜ)
      (fun x hx ↦ by simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2)
      fun σ₁ σ₂ heq ↦ ?_
    have hdir : ∀ {τ₁ τ₂ : (ℤ × ℤ) → Bool}, (∀ z ∈ triangularBall 0 n \ S, τ₁ z = τ₂ z) →
        triBallDisconnectedSet n τ₁ = S → triBallDisconnectedSet n τ₂ = S :=
      fun {τ₁ τ₂} hAg hEq ↦ by
        have hcl := triBoundaryCluster_eq_of_eqOn_sdiff hS.2
          (fun y hy ↦ (triBallDisconnectedSet_extBoundary_false hEq hy).2) hAg
        rw [← hEq]; ext x; simp only [mem_triBallDisconnectedSet, hcl]
    exact ⟨hdir heq, hdir fun z hz ↦ (heq z hz).symm⟩
  · rw [show {σ : (ℤ × ℤ) → Bool | triBallDisconnectedSet n σ = S} = ∅ from
      Set.eq_empty_of_forall_notMem fun σ hEq ↦ hS
        ⟨hEq ▸ triBallDisconnectedSet_subset_ball n σ,
          fun x hx ↦ (mem_triBallDisconnectedSet.mp (hEq ▸ hx)).1⟩]
    exact @MeasurableSet.empty _
      (MeasurableSpace.comap (Sᶜ : Set (ℤ × ℤ)).domRestrict MeasurableSpace.pi)

/-- Independence of `{σ | triBallDisconnectedSet n σ = S}` and
`triangularSiteInduceBoundaryEvent S y` under `triangularLatticeGraph.siteMeasure p`. -/
theorem indepSet_triBallDisconnectedSet_triangularSiteInduceBoundaryEvent (n : ℕ)
    (p : unitInterval) (S : Finset (ℤ × ℤ)) (y : ℤ × ℤ) :
    IndepSet {σ : (ℤ × ℤ) → Bool | triBallDisconnectedSet n σ = S}
      (triangularSiteInduceBoundaryEvent S y) (triangularLatticeGraph.siteMeasure p) := by
  rw [siteMeasure_def, bernoulliHomMeasure_def]
  exact (indep_comap_domRestrict_bernoulliProdMeasure _
    (disjoint_compl_left : Disjoint (S : Set (ℤ × ℤ))ᶜ (S : Set (ℤ × ℤ)))).indepSet_of_measurableSet
    (measurableSet_comap_compl_triBallDisconnectedSet n S)
    (measurableSet_comap_triangularSiteInduceBoundaryEvent S y)

private lemma zero_notMem_triBallDisconnectedSet_pivotal {n : ℕ} {σ : (ℤ × ℤ) → Bool}
    (hnot : σ ∉ triBallCrossEvent n) (h0 : 0 ∉ triBallDisconnectedSet n σ) :
    σ 0 = false ∧ σ ∈ pivotalSet (triBallCrossEvent n) 0 := by
  by_cases hn0 : n = 0
  · subst hn0; have h0f : σ 0 = false := by
      cases h : σ 0
      · rfl
      · exact False.elim (hnot ⟨0, by simp, Walk.nil,
          fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact ⟨by simp, h⟩⟩)
    refine ⟨h0f, ⟨0, by simp, Walk.nil,
        fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact ⟨by simp, by simp⟩⟩, ?_⟩
    rwa [show setCoord σ 0 false = σ by rw [← h0f, setCoord_self]]
  · have h0_not_cl : 0 ∉ triBoundaryCluster n σ := fun hcl ↦ by
      obtain ⟨_, u, huS, w, hw⟩ := mem_triBoundaryCluster.mp hcl; exact hnot ⟨u, huS, w, hw⟩
    obtain ⟨u, hu_cl, hu0⟩ :=
      (exists_adj_triBoundaryCluster_of_notMem (by simp; omega) h0).resolve_left h0_not_cl
    obtain ⟨_, v, hvS, w, hw⟩ := mem_triBoundaryCluster.mp hu_cl
    have h0f : σ 0 = false := by
      cases h : σ 0
      · rfl
      · exact False.elim (h0_not_cl (mem_triBoundaryCluster.mpr
          ⟨by simp, v, hvS, Walk.cons hu0.symm w, fun z hz ↦
            (List.mem_cons.mp hz).elim (fun h' ↦ by rw [h']; exact ⟨by simp, h⟩) (hw z)⟩))
    refine ⟨h0f, ⟨v, hvS, Walk.cons hu0.symm w, fun z hz ↦ ?_⟩, ?_⟩
    · exact (List.mem_cons.mp hz).elim (fun h' ↦ by rw [h']; exact ⟨by simp, by simp⟩)
        fun hz' ↦ ⟨(hw z hz').1, Bool.eq_true_of_true_le ((hw z hz').2 ▸ le_setCoord_true σ 0 z)⟩
    · rwa [show setCoord σ 0 false = σ by rw [← h0f, setCoord_self]]

private lemma mem_triBallDisconnectedSet_extBoundary_pivotal {n : ℕ} {S : Finset (ℤ × ℤ)}
    {σ : (ℤ × ℤ) → Bool} (hS : triBallDisconnectedSet n σ = S) (h0S : 0 ∈ S)
    {y : ℤ × ℤ} (hy : y ∈ triangularExtBoundary S) :
    y ∈ triangularBall 0 n ∧ σ y = false ∧
      (σ ∈ triangularSiteInduceBoundaryEvent S y → σ ∈ pivotalSet (triBallCrossEvent n) y) := by
  obtain ⟨hy_ball, hy_false⟩ := triBallDisconnectedSet_extBoundary_false hS hy
  have hnot_cross : σ ∉ triBallCrossEvent n := fun ⟨u, huS, w, hw⟩ ↦
    (mem_triBallDisconnectedSet.mp (hS.symm ▸ h0S)).2.1
      (mem_triBoundaryCluster.mpr ⟨by simp, u, huS, w, hw⟩)
  refine ⟨hy_ball, hy_false, fun hy_ind ↦ ⟨?_, by
      rwa [show setCoord σ y false = σ by rw [← hy_false, setCoord_self]]⟩⟩
  obtain ⟨x, _, hxy, w₁, hw₁⟩ := mem_triangularSiteInduceBoundaryEvent.mp hy_ind
  have hle : σ ≤ setCoord σ y true := le_setCoord_true σ y
  have hw₁_ball : ∀ z ∈ w₁.support, z ∈ triangularBall 0 n ∧ setCoord σ y true z = true :=
    fun z hz ↦ ⟨triBallDisconnectedSet_subset_ball n σ (hS.symm ▸ (hw₁ z hz).1),
      Bool.eq_true_of_true_le ((hw₁ z hz).2 ▸ hle z)⟩
  by_cases hy_sph : y ∈ triangularSphere 0 n
  · refine ⟨y, hy_sph, w₁.append (.cons hxy .nil), fun z hz ↦ ?_⟩
    rw [Walk.support_append] at hz; rcases List.mem_append.mp hz with h1 | h2
    · exact hw₁_ball z h1
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h2
      rw [h2]; exact ⟨hy_ball, setCoord_same σ y true⟩
  · have hy_lt : triangularDist 0 y < n :=
      lt_of_le_of_ne (mem_triangularBall.mp hy_ball) fun h ↦ hy_sph (mem_triangularSphere.mpr h)
    have hu_ex : ∃ u ∈ triBoundaryCluster n σ, triangularLatticeGraph.Adj u y := by
      rcases exists_adj_triBoundaryCluster_of_notMem hy_lt
          (hS.symm ▸ (mem_triangularExtBoundary.mp hy).1) with hy_cl | h
      · obtain ⟨_, v, hvS, w₂, hw₂⟩ := mem_triBoundaryCluster.mp hy_cl
        cases w₂ with
        | nil => have := mem_triangularSphere.mp hvS; omega
        | @cons _ u _ hyu rest =>
          exact ⟨u, mem_triBoundaryCluster.mpr ⟨(hw₂ u (List.mem_cons_of_mem y
            rest.start_mem_support)).1, v, hvS, rest,
            fun z hz ↦ hw₂ z (List.mem_cons_of_mem y hz)⟩, hyu.symm⟩
      · exact h
    obtain ⟨u, hu_cl, huy⟩ := hu_ex
    obtain ⟨_, v, hvS, w₂, hw₂⟩ := mem_triBoundaryCluster.mp hu_cl
    refine ⟨v, hvS, w₁.append (.cons hxy (.cons huy.symm w₂)), fun z hz ↦ ?_⟩
    rw [Walk.support_append] at hz; rcases List.mem_append.mp hz with h1 | h2
    · exact hw₁_ball z h1
    · simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at h2
      rcases h2 with h2' | h3
      · rw [h2']; exact ⟨hy_ball, setCoord_same σ y true⟩
      · exact ⟨(hw₂ z h3).1, Bool.eq_true_of_true_le ((hw₂ z h3).2 ▸ hle z)⟩

private lemma one_sub_le_one_sub_mul_sum_pivotal_site (n : ℕ) (q : unitInterval)
    (hq : (1 : ℝ) / 2 ≤ (q : ℝ)) :
    1 - (triangularLatticeGraph.siteMeasure q).real (triBallCrossEvent n) ≤
      (1 - (q : ℝ)) * ∑ v ∈ triangularBall 0 n,
        (triangularLatticeGraph.siteMeasure q).real (pivotalSet (triBallCrossEvent n) v) := by
  classical
  let P := (triangularLatticeGraph.siteMeasure q).real
  have hPiv_prob : ∀ v : ℤ × ℤ, (1 - (q : ℝ)) * P (pivotalSet (triBallCrossEvent n) v) =
      P (pivotalSet (triBallCrossEvent n) v ∩ {σ | σ v = false}) := fun v ↦ by
    have hm_piv := measurableSet_pivotalSet (measurableSet_triBallCrossEvent n) v
    have hdiff : pivotalSet (triBallCrossEvent n) v ∩ {σ | σ v = false} =
        pivotalSet (triBallCrossEvent n) v \
          (triBallCrossEvent n ∩ pivotalSet (triBallCrossEvent n) v) := by
      ext σ; rw [inter_pivotalSet_eq_eval_true_inter]
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_and]
      exact ⟨fun ⟨hp, hf⟩ ↦ ⟨hp, fun h _ ↦ Bool.false_ne_true (hf.symm.trans h)⟩,
        fun ⟨hp, hn⟩ ↦ ⟨hp, Bool.eq_false_iff.mpr fun ht ↦ hn ht hp⟩⟩
    have hinter : P (triBallCrossEvent n ∩ pivotalSet (triBallCrossEvent n) v) =
        (q : ℝ) * P (pivotalSet (triBallCrossEvent n) v) := by
      dsimp only [P]; rw [siteMeasure_def, bernoulliHomMeasure_def]
      exact bernoulliProdMeasure_real_inter_pivotalSet _ (measurableSet_triBallCrossEvent n) v
    rw [hdiff]; dsimp only [P]
    rw [measureReal_sdiff Set.inter_subset_right
      ((measurableSet_triBallCrossEvent n).inter hm_piv) (measure_ne_top _ _)]
    dsimp only [P] at hinter; rw [hinter]; ring
  change 1 - P (triBallCrossEvent n) ≤
    (1 - (q : ℝ)) * ∑ v ∈ triangularBall 0 n, P (pivotalSet (triBallCrossEvent n) v)
  rw [Finset.mul_sum]; simp_rw [hPiv_prob]
  let A₀ : Set ((ℤ × ℤ) → Bool) :=
    {σ | σ ∉ triBallCrossEvent n ∧ 0 ∉ triBallDisconnectedSet n σ}
  let cand : Finset (Finset (ℤ × ℤ)) :=
    (triangularBall 0 n).powerset.filter fun S ↦ 0 ∈ S ∧ ∀ x ∈ S, triangularDist 0 x < n
  let A_S : Finset (ℤ × ℤ) → Set ((ℤ × ℤ) → Bool) := fun S ↦ {σ | triBallDisconnectedSet n σ = S}
  have hm_A_S : ∀ S : Finset (ℤ × ℤ), MeasurableSet (A_S S) := fun S ↦
    measurableSet_of_comap (measurableSet_comap_compl_triBallDisconnectedSet n S)
  have hdisj_S : Set.PairwiseDisjoint (cand : Set (Finset (ℤ × ℤ))) A_S :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hdisj_0S : ∀ S ∈ cand, Disjoint A₀ (A_S S) := fun _ hS ↦
    Set.disjoint_left.mpr fun _ h0 hσS ↦ h0.2 (hσS.symm ▸ (Finset.mem_filter.mp hS).2.1)
  have hpart : (triBallCrossEvent n)ᶜ = A₀ ∪ ⋃ S ∈ cand, A_S S := by
    ext σ; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, A₀, A_S, cand,
      Finset.mem_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · by_cases h0 : 0 ∈ triBallDisconnectedSet n σ
      · exact Or.inr ⟨_, ⟨triBallDisconnectedSet_subset_ball n σ, h0,
          fun x hx ↦ (mem_triBallDisconnectedSet.mp hx).1⟩, rfl⟩
      · exact Or.inl ⟨hnot, h0⟩
    · rintro (h | ⟨_, ⟨_, h0S, _⟩, hEq⟩)
      · exact h.1
      · rintro ⟨u, huS, w, hw⟩
        exact (mem_triBallDisconnectedSet.mp (hEq.symm ▸ h0S)).2.1
          (mem_triBoundaryCluster.mpr ⟨by simp, u, huS, w, hw⟩)
  have h1_sub : 1 - P (triBallCrossEvent n) = P A₀ + ∑ S ∈ cand, P (A_S S) := by
    rw [show P = (triangularLatticeGraph.siteMeasure q).real from rfl,
      ← probReal_compl_eq_one_sub (measurableSet_triBallCrossEvent n), hpart,
      measureReal_union (Set.disjoint_iUnion_right.mpr fun S ↦
        Set.disjoint_iUnion_right.mpr fun hS ↦ hdisj_0S S hS)
        (.iUnion fun _ ↦ .iUnion fun _ ↦ hm_A_S _) (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_biUnion_finset hdisj_S (fun S _ ↦ hm_A_S S)]
  have hA0_le : P A₀ ≤ ∑ v ∈ triangularBall 0 n,
      P (A₀ ∩ (pivotalSet (triBallCrossEvent n) v ∩ {σ | σ v = false})) := by
    have hsub0 : A₀ ⊆ A₀ ∩ (pivotalSet (triBallCrossEvent n) 0 ∩ {σ | σ 0 = false}) :=
      fun _ hσ ↦ let ⟨h0f, hpiv⟩ := zero_notMem_triBallDisconnectedSet_pivotal hσ.1 hσ.2
        ⟨hσ, hpiv, h0f⟩
    exact (measureReal_mono hsub0 (measure_ne_top _ _)).trans
      (Finset.single_le_sum (f := fun v ↦ P (A₀ ∩ (pivotalSet (triBallCrossEvent n) v ∩
        {σ | σ v = false}))) (fun _ _ ↦ measureReal_nonneg) (self_mem_triangularBall 0 n))
  have hAS_le : ∀ S ∈ cand, P (A_S S) ≤ ∑ v ∈ triangularBall 0 n,
      P (A_S S ∩ (pivotalSet (triBallCrossEvent n) v ∩ {σ | σ v = false})) := fun S hS ↦ by
    have h0S := (Finset.mem_filter.mp hS).2.1
    have hbd_sub : triangularExtBoundary S ⊆ triangularBall 0 n := fun y hy ↦ by
      rcases mem_triangularExtBoundary.mp hy with ⟨_, x, hxS, hxy⟩
      have h1 := triangularDist_le_add_one_of_adj 0 hxy.symm
      have h2 := (Finset.mem_filter.mp hS).2.2 x hxS; exact mem_triangularBall.mpr (by omega)
    calc P (A_S S) ≤ P (A_S S) * triangularSiteDctPhi q S :=
          le_mul_of_one_le_right measureReal_nonneg ((one_le_triangularSiteDctPhi_half S h0S).trans
            (triangularSiteDctPhi_mono S (show ⟨1 / 2, by norm_num⟩ ≤ q from hq)))
      _ = ∑ y ∈ triangularExtBoundary S, P (A_S S) * P (triangularSiteInduceBoundaryEvent S y) := by
          rw [triangularSiteDctPhi_def, Finset.mul_sum]
      _ ≤ ∑ y ∈ triangularExtBoundary S,
            P (A_S S ∩ (pivotalSet (triBallCrossEvent n) y ∩ {σ | σ y = false})) :=
          Finset.sum_le_sum fun y hy ↦ by
            rw [show P (A_S S) * P (triangularSiteInduceBoundaryEvent S y) =
                P (A_S S ∩ triangularSiteInduceBoundaryEvent S y) by
              dsimp only [P]; rw [measureReal_def, measureReal_def, measureReal_def,
                (indepSet_triBallDisconnectedSet_triangularSiteInduceBoundaryEvent n q S
                  y).measure_inter_eq_mul, ENNReal.toReal_mul]]
            exact measureReal_mono (fun σ ⟨hσS, hσind⟩ ↦
              let ⟨_, hyf, hpiv⟩ := mem_triBallDisconnectedSet_extBoundary_pivotal hσS h0S hy
              ⟨hσS, hpiv hσind, hyf⟩) (measure_ne_top _ _)
      _ ≤ ∑ v ∈ triangularBall 0 n,
            P (A_S S ∩ (pivotalSet (triBallCrossEvent n) v ∩ {σ | σ v = false})) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbd_sub fun _ _ _ ↦ measureReal_nonneg
  calc 1 - P (triBallCrossEvent n) = P A₀ + ∑ S ∈ cand, P (A_S S) := h1_sub
    _ ≤ ∑ v ∈ triangularBall 0 n, (P (A₀ ∩ (pivotalSet (triBallCrossEvent n) v ∩
            {σ | σ v = false})) + ∑ S ∈ cand,
            P (A_S S ∩ (pivotalSet (triBallCrossEvent n) v ∩ {σ | σ v = false}))) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        exact add_le_add hA0_le (Finset.sum_le_sum hAS_le)
    _ ≤ ∑ v ∈ triangularBall 0 n, P (pivotalSet (triBallCrossEvent n) v ∩ {σ | σ v = false}) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        let P_v := pivotalSet (triBallCrossEvent n) v ∩ {σ | σ v = false}
        have hm_Pv : MeasurableSet P_v :=
          (measurableSet_pivotalSet (measurableSet_triBallCrossEvent n) v).inter
            ((measurableSet_singleton false).preimage (measurable_pi_apply v))
        calc P (A₀ ∩ P_v) + ∑ S ∈ cand, P (A_S S ∩ P_v)
            = P ((A₀ ∪ ⋃ S ∈ cand, A_S S) ∩ P_v) := by
              dsimp only [P]
              rw [Set.union_inter_distrib_right, Set.iUnion₂_inter,
                measureReal_union (Set.disjoint_iUnion_right.mpr fun S ↦
                  Set.disjoint_iUnion_right.mpr fun hS ↦
                    (hdisj_0S S hS).mono Set.inter_subset_left Set.inter_subset_left)
                  (.iUnion fun _ ↦ .iUnion fun _ ↦ (hm_A_S _).inter hm_Pv)
                  (measure_ne_top _ _) (measure_ne_top _ _),
                measureReal_biUnion_finset (fun _ h₁ _ h₂ hne ↦ (hdisj_S h₁ h₂ hne).mono
                  Set.inter_subset_left Set.inter_subset_left) fun _ _ ↦ (hm_A_S _).inter hm_Pv]
          _ ≤ P P_v := measureReal_mono Set.inter_subset_right (measure_ne_top _ _)

private noncomputable def zeroExtendSite (U : Set (ℤ × ℤ)) (η : U → Bool) (v : ℤ × ℤ) :
    Bool := by
  classical exact if hv : v ∈ U then η ⟨v, hv⟩ else false

private lemma zeroExtendSite_mono (U : Set (ℤ × ℤ)) : Monotone (zeroExtendSite U) :=
  fun _ _ hle v ↦ by
    classical
    by_cases hv : v ∈ U
    · simp only [zeroExtendSite, hv, ↓reduceDIte]; exact hle ⟨v, hv⟩
    · simp only [zeroExtendSite, hv, ↓reduceDIte, le_refl]

private lemma two_mul_sub_one_le_triBallCrossEvent {p : unitInterval}
    (hp1 : (p : ℝ) < 1) (hp_half : (1 : ℝ) / 2 ≤ (p : ℝ)) (n : ℕ) :
    2 * (p : ℝ) - 1 ≤ (triangularLatticeGraph.siteMeasure p).real (triBallCrossEvent n) := by
  classical
  let F : Set (ℤ × ℤ) := (triangularBall 0 n : Set (ℤ × ℤ))
  let E_F : Set (F → Bool) := {η | zeroExtendSite F η ∈ triBallCrossEvent n}
  have hE_up : IsUpperSet E_F := fun _ _ hle ⟨u, hu, w, hw⟩ ↦
    ⟨u, hu, w, fun z hz ↦ ⟨(hw z hz).1, Bool.eq_true_of_true_le
      ((hw z hz).2 ▸ zeroExtendSite_mono F hle z)⟩⟩
  have hE_pre : triBallCrossEvent n = F.domRestrict ⁻¹' E_F := by
    ext σ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_F, mem_triBallCrossEvent]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
      forall₂_congr fun z _ ↦ and_congr_right fun hzB ↦ by
        simp only [zeroExtendSite, Set.domRestrict_apply, F, Finset.mem_coe.mpr hzB, ↓reduceDIte]
  have hres_meas : Measurable (F.domRestrict : ((ℤ × ℤ) → Bool) → (F → Bool)) :=
    Measurable.of_eval fun v ↦ measurable_pi_apply v.1
  have hmap : ∀ q : unitInterval, (triangularLatticeGraph.siteMeasure q).map F.domRestrict =
      bernoulliHomMeasure F q := fun q ↦ by
    rw [siteMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      map_domRestrict_bernoulliProdMeasure]
  have hprob_eq : ∀ q : unitInterval, (triangularLatticeGraph.siteMeasure q).real
      (triBallCrossEvent n) = multilinearExt E_F (fun _ ↦ (q : ℝ)) := fun q ↦ by
    rw [multilinearExt_const_coe_eq_bernoulliHomMeasure_real, hE_pre, ← hmap q,
      map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _))]
  let θ : ℝ → ℝ := fun s ↦ multilinearExt E_F (fun _ ↦ s)
  let g : ℝ → ℝ := fun s ↦ (1 - θ s) / (1 - s)
  have hIcc_lt1 : ∀ s ∈ Set.Icc ((1 : ℝ) / 2) (p : ℝ), s < 1 := fun _ hs ↦ lt_of_le_of_lt hs.2 hp1
  have hIcc_ne1 : ∀ s ∈ Set.Icc ((1 : ℝ) / 2) (p : ℝ), 1 - s ≠ 0 :=
    fun s hs ↦ sub_ne_zero.mpr (hIcc_lt1 s hs).ne'
  have hg_cont : ContinuousOn g (Set.Icc ((1 : ℝ) / 2) (p : ℝ)) :=
    (continuousOn_const.sub (ContDiff.comp (contDiff_multilinearExt E_F)
      (contDiff_pi.mpr fun _ ↦ contDiff_id)).continuous.continuousOn).div
      (continuousOn_const.sub continuousOn_id) hIcc_ne1
  have hg_deriv : ∀ s ∈ Set.Icc ((1 : ℝ) / 2) (p : ℝ), ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 := by
    intro s hs; let qs : unitInterval := ⟨s, by linarith [hs.1], (hIcc_lt1 s hs).le⟩
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - θ t)
        (0 - ∑ v : F, (bernoulliHomMeasure F qs).real (pivotalSet E_F v)) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_multilinearExt_const_of_isUpperSet hE_up qs)
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    refine ⟨_, HasDerivAt.div hnum hden (hIcc_ne1 s hs), ?_⟩
    have hPiv_eq : ∀ v : F, (bernoulliHomMeasure F qs).real (pivotalSet E_F v) =
        (triangularLatticeGraph.siteMeasure qs).real (pivotalSet (triBallCrossEvent n) v.1) := by
      intro v
      have hpre : pivotalSet (triBallCrossEvent n) v.1 = F.domRestrict ⁻¹' pivotalSet E_F v := by
        ext σ; simp only [Set.mem_preimage, mem_pivotalSet, hE_pre]
        have hcomm : ∀ b : Bool,
            F.domRestrict (setCoord σ v.1 b) = setCoord (F.domRestrict σ) v b := fun b ↦ by
          ext v'; by_cases hvv : v' = v
          · subst hvv; simp
          · simp [Set.domRestrict_apply, setCoord_of_ne _ _ hvv,
              setCoord_of_ne _ _ (fun h ↦ hvv (Subtype.ext h))]
        simp [hcomm]
      rw [hpre, ← hmap qs,
        map_measureReal_apply hres_meas (Set.Countable.measurableSet (Set.to_countable _))]
    have hineq := one_sub_le_one_sub_mul_sum_pivotal_site n qs hs.1
    rw [hprob_eq qs] at hineq; simp_rw [hPiv_eq]
    rw [show (∑ v : F, (triangularLatticeGraph.siteMeasure qs).real
          (pivotalSet (triBallCrossEvent n) v.1)) =
        ∑ v ∈ triangularBall 0 n, (triangularLatticeGraph.siteMeasure qs).real
          (pivotalSet (triBallCrossEvent n) v) from
      Finset.sum_coe_sort (triangularBall 0 n) (fun v ↦
        (triangularLatticeGraph.siteMeasure qs).real (pivotalSet (triBallCrossEvent n) v))]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg (1 - s))
    have hθ_qs : θ s = (bernoulliHomMeasure F qs).real E_F :=
      multilinearExt_const_coe_eq_bernoulliHomMeasure_real qs E_F
    change (0 - _) * (1 - s) - (1 - θ s) * (0 - 1) ≤ 0
    rw [hθ_qs]; dsimp only [qs] at hineq; linarith
  have hgp_le : g (p : ℝ) ≤ g ((1 : ℝ) / 2) :=
    (antitoneOn_of_deriv_nonpos (convex_Icc ((1 : ℝ) / 2) (p : ℝ)) hg_cont
      (fun s hs ↦
        (hg_deriv s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        obtain ⟨g', hg', hle0⟩ := hg_deriv s (interior_subset hs); rwa [hg'.deriv]))
      ⟨by linarith, hp_half⟩ ⟨hp_half, le_rfl⟩ hp_half
  have hθhalf_nn : 0 ≤ θ ((1 : ℝ) / 2) := by
    change 0 ≤ multilinearExt E_F (fun _ ↦ ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ))
    rw [← hprob_eq ⟨1 / 2, by norm_num⟩]; exact measureReal_nonneg
  have hstep : (1 - θ (p : ℝ)) / (1 - (p : ℝ)) ≤ 2 := by
    refine hgp_le.trans ?_
    change (1 - θ ((1 : ℝ) / 2)) / (1 - (1 : ℝ) / 2) ≤ 2
    rw [show (1 - θ ((1 : ℝ) / 2)) / (1 - (1 : ℝ) / 2) = 2 * (1 - θ ((1 : ℝ) / 2)) by ring]
    linarith
  have hstep' : 1 - θ (p : ℝ) ≤ 2 * (1 - (p : ℝ)) := (div_le_iff₀ (sub_pos.mpr hp1)).mp hstep
  rw [hprob_eq p]; change _ ≤ θ (p : ℝ); linarith

/-- **Kesten–DCT supercritical mean-field lower bound on the triangular lattice**: for every
$p \in [1 / 2, 1]$ and $v \in \mathbb{Z} \times \mathbb{Z}$,
$2p - 1 \le \theta_{\mathbb{T}}^{\mathrm{site}}(p, v)$. -/
theorem two_mul_sub_one_le_siteTheta_triangularLatticeGraph {p : unitInterval}
    (hp : (1 : ℝ) / 2 ≤ (p : ℝ)) (v : ℤ × ℤ) :
    2 * (p : ℝ) - 1 ≤ triangularLatticeGraph.siteTheta p v := by
  rw [siteTheta_triangularLatticeGraph_eq p v]
  by_cases hp1 : (p : ℝ) = 1
  · have hp_eq : p = 1 := Subtype.ext hp1; subst hp_eq
    rw [triangularLatticeGraph.siteTheta_one_of_infinite
      (Set.infinite_univ.mono fun y _ ↦ connected_triangularLatticeGraph 0 y)]; norm_num
  · have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ (triangularLatticeGraph.siteMeasure p).real (triBallCrossEvent n))
        Filter.atTop
        (nhds ((triangularLatticeGraph.siteMeasure p).real (⋂ n : ℕ, triBallCrossEvent n))) := by
      simp only [measureReal_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (tendsto_measure_iInter_atTop
          (fun n ↦ (measurableSet_triBallCrossEvent n).nullMeasurableSet)
          triBallCrossEvent_anti ⟨0, measure_ne_top _ _⟩)
    rw [siteTheta_def, ← iInter_triBallCrossEvent_eq_siteInfClusterEvent]
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      two_mul_sub_one_le_triBallCrossEvent hp_lt hp n)

/-- Strictly positive supercritical percolation density on `SimpleGraph.triangularLatticeGraph`
for every $p \in (1 / 2, 1]$ and $v \in \mathbb{Z} \times \mathbb{Z}$. -/
theorem siteTheta_triangularLatticeGraph_pos_of_half_lt {p : unitInterval}
    (hp : (1 : ℝ) / 2 < (p : ℝ)) (v : ℤ × ℤ) : 0 < triangularLatticeGraph.siteTheta p v := by
  linarith [two_mul_sub_one_le_siteTheta_triangularLatticeGraph hp.le v]

end SupercriticalMeanFieldBound

/-! ### Critical vanishing, Kesten's theorem, phase dichotomy, and witnesses -/

section CriticalProbabilityAndWitnesses

private lemma hexNorm_eq_triangularDist_zero (p : ℤ × ℤ) : hexNorm p = triangularDist 0 p := by
  apply le_antisymm
  · rw [hexNorm_le_iff]
    have h := triangularNorm_le_iff.mp (le_refl (triangularNorm p))
    rw [← triangularDist_zero_left] at h; omega
  · rw [triangularDist_zero_left, triangularNorm_le_iff]
    have h := hexNorm_le_iff.mp (le_refl (hexNorm p)); omega

/-- **Critical vanishing on the triangular lattice**: at $p = 1 / 2$,
$\theta_{\mathbb{T}}^{\mathrm{site}}(1/2, v) = 0$ for every $v \in \mathbb{Z} \times \mathbb{Z}$. -/
theorem triangularLatticeGraph_siteTheta_half (v : ℤ × ℤ) :
    triangularLatticeGraph.siteTheta ⟨1 / 2, by norm_num⟩ v = 0 := by
  rw [siteTheta_triangularLatticeGraph_eq _ v]
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hle : ∀ K : ℕ, triangularLatticeGraph.siteTheta half 0 ≤ (1 - annulusProbLB) ^ K :=
    fun K ↦ by
      have hsub : triangularLatticeGraph.siteInfClusterEvent 0 ⊆ hexArmEvent 0 0 (4 ^ K) true := by
        intro σ hσ; rw [← iInter_triBallCrossEvent_eq_siteInfClusterEvent] at hσ
        obtain ⟨u, huS, w, hw⟩ := Set.mem_iInter.mp hσ (4 ^ K)
        refine mem_walkEvent_iff.mpr ⟨0, mem_hexBall_iff.mpr (by
            rw [sub_self]; exact hexNorm_zero.le),
          u, mem_hexSphere_iff.mpr ?_, w, fun p hp ↦ ?_⟩
        · simpa [hexNorm_eq_triangularDist_zero] using mem_triangularSphere.mp huS
        · exact ⟨mem_hexBall_iff.mpr (by
            simpa [hexNorm_eq_triangularDist_zero] using mem_triangularBall.mp (hw p hp).1),
            (hw p hp).2⟩
      have hm : triangularLatticeGraph.siteTheta half 0 ≤
          (triangularLatticeGraph.siteMeasure half).real (hexArmEvent 0 0 (4 ^ K) true) :=
        measureReal_mono hsub
      have harm : (triangularLatticeGraph.siteMeasure half).real
          (hexArmEvent 0 0 (4 ^ K) true) ≤ (1 - annulusProbLB) ^ K :=
        critProb_hexArmEvent_pow_le (0 : ℤ × ℤ) (r := 0) (R := 4 ^ K) (m₀ := 1)
          (K := K) le_rfl (by omega) (by omega) true
      exact hm.trans harm
  exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith [annulusProbLB_lt_one]) (by linarith [annulusProbLB_pos]))
    (Filter.Eventually.of_forall hle)) measureReal_nonneg

/-- **Kesten's critical probability theorem for site percolation on the triangular lattice**:
$p_c^{\mathrm{site}}(\mathbb{T}, v) = 1 / 2$ for every $v \in \mathbb{Z} \times \mathbb{Z}$. -/
theorem triangularLatticeGraph_siteCritProb_eq_half (v : ℤ × ℤ) :
    triangularLatticeGraph.siteCritProb v = 1 / 2 := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  refine le_antisymm ?_ (le_csSup (triangularLatticeGraph.bddAbove_image_siteTheta_eq_zero v)
    ⟨half, triangularLatticeGraph_siteTheta_half v, rfl⟩)
  refine csSup_le ((triangularLatticeGraph.nonempty_siteTheta_eq_zero v).image _) ?_
  rintro _ ⟨q, hq0, rfl⟩; change triangularLatticeGraph.siteTheta q v = 0 at hq0
  by_contra hgt; push Not at hgt
  linarith [siteTheta_triangularLatticeGraph_pos_of_half_lt hgt v]

/-- Exact positivity characterization on `SimpleGraph.triangularLatticeGraph`:
$0 < \theta_{\mathbb{T}}^{\mathrm{site}}(p, v) \iff 1 / 2 < p$. -/
theorem triangularLatticeGraph_siteTheta_pos_iff (p : unitInterval) (v : ℤ × ℤ) :
    0 < triangularLatticeGraph.siteTheta p v ↔ 1 / 2 < (p : ℝ) := by
  refine ⟨fun hpos ↦ ?_, fun hp ↦ siteTheta_triangularLatticeGraph_pos_of_half_lt hp v⟩
  by_contra hle; push Not at hle
  have hmono := triangularLatticeGraph.siteTheta_mono
    (show p ≤ ⟨1 / 2, by norm_num⟩ from hle) v
  rw [triangularLatticeGraph_siteTheta_half v] at hmono; linarith

/-- Global subcritical and critical vanishing: for every $p \in [0, 1 / 2]$,
$\mathbb{P}_{\mathbb{T}, p}^{\mathrm{site}}(\mathcal{I}_{\mathbb{T}}^{\mathrm{site}}) = 0$. -/
theorem siteMeasure_real_siteGlobalInfEvent_triangularLatticeGraph_eq_zero_of_le_half
    {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) :
    (triangularLatticeGraph.siteMeasure p).real triangularLatticeGraph.siteGlobalInfEvent = 0 := by
  have hnull :
      triangularLatticeGraph.siteMeasure p triangularLatticeGraph.siteGlobalInfEvent = 0 := by
    rw [show triangularLatticeGraph.siteGlobalInfEvent =
      ⋃ v : ℤ × ℤ, triangularLatticeGraph.siteInfClusterEvent v by ext σ; simp]
    refine measure_iUnion_null fun v ↦ ?_
    have h0 : triangularLatticeGraph.siteTheta p v = 0 :=
      le_antisymm ((triangularLatticeGraph.siteTheta_mono
        (show p ≤ ⟨1 / 2, by norm_num⟩ from hp) v).trans
        (triangularLatticeGraph_siteTheta_half v).le) measureReal_nonneg
    rw [siteTheta_def, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top _ _)
  simp [measureReal_def, hnull]

/-- Global supercritical percolation zero–one law: for every $p \in (1 / 2, 1]$,
$\mathbb{P}_{\mathbb{T}, p}^{\mathrm{site}}(\mathcal{I}_{\mathbb{T}}^{\mathrm{site}}) = 1$. -/
theorem siteMeasure_real_siteGlobalInfEvent_triangularLatticeGraph_eq_one_of_half_lt
    {p : unitInterval} (hp : (1 : ℝ) / 2 < (p : ℝ)) :
    (triangularLatticeGraph.siteMeasure p).real triangularLatticeGraph.siteGlobalInfEvent = 1 := by
  have hloc : ∀ x : ℤ × ℤ, (triangularLatticeGraph.neighborSet x).Finite := fun x ↦ by
    rw [show triangularLatticeGraph.neighborSet x = (triangularNeighbors x : Set (ℤ × ℤ)) by
      ext y; simp]
    exact (triangularNeighbors x).finite_toSet
  refine (triangularLatticeGraph.siteMeasure_real_siteGlobalInfEvent_eq_zero_or_one
      hloc p).resolve_left ?_
  have hpos := siteTheta_triangularLatticeGraph_pos_of_half_lt hp 0
  have hle : triangularLatticeGraph.siteTheta p 0 ≤
      (triangularLatticeGraph.siteMeasure p).real triangularLatticeGraph.siteGlobalInfEvent :=
    measureReal_mono (fun _ hσ ↦ ⟨0, hσ⟩)
  linarith

/-- Positive and negative non-vacuity witness across $p_c = 1 / 2$: at $p = 1/8 < 1/6$,
$\theta_{\mathbb{T}}^{\mathrm{site}}(1/8, 0) = 0$ with tail $(3/4)^k$, whereas at $p = 3/4 > 1/2$,
$\theta_{\mathbb{T}}^{\mathrm{site}}(3/4, 0) \ge 1/2 > 0$ and
$\mathbb{P}_{3/4}(\mathcal{I}_{\mathbb{T}}^{\mathrm{site}}) = 1$. -/
theorem exists_triangular_site_subcritical_and_supercritical_witness (k : ℕ) :
    triangularLatticeGraph.siteTheta ⟨1 / 8, by norm_num⟩ 0 = 0 ∧
      (triangularLatticeGraph.siteMeasure ⟨1 / 8, by norm_num⟩).real
          (triangularReachOutsideEvent k) ≤ (3 / 4 : ℝ) ^ k ∧
      (1 : ℝ) / 2 ≤ triangularLatticeGraph.siteTheta ⟨3 / 4, by norm_num⟩ 0 ∧
      0 < triangularLatticeGraph.siteTheta ⟨3 / 4, by norm_num⟩ 0 ∧
      (triangularLatticeGraph.siteMeasure ⟨3 / 4, by norm_num⟩).real
          triangularLatticeGraph.siteGlobalInfEvent = 1 := by
  have hdecay := siteMeasure_real_triangularReachOutside_le_dctPhi_pow
    ⟨1 / 8, by norm_num⟩ {(0 : ℤ × ℤ)} (L := 1) (Finset.mem_singleton_self 0)
    (fun x hx ↦ by simp [Finset.mem_singleton.mp hx]) k
  rw [mul_one, triangularSiteDctPhi_singleton_zero] at hdecay; norm_num at hdecay
  have hsup := two_mul_sub_one_le_siteTheta_triangularLatticeGraph
    (p := ⟨3 / 4, by norm_num⟩) (by norm_num) 0
  norm_num at hsup
  exact ⟨triangularLatticeGraph_siteTheta_eq_zero_of_lt_sixth (by norm_num) 0, hdecay, hsup,
    siteTheta_triangularLatticeGraph_pos_of_half_lt (by norm_num) 0,
    siteMeasure_real_siteGlobalInfEvent_triangularLatticeGraph_eq_one_of_half_lt (by norm_num)⟩

/-- Critical sharpness witness at $p = 1 / 2$: $\theta_{\mathbb{T}}^{\mathrm{site}}(1/2, 0) = 0$
and $\mathbb{P}_{1/2}(\mathcal{I}_{\mathbb{T}}^{\mathrm{site}}) = 0$, while
$\mathbb{P}_{1/2}(\mathcal{R}_n) \ge \frac{1}{2(n + 1)}$ and
$\varphi_{1/2}^{\mathrm{site}}(S) \ge 1$ on every finite $S \ni 0$. -/
theorem exists_triangular_site_critical_sharpness_witness (n : ℕ) (S : Finset (ℤ × ℤ))
    (h0 : (0 : ℤ × ℤ) ∈ S) :
    triangularLatticeGraph.siteTheta ⟨1 / 2, by norm_num⟩ 0 = 0 ∧
      (triangularLatticeGraph.siteMeasure ⟨1 / 2, by norm_num⟩).real
          triangularLatticeGraph.siteGlobalInfEvent = 0 ∧
      (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤
        (triangularLatticeGraph.siteMeasure ⟨1 / 2, by norm_num⟩).real
          (triangularReachOutsideEvent n) ∧
      (1 : ℝ) ≤ triangularSiteDctPhi ⟨1 / 2, by norm_num⟩ S :=
  ⟨triangularLatticeGraph_siteTheta_half 0,
    siteMeasure_real_siteGlobalInfEvent_triangularLatticeGraph_eq_zero_of_le_half le_rfl,
    half_div_le_siteMeasure_real_triangularReachOutside n,
    one_le_triangularSiteDctPhi_half S h0⟩

end CriticalProbabilityAndWitnesses

end SimpleGraph
