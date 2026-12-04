module

public import PaperLib.Geometry.StrebelDessinModuli.CriticalGraphIso
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.Subdivision

/-!
# Vertex-Insertion Edge Subdivision of Critical Atlases

Enlarging the marked vertex set `V₀ ⊆ V` of a `CriticalAtlas A` within `W.criticalSet` subdivides
each critical edge `e` of `A.toRibbonGraph` into `A.subdivCount V e ≥ 1` consecutive edges whose
lengths sum to `A.edgeLen e`:

1. `CriticalAtlas.extendAtlas`: builds a compatible `CriticalAtlas` on `V ⊇ V₀` whose vertex
   charts at `z ∈ V₀` are ball restrictions `restrBallChart (A.eOf z) δ_z`, leaving outgoing ray
   germs at `V₀` definitionally unchanged.
2. `CriticalAtlas.subdivIso`: proves `(A.toRibbonGraph.subdivide (A.subdivCount V) _).Iso
   (A.extendAtlas hSub hV_crit).toRibbonGraph` with exact segment lengths.
3. `CriticalAtlas.exists_subdiv_of_const_half`: if every edge of a finer atlas `B` on `V ⊇ V₀` has
   length `1 / 2`, then every edge of `A` has half-integer length `k e / 2` and `B.toRibbonGraph`
   is isomorphic to `A.toRibbonGraph.subdivide k hk`.
4. `CriticalAtlas.exists_atlas_metricIso_subdiv_half`: conversely, if every edge of `A` has
   half-integer length `k e / 2`, then inserting the uniformly spaced half-integer points produces
   a finer atlas metric-isomorphic to `(A.toRibbonGraph.subdivide k hk, fun _ ↦ 1 / 2)`.

## Main declarations

* `TauCeti.RiemannSurface.CriticalAtlas.extendAtlas`,
  `TauCeti.RiemannSurface.CriticalAtlas.subdivCount`,
  `TauCeti.RiemannSurface.CriticalAtlas.subdivIso`.
* `TauCeti.RiemannSurface.CriticalAtlas.exists_subdiv_of_const_half`,
  `TauCeti.RiemannSurface.CriticalAtlas.exists_atlas_metricIso_subdiv_half`.
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology Metric
open scoped Manifold

namespace TauCeti.RiemannSurface

private theorem fin_sum_sub_telescope :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
      ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hEq : (fun i : Fin n ↦ f i.castSucc.succ - f i.castSucc.castSucc) =
        (fun i : Fin n ↦ f i.succ.castSucc - f i.castSucc.castSucc) :=
      funext fun i ↦ by congr 2
    rw [hEq, fin_sum_sub_telescope n (fun i ↦ f i.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

section VertexInsertion

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [PreconnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

namespace CriticalAtlas

variable {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
  {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
  {W : StrebelWitness q P L} {V₀ : Finset X}

/-- Enlarge `A : CriticalAtlas hq hP W V₀` to a super-vertex set `V ⊇ V₀` (`V ⊆ W.criticalSet`),
preserving each `z ∈ V₀` chart as a ball restriction `restrBallChart (A.eOf z) δ_z` so that
outgoing ray germs at `z ∈ V₀` are definitionally unchanged. -/
def extendAtlas (A : CriticalAtlas hq hP W V₀) {V : Finset X}
    (hSub : V₀ ⊆ V) (hV_crit : (V : Set X) ⊆ W.criticalSet) :
    CriticalAtlas hq hP W V := by
  classical
  have hδ : ∀ z : V₀, ∃ δ : ℝ, 0 < δ ∧ δ ≤ A.rOf z ∧
      (restrBallChart (A.eOf z) δ).source ∩ (V : Set X) = {z.1} := by
    intro z
    let U : Set X := (A.eOf z).source ∩ ((V.erase z.1 : Finset X) : Set X)ᶜ
    have hU_open : IsOpen U :=
      (A.eOf z).open_source.inter (V.erase z.1).finite_toSet.isClosed.isOpen_compl
    have hzU : z.1 ∈ U := ⟨A.hz_src z, fun h ↦ (Finset.mem_erase.mp h).1 rfl⟩
    have hpre_nhd : (A.eOf z).symm ⁻¹' U ∩ (A.eOf z).target ∈ 𝓝 (0 : ℂ) := by
      have h0t : (0 : ℂ) ∈ (A.eOf z).target :=
        (A.he_tgt z).symm ▸ Metric.mem_ball_self (A.hr_pos z)
      have h1 : (A.eOf z).symm ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        ((A.eOf z).continuousAt_symm h0t).preimage_mem_nhds
          (by rw [← A.he_zero z, (A.eOf z).left_inv (A.hz_src z)]; exact hU_open.mem_nhds hzU)
      exact Filter.inter_mem h1 ((A.eOf z).open_target.mem_nhds h0t)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhd
    let δ : ℝ := min ε (A.rOf z)
    have hδ_pos : 0 < δ := lt_min hε_pos (A.hr_pos z)
    refine ⟨δ, hδ_pos, min_le_right _ _, ?_⟩
    ext y; constructor
    · rintro ⟨hy_r, hy_V⟩
      have hy_s : y ∈ (A.eOf z).source := hy_r.1
      have hy_b : A.eOf z y ∈ Metric.ball (0 : ℂ) ε :=
        Metric.ball_subset_ball (min_le_left _ _) hy_r.2
      have hy_U : y ∈ U := by
        have hmem := (hε_sub hy_b).1
        rwa [mem_preimage, (A.eOf z).left_inv hy_s] at hmem
      by_contra hne
      exact hy_U.2 (Finset.mem_erase.mpr ⟨hne, hy_V⟩)
    · rintro rfl
      refine ⟨⟨A.hz_src z, ?_⟩, hSub z.2⟩
      change A.eOf z z.1 ∈ Metric.ball (0 : ℂ) δ
      rw [A.he_zero z]; exact Metric.mem_ball_self hδ_pos
  have hex_new : ∀ z : V, z.1 ∉ V₀ → ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ),
      0 < r ∧ e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ z.1 ∈ e.source ∧ e z.1 = 0 ∧
      e.target = Metric.ball 0 r ∧ e.source ⊆ (P : Set X)ᶜ ∧
      e.source ∩ (V : Set X) = {z.1} ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r, q.coeff e w =
        (((((q.order z.1).untop₀.toNat + 2 : ℕ) : ℂ) / 2) ^ 2) *
          w ^ ((q.order z.1).untop₀.toNat) := by
    intro z _
    have hz_crit : z.1 ∈ W.criticalSet := hV_crit z.2
    have hz_notP : z.1 ∉ P := W.notMem_poles_of_mem_criticalSet hz_crit
    have hz_hol : q.HolomorphicAt z.1 := hq.holomorphicAt_of_notMem hz_notP
    have hz_ord : q.order z.1 = (((q.order z.1).untop₀.toNat : ℕ) : ℤ) := by
      have hnt := hq.order_ne_top z.1
      have hnn : (0 : WithTop ℤ) ≤ q.order z.1 := by
        rw [QuadraticDifferential.order_def]; exact hz_hol.meromorphicOrderAt_nonneg
      have hne : q.order z.1 = (((q.order z.1).untop₀ : ℤ) : WithTop ℤ) :=
        (WithTop.coe_untop₀_of_ne_top hnt).symm
      have hnn' : (0 : ℤ) ≤ (q.order z.1).untop₀ := by
        rw [hne] at hnn; exact WithTop.coe_le_coe.mp hnn
      calc q.order z.1 = (((q.order z.1).untop₀ : ℤ) : WithTop ℤ) := hne
        _ = (((q.order z.1).untop₀.toNat : ℕ) : ℤ) := by
          exact_mod_cast (Int.toNat_of_nonneg hnn').symm
    let U : Set X := (P : Set X)ᶜ ∩ ((V.erase z.1 : Finset X) : Set X)ᶜ
    have hU_nhd : U ∈ 𝓝 z.1 :=
      (P.finite_toSet.isClosed.isOpen_compl.inter
        (V.erase z.1).finite_toSet.isClosed.isOpen_compl).mem_nhds
        ⟨hz_notP, fun h ↦ (Finset.mem_erase.mp h).1 rfl⟩
    obtain ⟨r, e, hr, hmax, hsrc, hzero, hsub, htgt, hcoeff⟩ :=
      exists_localFlatChart hz_hol hz_ord hU_nhd
    refine ⟨r, e, hr, hmax, hsrc, hzero, htgt, hsub.trans inter_subset_left, ?_, hcoeff⟩
    ext y; constructor
    · rintro ⟨hy_e, hy_V⟩
      by_contra hne
      exact (hsub hy_e).2 (Finset.mem_erase.mpr ⟨hne, hy_V⟩)
    · rintro rfl; exact ⟨hsrc, z.2⟩
  exact
    { hV_zero := A.hV_zero.trans hSub
      hV_crit := hV_crit
      rOf := fun z ↦ if hz : z.1 ∈ V₀ then (hδ ⟨z.1, hz⟩).choose else (hex_new z hz).choose
      eOf := fun z ↦ if hz : z.1 ∈ V₀ then
          restrBallChart (A.eOf ⟨z.1, hz⟩) (hδ ⟨z.1, hz⟩).choose
        else (hex_new z hz).choose_spec.choose
      hr_pos := fun z ↦ by
        by_cases hz : z.1 ∈ V₀
        · simp only [hz, ↓reduceDIte]; exact (hδ ⟨z.1, hz⟩).choose_spec.1
        · simp only [hz, ↓reduceDIte]; exact (hex_new z hz).choose_spec.choose_spec.1
      he_max := fun z ↦ by
        by_cases hz : z.1 ∈ V₀
        · simp only [hz, ↓reduceDIte]
          exact restrBallChart_mem_maximalAtlas (A.he_max ⟨z.1, hz⟩) _
        · simp only [hz, ↓reduceDIte]; exact (hex_new z hz).choose_spec.choose_spec.2.1
      hz_src := fun z ↦ by
        by_cases hz : z.1 ∈ V₀
        · simp only [hz, ↓reduceDIte]
          refine ⟨A.hz_src ⟨z.1, hz⟩, ?_⟩
          change A.eOf ⟨z.1, hz⟩ z.1 ∈ Metric.ball (0 : ℂ) _
          rw [A.he_zero ⟨z.1, hz⟩]; exact Metric.mem_ball_self (hδ ⟨z.1, hz⟩).choose_spec.1
        · simp only [hz, ↓reduceDIte]; exact (hex_new z hz).choose_spec.choose_spec.2.2.1
      he_zero := fun z ↦ by
        by_cases hz : z.1 ∈ V₀
        · simp only [hz, ↓reduceDIte, restrBallChart_apply]; exact A.he_zero ⟨z.1, hz⟩
        · simp only [hz, ↓reduceDIte]; exact (hex_new z hz).choose_spec.choose_spec.2.2.2.1
      he_tgt := fun z ↦ by
        by_cases hz : z.1 ∈ V₀
        · simp only [hz, ↓reduceDIte]
          exact restrBallChart_target (A.he_tgt ⟨z.1, hz⟩) (hδ ⟨z.1, hz⟩).choose_spec.2.1
        · simp only [hz, ↓reduceDIte]; exact (hex_new z hz).choose_spec.choose_spec.2.2.2.2.1
      he_poles := fun z ↦ by
        by_cases hz : z.1 ∈ V₀
        · simp only [hz, ↓reduceDIte]
          exact (restrBallChart_source_subset _ _).trans (A.he_poles ⟨z.1, hz⟩)
        · simp only [hz, ↓reduceDIte]; exact (hex_new z hz).choose_spec.choose_spec.2.2.2.2.2.1
      he_verts := fun z ↦ by
        by_cases hz : z.1 ∈ V₀
        · simp only [hz, ↓reduceDIte]; exact (hδ ⟨z.1, hz⟩).choose_spec.2.2
        · simp only [hz, ↓reduceDIte]
          exact (hex_new z hz).choose_spec.choose_spec.2.2.2.2.2.2.1
      he_coeff := fun z w hw ↦ by
        by_cases hz : z.1 ∈ V₀
        · simp only [hz, ↓reduceDIte] at hw ⊢
          have htgt := restrBallChart_target (A.he_tgt ⟨z.1, hz⟩) (hδ ⟨z.1, hz⟩).choose_spec.2.1
          rw [coeff_restrBallChart q (A.he_max ⟨z.1, hz⟩) (htgt.symm ▸ hw)]
          exact A.he_coeff ⟨z.1, hz⟩ w (Metric.ball_subset_ball (hδ ⟨z.1, hz⟩).choose_spec.2.1 hw)
        · simp only [hz, ↓reduceDIte] at hw ⊢
          exact (hex_new z hz).choose_spec.choose_spec.2.2.2.2.2.2.2 w hw }

omit [PreconnectedSpace X] in
/-- At every original vertex `z ∈ V₀`, the ray map of `A.extendAtlas hSub hV_crit` agrees
pointwise with `A.rayMap`. -/
theorem extendAtlas_rayMap (A : CriticalAtlas hq hP W V₀) {V : Finset X}
    (hSub : V₀ ⊆ V) (hV_crit : (V : Set X) ⊆ W.criticalSet)
    (d : A.Dart) (t : ℝ) :
    (A.extendAtlas hSub hV_crit).rayMap ⟨⟨d.1.1, hSub d.1.2⟩, d.2⟩ t = A.rayMap d t := by
  classical
  change ((if hz : d.1.1 ∈ V₀ then restrBallChart (A.eOf ⟨d.1.1, hz⟩) _ else _).symm
    (sectorCoord _ d.2 (t : ℂ))) = A.rayMap d t
  simp only [d.1.2, ↓reduceDIte, restrBallChart_symm_apply]
  rfl

/-- Interior hit times of `A.dartTraj d` with a super-vertex set `V`. -/
def hitSet (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) : Set ℝ :=
  {t ∈ Set.Ioo 0 (A.dartLen d) | A.dartTraj d t ∈ V}

/-- `hitSet A V d` is finite (since `A.dartTraj d` is injective on `(0, dartLen d)`). -/
theorem hitSet_finite (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) :
    (A.hitSet V d).Finite :=
  Set.Finite.of_finite_image
    (V.finite_toSet.subset fun _ ⟨_, ht, hx⟩ ↦ hx ▸ ht.2)
    (((A.dartTraj_isRegularTraj d).injOn hq hP).mono fun _ ht ↦ ht.1)

/-- The finite set of interior hit times of `A.dartTraj d` with `V`. -/
def hitFinset (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) : Finset ℝ :=
  (A.hitSet_finite V d).toFinset

/-- Membership characterization for `hitFinset A V d`. -/
@[simp] theorem mem_hitFinset (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart)
    {t : ℝ} :
    t ∈ A.hitFinset V d ↔ t ∈ Set.Ioo 0 (A.dartLen d) ∧ A.dartTraj d t ∈ V :=
  (A.hitSet_finite V d).mem_toFinset

/-- Reversing a dart reflects `hitFinset A V d` via `t ↦ A.dartLen d - t`. -/
theorem hitFinset_dartRev (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) :
    A.hitFinset V (A.dartRev d) = (A.hitFinset V d).image (fun t ↦ A.dartLen d - t) := by
  classical
  ext s
  simp only [mem_hitFinset, Finset.mem_image, A.dartLen_dartRev]
  constructor
  · rintro ⟨hs, hV⟩
    have hsub : A.dartLen d - s ∈ Set.Ioo 0 (A.dartLen d) :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨A.dartLen d - s, ⟨hsub, ?_⟩, sub_sub_cancel _ _⟩
    rwa [A.dartTraj_dartRev d hs] at hV
  · rintro ⟨t, ⟨ht, hV⟩, rfl⟩
    have hsub : A.dartLen d - t ∈ Set.Ioo 0 (A.dartLen d) :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hsub, ?_⟩
    rw [A.dartTraj_dartRev d hsub, sub_sub_cancel]
    exact hV

/-- Reversing a dart preserves the cardinality of `hitFinset A V d`. -/
theorem card_hitFinset_dartRev (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) :
    (A.hitFinset V (A.dartRev d)).card = (A.hitFinset V d).card := by
  rw [A.hitFinset_dartRev V d]
  exact Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)

/-- Number of subdivided edges replacing each edge `e` of `A.toRibbonGraph` when inserting `V`. -/
def subdivCount (A : CriticalAtlas hq hP W V₀) (V : Finset X) : A.toRibbonGraph.Edge → ℕ :=
  Quotient.lift (fun d : A.toRibbonGraph.D ↦ (A.hitFinset V (A.ofD d)).card + 1)
    fun d₁ d₂ ⟨n, hn⟩ ↦ by
      have hpow : ∀ (m : ℤ) (d : A.Dart),
          (A.hitFinset V ((A.edgeRevPerm ^ m) d)).card = (A.hitFinset V d).card := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ k ih =>
          intro d
          rw [zpow_add_one, Equiv.Perm.mul_apply, A.edgeRevPerm_apply, ih,
            A.card_hitFinset_dartRev]
        | pred k ih =>
          intro d
          have hinv : A.edgeRevPerm⁻¹ = A.edgeRevPerm := by
            refine Equiv.ext fun x ↦ ?_
            apply A.edgeRevPerm.injective
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
              A.edgeRevPerm_apply, A.edgeRevPerm_apply, A.dartRev_dartRev]
          rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, A.edgeRevPerm_apply, ih,
            A.card_hitFinset_dartRev]
      have hn' : (A.edgeRevPerm ^ n) (A.ofD d₁) = A.ofD d₂ := hn
      change (A.hitFinset V (A.ofD d₁)).card + 1 = (A.hitFinset V (A.ofD d₂)).card + 1
      rw [← hn', hpow]

/-- Evaluation of `subdivCount` on an edge `edgeOf d`. -/
@[simp] theorem subdivCount_edgeOf (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) :
    A.subdivCount V (A.toRibbonGraph.edgeOf (A.toD d)) = (A.hitFinset V d).card + 1 := rfl

/-- Every edge is subdivided into at least one edge (`0 < subdivCount A V ed`). -/
theorem subdivCount_pos (A : CriticalAtlas hq hP W V₀) (V : Finset X) (ed : A.toRibbonGraph.Edge) :
    0 < A.subdivCount V ed := by
  obtain ⟨d, rfl⟩ := A.toRibbonGraph.edgeOf_surjective ed
  change 0 < (A.hitFinset V (A.ofD d)).card + 1
  omega

/-- The sorted subdivision breakpoints `0 = t_0 < t_1 < ... < t_k = A.dartLen d` along `d`. -/
def subdivPts (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) :
    Fin ((A.hitFinset V d).card + 2) → ℝ := fun i ↦
  if h0 : i.1 = 0 then 0
  else if hlast : i.1 = (A.hitFinset V d).card + 1 then A.dartLen d
  else (A.hitFinset V d).orderEmbOfFin rfl ⟨i.1 - 1, by omega⟩

theorem subdivPts_zero (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) :
    A.subdivPts V d 0 = 0 := by
  simp [subdivPts]

theorem subdivPts_last (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) :
    A.subdivPts V d (Fin.last _) = A.dartLen d := by
  simp [subdivPts]

theorem subdivPts_interior (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart)
    (i : Fin ((A.hitFinset V d).card + 2)) (h0 : 0 < i.1)
    (hl : i.1 < (A.hitFinset V d).card + 1) :
    A.subdivPts V d i = (A.hitFinset V d).orderEmbOfFin rfl ⟨i.1 - 1, by omega⟩ := by
  simp [subdivPts, Nat.ne_of_gt h0, Nat.ne_of_lt hl]

theorem subdivPts_interior_mem (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart)
    (i : Fin ((A.hitFinset V d).card + 2)) (h0 : 0 < i.1)
    (hl : i.1 < (A.hitFinset V d).card + 1) :
    A.subdivPts V d i ∈ A.hitFinset V d := by
  rw [A.subdivPts_interior V d i h0 hl]
  exact Finset.orderEmbOfFin_mem _ rfl _

theorem subdivPts_strictMono (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart) :
    StrictMono (A.subdivPts V d) := by
  intro i j hij
  have hij' : i.1 < j.1 := hij
  by_cases hi0 : i.1 = 0
  · have hi_eq : A.subdivPts V d i = 0 := by simp [subdivPts, hi0]
    rw [hi_eq]
    by_cases hjl : j.1 = (A.hitFinset V d).card + 1
    · rw [show A.subdivPts V d j = A.dartLen d by simp [subdivPts, hjl]]
      exact A.dartLen_pos d
    · exact ((A.mem_hitFinset V d).mp (A.subdivPts_interior_mem V d j (by omega) (by omega))).1.1
  · by_cases hjl : j.1 = (A.hitFinset V d).card + 1
    · rw [show A.subdivPts V d j = A.dartLen d by simp [subdivPts, hjl]]
      exact ((A.mem_hitFinset V d).mp (A.subdivPts_interior_mem V d i (by omega) (by omega))).1.2
    · rw [A.subdivPts_interior V d i (by omega) (by omega),
        A.subdivPts_interior V d j (by omega) (by omega)]
      exact ((A.hitFinset V d).orderEmbOfFin rfl).strictMono (by
        change (i.1 - 1 : ℕ) < j.1 - 1; omega)

theorem subdivPts_open_notMem_V (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart)
    (j : Fin ((A.hitFinset V d).card + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (A.subdivPts V d j.castSucc) (A.subdivPts V d j.succ)) :
    A.dartTraj d t ∉ V := by
  intro htV
  have ht0 : 0 < t := lt_of_le_of_lt (by
    rw [← A.subdivPts_zero V d]
    exact (A.subdivPts_strictMono V d).monotone (Fin.zero_le _)) ht.1
  have htl : t < A.dartLen d := lt_of_lt_of_le ht.2 (by
    rw [← A.subdivPts_last V d]
    exact (A.subdivPts_strictMono V d).monotone (Fin.le_last _))
  have ht_hit : t ∈ A.hitFinset V d := (A.mem_hitFinset V d).mpr ⟨⟨ht0, htl⟩, htV⟩
  have hrange := Finset.range_orderEmbOfFin (A.hitFinset V d) rfl
  have ht_mem : t ∈ Set.range ((A.hitFinset V d).orderEmbOfFin rfl) := by
    rw [hrange]; exact ht_hit
  obtain ⟨m, rfl⟩ := ht_mem
  have hm_lt : m.1 + 1 < (A.hitFinset V d).card + 1 := Nat.succ_lt_succ m.2
  have heq_pt : A.subdivPts V d ⟨m.1 + 1, Nat.lt_succ_of_lt hm_lt⟩ =
      (A.hitFinset V d).orderEmbOfFin rfl m := by
    rw [A.subdivPts_interior V d ⟨m.1 + 1, Nat.lt_succ_of_lt hm_lt⟩ (Nat.succ_pos m.1) hm_lt]
    congr 1
  rw [← heq_pt] at ht
  have h1 : j.castSucc < ⟨m.1 + 1, Nat.lt_succ_of_lt hm_lt⟩ :=
    (A.subdivPts_strictMono V d).lt_iff_lt.mp ht.1
  have h2 : ⟨m.1 + 1, Nat.lt_succ_of_lt hm_lt⟩ < j.succ :=
    (A.subdivPts_strictMono V d).lt_iff_lt.mp ht.2
  have h1' : j.1 < m.1 + 1 := h1
  have h2' : m.1 + 1 < j.1 + 1 := h2
  omega

/-- Reversing a dart reflects `subdivPts` via `t ↦ A.dartLen d - t`. -/
theorem subdivPts_dartRev_val (A : CriticalAtlas hq hP W V₀) (V : Finset X) (d : A.Dart)
    {m : ℕ} (hm : m < (A.hitFinset V (A.dartRev d)).card + 2) :
    A.subdivPts V (A.dartRev d) ⟨m, hm⟩ =
      A.dartLen d - A.subdivPts V d
        ⟨(A.hitFinset V d).card + 1 - m, by have := A.card_hitFinset_dartRev V d; omega⟩ := by
  set n := (A.hitFinset V d).card
  have hcard : (A.hitFinset V (A.dartRev d)).card = n := A.card_hitFinset_dartRev V d
  let f : Fin n ↪o ℝ :=
    OrderEmbedding.ofStrictMono
      (fun k : Fin n ↦ A.dartLen d - (A.hitFinset V d).orderEmbOfFin rfl k.rev)
      (fun a b hab ↦ by
        dsimp only
        have hrev : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
        linarith [((A.hitFinset V d).orderEmbOfFin rfl).strictMono hrev])
  have hrange : Set.range f = (A.hitFinset V (A.dartRev d) : Set ℝ) := by
    ext x
    rw [A.hitFinset_dartRev V d, Finset.coe_image, mem_range, mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(A.hitFinset V d).orderEmbOfFin rfl k.rev,
        Finset.orderEmbOfFin_mem _ rfl k.rev, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ Set.range ((A.hitFinset V d).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact ht
      obtain ⟨k, rfl⟩ := ht'
      refine ⟨k.rev, ?_⟩
      change A.dartLen d - (A.hitFinset V d).orderEmbOfFin rfl k.rev.rev = _
      rw [Fin.rev_rev]
  have heq_emb : (A.hitFinset V (A.dartRev d)).orderEmbOfFin hcard = f :=
    (Finset.orderEmbOfFin_unique' hcard (f := f) fun k ↦ by
      have hk : f k ∈ Set.range f := mem_range_self k
      rw [hrange] at hk; exact hk).symm
  by_cases h0 : m = 0
  · subst h0
    have hlast : (⟨n + 1 - 0, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by ext; simp
    rw [show A.subdivPts V (A.dartRev d) ⟨0, hm⟩ = 0 by simp [subdivPts], hlast,
      A.subdivPts_last, sub_self]
  · by_cases hl : m = (A.hitFinset V (A.dartRev d)).card + 1
    · have hzero : (⟨n + 1 - m, by omega⟩ : Fin (n + 2)) = 0 := by ext; simp [hl, hcard]
      rw [show A.subdivPts V (A.dartRev d) ⟨m, hm⟩ = A.dartLen (A.dartRev d) by
          simp [subdivPts, hl],
        A.dartLen_dartRev, hzero, A.subdivPts_zero, sub_zero]
    · have h0' : 0 < m := Nat.pos_of_ne_zero h0
      have hl' : m < (A.hitFinset V (A.dartRev d)).card + 1 := by omega
      have h0_rev : 0 < n + 1 - m := by omega
      have hl_rev : n + 1 - m < n + 1 := by omega
      rw [A.subdivPts_interior V (A.dartRev d) ⟨m, hm⟩ h0' hl',
        A.subdivPts_interior V d ⟨n + 1 - m, by omega⟩ h0_rev hl_rev]
      have hcast_emb : (A.hitFinset V (A.dartRev d)).orderEmbOfFin rfl ⟨m - 1, by omega⟩ =
          (A.hitFinset V (A.dartRev d)).orderEmbOfFin hcard ⟨m - 1, by omega⟩ := by
        let g : Fin (A.hitFinset V (A.dartRev d)).card ↪o ℝ :=
          (Fin.castOrderIso hcard).toOrderEmbedding.trans
            ((A.hitFinset V (A.dartRev d)).orderEmbOfFin hcard)
        have h1 : g = (A.hitFinset V (A.dartRev d)).orderEmbOfFin rfl :=
          Finset.orderEmbOfFin_unique' rfl fun k ↦
            Finset.orderEmbOfFin_mem (A.hitFinset V (A.dartRev d)) hcard (k.cast hcard)
        exact (congrFun (congrArg DFunLike.coe h1) ⟨m - 1, by omega⟩).symm
      rw [hcast_emb, heq_emb]
      change A.dartLen d - (A.hitFinset V d).orderEmbOfFin rfl (⟨m - 1, by omega⟩ : Fin n).rev =
        A.dartLen d - (A.hitFinset V d).orderEmbOfFin rfl ⟨n + 1 - m - 1, by omega⟩
      congr 1
      refine congrArg ((A.hitFinset V d).orderEmbOfFin rfl) (Fin.ext ?_)
      rw [Fin.val_rev]
      change n - (m - 1 + 1) = n + 1 - m - 1
      omega

/-- Every subdivided segment `(subdivPts d j, subdivPts d (j+1))` matches a unique dart of the
enlarged atlas `B = A.extendAtlas hSub hV_crit`. -/
theorem exists_subdiv_dart_match (A : CriticalAtlas hq hP W V₀) {V : Finset X}
    (hSub : V₀ ⊆ V) (hV_crit : (V : Set X) ⊆ W.criticalSet)
    (d : A.Dart) (j : Fin ((A.hitFinset V d).card + 1)) :
    ∃ b : (A.extendAtlas hSub hV_crit).Dart,
      (A.extendAtlas hSub hV_crit).dartLen b =
        A.subdivPts V d j.succ - A.subdivPts V d j.castSucc ∧
      Set.EqOn ((A.extendAtlas hSub hV_crit).dartTraj b)
        (fun s ↦ A.dartTraj d (A.subdivPts V d j.castSucc + s))
        (Set.Ioo 0 (A.subdivPts V d j.succ - A.subdivPts V d j.castSucc)) := by
  let B := A.extendAtlas hSub hV_crit
  set a : ℝ := A.subdivPts V d j.castSucc
  set c : ℝ := A.subdivPts V d j.succ
  set L₀ : ℝ := c - a
  have ha_ge : 0 ≤ a := by
    rw [← A.subdivPts_zero V d]
    exact (A.subdivPts_strictMono V d).monotone (Fin.zero_le _)
  have hc_le : c ≤ A.dartLen d := by
    rw [← A.subdivPts_last V d]
    exact (A.subdivPts_strictMono V d).monotone (Fin.le_last _)
  have hL₀_pos : 0 < L₀ := sub_pos.mpr (A.subdivPts_strictMono V d Fin.castSucc_lt_succ)
  let γ : ℝ → X := fun s ↦ A.dartTraj d (a + s)
  have hγ_reg : IsRegularTraj W V 0 L₀ γ := fun s hs ↦ by
    have has_mem : a + s ∈ Set.Ioo a c := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have has_d : a + s ∈ Set.Ioo 0 (A.dartLen d) :=
      ⟨lt_of_le_of_lt ha_ge has_mem.1, lt_of_lt_of_le has_mem.2 hc_le⟩
    obtain ⟨hcrit, _, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ :=
      A.dartTraj_isRegularTraj d (a + s) has_d
    refine ⟨hcrit, A.subdivPts_open_notMem_V V d j has_mem, r, e, hr, hmax, hsrc, he0, htgt, hpol,
      hcoeff, fun u hu hsu ↦ ?_⟩
    have hmem' : a + s + u ∈ Set.Ioo 0 (A.dartLen d) :=
      ⟨by linarith [ha_ge, hsu.1], by linarith [hc_le, hsu.2]⟩
    simpa [γ, add_assoc] using hloc u hu hmem'
  have hend_V : ∀ i : Fin ((A.hitFinset V d).card + 2),
      ∃ z ∈ V,
        (i.1 < (A.hitFinset V d).card + 1 →
          Tendsto (A.dartTraj d) (𝓝[>] (A.subdivPts V d i)) (𝓝 z)) ∧
        (0 < i.1 →
          Tendsto (A.dartTraj d) (𝓝[<] (A.subdivPts V d i)) (𝓝 z)) := by
    intro i
    by_cases h0 : i.1 = 0
    · refine ⟨d.1.1, hSub d.1.2, fun _ ↦ ?_, fun h ↦ by omega⟩
      rw [show A.subdivPts V d i = 0 by simp [subdivPts, h0]]
      exact A.dartTraj_tendsto_zero d
    · by_cases hl : i.1 = (A.hitFinset V d).card + 1
      · refine ⟨(A.dartRev d).1.1, hSub (A.dartRev d).1.2, fun h ↦ by omega, fun _ ↦ ?_⟩
        rw [show A.subdivPts V d i = A.dartLen d by simp [subdivPts, hl]]
        have hca : ContinuousAt (fun t : ℝ ↦ A.dartLen d - t) (A.dartLen d) :=
          continuousAt_const.sub continuousAt_id
        have hsub_t : Tendsto (fun t : ℝ ↦ A.dartLen d - t) (𝓝[<] (A.dartLen d)) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨by simpa [sub_self] using hca.tendsto.mono_left nhdsWithin_le_nhds,
              by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht⟩
        have hev : A.dartTraj d =ᶠ[𝓝[<] (A.dartLen d)]
            fun t ↦ A.dartTraj (A.dartRev d) (A.dartLen d - t) := by
          filter_upwards [Ioo_mem_nhdsLT (A.dartLen_pos d)] with t ht
          have hsub : A.dartLen d - t ∈ Set.Ioo 0 (A.dartLen d) :=
            ⟨by linarith [ht.2], by linarith [ht.1]⟩
          rw [A.dartTraj_dartRev d hsub, sub_sub_cancel]
        exact ((A.dartTraj_tendsto_zero (A.dartRev d)).comp hsub_t).congr' hev.symm
      · have hhit := (A.mem_hitFinset V d).mp (A.subdivPts_interior_mem V d i
          (Nat.pos_of_ne_zero h0) (by omega))
        have hcont := (A.dartTraj_isRegularTraj d).continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds hhit.1)
        exact ⟨A.dartTraj d (A.subdivPts V d i), hhit.2,
          fun _ ↦ hcont.tendsto.mono_left nhdsWithin_le_nhds,
          fun _ ↦ hcont.tendsto.mono_left nhdsWithin_le_nhds⟩
  have hγ_max : ∀ T' > L₀, ∀ γ' : ℝ → X, IsRegularTraj W V 0 T' γ' →
      Set.EqOn γ' γ (Set.Ioo 0 L₀) → False := by
    intro T' hT' γ' hγ' hEq'
    obtain ⟨z, hzV, _, hz_lim⟩ := hend_V j.succ
    have hca : ContinuousAt (fun s : ℝ ↦ a + s) L₀ := continuousAt_const.add continuousAt_id
    have hlim_γ : Tendsto γ (𝓝[<] L₀) (𝓝 z) := by
      have hadd : Tendsto (fun s : ℝ ↦ a + s) (𝓝[<] L₀) (𝓝[<] c) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa [L₀] using hca.tendsto.mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin] with s hs
               change a + s < c; have : s < L₀ := hs; linarith⟩
      exact (hz_lim (Nat.succ_pos j.1)).comp hadd
    have hmem : L₀ ∈ Set.Ioo 0 T' := ⟨hL₀_pos, hT'⟩
    have hcont' : Tendsto γ' (𝓝[<] L₀) (𝓝 (γ' L₀)) :=
      (hγ'.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : γ' =ᶠ[𝓝[<] L₀] γ := by
      filter_upwards [Ioo_mem_nhdsLT hL₀_pos] with s hs; exact hEq' hs
    have hval : γ' L₀ = z := tendsto_nhds_unique (hcont'.congr' hev) hlim_γ
    exact (hγ' L₀ hmem).2.1 (hval.symm ▸ hzV)
  have hγrev_reg : IsRegularTraj W V 0 L₀ (fun s ↦ γ (L₀ - s)) := by
    have h := hγ_reg.rev (c := L₀); rwa [sub_self, sub_zero] at h
  have hγrev_max : ∀ T' > L₀, ∀ γ' : ℝ → X, IsRegularTraj W V 0 T' γ' →
      Set.EqOn γ' (fun s ↦ γ (L₀ - s)) (Set.Ioo 0 L₀) → False := by
    intro T' hT' γ' hγ' hEq'
    obtain ⟨z, hzV, hz_lim, _⟩ := hend_V j.castSucc
    have hca : ContinuousAt (fun s : ℝ ↦ a + (L₀ - s)) L₀ :=
      continuousAt_const.add (continuousAt_const.sub continuousAt_id)
    have hlim_rev : Tendsto (fun s ↦ γ (L₀ - s)) (𝓝[<] L₀) (𝓝 z) := by
      have hsub : Tendsto (fun s : ℝ ↦ a + (L₀ - s)) (𝓝[<] L₀) (𝓝[>] a) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using hca.tendsto.mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin] with s hs
               change a < a + (L₀ - s); have : s < L₀ := hs; linarith⟩
      exact (hz_lim j.2).comp hsub
    have hmem : L₀ ∈ Set.Ioo 0 T' := ⟨hL₀_pos, hT'⟩
    have hcont' : Tendsto γ' (𝓝[<] L₀) (𝓝 (γ' L₀)) :=
      (hγ'.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : γ' =ᶠ[𝓝[<] L₀] fun s ↦ γ (L₀ - s) := by
      filter_upwards [Ioo_mem_nhdsLT hL₀_pos] with s hs; exact hEq' hs
    have hval : γ' L₀ = z := tendsto_nhds_unique (hcont'.congr' hev) hlim_rev
    exact (hγ' L₀ hmem).2.1 (hval.symm ▸ hzV)
  obtain ⟨z', j', δ, hδ_pos, hδ_le, hterm⟩ := exists_terminal_ray_of_maximal hq B.hV_zero
    B.rOf B.eOf B.hr_pos B.he_max B.hz_src B.he_zero B.he_tgt B.he_poles B.he_verts B.he_coeff
    hL₀_pos hγrev_reg hγrev_max
  let b : B.Dart := ⟨z', j'⟩
  have hEq_ray : Set.EqOn γ (B.rayMap b) (Set.Ioo 0 δ) := fun s hs ↦ by
    have h1 := hterm s hs
    simpa [sub_sub_cancel] using h1
  obtain ⟨hL₀_le, hEq⟩ := B.dartTraj_unique hδ_pos (le_trans hδ_le (min_le_left _ _))
    (show δ ≤ B.rad b.1 by
      rw [B.rad_def]
      simpa [CriticalAtlas.deg_def, CriticalAtlas.ord_def, b] using
        le_trans hδ_le (min_le_right _ _))
    hγ_reg hEq_ray
  have hlen_eq : B.dartLen b = L₀ := by
    by_contra hne
    exact hγ_max (B.dartLen b) (lt_of_le_of_ne hL₀_le (Ne.symm hne)) (B.dartTraj b)
      (B.dartTraj_isRegularTraj b) hEq.symm
  exact ⟨b, hlen_eq, hEq.symm⟩

/-- Canonical dart map from `(A.toRibbonGraph.subdivide (A.subdivCount V) _).D` into
`(A.extendAtlas hSub hV_crit).Dart`. -/
def subdivDartMap (A : CriticalAtlas hq hP W V₀) {V : Finset X}
    (hSub : V₀ ⊆ V) (hV_crit : (V : Set X) ⊆ W.criticalSet)
    (x : (A.toRibbonGraph.subdivide (A.subdivCount V) (A.subdivCount_pos V)).D) :
    (A.extendAtlas hSub hV_crit).Dart :=
  (A.exists_subdiv_dart_match hSub hV_crit (A.ofD x.1) x.2).choose

theorem dartLen_subdivDartMap (A : CriticalAtlas hq hP W V₀) {V : Finset X}
    (hSub : V₀ ⊆ V) (hV_crit : (V : Set X) ⊆ W.criticalSet)
    (x : (A.toRibbonGraph.subdivide (A.subdivCount V) (A.subdivCount_pos V)).D) :
    (A.extendAtlas hSub hV_crit).dartLen (A.subdivDartMap hSub hV_crit x) =
      A.subdivPts V (A.ofD x.1) x.2.succ - A.subdivPts V (A.ofD x.1) x.2.castSucc :=
  (A.exists_subdiv_dart_match hSub hV_crit (A.ofD x.1) x.2).choose_spec.1

theorem dartTraj_subdivDartMap (A : CriticalAtlas hq hP W V₀) {V : Finset X}
    (hSub : V₀ ⊆ V) (hV_crit : (V : Set X) ⊆ W.criticalSet)
    (x : (A.toRibbonGraph.subdivide (A.subdivCount V) (A.subdivCount_pos V)).D) :
    Set.EqOn ((A.extendAtlas hSub hV_crit).dartTraj (A.subdivDartMap hSub hV_crit x))
      (fun s ↦ A.dartTraj (A.ofD x.1) (A.subdivPts V (A.ofD x.1) x.2.castSucc + s))
      (Set.Ioo 0 (A.subdivPts V (A.ofD x.1) x.2.succ -
        A.subdivPts V (A.ofD x.1) x.2.castSucc)) :=
  (A.exists_subdiv_dart_match hSub hV_crit (A.ofD x.1) x.2).choose_spec.2

/-- **Unified vertex-insertion subdivision isomorphism**: inserting vertices `V ⊇ V₀` subdivides
`A.toRibbonGraph` into `(A.extendAtlas hSub hV_crit).toRibbonGraph`. -/
def subdivIso (A : CriticalAtlas hq hP W V₀) {V : Finset X}
    (hSub : V₀ ⊆ V) (hV_crit : (V : Set X) ⊆ W.criticalSet) :
    (A.toRibbonGraph.subdivide (A.subdivCount V) (A.subdivCount_pos V)).Iso
      (A.extendAtlas hSub hV_crit).toRibbonGraph := by
  let S := A.toRibbonGraph.subdivide (A.subdivCount V) (A.subdivCount_pos V)
  let B := A.extendAtlas hSub hV_crit
  let f : S.D → B.Dart := A.subdivDartMap hSub hV_crit
  have hf_len : ∀ x : S.D, B.dartLen (f x) =
      A.subdivPts V (A.ofD x.1) x.2.succ - A.subdivPts V (A.ofD x.1) x.2.castSucc :=
    A.dartLen_subdivDartMap hSub hV_crit
  have hf_traj : ∀ x : S.D, Set.EqOn (B.dartTraj (f x))
      (fun s ↦ A.dartTraj (A.ofD x.1) (A.subdivPts V (A.ofD x.1) x.2.castSucc + s))
      (Set.Ioo 0 (B.dartLen (f x))) := fun x ↦ by
    rw [hf_len x]; exact A.dartTraj_subdivDartMap hSub hV_crit x
  have h_eq_of_traj : ∀ {x : S.D} {b : B.Dart},
      Set.EqOn (B.dartTraj b)
        (fun s ↦ A.dartTraj (A.ofD x.1) (A.subdivPts V (A.ofD x.1) x.2.castSucc + s))
        (Set.Ioo 0 (min (B.dartLen b) (B.dartLen (f x)))) → b = f x := by
    intro x b hEq
    have hpos : 0 < min (min (B.dartLen b) (B.dartLen (f x)))
        (min (B.rad b.1) (B.rad (f x).1)) :=
      lt_min (lt_min (B.dartLen_pos b) (B.dartLen_pos (f x)))
        (lt_min (B.rad_pos b.1) (B.rad_pos (f x).1))
    refine B.dart_eq_of_rayMap_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    have hs_min : s ∈ Set.Ioo 0 (min (B.dartLen b) (B.dartLen (f x))) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hs_fx : s ∈ Set.Ioo 0 (B.dartLen (f x)) :=
      ⟨hs.1, lt_of_lt_of_le hs_min.2 (min_le_right _ _)⟩
    have hs_rb : s ∈ Set.Ioo 0 (B.rad b.1) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
    have hs_rf : s ∈ Set.Ioo 0 (B.rad (f x).1) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans (min_le_right _ _) (min_le_right _ _))⟩
    rw [← B.dartTraj_eqOn_rayMap b hs_rb, ← B.dartTraj_eqOn_rayMap (f x) hs_rf,
      hEq hs_min, hf_traj x hs_fx]
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hfx
    have hlen_eq : B.dartLen (f x₁) = B.dartLen (f x₂) := congrArg B.dartLen hfx
    set L₁ := B.dartLen (f x₁)
    have hL₁_pos : 0 < L₁ := B.dartLen_pos (f x₁)
    have hhit : ∀ s ∈ Set.Ioo 0 L₁,
        A.dartTraj (A.ofD x₁.1) (A.subdivPts V (A.ofD x₁.1) x₁.2.castSucc + s) =
          A.dartTraj (A.ofD x₂.1) (A.subdivPts V (A.ofD x₂.1) x₂.2.castSucc + s) := by
      intro s hs
      have h1 := (hf_traj x₁ hs).symm
      have h2 := hf_traj x₂ (hlen_eq ▸ hs)
      rw [hfx] at h1; exact h1.trans h2
    have hmem_dom : ∀ (x : S.D) (s : ℝ), s ∈ Set.Ioo 0 (B.dartLen (f x)) →
        A.subdivPts V (A.ofD x.1) x.2.castSucc + s ∈ Set.Ioo 0 (A.dartLen (A.ofD x.1)) := by
      intro x s hs
      have h0 : 0 ≤ A.subdivPts V (A.ofD x.1) x.2.castSucc := by
        rw [← A.subdivPts_zero V (A.ofD x.1)]
        exact (A.subdivPts_strictMono V (A.ofD x.1)).monotone (Fin.zero_le _)
      have hl : A.subdivPts V (A.ofD x.1) x.2.succ ≤ A.dartLen (A.ofD x.1) := by
        rw [← A.subdivPts_last V (A.ofD x.1)]
        exact (A.subdivPts_strictMono V (A.ofD x.1)).monotone (Fin.le_last _)
      have hsl : s < A.subdivPts V (A.ofD x.1) x.2.succ - A.subdivPts V (A.ofD x.1) x.2.castSucc :=
        hf_len x ▸ hs.2
      exact ⟨by linarith [h0, hs.1], by linarith [hl, hsl]⟩
    have hs1 : L₁ / 3 ∈ Set.Ioo 0 L₁ := ⟨by linarith, by linarith⟩
    have hs2 : 2 * L₁ / 3 ∈ Set.Ioo 0 L₁ := ⟨by linarith, by linarith⟩
    have hcase1 := (A.dartTraj_eq_iff (hmem_dom x₁ _ hs1)
      (hmem_dom x₂ _ (hlen_eq ▸ hs1))).mp (hhit _ hs1)
    have hcase2 := (A.dartTraj_eq_iff (hmem_dom x₁ _ hs2)
      (hmem_dom x₂ _ (hlen_eq ▸ hs2))).mp (hhit _ hs2)
    rcases hcase1 with ⟨hd, ht1⟩ | ⟨hd, ht1⟩
    · have hpt_eq : A.subdivPts V (A.ofD x₁.1) x₁.2.castSucc =
          A.subdivPts V (A.ofD x₂.1) x₂.2.castSucc := by linarith
      rcases x₁ with ⟨d₁, j₁⟩; rcases x₂ with ⟨d₂, j₂⟩
      have hd' : d₁ = d₂ := hd.symm
      subst hd'
      have hj_eq : j₁.castSucc = j₂.castSucc :=
        (A.subdivPts_strictMono V (A.ofD d₁)).injective hpt_eq
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hj_eq)))
    · exfalso
      rcases hcase2 with ⟨hd', _⟩ | ⟨_, ht2⟩
      · exact A.dartRev_ne (A.ofD x₁.1) (hd.symm.trans hd')
      · linarith
  have hf_rev : ∀ x : S.D, f (S.edgeRev x) = B.dartRev (f x) := by
    rintro ⟨d, j⟩
    let x : S.D := ⟨d, j⟩
    let d₀ : A.Dart := A.ofD d
    have hj2 : j.1 < (A.hitFinset V d₀).card + 1 := by
      rw [← A.subdivCount_edgeOf V d₀]; exact j.2
    have hrev_val : (S.edgeRev x).2.1 = (A.hitFinset V d₀).card - j.1 := by
      have h1 : S.edgeRev x = A.toRibbonGraph.subMk (A.subdivCount V) (A.subdivCount_pos V)
          (A.toRibbonGraph.edgeRev d)
          (j.rev.cast (congrArg (A.subdivCount V) (A.toRibbonGraph.edgeOf_edgeRev d).symm)) :=
        A.toRibbonGraph.subdivide_edgeRev_subMk (A.subdivCount V) (A.subdivCount_pos V) d j
      have hcnt : A.subdivCount V (A.toRibbonGraph.edgeOf d) = (A.hitFinset V d₀).card + 1 :=
        A.subdivCount_edgeOf V d₀
      rw [h1, PaperLib.RibbonGraph.subMk_snd, Fin.val_cast, Fin.val_rev]
      omega
    have ha' : A.subdivPts V (A.ofD (S.edgeRev x).1) (S.edgeRev x).2.castSucc =
        A.dartLen d₀ - A.subdivPts V d₀ j.succ := by
      have hsub := A.subdivPts_dartRev_val V d₀ (m := (S.edgeRev x).2.1) (S.edgeRev x).2.castSucc.2
      change A.subdivPts V (A.dartRev d₀) ⟨(S.edgeRev x).2.1, _⟩ = _
      rw [hsub]
      congr 2; ext; simp only [Fin.val_succ, hrev_val]; omega
    have hc' : A.subdivPts V (A.ofD (S.edgeRev x).1) (S.edgeRev x).2.succ =
        A.dartLen d₀ - A.subdivPts V d₀ j.castSucc := by
      have hsub := A.subdivPts_dartRev_val V d₀ (m := (S.edgeRev x).2.1 + 1) (S.edgeRev x).2.succ.2
      change A.subdivPts V (A.dartRev d₀) ⟨(S.edgeRev x).2.1 + 1, _⟩ = _
      rw [hsub]
      congr 2; ext; simp only [Fin.val_castSucc, hrev_val]; omega
    have hlen_rev : B.dartLen (f (S.edgeRev x)) = B.dartLen (f x) := by
      rw [hf_len, hf_len, ha', hc']; ring
    refine (h_eq_of_traj (x := S.edgeRev x) (b := B.dartRev (f x)) ?_).symm
    intro s hs
    have hs_fx : s ∈ Set.Ioo 0 (B.dartLen (f x)) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans (min_le_left _ _) (B.dartLen_dartRev (f x)).le)⟩
    have hsub_fx : B.dartLen (f x) - s ∈ Set.Ioo 0 (B.dartLen (f x)) :=
      ⟨by linarith [hs_fx.2], by linarith [hs_fx.1]⟩
    rw [B.dartTraj_dartRev (f x) hs_fx, hf_traj x hsub_fx]
    have harg_mem : A.subdivPts V (A.ofD (S.edgeRev x).1) (S.edgeRev x).2.castSucc + s ∈
        Set.Ioo 0 (A.dartLen d₀) := by
      have h0 : 0 ≤ A.subdivPts V d₀ j.castSucc := by
        rw [← A.subdivPts_zero V d₀]
        exact (A.subdivPts_strictMono V d₀).monotone (Fin.zero_le _)
      have hl : A.subdivPts V d₀ j.succ ≤ A.dartLen d₀ := by
        rw [← A.subdivPts_last V d₀]
        exact (A.subdivPts_strictMono V d₀).monotone (Fin.le_last _)
      have hlt_s : s < A.subdivPts V d₀ j.succ - A.subdivPts V d₀ j.castSucc := hf_len x ▸ hs_fx.2
      rw [ha']
      exact ⟨by linarith [hl, hs.1], by linarith [h0, hlt_s]⟩
    change A.dartTraj d₀ _ = A.dartTraj (A.dartRev d₀) _
    rw [A.dartTraj_dartRev d₀ harg_mem]
    congr 1
    rw [hf_len x, ha']; ring
  have hf_surj : Function.Surjective f := by
    intro b
    set tmid : ℝ := B.dartLen b / 2
    have hmid : tmid ∈ Set.Ioo 0 (B.dartLen b) :=
      ⟨half_pos (B.dartLen_pos b), half_lt_self (B.dartLen_pos b)⟩
    have hx_crit : B.dartTraj b tmid ∈ W.criticalSet := (B.dartTraj_isRegularTraj b tmid hmid).1
    have hx_notV : B.dartTraj b tmid ∉ V := (B.dartTraj_isRegularTraj b tmid hmid).2.1
    have hx_notV0 : B.dartTraj b tmid ∉ V₀ := fun h ↦ hx_notV (hSub h)
    obtain ⟨d, t₀, ht₀, htx⟩ := A.exists_dartTraj_of_mem_criticalSet hx_crit hx_notV0
    have hnot_eq : ∀ i : Fin ((A.hitFinset V d).card + 2), t₀ ≠ A.subdivPts V d i := by
      intro i hi
      by_cases h0 : i.1 = 0
      · rw [show A.subdivPts V d i = 0 by simp [subdivPts, h0]] at hi; linarith [ht₀.1]
      · by_cases hl : i.1 = (A.hitFinset V d).card + 1
        · rw [show A.subdivPts V d i = A.dartLen d by simp [subdivPts, hl]] at hi
          linarith [ht₀.2]
        · have hmem := (A.mem_hitFinset V d).mp (A.subdivPts_interior_mem V d i
            (Nat.pos_of_ne_zero h0) (by omega))
          exact hx_notV (htx ▸ hi.symm ▸ hmem.2)
    have hex_j : ∃ j : Fin ((A.hitFinset V d).card + 1),
        t₀ ∈ Set.Ioo (A.subdivPts V d j.castSucc) (A.subdivPts V d j.succ) := by
      let S_lt : Finset (Fin ((A.hitFinset V d).card + 2)) :=
        Finset.univ.filter fun i ↦ A.subdivPts V d i < t₀
      have h0_mem : (0 : Fin ((A.hitFinset V d).card + 2)) ∈ S_lt :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [A.subdivPts_zero]; exact ht₀.1⟩
      let imax := S_lt.max' ⟨0, h0_mem⟩
      have himax_lt : A.subdivPts V d imax < t₀ :=
        (Finset.mem_filter.mp (Finset.max'_mem S_lt ⟨0, h0_mem⟩)).2
      have himax_ne_last : imax.1 < (A.hitFinset V d).card + 1 := by
        by_contra hge
        have hlast : imax = Fin.last _ :=
          Fin.ext (by simp only [Fin.val_last]; have := imax.2; omega)
        rw [hlast, A.subdivPts_last] at himax_lt
        linarith [ht₀.2]
      refine ⟨⟨imax.1, himax_ne_last⟩, himax_lt, ?_⟩
      by_contra hnot
      push Not at hnot
      have hlt' : A.subdivPts V d (⟨imax.1, himax_ne_last⟩ : Fin _).succ < t₀ :=
        lt_of_le_of_ne hnot (hnot_eq _).symm
      have hmem' : (⟨imax.1, himax_ne_last⟩ : Fin _).succ ∈ S_lt :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
      have hle' := Finset.le_max' S_lt _ hmem'
      have hle_val : imax.1 + 1 ≤ imax.1 := hle'
      omega
    obtain ⟨j, hj⟩ := hex_j
    let x : S.D := ⟨A.toD d, j⟩
    have hs_mem : t₀ - A.subdivPts V d j.castSucc ∈ Set.Ioo 0 (B.dartLen (f x)) := by
      rw [hf_len x]
      change t₀ - A.subdivPts V d j.castSucc ∈
        Set.Ioo 0 (A.subdivPts V d j.succ - A.subdivPts V d j.castSucc)
      exact ⟨sub_pos.mpr hj.1, by linarith [hj.2]⟩
    have htraj_hit : B.dartTraj (f x) (t₀ - A.subdivPts V d j.castSucc) = B.dartTraj b tmid := by
      rw [hf_traj x hs_mem]
      change A.dartTraj d (A.subdivPts V d j.castSucc + (t₀ - A.subdivPts V d j.castSucc)) =
        B.dartTraj b tmid
      rw [add_sub_cancel]; exact htx
    rcases (B.dartTraj_eq_iff hs_mem hmid).mp htraj_hit with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · exact ⟨x, hEq.symm⟩
    · exact ⟨S.edgeRev x, (hf_rev x).trans hEq.symm⟩
  have hf_zero : ∀ d : A.Dart,
      f (A.toRibbonGraph.subMk0 (A.subdivCount V) (A.subdivCount_pos V) (A.toD d)) =
        ⟨⟨d.1.1, hSub d.1.2⟩, d.2⟩ := by
    intro d
    let x0 : S.D := A.toRibbonGraph.subMk0 (A.subdivCount V) (A.subdivCount_pos V) (A.toD d)
    let b0 : B.Dart := ⟨⟨d.1.1, hSub d.1.2⟩, d.2⟩
    refine (h_eq_of_traj (x := x0) (b := b0) ?_).symm
    intro s hs
    have h0 : A.subdivPts V (A.ofD x0.1) x0.2.castSucc = 0 := A.subdivPts_zero V d
    change B.dartTraj b0 s = A.dartTraj d (A.subdivPts V (A.ofD x0.1) x0.2.castSucc + s)
    rw [h0, zero_add]
    have hpos : 0 < min (min (B.dartLen b0) (B.dartLen (f x0)))
        (min (B.rad b0.1) (A.rad d.1)) :=
      lt_min (lt_min (B.dartLen_pos b0) (B.dartLen_pos (f x0)))
        (lt_min (B.rad_pos b0.1) (A.rad_pos d.1))
    have hreg1 : IsRegularTraj W V 0 (min (B.dartLen b0) (B.dartLen (f x0))) (B.dartTraj b0) :=
      (B.dartTraj_isRegularTraj b0).mono (le_refl 0) (min_le_left _ _)
    have hreg2 : IsRegularTraj W V 0 (min (B.dartLen b0) (B.dartLen (f x0))) (A.dartTraj d) := by
      have hreg_fx := (B.dartTraj_isRegularTraj (f x0)).mono (le_refl 0)
        (min_le_right (B.dartLen b0) (B.dartLen (f x0)))
      refine fun u hu ↦ ?_
      have hu_fx : u ∈ Set.Ioo 0 (B.dartLen (f x0)) :=
        ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
      have hEq_u : B.dartTraj (f x0) u = A.dartTraj d u := by
        have h1 := hf_traj x0 hu_fx
        dsimp only at h1
        rw [h0, zero_add] at h1
        exact h1
      obtain ⟨h1, h2, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hreg_fx u hu
      rw [hEq_u] at h1 h2 hsrc he0
      refine ⟨h1, h2, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, fun v hv huv ↦ ?_⟩
      have huv_fx : u + v ∈ Set.Ioo 0 (B.dartLen (f x0)) :=
        ⟨huv.1, lt_of_lt_of_le huv.2 (min_le_right _ _)⟩
      have hEq_uv : B.dartTraj (f x0) (u + v) = A.dartTraj d (u + v) := by
        have h1 := hf_traj x0 huv_fx
        dsimp only at h1
        rw [h0, zero_add] at h1
        exact h1
      rw [← hEq_uv]
      exact hloc v hv huv
    have hmid : min (min (B.dartLen b0) (B.dartLen (f x0))) (min (B.rad b0.1) (A.rad d.1)) / 2 ∈
        Set.Ioo 0 (min (B.dartLen b0) (B.dartLen (f x0))) :=
      ⟨half_pos hpos, lt_of_lt_of_le (half_lt_self hpos) (min_le_left _ _)⟩
    have hev : B.dartTraj b0 =ᶠ[𝓝 (min (min (B.dartLen b0) (B.dartLen (f x0)))
        (min (B.rad b0.1) (A.rad d.1)) / 2)] A.dartTraj d := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show min (min (B.dartLen b0) (B.dartLen (f x0))) (min (B.rad b0.1) (A.rad d.1)) / 2 ∈
          Set.Ioo 0 (min (B.rad b0.1) (A.rad d.1)) from
          ⟨half_pos hpos, lt_of_lt_of_le (half_lt_self hpos) (min_le_right _ _)⟩)] with u hu
      have hub : u ∈ Set.Ioo 0 (B.rad b0.1) := ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
      have hua : u ∈ Set.Ioo 0 (A.rad d.1) := ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
      rw [B.dartTraj_eqOn_rayMap b0 hub, A.dartTraj_eqOn_rayMap d hua]
      exact A.extendAtlas_rayMap hSub hV_crit d u
    exact hreg1.eqOn_of_eventuallyEq hreg2 hmid hev hs
  have hf_rot : ∀ x : S.D, f (S.rot x) = B.rotPerm (f x) := by
    rintro ⟨d, j⟩
    let d₀ : A.Dart := A.ofD d
    by_cases hj : j.1 = 0
    · have hx0 : (⟨d, j⟩ : S.D) =
          A.toRibbonGraph.subMk0 (A.subdivCount V) (A.subdivCount_pos V) (A.toD d₀) :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hj))
      rw [hx0, A.toRibbonGraph.subdivide_rot_zero, hf_zero d₀]
      have hrot_d : A.toRibbonGraph.rot (A.toD d₀) = A.toD (A.rotPerm d₀) := rfl
      rw [hrot_d, hf_zero (A.rotPerm d₀)]
      rfl
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj
      let x : S.D := ⟨d, j⟩
      let y : S.D := S.rot x
      have hrot_eq : y = A.toRibbonGraph.subMk (A.subdivCount V) (A.subdivCount_pos V)
          (A.toRibbonGraph.edgeRev d)
          ⟨A.subdivCount V (A.toRibbonGraph.edgeOf (A.toRibbonGraph.edgeRev d)) - j.1, by
            have := j.2; rw [A.toRibbonGraph.edgeOf_edgeRev]; omega⟩ :=
        A.toRibbonGraph.subdivide_rot_of_pos (A.subdivCount V) (A.subdivCount_pos V) d j hj_pos
      have hfx_fst : (f x).1.1 = A.dartTraj d₀ (A.subdivPts V d₀ j.castSucc) := by
        have hhit := (A.mem_hitFinset V d₀).mp
          (A.subdivPts_interior_mem V d₀ j.castSucc hj_pos j.2)
        have hcont := (A.dartTraj_isRegularTraj d₀).continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds hhit.1)
        have hca : ContinuousAt (fun s : ℝ ↦ A.subdivPts V d₀ j.castSucc + s) 0 :=
          continuousAt_const.add continuousAt_id
        have hadd : Tendsto (fun s : ℝ ↦ A.subdivPts V d₀ j.castSucc + s) (𝓝[>] 0)
            (𝓝 (A.subdivPts V d₀ j.castSucc)) := by
          simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
        have hev : B.dartTraj (f x) =ᶠ[𝓝[>] 0]
            fun s ↦ A.dartTraj d₀ (A.subdivPts V d₀ j.castSucc + s) := by
          filter_upwards [Ioo_mem_nhdsGT (B.dartLen_pos (f x))] with s hs
          exact hf_traj x hs
        exact tendsto_nhds_unique ((B.dartTraj_tendsto_zero (f x)).congr' hev)
          (hcont.tendsto.comp hadd)
      have hfy_fst : (f y).1.1 = (f x).1.1 := by
        have hj2 : j.1 < (A.hitFinset V d₀).card + 1 := by
          rw [← A.subdivCount_edgeOf V d₀]; exact j.2
        let j_y : Fin ((A.hitFinset V (A.dartRev d₀)).card + 1) :=
          ⟨(A.hitFinset V (A.dartRev d₀)).card + 1 - j.1, by
            have := A.card_hitFinset_dartRev V d₀; omega⟩
        have hy_def : y = ⟨A.toD (A.dartRev d₀), j_y⟩ := hrot_eq
        have hpt_y : A.subdivPts V (A.dartRev d₀) j_y.castSucc =
            A.dartLen d₀ - A.subdivPts V d₀ j.castSucc := by
          have hsub := A.subdivPts_dartRev_val V d₀ (m := j_y.1) j_y.castSucc.2
          change A.subdivPts V (A.dartRev d₀) ⟨j_y.1, _⟩ = _
          rw [hsub]
          congr 2; ext
          simp only [Fin.val_castSucc, j_y]
          have := A.card_hitFinset_dartRev V d₀; omega
        have hhit := (A.mem_hitFinset V d₀).mp
          (A.subdivPts_interior_mem V d₀ j.castSucc hj_pos j.2)
        have hhit_y : A.subdivPts V (A.dartRev d₀) j_y.castSucc ∈
            Set.Ioo 0 (A.dartLen d₀) := by
          rw [hpt_y]
          exact ⟨by linarith [hhit.1.2], by linarith [hhit.1.1]⟩
        have hcont := (A.dartTraj_isRegularTraj (A.dartRev d₀)).continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds (A.dartLen_dartRev d₀ ▸ hhit_y))
        have hca : ContinuousAt (fun s : ℝ ↦ A.subdivPts V (A.dartRev d₀) j_y.castSucc + s) 0 :=
          continuousAt_const.add continuousAt_id
        have hadd : Tendsto (fun s : ℝ ↦ A.subdivPts V (A.dartRev d₀) j_y.castSucc + s) (𝓝[>] 0)
            (𝓝 (A.subdivPts V (A.dartRev d₀) j_y.castSucc)) := by
          simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
        have hev : B.dartTraj (f y) =ᶠ[𝓝[>] 0]
            fun s ↦ A.dartTraj (A.dartRev d₀) (A.subdivPts V (A.dartRev d₀) j_y.castSucc + s) := by
          filter_upwards [Ioo_mem_nhdsGT (B.dartLen_pos (f y))] with s hs
          have h := hf_traj y hs
          rw [hy_def] at h ⊢
          exact h
        have hval := tendsto_nhds_unique ((B.dartTraj_tendsto_zero (f y)).congr' hev)
          (hcont.tendsto.comp hadd)
        rw [hval, hfx_fst, hpt_y, A.dartTraj_dartRev d₀ (hpt_y ▸ hhit_y), sub_sub_cancel]
      have hnotV0 : (f x).1.1 ∉ V₀ := by
        rw [hfx_fst]
        have hhit := (A.mem_hitFinset V d₀).mp
          (A.subdivPts_interior_mem V d₀ j.castSucc hj_pos j.2)
        exact (A.dartTraj_isRegularTraj d₀ _ hhit.1).2.1
      have hdeg2 : B.deg (f x).1 = 2 := by
        have hnotZ : (f x).1.1 ∉ q.zeroFinset := fun h ↦ hnotV0 (A.hV_zero h)
        have hnotP : (f x).1.1 ∉ P := W.notMem_poles_of_mem_criticalSet (B.hV_crit (f x).1.2)
        have hhol : q.HolomorphicAt (f x).1.1 := hq.holomorphicAt_of_notMem hnotP
        have hnn : (0 : WithTop ℤ) ≤ q.order (f x).1.1 := by
          rw [QuadraticDifferential.order_def]; exact hhol.meromorphicOrderAt_nonneg
        have hle : ¬ ((0 : WithTop ℤ) < q.order (f x).1.1) := fun hgt ↦
          hnotZ ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt
            hq.order_ne_top).mpr hgt)
        have hord0 : q.order (f x).1.1 = 0 := le_antisymm (not_lt.mp hle) hnn
        simp [CriticalAtlas.deg_def, CriticalAtlas.ord_def, hord0]
      have hne_yx : f y ≠ f x := fun h ↦ by
        have hxy : y = x := hf_inj h
        have hfst := congrArg Sigma.fst hxy
        rw [hrot_eq] at hfst
        exact A.dartRev_ne d₀ hfst
      have hsame_v : (f y).1 = (f x).1 := Subtype.ext hfy_fst
      rcases hfx_eq : f x with ⟨vx, jx⟩
      rcases hfy_eq : f y with ⟨vy, jy⟩
      rw [hfx_eq, hfy_eq] at hsame_v hne_yx
      rw [hfx_eq] at hdeg2
      dsimp only at hsame_v hdeg2
      subst hsame_v
      refine Sigma.ext rfl (heq_of_eq ?_)
      have hjne : jy ≠ jx := fun h ↦ hne_yx (by rw [h])
      have hrot2 : ∀ {n : ℕ}, n = 2 → ∀ a b : Fin n, a ≠ b → a = finRotate n b := by
        rintro _ rfl a b hab
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
      exact hrot2 hdeg2 jy jx hjne
  exact
    { dart := Equiv.ofBijective (fun x ↦ B.toD (f x)) ⟨hf_inj, hf_surj⟩
      map_rot := fun x ↦ hf_rot x
      map_edgeRev := fun x ↦ hf_rev x }

/-- **Backward subdivision theorem**: if a finer atlas `B` on `V ⊇ V₀` has all edge lengths equal
to `1 / 2`, then every edge of `A` has half-integer length `k e / 2` and `B.toRibbonGraph` is
isomorphic to `A.toRibbonGraph.subdivide k hk`. -/
theorem exists_subdiv_of_const_half (A : CriticalAtlas hq hP W V₀) {V : Finset X}
    (hSub : V₀ ⊆ V) {W' : StrebelWitness q P L}
    (B : CriticalAtlas hq hP W' V) (hB : ∀ ed : B.toRibbonGraph.Edge, B.edgeLen ed = 1 / 2) :
    ∃ (k : A.toRibbonGraph.Edge → ℕ) (hk : ∀ ed, 0 < k ed),
      Nonempty ((A.toRibbonGraph.subdivide k hk).Iso B.toRibbonGraph) ∧
      ∀ ed : A.toRibbonGraph.Edge, A.edgeLen ed = (k ed : ℝ) / 2 := by
  have hV_crit : (V : Set X) ⊆ W.criticalSet := by
    rw [W.criticalSet_eq hq hP W']; exact B.hV_crit
  let B₀ := A.extendAtlas hSub hV_crit
  let φ₁ : (A.toRibbonGraph.subdivide (A.subdivCount V) (A.subdivCount_pos V)).Iso
      B₀.toRibbonGraph := A.subdivIso hSub hV_crit
  let φ₂ : B₀.toRibbonGraph.Iso B.toRibbonGraph := B₀.isoOfCriticalAtlas B
  have hφ₂ := B₀.isMetricIso_isoOfCriticalAtlas B
  have hB₀_half : ∀ b : B₀.Dart, B₀.dartLen b = 1 / 2 := fun b ↦ by
    have h1 := (PaperLib.RibbonGraph.Iso.isMetricIso_iff _ _ _).mp hφ₂
      (B₀.toRibbonGraph.edgeOf (B₀.toD b))
    rw [B₀.edgeLen_edgeOf] at h1
    exact h1.symm.trans (hB _)
  refine ⟨A.subdivCount V, A.subdivCount_pos V, ⟨φ₁.trans φ₂⟩, fun ed ↦ ?_⟩
  obtain ⟨d, rfl⟩ := A.toRibbonGraph.edgeOf_surjective ed
  change A.edgeLen (A.toRibbonGraph.edgeOf (A.toD (A.ofD d))) =
    (A.subdivCount V (A.toRibbonGraph.edgeOf (A.toD (A.ofD d))) : ℝ) / 2
  rw [A.edgeLen_edgeOf, A.subdivCount_edgeOf]
  set d₀ : A.Dart := A.ofD d
  set n : ℕ := (A.hitFinset V d₀).card
  have hstep : ∀ j : Fin (n + 1),
      A.subdivPts V d₀ j.succ - A.subdivPts V d₀ j.castSucc = 1 / 2 := fun j ↦ by
    have h1 := A.dartLen_subdivDartMap hSub hV_crit ⟨d, j⟩
    rw [hB₀_half] at h1
    exact h1.symm
  have hsum : ∑ j : Fin (n + 1), (A.subdivPts V d₀ j.succ - A.subdivPts V d₀ j.castSucc) =
      A.subdivPts V d₀ (Fin.last (n + 1)) - A.subdivPts V d₀ 0 :=
    fin_sum_sub_telescope (n + 1) (fun i : Fin (n + 2) ↦ A.subdivPts V d₀ i)
  rw [A.subdivPts_last, A.subdivPts_zero, sub_zero] at hsum
  have hsum_half : ∑ j : Fin (n + 1), (A.subdivPts V d₀ j.succ - A.subdivPts V d₀ j.castSucc) =
      ((n + 1 : ℕ) : ℝ) / 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  exact hsum.symm.trans hsum_half

/-- **Forward subdivision theorem**: if every edge of `A` has half-integer length `k e / 2`
(`0 < k e`), then inserting the uniformly spaced interior points at distance `j / 2` yields a
finer `CriticalAtlas B` on `V ⊇ V₀` metric-isomorphic to
`(A.toRibbonGraph.subdivide k hk, fun _ ↦ 1 / 2)`. -/
theorem exists_atlas_metricIso_subdiv_half (A : CriticalAtlas hq hP W V₀)
    (k : A.toRibbonGraph.Edge → ℕ) (hk : ∀ ed, 0 < k ed)
    (hlen : ∀ ed : A.toRibbonGraph.Edge, A.edgeLen ed = (k ed : ℝ) / 2) :
    ∃ (V : Finset X) (B : CriticalAtlas hq hP W V),
      V₀ ⊆ V ∧
      PaperLib.RibbonGraph.AreMetricIso (A.toRibbonGraph.subdivide k hk) (fun _ ↦ 1 / 2)
        B.toRibbonGraph B.edgeLen := by
  classical
  let kD : A.Dart → ℕ := fun d ↦ k (A.toRibbonGraph.edgeOf (A.toD d))
  have hkD_pos : ∀ d : A.Dart, 0 < kD d := fun d ↦ hk _
  have hkD_rev : ∀ d : A.Dart, kD (A.dartRev d) = kD d := fun d ↦ by
    dsimp only [kD]
    have h : A.toRibbonGraph.edgeOf (A.toD (A.dartRev d)) =
        A.toRibbonGraph.edgeOf (A.toD d) := A.toRibbonGraph.edgeOf_edgeRev (A.toD d)
    rw [h]
  have hlen_d : ∀ d : A.Dart, A.dartLen d = (kD d : ℝ) / 2 := fun d ↦ by
    rw [← A.edgeLen_edgeOf d]; exact hlen _
  let V : Finset X := V₀ ∪ Finset.univ.biUnion fun d : A.Dart ↦
    (Finset.range (kD d - 1)).image fun j : ℕ ↦ A.dartTraj d (((j + 1 : ℕ) : ℝ) / 2)
  have hSub : V₀ ⊆ V := Finset.subset_union_left
  have hV_crit : (V : Set X) ⊆ W.criticalSet := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx0 | hx1
    · exact A.hV_crit hx0
    · obtain ⟨d, _, hj⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨j, hj_lt, rfl⟩ := Finset.mem_image.mp hj
      have hj_mem : ((j + 1 : ℕ) : ℝ) / 2 ∈ Set.Ioo 0 (A.dartLen d) := by
        rw [hlen_d d]
        have hlt : j + 1 < kD d := by have := Finset.mem_range.mp hj_lt; have := hkD_pos d; omega
        exact ⟨by positivity, div_lt_div_of_pos_right (by exact_mod_cast hlt) two_pos⟩
      exact (A.dartTraj_isRegularTraj d _ hj_mem).1
  have hhit_eq : ∀ d : A.Dart,
      A.hitFinset V d = (Finset.range (kD d - 1)).image fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) / 2 := by
    intro d
    ext t
    rw [A.mem_hitFinset, Finset.mem_image]
    constructor
    · rintro ⟨ht, htV⟩
      rcases Finset.mem_union.mp htV with htV0 | htU
      · exact absurd htV0 (A.dartTraj_isRegularTraj d t ht).2.1
      · obtain ⟨d', _, hj⟩ := Finset.mem_biUnion.mp htU
        obtain ⟨j, hj_r, htraj⟩ := Finset.mem_image.mp hj
        have hj_lt : j + 1 < kD d' := by
          have := Finset.mem_range.mp hj_r; have := hkD_pos d'; omega
        have hj_mem : ((j + 1 : ℕ) : ℝ) / 2 ∈ Set.Ioo 0 (A.dartLen d') := by
          rw [hlen_d d']
          exact ⟨by positivity, div_lt_div_of_pos_right (by exact_mod_cast hj_lt) two_pos⟩
        rcases (A.dartTraj_eq_iff hj_mem ht).mp htraj with ⟨hd_eq, ht_eq⟩ | ⟨hd_eq, ht_eq⟩
        · subst hd_eq
          exact ⟨j, hj_r, ht_eq.symm⟩
        · have hk_eq : kD d = kD d' := by rw [hd_eq, hkD_rev]
          refine ⟨kD d - 2 - j, Finset.mem_range.mpr (by omega), ?_⟩
          have hsub_nat : (kD d - 2 - j + 1 : ℕ) = kD d' - (j + 1) := by omega
          rw [hsub_nat, Nat.cast_sub hj_lt.le, ht_eq, hlen_d d']
          ring
    · rintro ⟨j, hj_r, rfl⟩
      have hj_lt : j + 1 < kD d := by
        have := Finset.mem_range.mp hj_r; have := hkD_pos d; omega
      have hj_mem : ((j + 1 : ℕ) : ℝ) / 2 ∈ Set.Ioo 0 (A.dartLen d) := by
        rw [hlen_d d]
        exact ⟨by positivity, div_lt_div_of_pos_right (by exact_mod_cast hj_lt) two_pos⟩
      exact ⟨hj_mem, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, hj_r, rfl⟩⟩)⟩
  have hcard_hit : ∀ d : A.Dart, (A.hitFinset V d).card = kD d - 1 := fun d ↦ by
    rw [hhit_eq d, Finset.card_image_of_injective _ (fun a b h ↦ by
      have : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := by linarith
      exact Nat.succ_injective (by exact_mod_cast this)), Finset.card_range]
  have hk_eq : A.subdivCount V = k := by
    funext ed
    obtain ⟨d, rfl⟩ := A.toRibbonGraph.edgeOf_surjective ed
    change (A.hitFinset V (A.ofD d)).card + 1 = kD (A.ofD d)
    rw [hcard_hit (A.ofD d)]
    have := hkD_pos (A.ofD d); omega
  have hpts_eq : ∀ (d : A.Dart) (i : Fin ((A.hitFinset V d).card + 2)),
      A.subdivPts V d i = (i.1 : ℝ) / 2 := by
    intro d i
    have hn : (A.hitFinset V d).card = kD d - 1 := hcard_hit d
    let emb : Fin (A.hitFinset V d).card ↪o ℝ :=
      OrderEmbedding.ofStrictMono (fun m ↦ ((m.1 + 1 : ℕ) : ℝ) / 2)
        (fun a b hab ↦ div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hab) two_pos)
    have heq_emb : (A.hitFinset V d).orderEmbOfFin rfl = emb :=
      (Finset.orderEmbOfFin_unique' rfl (f := emb) fun m ↦
        (Finset.ext_iff.mp (hhit_eq d) (emb m)).mpr
          (Finset.mem_image.mpr ⟨m.1, Finset.mem_range.mpr (hn ▸ m.2), rfl⟩)).symm
    by_cases h0 : i.1 = 0
    · rw [show i = 0 from Fin.ext h0, A.subdivPts_zero]; simp
    · by_cases hl : i.1 = (A.hitFinset V d).card + 1
      · rw [show i = Fin.last _ from Fin.ext hl, A.subdivPts_last, hlen_d d]
        have : (A.hitFinset V d).card + 1 = kD d := by have := hkD_pos d; omega
        simp [this]
      · rw [A.subdivPts_interior V d i (Nat.pos_of_ne_zero h0) (by omega), heq_emb]
        change ((i.1 - 1 + 1 : ℕ) : ℝ) / 2 = (i.1 : ℝ) / 2
        have : i.1 - 1 + 1 = i.1 := by omega
        rw [this]
  let B := A.extendAtlas hSub hV_crit
  refine ⟨V, B, hSub, ?_⟩
  let φ_cast : (A.toRibbonGraph.subdivide k hk).Iso
      (A.toRibbonGraph.subdivide (A.subdivCount V) (A.subdivCount_pos V)) :=
    (PaperLib.RibbonGraph.Iso.refl A.toRibbonGraph).liftSubdivide hk (A.subdivCount_pos V)
      (fun ed ↦ by simp [hk_eq])
  let φ := φ_cast.trans (A.subdivIso hSub hV_crit)
  refine (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr ⟨φ, ?_⟩
  rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
  intro ed
  obtain ⟨x, rfl⟩ := (A.toRibbonGraph.subdivide k hk).edgeOf_surjective ed
  rw [PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf, PaperLib.RibbonGraph.Iso.trans_dart_apply]
  rcases hy : φ_cast.dart x with ⟨yd, yj⟩
  have hdart : (A.subdivIso hSub hV_crit).dart ⟨yd, yj⟩ =
      B.toD (A.subdivDartMap hSub hV_crit ⟨yd, yj⟩) := rfl
  rw [hdart, B.edgeLen_edgeOf, A.dartLen_subdivDartMap hSub hV_crit ⟨yd, yj⟩]
  have h1 : A.subdivPts V (A.ofD yd) yj.succ = (yj.succ.1 : ℝ) / 2 :=
    hpts_eq (A.ofD yd) yj.succ
  have h2 : A.subdivPts V (A.ofD yd) yj.castSucc = (yj.castSucc.1 : ℝ) / 2 :=
    hpts_eq (A.ofD yd) yj.castSucc
  change A.subdivPts V (A.ofD yd) yj.succ - A.subdivPts V (A.ofD yd) yj.castSucc = 1 / 2
  rw [h1, h2]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

end CriticalAtlas

end VertexInsertion

end TauCeti.RiemannSurface
