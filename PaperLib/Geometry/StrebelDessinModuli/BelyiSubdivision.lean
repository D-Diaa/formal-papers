module

public import PaperLib.Geometry.StrebelDessinModuli.AtlasScaling
public import PaperLib.Geometry.StrebelDessinModuli.BelyiGluedMonodromy
public import PaperLib.Geometry.StrebelDessinModuli.ConformalRigidity
public import PaperLib.Geometry.StrebelDessinModuli.SubdivisionAtlas
public import PaperLib.Geometry.StrebelDessinModuli.SubdivisionBelyiBridge

/-!
# Belyi--Strebel Subdivision Correspondence on the Riemann Sphere

Pure-proofs under standard Lean axioms of conjuncts **(C7)** and **(C8)** of
`IsSphereStrebelRibbonCorrespondence`:

* **Backward direction (C7)** (`exists_belyi_subdivision_of_strebelDifferential_meromorphicEq`):
  if an analytic Belyi pair `P` on `OnePoint ℂ` (via a biholomorphism `e : P.X ≃ₘ OnePoint ℂ`)
  satisfies `P.strebelDifferential.MeromorphicEq (((m : ℂ) ^ 2) • q.pullback e)` for a unit-residue
  Strebel differential `q` on `S ⊆ OnePoint ℂ` (`3 ≤ S.card`, `0 < m`), then the connected
  bipartite ribbon graph `Γ` corresponding to `P` under `isoClassEquivBipartiteRibbonGraph` has
  `ofBipartite Γ` isomorphic to a subdivision `(sphereCriticalGraph q).subdivide k hk` with edge
  lengths `sphereCriticalLength q ed = k ed / (2 * m)`.
* **Forward direction (C8)** (`exists_belyi_of_subdivision_isBipartite`):
  conversely, if `q` is unit-residue Strebel on `S` (`3 ≤ S.card`), `0 < m`, every edge length of
  `sphereCriticalGraph q` equals `k ed / (2 * m)`, and `(sphereCriticalGraph q).subdivide k hk` is
  bipartite, then there exist `P : AnalyticBelyiPair.{0}` and a biholomorphism
  `e : P.X ≃ₘ OnePoint ℂ` with `degree P.β = ((sphereCriticalGraph q).subdivide k hk).edgeCount`
  and `P.strebelDifferential.MeromorphicEq (((m : ℂ) ^ 2) • q.pullback e)`.

## Main declarations

* `TauCeti.RiemannSurface.exists_belyi_subdivision_of_strebelDifferential_meromorphicEq`
* `TauCeti.RiemannSurface.exists_belyi_of_subdivision_isBipartite`
-/

@[expose] public noncomputable section

open Filter Function IsManifold OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

open TauCeti.ThricePuncturedSphere

universe u

/-! ### 1. Combinatorial and Meromorphic Transport Lemmas -/

section Helpers

/-- Connectedness of `PaperLib.RibbonGraph.ofBipartite Γ` implies connectedness of `Γ`. -/
private theorem isConnected_of_ofBipartite {Γ : BipartiteRibbonGraph.{0}}
    (hconn : (PaperLib.RibbonGraph.ofBipartite Γ).IsConnected) : Γ.IsConnected := by
  rw [PaperLib.RibbonGraph.isConnected_iff] at hconn
  rw [BipartiteRibbonGraph.isConnected_def]
  obtain ⟨⟨d0⟩, htrans⟩ := hconn
  refine ⟨⟨d0.2⟩, ⟨fun e₁ e₂ ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := htrans.exists_smul_eq ((true, e₁) : (PaperLib.RibbonGraph.ofBipartite Γ).D)
    ((true, e₂) : (PaperLib.RibbonGraph.ofBipartite Γ).D)
  have hmem : (g : Equiv.Perm (PaperLib.RibbonGraph.ofBipartite Γ).D) ∈
      Subgroup.closure {(PaperLib.RibbonGraph.ofBipartite Γ).rot,
        (PaperLib.RibbonGraph.ofBipartite Γ).edgeRev} := by
    rw [← (PaperLib.RibbonGraph.ofBipartite Γ).monodromyGroup_def]
    exact g.2
  have hact : ∀ (σ : Equiv.Perm (PaperLib.RibbonGraph.ofBipartite Γ).D),
      σ ∈ Subgroup.closure {(PaperLib.RibbonGraph.ofBipartite Γ).rot,
        (PaperLib.RibbonGraph.ofBipartite Γ).edgeRev} →
      ∀ (x : (PaperLib.RibbonGraph.ofBipartite Γ).D),
        ∃ h ∈ Γ.rotationGroup, (σ x).2 = h x.2 := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem τ hτ =>
      rintro ⟨b, e⟩
      rcases hτ with rfl | rfl
      · cases b
        · exact ⟨Γ.rotW, Γ.rotW_mem_rotationGroup, rfl⟩
        · exact ⟨Γ.rotB, Γ.rotB_mem_rotationGroup, rfl⟩
      · exact ⟨1, Γ.rotationGroup.one_mem, rfl⟩
    | one => intro x; exact ⟨1, Γ.rotationGroup.one_mem, rfl⟩
    | mul τ₁ τ₂ _ _ ih₁ ih₂ =>
      intro x
      obtain ⟨h₂, hh₂, heq₂⟩ := ih₂ x
      obtain ⟨h₁, hh₁, heq₁⟩ := ih₁ (τ₂ x)
      refine ⟨h₁ * h₂, Γ.rotationGroup.mul_mem hh₁ hh₂, ?_⟩
      change (τ₁ (τ₂ x)).2 = h₁ (h₂ x.2)
      rw [heq₁, heq₂]
    | inv τ _ ih =>
      intro x
      obtain ⟨h, hh, heq⟩ := ih (τ⁻¹ x)
      refine ⟨h⁻¹, Γ.rotationGroup.inv_mem hh, ?_⟩
      have h1 : (τ (τ⁻¹ x)).2 = x.2 := by simp
      rw [heq] at h1
      exact (Equiv.Perm.inv_eq_iff_eq.mpr h1.symm).symm
  obtain ⟨h, hh, heq⟩ := hact g.1 hmem (true, e₁)
  refine ⟨⟨h, hh⟩, ?_⟩
  have h2 : (g.1 (true, e₁)).2 = e₂ := congrArg Prod.snd hg
  change h e₁ = e₂
  rw [← heq]
  exact h2

/-- Pulling back meromorphically equal quadratic differentials along a biholomorphism preserves
meromorphic equality. -/
private theorem meromorphicEq_pullback_diffeomorph
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {q₁ q₂ : QuadraticDifferential X} (hq : q₁.MeromorphicEq q₂)
    (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    (q₁.pullback e).MeromorphicEq (q₂.pullback e) := by
  intro y
  have hne : ∀ᶠ u in 𝓝[≠] y, e u ≠ e y :=
    eventually_nhdsWithin_of_forall fun u hu h ↦ hu (e.injective h)
  have htend : Tendsto e (𝓝[≠] y) (𝓝[≠] (e y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨e.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hne⟩
  filter_upwards [htend (hq (e y))] with u hu
  have hq_eu : q₁ (e u) = q₂ (e u) := hu
  exact ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
    simp only [QuadraticDifferential.pullback_apply, hq_eu]

/-- Pointwise pullback by a biholomorphism and its inverse cancels. -/
private theorem pullback_diffeomorph_symm
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y]
    (q : QuadraticDifferential X) (e : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) :
    (q.pullback e).pullback e.symm = q := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [← q.pullback_comp (e.symm.contMDiff.mdifferentiable (by simp))
    (e.contMDiff.mdifferentiable (by simp))]
  have hcomp : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
  rw [hcomp]
  exact q.pullback_id

/-- Pullback of a meromorphic equality `q₁.MeromorphicEq (((m : ℂ) ^ 2) • q.pullback e)` gives
`∀ x, P.β x = 0 ∨ P.β x = 1 → 2 ≤ localMultiplicity P.β x`. -/
private theorem two_le_localMultiplicity_of_strebel_meromorphicEq
    (P : AnalyticBelyiPair.{0}) (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    {q : QuadraticDifferential (OnePoint ℂ)} {S : Finset (OnePoint ℂ)} {m : ℕ}
    (hq : q.IsStrebelOn S (fun _ ↦ 1)) (hm : 0 < m)
    (hmer : P.strebelDifferential.MeromorphicEq (((m : ℂ) ^ 2) • q.pullback e))
    {x : P.X} (hx : P.β x = ((0 : ℂ) : OnePoint ℂ) ∨ P.β x = ((1 : ℂ) : OnePoint ℂ)) :
    2 ≤ localMultiplicity P.β x := by
  have hm_ne : ((m : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')
  have hord_P : P.strebelDifferential.order x =
      (((localMultiplicity P.β x : ℤ) - 2 : ℤ) : WithTop ℤ) := by
    rcases hx with h0 | h1
    · exact P.order_strebelDifferential_of_eq_zero h0
    · exact P.order_strebelDifferential_of_eq_one h1
  have hord_eq : P.strebelDifferential.order x = q.order (e x) := by
    rw [hmer.order_eq x, QuadraticDifferential.order_const_smul hm_ne,
      order_pullback_diffeomorph e (hq.meromorphicAt (e x))]
  have hmult_pos : 0 < localMultiplicity P.β x :=
    (localMultiplicity_pos_iff (Eventually.of_forall fun y ↦ P.β.holomorphic y)).mpr
      (P.β.not_eventuallyConst x)
  by_cases hmem : e x ∈ S
  · exfalso
    have hpole : q.order (e x) = ((-2 : ℤ) : WithTop ℤ) := (hq.isStrebelRingPole hmem).2.2.1
    rw [hord_P, hpole] at hord_eq
    have hint : (localMultiplicity P.β x : ℤ) - 2 = -2 := WithTop.coe_injective hord_eq
    omega
  · have hnn : (0 : WithTop ℤ) ≤ q.order (e x) := (hq.holomorphicAt_of_notMem hmem).order_nonneg
    rw [← hord_eq, hord_P] at hnn
    have hint : (0 : ℤ) ≤ (localMultiplicity P.β x : ℤ) - 2 := WithTop.coe_le_coe.mp hnn
    omega

/-- If every fiber point of `P.β` over `0` and `1` has local multiplicity at least `2`, then the
corresponding connected bipartite ribbon graph `Γ` has all vertex degrees at least `2` in
`PaperLib.RibbonGraph.ofBipartite Γ`. -/
private theorem two_le_vertexDegree_of_bipartite_corr
    (P : AnalyticBelyiPair.{0}) (Γ : BipartiteRibbonGraph.{0})
    (hcard : Fintype.card Γ.E = degree P.β) (hconn : Γ.IsConnected)
    (hcorr : AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph (degree P.β)
      (Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (degree P.β)) ⟨P, rfl⟩) =
      Quotient.mk (BipartiteRibbonGraph.connectedIsoSetoid.{0} (degree P.β))
        ⟨⟨Γ, hcard⟩, hconn⟩)
    (hmult : ∀ x : P.X,
      P.β x = ((0 : ℂ) : OnePoint ℂ) ∨ P.β x = ((1 : ℂ) : OnePoint ℂ) →
      2 ≤ localMultiplicity P.β x) :
    ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v := by
  obtain ⟨νP⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  let νΓ : Γ.E ≃ Fin (degree P.β) := (Fintype.equivFin Γ.E).trans (finCongr hcard)
  have hclass := congrArg (BipartiteRibbonGraph.connectedIsoClassEquiv.{0} (degree P.β)) hcorr
  rw [AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph_def, Equiv.trans_apply,
    Equiv.apply_symm_apply,
    AnalyticBelyiPair.isoClassEquivConnectedIsoClass_mk ⟨P, rfl⟩ νP,
    BipartiteRibbonGraph.connectedIsoClassEquiv_mk ⟨⟨Γ, hcard⟩, hconn⟩ νΓ] at hclass
  have hequiv : PermutationTriple.Equivalent
      (P.isCoveringMap_restrict.monodromyTriple νP) (Γ.toPermutationTriple νΓ) :=
    ConnectedIsoClass.mk_eq_mk_iff_equivalent.mp hclass
  have hcd := PermutationTriple.cycleData_eq_of_equivalent hequiv
  have hctB : Equiv.Perm.fullCycleType Γ.rotB =
      (P.β.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β) := by
    have h0 := congrArg (fun x ↦ x.1) hcd
    rw [PermutationTriple.cycleData_σ0, PermutationTriple.cycleData_σ0] at h0
    calc Equiv.Perm.fullCycleType Γ.rotB
        = Equiv.Perm.fullCycleType (νΓ.permCongr Γ.rotB) :=
            (Equiv.Perm.fullCycleType_permCongr νΓ Γ.rotB).symm
      _ = (Γ.toPermutationTriple νΓ).σ0.partition.parts := by
            rw [Equiv.Perm.fullCycleType_def, BipartiteRibbonGraph.toPermutationTriple_σ0]
      _ = (P.isCoveringMap_restrict.monodromyTriple νP).σ0.partition.parts := h0.symm
      _ = (P.isCoveringMap_restrict.monodromyTriple νP).σ0.fullCycleType :=
            (Equiv.Perm.fullCycleType_def _).symm
      _ = (P.β.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β) :=
            (P.map_localMultiplicity_fiber_zero νP).symm
  have hctW : Equiv.Perm.fullCycleType Γ.rotW =
      (P.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β) := by
    have h1 := congrArg (fun x ↦ x.2.1) hcd
    rw [PermutationTriple.cycleData_σ1, PermutationTriple.cycleData_σ1] at h1
    calc Equiv.Perm.fullCycleType Γ.rotW
        = Equiv.Perm.fullCycleType (νΓ.permCongr Γ.rotW) :=
            (Equiv.Perm.fullCycleType_permCongr νΓ Γ.rotW).symm
      _ = (Γ.toPermutationTriple νΓ).σ1.partition.parts := by
            rw [Equiv.Perm.fullCycleType_def, BipartiteRibbonGraph.toPermutationTriple_σ1]
      _ = (P.isCoveringMap_restrict.monodromyTriple νP).σ1.partition.parts := h1.symm
      _ = (P.isCoveringMap_restrict.monodromyTriple νP).σ1.fullCycleType :=
            (Equiv.Perm.fullCycleType_def _).symm
      _ = (P.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β) :=
            (P.map_localMultiplicity_fiber_one νP).symm
  have hno_fixB : ∀ ed : Γ.E, Γ.rotB ed ≠ ed := by
    intro ed hfix
    have hcnt : Multiset.count 1 (Equiv.Perm.fullCycleType Γ.rotB) = 0 := by
      rw [Multiset.count_eq_zero, hctB]
      rintro hmem
      obtain ⟨x, hxmem, hxeq⟩ := Multiset.mem_map.mp hmem
      have hx0 : P.β x = ((0 : ℂ) : OnePoint ℂ) := (P.β.finite_fiber _).mem_toFinset.mp hxmem
      have h2 := hmult x (Or.inl hx0)
      omega
    have hpos : 0 < Multiset.count 1 (Equiv.Perm.fullCycleType Γ.rotB) := by
      rw [Equiv.Perm.count_one_fullCycleType]
      have hnot : ed ∉ Γ.rotB.support := by simp [Equiv.Perm.mem_support, hfix]
      have hlt : Γ.rotB.support.card < Fintype.card Γ.E :=
        Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦ hnot (h (Finset.mem_univ ed))⟩
      omega
    omega
  have hno_fixW : ∀ ed : Γ.E, Γ.rotW ed ≠ ed := by
    intro ed hfix
    have hcnt : Multiset.count 1 (Equiv.Perm.fullCycleType Γ.rotW) = 0 := by
      rw [Multiset.count_eq_zero, hctW]
      rintro hmem
      obtain ⟨x, hxmem, hxeq⟩ := Multiset.mem_map.mp hmem
      have hx1 : P.β x = ((1 : ℂ) : OnePoint ℂ) := (P.β.finite_fiber _).mem_toFinset.mp hxmem
      have h2 := hmult x (Or.inr hx1)
      omega
    have hpos : 0 < Multiset.count 1 (Equiv.Perm.fullCycleType Γ.rotW) := by
      rw [Equiv.Perm.count_one_fullCycleType]
      have hnot : ed ∉ Γ.rotW.support := by simp [Equiv.Perm.mem_support, hfix]
      have hlt : Γ.rotW.support.card < Fintype.card Γ.E :=
        Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦ hnot (h (Finset.mem_univ ed))⟩
      omega
    omega
  intro v
  obtain ⟨⟨b, ed⟩, rfl⟩ := (PaperLib.RibbonGraph.ofBipartite Γ).vertexOf_surjective v
  rw [PaperLib.RibbonGraph.vertexDegree_def]
  let d₁ : (PaperLib.RibbonGraph.ofBipartite Γ).D := (b, ed)
  let d₂ : (PaperLib.RibbonGraph.ofBipartite Γ).D := (PaperLib.RibbonGraph.ofBipartite Γ).rot d₁
  have hne : d₁ ≠ d₂ := by
    intro heq
    cases b
    · exact hno_fixW ed (congrArg Prod.snd heq).symm
    · exact hno_fixB ed (congrArg Prod.snd heq).symm
  have hsub : ({d₁, d₂} : Finset (PaperLib.RibbonGraph.ofBipartite Γ).D) ⊆
      Finset.univ.filter fun d ↦ (PaperLib.RibbonGraph.ofBipartite Γ).vertexOf d =
        (PaperLib.RibbonGraph.ofBipartite Γ).vertexOf d₁ := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ d, ?_⟩
    rcases hd with rfl | rfl
    · rfl
    · exact (PaperLib.RibbonGraph.ofBipartite Γ).vertexOf_rot d₁
  calc 2 = ({d₁, d₂} : Finset (PaperLib.RibbonGraph.ofBipartite Γ).D).card :=
        (Finset.card_pair hne).symm
    _ ≤ (Finset.univ.filter fun d ↦ (PaperLib.RibbonGraph.ofBipartite Γ).vertexOf d =
          (PaperLib.RibbonGraph.ofBipartite Γ).vertexOf d₁).card := Finset.card_le_card hsub

/-- Generalized isomorphism extraction between an analytic Belyi pair `P` and `belyiGluedPair`. -/
private theorem nonempty_iso_belyiGluedPair {n : ℕ}
    (P : AnalyticBelyiPair.{0}) (hP : degree P.β = n)
    (Γ : BipartiteRibbonGraph.{0}) (hcard : Fintype.card Γ.E = n)
    (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (hcorr : AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph n
      (Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} n) ⟨P, hP⟩) =
      Quotient.mk (BipartiteRibbonGraph.connectedIsoSetoid.{0} n)
        ⟨⟨Γ, hcard⟩, hconn⟩) :
    Nonempty (P.Iso (belyiGluedPair Γ hconn hdeg)) := by
  subst hcard
  have hglued := isoClassEquivBipartiteRibbonGraph_belyiGluedPair Γ hconn hdeg
  have hq : Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (Fintype.card Γ.E)) ⟨P, hP⟩ =
      Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (Fintype.card Γ.E))
        ⟨belyiGluedPair Γ hconn hdeg, degree_belyiGluedPair Γ hconn hdeg⟩ :=
    (AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph (Fintype.card Γ.E)).injective
      (hcorr.trans hglued.symm)
  exact AnalyticBelyiPair.isoSetoid_r.mp (Quotient.exact hq)

/-- Metric isomorphism along a biholomorphism `f : Y ≃ₘ X` when `q₂ = q₁.pullback f`. -/
private theorem areMetricIso_of_pullback_eq
    {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] [IsManifold 𝓘(ℂ) 1 Y]
    {q₁ : QuadraticDifferential X} {P₁ : Finset X} {L₁ : X → ℝ}
    {hq₁ : q₁.IsStrebelOn P₁ L₁} {hP₁ : 3 ≤ P₁.card}
    {W₁ : StrebelWitness q₁ P₁ L₁} {V₁ : Finset X}
    (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (f : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    {q₂ : QuadraticDifferential Y} (heq : q₂ = q₁.pullback f)
    {P₂ : Finset Y} {L₂ : Y → ℝ}
    {hq₂ : q₂.IsStrebelOn P₂ L₂} {hP₂ : 3 ≤ P₂.card}
    {W₂ : StrebelWitness q₂ P₂ L₂}
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ (V₁.map f.symm.toEquiv.toEmbedding)) :
    PaperLib.RibbonGraph.AreMetricIso A₂.toRibbonGraph A₂.edgeLen A₁.toRibbonGraph A₁.edgeLen := by
  subst heq
  exact A₁.areMetricIso_pullback f A₂

/-- `zeroFinset` commutes with pullback by a biholomorphism on everywhere-meromorphic quadratic
differentials with finite order. -/
private theorem zeroFinset_pullback_eq
    {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) Y] [IsManifold 𝓘(ℂ) 1 Y]
    {q : QuadraticDifferential X} (f : Y ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (hm : ∀ x, q.MeromorphicAt x) (hnt : ∀ x, q.order x ≠ ⊤)
    (hmf : ∀ y, (q.pullback f).MeromorphicAt y) (hntf : ∀ y, (q.pullback f).order y ≠ ⊤) :
    (q.pullback f).zeroFinset = q.zeroFinset.map f.symm.toEquiv.toEmbedding := by
  ext y
  rw [QuadraticDifferential.mem_zeroFinset_iff hmf hntf,
    order_pullback_diffeomorph f (hm (f y)), Finset.mem_map]
  constructor
  · intro hy
    refine ⟨f y, (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mpr hy, ?_⟩
    exact f.symm_apply_apply y
  · rintro ⟨x, hx, hxy⟩
    have h1 := (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hx
    have hfx : f y = x := by
      have hxy' : f.symm x = y := hxy
      rw [← hxy', f.apply_symm_apply]
    rwa [hfx]

/-- Re-index a `StrebelWitness` along equalities of `q`, `P`, and `L` on `P`, preserving
`criticalSet`. -/
private def witnessCongr {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q₁ q₂ : QuadraticDifferential X} {P₁ P₂ : Finset X} {L₁ L₂ : X → ℝ}
    (W : StrebelWitness q₁ P₁ L₁) (hq : q₁ = q₂) (hP : P₁ = P₂)
    (hL : ∀ p ∈ P₁, L₁ p = L₂ p) : StrebelWitness q₂ P₂ L₂ := by
  subst hq; subst hP
  exact
    { U := W.U
      φ := W.φ
      ψ := W.ψ
      isOpen_U := W.isOpen_U
      mem_U := W.mem_U
      pairwise_disjoint := W.pairwise_disjoint
      dense_iUnion := W.dense_iUnion
      mapsTo_φ := W.mapsTo_φ
      mapsTo_ψ := W.mapsTo_ψ
      leftInvOn := W.leftInvOn
      rightInvOn := W.rightInvOn
      φ_zero := W.φ_zero
      mdiff_φ := W.mdiff_φ
      mdiff_ψ := W.mdiff_ψ
      coeff_pullback_φ := fun p z hz ↦ by
        rw [W.coeff_pullback_φ p z hz, hL p.1 p.2] }

private theorem criticalSet_witnessCongr {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q₁ q₂ : QuadraticDifferential X} {P₁ P₂ : Finset X} {L₁ L₂ : X → ℝ}
    (W : StrebelWitness q₁ P₁ L₁) (hq : q₁ = q₂) (hP : P₁ = P₂)
    (hL : ∀ p ∈ P₁, L₁ p = L₂ p) :
    (witnessCongr W hq hP hL).criticalSet = W.criticalSet := by
  subst hq; subst hP; rfl

end Helpers

/-! ### 2. Conjunct (C7): Belyi--Strebel Pullback Implies Metric Subdivision -/

/-- **Conjunct (C7)** of `IsSphereStrebelRibbonCorrespondence`: if `P.strebelDifferential` is
meromorphically equal to `((m : ℂ) ^ 2) • q.pullback e` for a unit-residue Strebel differential `q`
on `OnePoint ℂ` with at least `3` poles and `0 < m`, then the connected bipartite ribbon graph `Γ`
corresponding to `P` embeds as a uniform `1 / (2 m)`-subdivision of `sphereCriticalGraph q`. -/
theorem exists_belyi_subdivision_of_strebelDifferential_meromorphicEq
    (P : AnalyticBelyiPair.{0}) (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (q : QuadraticDifferential (OnePoint ℂ)) (S : Finset (OnePoint ℂ)) (m : ℕ)
    (hS : 3 ≤ S.card) (hq : q.IsStrebelOn S (fun _ ↦ 1)) (hm : 0 < m)
    (hmer : P.strebelDifferential.MeromorphicEq (((m : ℂ) ^ 2) • q.pullback e)) :
    ∃ (Γ : BipartiteRibbonGraph.{0}) (hcard : Fintype.card Γ.E = degree P.β)
      (hconn : Γ.IsConnected) (k : (sphereCriticalGraph q).Edge → ℕ) (hk : ∀ ed, 0 < k ed),
      AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph (degree P.β)
        (Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (degree P.β)) ⟨P, rfl⟩) =
        Quotient.mk (BipartiteRibbonGraph.connectedIsoSetoid.{0} (degree P.β))
          ⟨⟨Γ, hcard⟩, hconn⟩ ∧
      (∀ ed : (sphereCriticalGraph q).Edge,
        sphereCriticalLength q ed = (k ed : ℝ) / (2 * (m : ℝ))) ∧
      Nonempty
        ((PaperLib.RibbonGraph.ofBipartite Γ).Iso ((sphereCriticalGraph q).subdivide k hk)) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  obtain ⟨⟨⟨Γ, hcard⟩, hconn⟩, hcorr_symm⟩ := Quotient.exists_rep
    (AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph (degree P.β)
      (Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (degree P.β)) ⟨P, rfl⟩))
  have hcorr : AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph (degree P.β)
      (Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (degree P.β)) ⟨P, rfl⟩) =
      Quotient.mk (BipartiteRibbonGraph.connectedIsoSetoid.{0} (degree P.β))
        ⟨⟨Γ, hcard⟩, hconn⟩ := hcorr_symm.symm
  have hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v :=
    two_le_vertexDegree_of_bipartite_corr P Γ hcard hconn hcorr fun x hx ↦
      two_le_localMultiplicity_of_strebel_meromorphicEq P e hq hm hmer hx
  obtain ⟨eB⟩ := nonempty_iso_belyiGluedPair P rfl Γ hcard hconn hdeg hcorr
  let D := belyiGluedRibbon Γ hconn hdeg
  let P_D := belyiGluedPair Γ hconn hdeg
  let f : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ GluedSurface D :=
    e.symm.trans eB.toDiffeomorph
  have hmer_PB : ((GluedSurface.gluedStrebelDiff D).pullback eB.toDiffeomorph).MeromorphicEq
      (((m : ℂ) ^ 2) • q.pullback e) := by
    have h1 := meromorphicEq_pullback_diffeomorph
      (belyiGluedPair_strebelDifferential_meromorphicEq Γ hconn hdeg) eB.toDiffeomorph
    have h2 : P_D.strebelDifferential.pullback eB.toDiffeomorph = P.strebelDifferential := by
      have hcoe : (⇑eB.toDiffeomorph : P.X → P_D.X) = ⇑eB :=
        AnalyticBelyiPair.Iso.coe_toDiffeomorph eB
      rw [hcoe]
      exact eB.pullback_strebelDifferential
    rw [h2] at h1
    exact h1.symm.trans hmer
  have hmer_f : ((GluedSurface.gluedStrebelDiff D).pullback f).MeromorphicEq
      (((m : ℂ) ^ 2) • q) := by
    have h1 := meromorphicEq_pullback_diffeomorph hmer_PB e.symm
    have hlhs : ((GluedSurface.gluedStrebelDiff D).pullback eB.toDiffeomorph).pullback e.symm =
        (GluedSurface.gluedStrebelDiff D).pullback f := by
      rw [← (GluedSurface.gluedStrebelDiff D).pullback_comp
        (e.symm.contMDiff.mdifferentiable (by simp))
        (eB.toDiffeomorph.contMDiff.mdifferentiable (by simp))]
      rfl
    have hrhs : (((m : ℂ) ^ 2) • q.pullback e).pullback e.symm = ((m : ℂ) ^ 2) • q := by
      rw [QuadraticDifferential.pullback_const_smul, pullback_diffeomorph_symm]
    rwa [hlhs, hrhs] at h1
  let q₁ : QuadraticDifferential (OnePoint ℂ) := ((m : ℂ) ^ 2) • q
  have hq₁ : q₁.IsStrebelOn S (fun _ ↦ (m : ℝ) * 1) := hq.smul_sq hm_pos
  have hqD_f := (GluedSurface.isStrebelOn_gluedStrebelDiff D).pullback_diffeomorph f
  obtain ⟨hP_eq, hL_eq, hq_eq⟩ := eq_of_isStrebelOn_of_meromorphicEq hqD_f hq₁ hmer_f
  have hF : 3 ≤ D.G.faceCount := by
    rw [← GluedSurface.card_polesFinset D]
    have hcard_map : ((GluedSurface.polesFinset D).map f.symm.toEquiv.toEmbedding).card =
        (GluedSurface.polesFinset D).card := Finset.card_map _
    rw [← hcard_map, hP_eq]
    exact hS
  let A_D := GluedSurface.gluedCriticalAtlas D hF
  let W : StrebelWitness q S (fun _ ↦ 1) := hq.nonempty_witness.some
  have hcrit0 : (q.zeroFinset : Set (OnePoint ℂ)) ⊆ W.criticalSet := fun _ hz ↦
    W.zero_mem_criticalSet hq
      ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mp hz)
  let A : CriticalAtlas hq hS W q.zeroFinset :=
    (CriticalAtlas.nonempty hq hS W (Finset.Subset.refl _) hcrit0).some
  let W₁ := W.smulSq hm_pos
  let A₁ : CriticalAtlas hq₁ hS W₁ q.zeroFinset := A.smulSq hm_pos
  let V_f : Finset (OnePoint ℂ) := (GluedSurface.vertsFinset D).map f.symm.toEquiv.toEmbedding
  have hZ_eq : q₁.zeroFinset = q.zeroFinset := by
    have hm2_ne : ((m : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')
    ext z
    rw [QuadraticDifferential.mem_zeroFinset_iff hq₁.meromorphicAt hq₁.order_ne_top,
      QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top,
      QuadraticDifferential.order_const_smul hm2_ne]
  have hSub : q.zeroFinset ⊆ V_f := by
    have hqD := GluedSurface.isStrebelOn_gluedStrebelDiff D
    rw [← hZ_eq, ← hq_eq, zeroFinset_pullback_eq f hqD.meromorphicAt hqD.order_ne_top
      hqD_f.meromorphicAt hqD_f.order_ne_top]
    exact Finset.map_subset_map.mpr A_D.hV_zero
  have hV_crit : (V_f : Set (OnePoint ℂ)) ⊆ W₁.criticalSet := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    have hcritD : v ∈ (GluedSurface.gluedStrebelWitness D).criticalSet := A_D.hV_crit hv
    let W_f : StrebelWitness ((GluedSurface.gluedStrebelDiff D).pullback f)
        ((GluedSurface.polesFinset D).map f.symm.toEquiv.toEmbedding)
        (GluedSurface.poleCircum D ∘ f) :=
      (GluedSurface.gluedStrebelWitness D).pullback f
    have hmem_f : f.symm v ∈ W_f.criticalSet := by
      have heq_cs := (GluedSurface.gluedStrebelWitness D).criticalSet_pullback f
      change f.symm v ∈ ((GluedSurface.gluedStrebelWitness D).pullback f).criticalSet
      rw [heq_cs, Set.mem_preimage, f.apply_symm_apply]
      exact hcritD
    have hcs_eq : W_f.criticalSet = W₁.criticalSet := by
      let W_f' : StrebelWitness q₁ S (fun _ ↦ (m : ℝ) * 1) :=
        witnessCongr W_f hq_eq hP_eq hL_eq
      rw [← criticalSet_witnessCongr W_f hq_eq hP_eq hL_eq]
      exact StrebelWitness.criticalSet_eq hq₁ hS W_f' W₁
    rwa [← hcs_eq]
  have hSub₁ : q₁.zeroFinset ⊆ V_f := hZ_eq ▸ hSub
  let B : CriticalAtlas hq₁ hS W₁ V_f :=
    (CriticalAtlas.nonempty hq₁ hS W₁ hSub₁ hV_crit).some
  have hB_AD : PaperLib.RibbonGraph.AreMetricIso B.toRibbonGraph B.edgeLen
      A_D.toRibbonGraph A_D.edgeLen :=
    areMetricIso_of_pullback_eq A_D f hq_eq.symm B
  have hB_Γ : PaperLib.RibbonGraph.AreMetricIso B.toRibbonGraph B.edgeLen
      (PaperLib.RibbonGraph.ofBipartite Γ) (fun _ ↦ 1 / 2) :=
    hB_AD.trans (GluedSurface.gluedCriticalAtlas_areMetricIso D hF)
  obtain ⟨ψB, hψB⟩ := (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp hB_Γ
  have hB_half : ∀ ed : B.toRibbonGraph.Edge, B.edgeLen ed = 1 / 2 := fun ed ↦ by
    exact ((PaperLib.RibbonGraph.Iso.isMetricIso_iff _ _ _).mp hψB ed).symm
  obtain ⟨k₁, hk₁, ⟨ψ_sub⟩, hlen₁⟩ := A₁.exists_subdiv_of_const_half hSub B hB_half
  obtain ⟨φ₀, hφ₀⟩ :=
    (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp (sphereCriticalGraph_areMetricIso_atlas A)
  obtain ⟨ψ₁, hψ₁⟩ := A.exists_iso_of_smulSq hm_pos A₁
  let χ : A₁.toRibbonGraph.Iso (sphereCriticalGraph q) := ψ₁.trans φ₀.symm
  let k : (sphereCriticalGraph q).Edge → ℕ := fun ed ↦ k₁ (χ.edgeEquiv.symm ed)
  have hk : ∀ ed, 0 < k ed := fun ed ↦ hk₁ _
  have hlen_q : ∀ ed : (sphereCriticalGraph q).Edge,
      sphereCriticalLength q ed = (k ed : ℝ) / (2 * (m : ℝ)) := by
    intro ed
    let ed₁ : A₁.toRibbonGraph.Edge := χ.edgeEquiv.symm ed
    have hA1 : A₁.edgeLen ed₁ = (k ed : ℝ) / 2 := hlen₁ ed₁
    have hA : A₁.edgeLen ed₁ = (m : ℝ) * A.edgeLen (ψ₁.edgeEquiv ed₁) := hψ₁ ed₁
    have hφ : A.edgeLen (ψ₁.edgeEquiv ed₁) =
        sphereCriticalLength q (φ₀.edgeEquiv.symm (ψ₁.edgeEquiv ed₁)) := by
      have h := (PaperLib.RibbonGraph.Iso.isMetricIso_iff _ _ _).mp hφ₀
        (φ₀.edgeEquiv.symm (ψ₁.edgeEquiv ed₁))
      simpa [Equiv.apply_symm_apply] using h
    have hχ_eq : φ₀.edgeEquiv.symm (ψ₁.edgeEquiv ed₁) = ed := by
      have h1 : χ.edgeEquiv ed₁ = φ₀.edgeEquiv.symm (ψ₁.edgeEquiv ed₁) := by
        dsimp only [χ]
        rw [PaperLib.RibbonGraph.Iso.edgeEquiv_trans, Equiv.trans_apply,
          PaperLib.RibbonGraph.Iso.edgeEquiv_symm]
      rw [← h1]
      exact χ.edgeEquiv.apply_symm_apply ed
    rw [hχ_eq] at hφ
    have hm_eq : (m : ℝ) * sphereCriticalLength q ed = (k ed : ℝ) / 2 := by
      rw [← hφ, ← hA, hA1]
    have : sphereCriticalLength q ed = ((m : ℝ) * sphereCriticalLength q ed) / (m : ℝ) := by
      field_simp [hm_ne]
    rw [this, hm_eq]
    field_simp [hm_ne]
  let φ_lift : (A₁.toRibbonGraph.subdivide k₁ hk₁).Iso
      ((sphereCriticalGraph q).subdivide k hk) :=
    χ.liftSubdivide hk₁ hk fun ed₁ ↦ by
      dsimp only [k]
      rw [χ.edgeEquiv.symm_apply_apply]
  refine ⟨Γ, hcard, hconn, k, hk, hcorr, hlen_q, ⟨(ψB.symm.trans ψ_sub.symm).trans φ_lift⟩⟩

/-! ### 3. Conjunct (C8): Bipartite Subdivision Realizes an Analytic Belyi Pair -/

/-- **Conjunct (C8)** of `IsSphereStrebelRibbonCorrespondence`: if `q` is unit-residue Strebel on
`S ⊆ OnePoint ℂ` (`3 ≤ S.card`), `0 < m`, every edge length of `sphereCriticalGraph q` equals
`k ed / (2 * m)`, and `(sphereCriticalGraph q).subdivide k hk` is bipartite, then there exist an
analytic Belyi pair `P` of degree `((sphereCriticalGraph q).subdivide k hk).edgeCount` and a
biholomorphism `e : P.X ≃ₘ OnePoint ℂ` with
`P.strebelDifferential.MeromorphicEq (((m : ℂ) ^ 2) • q.pullback e)`. -/
theorem exists_belyi_of_subdivision_isBipartite
    (q : QuadraticDifferential (OnePoint ℂ)) (S : Finset (OnePoint ℂ)) (m : ℕ)
    (k : (sphereCriticalGraph q).Edge → ℕ) (hk : ∀ ed, 0 < k ed)
    (hS : 3 ≤ S.card) (hq : q.IsStrebelOn S (fun _ ↦ 1)) (hm : 0 < m)
    (hlen : ∀ ed : (sphereCriticalGraph q).Edge,
      sphereCriticalLength q ed = (k ed : ℝ) / (2 * (m : ℝ)))
    (hbip : PaperLib.RibbonGraph.IsBipartite ((sphereCriticalGraph q).subdivide k hk)) :
    ∃ (P : AnalyticBelyiPair.{0}) (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
      degree P.β = ((sphereCriticalGraph q).subdivide k hk).edgeCount ∧
      P.strebelDifferential.MeromorphicEq (((m : ℂ) ^ 2) • q.pullback e) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let W : StrebelWitness q S (fun _ ↦ 1) := hq.nonempty_witness.some
  have hcrit0 : (q.zeroFinset : Set (OnePoint ℂ)) ⊆ W.criticalSet := fun _ hz ↦
    W.zero_mem_criticalSet hq
      ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mp hz)
  let A : CriticalAtlas hq hS W q.zeroFinset :=
    (CriticalAtlas.nonempty hq hS W (Finset.Subset.refl _) hcrit0).some
  let q₁ : QuadraticDifferential (OnePoint ℂ) := ((m : ℂ) ^ 2) • q
  have hq₁ : q₁.IsStrebelOn S (fun _ ↦ (m : ℝ) * 1) := hq.smul_sq hm_pos
  let W₁ := W.smulSq hm_pos
  let A₁ : CriticalAtlas hq₁ hS W₁ q.zeroFinset := A.smulSq hm_pos
  obtain ⟨φ₀, hφ₀⟩ :=
    (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp (sphereCriticalGraph_areMetricIso_atlas A)
  obtain ⟨ψ₁, hψ₁⟩ := A.exists_iso_of_smulSq hm_pos A₁
  let χ : A₁.toRibbonGraph.Iso (sphereCriticalGraph q) := ψ₁.trans φ₀.symm
  let k₁ : A₁.toRibbonGraph.Edge → ℕ := fun ed ↦ k (χ.edgeEquiv ed)
  have hk₁ : ∀ ed, 0 < k₁ ed := fun ed ↦ hk _
  have hlen₁ : ∀ ed : A₁.toRibbonGraph.Edge, A₁.edgeLen ed = (k₁ ed : ℝ) / 2 := by
    intro ed
    have hA : A₁.edgeLen ed = (m : ℝ) * A.edgeLen (ψ₁.edgeEquiv ed) := hψ₁ ed
    have hφ : A.edgeLen (ψ₁.edgeEquiv ed) = sphereCriticalLength q (χ.edgeEquiv ed) := by
      have h := (PaperLib.RibbonGraph.Iso.isMetricIso_iff _ _ _).mp hφ₀ (χ.edgeEquiv ed)
      simpa [χ, PaperLib.RibbonGraph.Iso.edgeEquiv_trans,
        PaperLib.RibbonGraph.Iso.edgeEquiv_symm] using h
    rw [hA, hφ, hlen (χ.edgeEquiv ed)]
    dsimp only [k₁]
    field_simp [hm_ne]
  obtain ⟨V, B, _, hB_iso⟩ := A₁.exists_atlas_metricIso_subdiv_half k₁ hk₁ hlen₁
  obtain ⟨Γ, ⟨ψ_bip⟩⟩ :=
    (PaperLib.RibbonGraph.isBipartite_iff_exists_bipartiteRibbonGraph _).mp hbip
  let φ_lift : (A₁.toRibbonGraph.subdivide k₁ hk₁).Iso
      ((sphereCriticalGraph q).subdivide k hk) :=
    χ.liftSubdivide hk₁ hk (fun _ ↦ rfl)
  obtain ⟨ψ_B, hψ_B⟩ := (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp hB_iso
  let ψ_tot : (PaperLib.RibbonGraph.ofBipartite Γ).Iso B.toRibbonGraph :=
    (ψ_bip.trans φ_lift.symm).trans ψ_B
  have hconn_Γ : Γ.IsConnected := by
    apply isConnected_of_ofBipartite
    exact ψ_tot.isConnected_iff.mpr B.isConnected
  have hdeg_Γ : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v := by
    intro v
    rw [← ψ_tot.vertexDegree_eq v, B.vertexDegree_eq (ψ_tot.vertexEquiv v)]
    exact B.two_le_deg _
  have hF : 3 ≤ (belyiGluedRibbon Γ hconn_Γ hdeg_Γ).G.faceCount := by
    change 3 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).faceCount
    rw [ψ_tot.faceCount_eq, PaperLib.RibbonGraph.faceCount_def, Fintype.card_congr B.faceEquiv,
      Fintype.card_coe]
    exact hS
  let D := belyiGluedRibbon Γ hconn_Γ hdeg_Γ
  let P := belyiGluedPair Γ hconn_Γ hdeg_Γ
  let A_D := GluedSurface.gluedCriticalAtlas D hF
  have hmet_ΓB : PaperLib.RibbonGraph.AreMetricIso (PaperLib.RibbonGraph.ofBipartite Γ)
      (fun _ ↦ 1 / 2) B.toRibbonGraph B.edgeLen := by
    refine (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr ⟨ψ_tot, ?_⟩
    rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
    intro ed
    have h1 := (PaperLib.RibbonGraph.Iso.isMetricIso_iff _ _ _).mp hψ_B
      ((ψ_bip.trans φ_lift.symm).edgeEquiv ed)
    simpa [ψ_tot, PaperLib.RibbonGraph.Iso.edgeEquiv_trans] using h1
  have hmet_ADB : PaperLib.RibbonGraph.AreMetricIso A_D.toRibbonGraph A_D.edgeLen
      B.toRibbonGraph B.edgeLen :=
    (GluedSurface.gluedCriticalAtlas_areMetricIso D hF).trans hmet_ΓB
  obtain ⟨φ_AB, hφ_AB⟩ := (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp hmet_ADB
  let e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    CriticalAtlas.isoToDiffeomorph A_D B φ_AB hφ_AB
  have hpb : q₁.pullback e = GluedSurface.gluedStrebelDiff D :=
    CriticalAtlas.pullback_isoToDiffeomorph A_D B φ_AB hφ_AB
  refine ⟨P, e, ?_, ?_⟩
  · rw [degree_belyiGluedPair Γ hconn_Γ hdeg_Γ, ← PaperLib.RibbonGraph.edgeCount_ofBipartite Γ]
    exact ψ_bip.edgeCount_eq
  · have hmerD := belyiGluedPair_strebelDifferential_meromorphicEq Γ hconn_Γ hdeg_Γ
    have hpb' : ((m : ℂ) ^ 2) • q.pullback e = GluedSurface.gluedStrebelDiff D := by
      rw [← QuadraticDifferential.pullback_const_smul]
      exact hpb
    rwa [← hpb'] at hmerD

end TauCeti.RiemannSurface
