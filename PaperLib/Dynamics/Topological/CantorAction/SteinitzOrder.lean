module

public import PaperLib.Dynamics.Topological.CantorAction.Stability
public import PaperLib.NumberTheory.Divisor.Supernatural.AsymptoticEquiv
public import TauCeti.Topology.Algebra.Group.Profinite.Index.Functoriality
public import TauCeti.Topology.Algebra.Group.Profinite.Index.Tower
public import TauCeti.Topology.Algebra.Group.Profinite.Lagrange

import Mathlib.Data.ZMod.QuotientGroup
import PaperLib.Topology.Instances.BrouwerCantor
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Steinitz Orders, Baer–Steinitz Types, and Non-Return-Equivalence of Cantor Actions

This module formalizes the Steinitz order and Baer–Steinitz type invariants of minimal
equicontinuous Cantor actions and their return-equivalence invariance (cf. Dyer–Hurder–Lukina,
*Topology Appl.* 2016; Hurder–Lukina, *Ergodic Theory Dynam. Systems* 2021; *Proc. Amer. Math.
Soc.* 2022):

1. **Steinitz order of a subgroup chain**: `PaperLib.MulAction.chainSteinitzOrder` defines the
   least common multiple $\Pi(\mathcal{G}) = \bigvee_{\ell \ge 0} [G : \Gamma_\ell]$ in
   `TauCeti.Supernatural`, shown equal to
   `(stabilizer (CoreChainLimit Γ hanti) basepoint).profiniteIndex`
   (`PaperLib.MulAction.profiniteIndex_stabilizer_coreChainLimit`).
2. **Action Steinitz order, enveloping order, and Baer–Steinitz type**:
   - `PaperLib.MulAction.actionSteinitzOrder`: the supernatural index
     `[EllisSemigroup G X : stabilizer _ x]` of the discriminant in the enveloping profinite group.
   - `PaperLib.MulAction.envelopingOrder`: `TauCeti.profiniteOrder (EllisSemigroup G X)`.
   - `PaperLib.MulAction.discriminantOrder`:
     `TauCeti.profiniteOrder (stabilizer (EllisSemigroup G X) x)`.
   - `PaperLib.MulAction.actionSteinitzType`: the Baer–Steinitz equivalence class
     `PaperLib.NumberTheory.BaerType.mk (actionSteinitzOrder G X x)` (via
     `PaperLib.NumberTheory.Divisor.Supernatural.AsymptoticEquiv`).
3. **Structure and invariance theorems**:
   - Lagrange factorization `envelopingOrder = discriminantOrder * actionSteinitzOrder` and the
     free-action specialization `actionSteinitzOrder = envelopingOrder`.
   - Basepoint independence under `[IsMinimal G X]`
     (`PaperLib.MulAction.actionSteinitzOrder_eq_of_isMinimal`), identification with
     `chainSteinitzOrder b.stabilizerChain` for any adapted basis `b`
     (`PaperLib.MulAction.AdaptedBasis.actionSteinitzOrder_eq`), and invariance under
     `AreIsomorphic`.
   - Holonomy index-scaling formula
     `actionSteinitzOrder (holonomyGroup hU) U x * ofNat [S_U] = actionSteinitzOrder G X x` and
     invariance of `actionSteinitzType` under `AreReturnEquivalent`
     (`PaperLib.MulAction.AreReturnEquivalent.actionSteinitzType_eq`).
4. **Non-return-equivalence criteria and prime-power odometer separations**:
   `PaperLib.MulAction.not_areReturnEquivalent_of_not_asymptoticEquiv`, spectral obstructions, and
   explicit Cantor-space `CosetChainLimit` odometers of prime-power Steinitz order $p^\infty$
   separating distinct primes $2 \ne 3$ and $2^\infty$ from the square-free odometer up to
   return equivalence (`PaperLib.Dynamics.odometerPrimeChain_not_areReturnEquivalent`).

## Main definitions

- `PaperLib.MulAction.chainSteinitzOrder`, `PaperLib.MulAction.actionSteinitzOrder`,
  `PaperLib.MulAction.envelopingOrder`, `PaperLib.MulAction.discriminantOrder`,
  `PaperLib.MulAction.actionSteinitzType`
- `PaperLib.Dynamics.primePowerSubgroupChain`, `PaperLib.Dynamics.squareFreeSubgroupChain`

## Main results

- `PaperLib.MulAction.chainSteinitzOrder_apply`,
  `PaperLib.MulAction.profiniteIndex_stabilizer_coreChainLimit`
- `PaperLib.MulAction.envelopingOrder_eq_discriminantOrder_mul`,
  `PaperLib.MulAction.actionSteinitzOrder_eq_envelopingOrder_of_isCancelSMul`,
  `PaperLib.MulAction.actionSteinitzOrder_eq_of_isMinimal`,
  `PaperLib.MulAction.AdaptedBasis.actionSteinitzOrder_eq`,
  `PaperLib.MulAction.AreIsomorphic.actionSteinitzOrder_eq`,
  `PaperLib.MulAction.IsAdapted.actionSteinitzOrder_holonomy_asymptoticEquiv`,
  `PaperLib.MulAction.AreReturnEquivalent.actionSteinitzType_eq`,
  `PaperLib.MulAction.not_areReturnEquivalent_of_not_asymptoticEquiv`,
  `PaperLib.MulAction.not_areReturnEquivalent_of_infinitePrimeSpectrum_ne`
- `PaperLib.Dynamics.odometerPrimeChain_not_areReturnEquivalent`,
  `PaperLib.Dynamics.odometerPrime_not_areReturnEquivalent_squareFree`
-/

public section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped Pointwise Uniformity

open _root_.MulAction

namespace PaperLib.MulAction

/-! ### Section 1: Steinitz Order of a Subgroup Chain and Core-Limit Profinite Index -/

section ChainSteinitz

/-- The **Steinitz order** of a finite-index subgroup chain `Γ : ℕ → Subgroup G`, defined as
the supremum `⨆ ℓ : ℕ, Supernatural.ofNat [G : Γ ℓ]` in `TauCeti.Supernatural`. -/
noncomputable def chainSteinitzOrder {G : Type*} [Group G] (Γ : ℕ → Subgroup G)
    [∀ ℓ, (Γ ℓ).FiniteIndex] : Supernatural :=
  ⨆ ℓ : ℕ, Supernatural.ofNat
    ⟨(Γ ℓ).index, Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩

theorem chainSteinitzOrder_def {G : Type*} [Group G] (Γ : ℕ → Subgroup G)
    [∀ ℓ, (Γ ℓ).FiniteIndex] :
    chainSteinitzOrder Γ =
      ⨆ ℓ : ℕ, Supernatural.ofNat
        ⟨(Γ ℓ).index, Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩ := by
  rfl

@[simp, grind =]
theorem chainSteinitzOrder_apply {G : Type*} [Group G] (Γ : ℕ → Subgroup G)
    [∀ ℓ, (Γ ℓ).FiniteIndex] (p : Nat.Primes) :
    chainSteinitzOrder Γ p = ⨆ ℓ : ℕ, (padicValNat p (Γ ℓ).index : ℕ∞) := by
  rw [chainSteinitzOrder, Supernatural.iSup_apply]
  congr 1
  funext ℓ
  exact Supernatural.ofNat_apply _ p

private def coreChainLevelOpen {G : Type*} [Group G] (Γ : ℕ → Subgroup G) (hanti : Antitone Γ)
    (ℓ : ℕ) : OpenSubgroup (CoreChainLimit Γ hanti) where
  toSubgroup := ((Γ ℓ).map (QuotientGroup.mk' (Γ ℓ).normalCore)).comap
    (CoreChainLimit.proj ℓ (Γ := Γ) (hanti := hanti))
  isOpen' := by
    let _ : ∀ k : ℕ, TopologicalSpace (G ⧸ (Γ k).normalCore) := fun _ ↦ ⊥
    have _ : ∀ k : ℕ, DiscreteTopology (G ⧸ (Γ k).normalCore) := fun _ ↦ ⟨rfl⟩
    have hcont : Continuous (CoreChainLimit.proj ℓ (Γ := Γ) (hanti := hanti)) :=
      (continuous_apply ℓ).comp continuous_subtype_val
    exact (isOpen_discrete _).preimage hcont

private lemma index_coreChainLevelOpen {G : Type*} [Group G] (Γ : ℕ → Subgroup G)
    (hanti : Antitone Γ) (ℓ : ℕ) :
    (coreChainLevelOpen Γ hanti ℓ).toSubgroup.index = (Γ ℓ).index := by
  let π := CoreChainLimit.proj ℓ (Γ := Γ) (hanti := hanti)
  let mk := QuotientGroup.mk' (Γ ℓ).normalCore
  have h1 : (((Γ ℓ).map mk).comap π).index = ((Γ ℓ).map mk).index :=
    Subgroup.index_comap_of_surjective _ (CoreChainLimit.proj_surjective ℓ)
  have h2 : (((Γ ℓ).map mk).comap mk).index = ((Γ ℓ).map mk).index :=
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective (Γ ℓ).normalCore)
  have hcomap : ((Γ ℓ).map mk).comap mk = Γ ℓ :=
    Subgroup.comap_map_eq_self (by
      rw [QuotientGroup.ker_mk']
      exact (Γ ℓ).normalCore_le)
  rw [← h2, hcomap] at h1
  exact h1

/-- In `CoreChainLimit Γ hanti`, the profinite index of the discriminant
`stabilizer (CoreChainLimit Γ hanti) (CosetChainLimit.basepoint Γ hanti)` equals
`chainSteinitzOrder Γ`. -/
theorem profiniteIndex_stabilizer_coreChainLimit {G : Type*} [Group G] (Γ : ℕ → Subgroup G)
    (hanti : Antitone Γ) [∀ ℓ, (Γ ℓ).FiniteIndex] :
    (stabilizer (CoreChainLimit Γ hanti) (CosetChainLimit.basepoint Γ hanti)).profiniteIndex =
      chainSteinitzOrder Γ := by
  let H : Subgroup (CoreChainLimit Γ hanti) :=
    stabilizer (CoreChainLimit Γ hanti) (CosetChainLimit.basepoint Γ hanti)
  have hH_le : ∀ ℓ : ℕ, H ≤ (coreChainLevelOpen Γ hanti ℓ).toSubgroup := fun ℓ g hg ↦
    (CoreChainLimit.mem_stabilizer_basepoint_iff g).mp hg ℓ
  have hH_inter : (⋂ ℓ : ℕ, ((coreChainLevelOpen Γ hanti ℓ).toSubgroup :
      Set (CoreChainLimit Γ hanti))) = (H : Set (CoreChainLimit Γ hanti)) := by
    ext g
    simp only [Set.mem_iInter, SetLike.mem_coe, coreChainLevelOpen, Subgroup.mem_comap,
      CoreChainLimit.proj_apply]
    exact (CoreChainLimit.mem_stabilizer_basepoint_iff g).symm
  have hanti_U : Antitone (fun ℓ : ℕ ↦ (coreChainLevelOpen Γ hanti ℓ).toSubgroup) := by
    intro i j hij g hg
    change g.1 i ∈ (Γ i).map (QuotientGroup.mk' (Γ i).normalCore)
    change g.1 j ∈ (Γ j).map (QuotientGroup.mk' (Γ j).normalCore) at hg
    obtain ⟨a, haΓ, haq⟩ := Subgroup.mem_map.mp hg
    have hcomp := g.2 hij
    rw [← haq] at hcomp
    refine Subgroup.mem_map.mpr ⟨a, hanti hij haΓ, ?_⟩
    exact hcomp
  rw [Subgroup.profiniteIndex_eq_iSup_openSubgroup]
  apply le_antisymm
  · refine iSup_le fun V ↦ ?_
    have hdir : Directed (· ≥ ·)
        (fun ℓ : ℕ ↦ ((coreChainLevelOpen Γ hanti ℓ).toSubgroup : Set (CoreChainLimit Γ hanti))) :=
      hanti_U.directed_ge
    have hcl : ∀ ℓ : ℕ, IsClosed
        ((coreChainLevelOpen Γ hanti ℓ).toSubgroup : Set (CoreChainLimit Γ hanti)) :=
      fun ℓ ↦ (coreChainLevelOpen Γ hanti ℓ).isClosed
    have hsub : ∀ z ∈ ⋂ ℓ : ℕ, ((coreChainLevelOpen Γ hanti ℓ).toSubgroup :
        Set (CoreChainLimit Γ hanti)), (V.1.toSubgroup : Set (CoreChainLimit Γ hanti)) ∈ 𝓝 z := by
      intro z hz
      rw [hH_inter] at hz
      exact V.1.isOpen'.mem_nhds (V.2 hz)
    obtain ⟨ℓ, hℓ⟩ := exists_subset_nhds_of_compactSpace hdir hcl (mem_nhdsSet_iff_forall.mpr hsub)
    have hle_sub : (coreChainLevelOpen Γ hanti ℓ).toSubgroup ≤ V.1.toSubgroup := hℓ
    have hdvd : V.1.toSubgroup.index ∣ (Γ ℓ).index := by
      rw [← index_coreChainLevelOpen Γ hanti ℓ]
      exact Subgroup.index_dvd_of_le hle_sub
    have hdvd_pnat : (⟨V.1.toSubgroup.index,
        Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩ : ℕ+) ∣
        ⟨(Γ ℓ).index, Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩ :=
      PNat.dvd_iff.mpr hdvd
    exact (Supernatural.ofNat_le_ofNat_iff.mpr hdvd_pnat).trans
      (le_iSup (fun k : ℕ ↦ Supernatural.ofNat
        ⟨(Γ k).index, Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩) ℓ)
  · refine iSup_le fun ℓ ↦ ?_
    have hU_eq : Supernatural.ofNat
        ⟨(Γ ℓ).index, Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩ =
        Supernatural.ofNat ⟨(coreChainLevelOpen Γ hanti ℓ).toSubgroup.index,
          Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩ := by
      congr 1
      exact Subtype.ext (index_coreChainLevelOpen Γ hanti ℓ).symm
    rw [hU_eq]
    exact le_iSup (fun V : {U : OpenSubgroup (CoreChainLimit Γ hanti) // H ≤ U.toSubgroup} ↦
      Supernatural.ofNat ⟨V.1.toSubgroup.index,
        Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩)
      ⟨coreChainLevelOpen Γ hanti ℓ, hH_le ℓ⟩

end ChainSteinitz

/-! ### Section 2: Action Steinitz Order, Enveloping Order, and Baer–Steinitz Type -/

section ActionSteinitz

/-- The **Steinitz order** of `(X, G)` at `x : X`: the supernatural index
`[EllisSemigroup G X : stabilizer (EllisSemigroup G X) x]` of the discriminant in the enveloping
profinite group. -/
noncomputable def actionSteinitzOrder (G X : Type*) [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) : Supernatural :=
  (stabilizer (EllisSemigroup G X) x).profiniteIndex

theorem actionSteinitzOrder_def (G X : Type*) [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) :
    actionSteinitzOrder G X x = (stabilizer (EllisSemigroup G X) x).profiniteIndex := by
  rfl

/-- The **enveloping profinite order** `profiniteOrder (EllisSemigroup G X)`. -/
noncomputable def envelopingOrder (G X : Type*) [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] : Supernatural :=
  profiniteOrder (EllisSemigroup G X)

theorem envelopingOrder_def (G X : Type*) [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] :
    envelopingOrder G X = profiniteOrder (EllisSemigroup G X) := by
  rfl

/-- The **discriminant order** `profiniteOrder (stabilizer (EllisSemigroup G X) x)`. -/
noncomputable def discriminantOrder (G X : Type*) [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) : Supernatural :=
  profiniteOrder (stabilizer (EllisSemigroup G X) x)

theorem discriminantOrder_def (G X : Type*) [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) :
    discriminantOrder G X x = profiniteOrder (stabilizer (EllisSemigroup G X) x) := by
  rfl

/-- The **Baer–Steinitz type** of `(X, G)` at `x : X`: the asymptotic equivalence class
`PaperLib.NumberTheory.BaerType.mk (actionSteinitzOrder G X x)`. -/
noncomputable def actionSteinitzType (G X : Type*) [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) :
    PaperLib.NumberTheory.BaerType :=
  PaperLib.NumberTheory.BaerType.mk (actionSteinitzOrder G X x)

theorem actionSteinitzType_def (G X : Type*) [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) :
    actionSteinitzType G X x = PaperLib.NumberTheory.BaerType.mk (actionSteinitzOrder G X x) := by
  rfl

section EquicontinuousInvariants

variable {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [IsUniformEquicontinuous G X]

/-- **Profinite Lagrange factorization**: `envelopingOrder G X = discriminantOrder G X x *
actionSteinitzOrder G X x`. -/
theorem envelopingOrder_eq_discriminantOrder_mul [TotallyDisconnectedSpace X] (x : X) :
    envelopingOrder G X = discriminantOrder G X x * actionSteinitzOrder G X x := by
  rw [envelopingOrder, discriminantOrder, actionSteinitzOrder]
  exact Subgroup.profiniteOrder_eq_mul_profiniteIndex (stabilizer (EllisSemigroup G X) x)

/-- When the enveloping action `EllisSemigroup G X ↷ X` is free
(`[IsCancelSMul (EllisSemigroup G X) X]`), the discriminant is trivial and
`actionSteinitzOrder G X x` equals `envelopingOrder G X`. -/
theorem actionSteinitzOrder_eq_envelopingOrder_of_isCancelSMul [TotallyDisconnectedSpace X]
    [IsCancelSMul (EllisSemigroup G X) X] (x : X) :
    actionSteinitzOrder G X x = envelopingOrder G X := by
  have hbot : stabilizer (EllisSemigroup G X) x = ⊥ := by
    ext p
    simp
  have hsub : Subsingleton (stabilizer (EllisSemigroup G X) x) := by
    rw [hbot]
    infer_instance
  have hdisc : discriminantOrder G X x = 1 := by
    rw [discriminantOrder, Supernatural.one_eq_bot]
    have hcl : CompactSpace (stabilizer (EllisSemigroup G X) x) :=
      isCompact_iff_compactSpace.mp (EllisSemigroup.isClosed_stabilizer x).isCompact
    have htd : TotallyDisconnectedSpace (stabilizer (EllisSemigroup G X) x) := inferInstance
    exact (profiniteOrder_eq_bot_iff _).mpr hsub
  rw [envelopingOrder_eq_discriminantOrder_mul x, hdisc, one_mul]

/-- Under `[IsMinimal G X]`, `actionSteinitzOrder G X x` is independent of the basepoint `x`. -/
theorem actionSteinitzOrder_eq_of_isMinimal [IsMinimal G X] (x y : X) :
    actionSteinitzOrder G X x = actionSteinitzOrder G X y := by
  obtain ⟨p, -, hconj⟩ := EllisSemigroup.stabilizer_conj_of_isMinimal (G := G) x y
  let e : EllisSemigroup G X ≃ₜ* EllisSemigroup G X :=
    { toMulEquiv := MulAut.conj p
      continuous_toFun := (continuous_const_mul p).mul continuous_const
      continuous_invFun := (continuous_const_mul p⁻¹).mul continuous_const }
  have hmap := Subgroup.profiniteIndex_map_equiv (stabilizer (EllisSemigroup G X) x) e
  rw [actionSteinitzOrder, actionSteinitzOrder, hconj]
  exact hmap.symm

/-- For any adapted neighborhood basis `b` at `x : X`, `actionSteinitzOrder G X x` coincides with
`chainSteinitzOrder b.stabilizerChain`. -/
theorem AdaptedBasis.actionSteinitzOrder_eq [IsMinimal G X] {x : X} (b : AdaptedBasis G X x) :
    actionSteinitzOrder G X x = chainSteinitzOrder b.stabilizerChain := by
  have hmap := b.map_stabilizer_ellisSemigroupContinuousMulEquiv
  have heqv := Subgroup.profiniteIndex_map_equiv (stabilizer (EllisSemigroup G X) x)
    b.ellisSemigroupContinuousMulEquiv
  rw [actionSteinitzOrder, ← heqv]
  exact (congrArg Subgroup.profiniteIndex hmap).trans
    (profiniteIndex_stabilizer_coreChainLimit b.stabilizerChain b.stabilizerChain_antitone)

/-- **Holonomy scaling identity**: for any adapted clopen set `U` with `x ∈ U`, the Steinitz order
of the holonomy action `(U, holonomyGroup hU)` multiplied by `[EllisSemigroup G X : S_U]` equals
`actionSteinitzOrder G X x`. -/
theorem IsAdapted.actionSteinitzOrder_holonomy_asymptoticEquiv
    [TotallyDisconnectedSpace X] {U : Set X} (hU : IsAdapted G U) {x : X} (hxU : x ∈ U) :
    PaperLib.NumberTheory.Supernatural.AsymptoticEquiv (actionSteinitzOrder G X x)
      (@actionSteinitzOrder (holonomyGroup hU) U _ _ hU.compactSpace_subtype inferInstance
        _ hU.isUniformEquicontinuous_holonomyGroup ⟨x, hxU⟩) := by
  have : ContinuousConstSMul G X := inferInstance
  have hUE : IsAdapted (EllisSemigroup G X) U := (isAdapted_ellisSemigroup_iff U).mpr hU
  have hUc : CompactSpace U := hU.compactSpace_subtype
  have hUeq : IsUniformEquicontinuous (holonomyGroup hU) U :=
    hU.isUniformEquicontinuous_holonomyGroup
  have hS_open : IsOpen (stabilizer (EllisSemigroup G X) U : Set (EllisSemigroup G X)) := by
    have heq : (stabilizer (EllisSemigroup G X) U : Set (EllisSemigroup G X)) =
        {q : EllisSemigroup G X | q • x ∈ U} := by
      ext q
      simp only [SetLike.mem_coe, hUE.mem_stabilizer_iff]
      exact ⟨fun hq ↦
        (MulAction.mem_stabilizer_iff.mp (hUE.smul_eq_of_nonempty_inter hq)) ▸
          Set.smul_mem_smul_set hxU,
        fun hq ↦ ⟨q • x, Set.smul_mem_smul_set hxU, hq⟩⟩
    rw [heq]
    exact hU.isOpen.preimage (EllisSemigroup.continuous_eval x)
  let S_U : OpenSubgroup (EllisSemigroup G X) :=
    { toSubgroup := stabilizer (EllisSemigroup G X) U
      isOpen' := hS_open }
  have hS_fin : Finite (EllisSemigroup G X ⧸ S_U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ S_U.isOpen
  have hD_le : stabilizer (EllisSemigroup G X) x ≤ S_U.toSubgroup := by
    intro p hp
    rw [hUE.mem_stabilizer_iff]
    exact ⟨x, (MulAction.mem_stabilizer_iff.mp hp) ▸ Set.smul_mem_smul_set hxU, hxU⟩
  have hres_mem : ∀ p : S_U,
      (holonomyHom hUE ⟨p.1, p.2⟩ : U ≃ₜ U).toFun ∈ ellisSemigroupSet (holonomyGroup hU) U := by
    intro p
    rw [ellisSemigroupSet_def, mem_closure_iff]
    intro O hOo hO
    have hres_cont : Continuous (fun q : S_U ↦ (holonomyHom hUE ⟨q.1, q.2⟩ : U → U)) :=
      continuous_pi fun y ↦
        ((EllisSemigroup.continuous_eval (y : X)).comp continuous_subtype_val).subtype_mk _
    let O' : Set S_U :=
      (fun q : S_U ↦ (holonomyHom hUE ⟨q.1, q.2⟩ : U → U)) ⁻¹' O
    have hO'_open : IsOpen O' := hOo.preimage hres_cont
    have hO'' : IsOpen (Subtype.val '' O') :=
      S_U.isOpen'.isOpenEmbedding_subtypeVal.isOpenMap _ hO'_open
    obtain ⟨_, hg, g, rfl⟩ := EllisSemigroup.denseRange_toEllisSemigroup.inter_open_nonempty
      _ hO'' ⟨p.1, ⟨p, hO, rfl⟩⟩
    obtain ⟨q, hqO', hqg⟩ := hg
    have hg_stab : g ∈ stabilizer G U := by
      rw [hU.mem_stabilizer_iff]
      exact (hUE.mem_stabilizer_iff (EllisSemigroup.toEllisSemigroup g)).mp (hqg ▸ q.2)
    refine ⟨((holonomyHom hU ⟨g, hg_stab⟩ : U ≃ₜ U) : U → U), ?_,
      ⟨⟨holonomyHom hU ⟨g, hg_stab⟩, ⟨g, hg_stab⟩, rfl⟩, rfl⟩⟩
    have heq_fn : ((holonomyHom hU ⟨g, hg_stab⟩ : U ≃ₜ U) : U → U) =
        (holonomyHom hUE ⟨q.1, q.2⟩ : U → U) := by
      ext y
      change (EllisSemigroup.toEllisSemigroup (X := X) g) • (y : X) = q.1 • (y : X)
      rw [← hqg]
    rw [heq_fn]
    exact hqO'
  let res : S_U →* EllisSemigroup (holonomyGroup hU) U :=
    { toFun := fun p ↦ ⟨(holonomyHom hUE ⟨p.1, p.2⟩ : U ≃ₜ U).toFun, hres_mem p⟩
      map_one' := by
        ext y
        rfl
      map_mul' := fun p₁ p₂ ↦ by
        ext y
        change (p₁.1 * p₂.1) • (y : X) = p₁.1 • (p₂.1 • (y : X))
        exact mul_smul p₁.1 p₂.1 (y : X) }
  have hres_cont : Continuous res := by
    refine EllisSemigroup.isClosedEmbedding_coe.continuous_iff.mpr ?_
    exact continuous_pi fun y ↦
      ((EllisSemigroup.continuous_eval (y : X)).comp continuous_subtype_val).subtype_mk _
  have hres_surj : Surjective res := by
    have _ : CompactSpace S_U := isCompact_iff_compactSpace.mp S_U.isClosed.isCompact
    have hcl : IsClosed (Set.range res) := (isCompact_range hres_cont).isClosed
    have hrng : Set.range (EllisSemigroup.toEllisSemigroup :
        holonomyGroup hU → EllisSemigroup (holonomyGroup hU) U) ⊆ Set.range res := by
      rintro _ ⟨⟨_, ⟨⟨g, hg⟩, rfl⟩⟩, rfl⟩
      have hgE : EllisSemigroup.toEllisSemigroup g ∈ S_U.toSubgroup := by
        rw [hUE.mem_stabilizer_iff]
        exact (hU.mem_stabilizer_iff g).mp hg
      refine ⟨⟨EllisSemigroup.toEllisSemigroup g, hgE⟩, ?_⟩
      ext y
      rfl
    rw [← Set.range_eq_univ]
    exact Set.eq_univ_of_subset (closure_minimal hrng hcl)
      EllisSemigroup.denseRange_toEllisSemigroup.closure_eq
  have hcomap_eq :
      (stabilizer (EllisSemigroup (holonomyGroup hU) U) (⟨x, hxU⟩ : U)).comap res =
        (stabilizer (EllisSemigroup G X) x).subgroupOf S_U.toSubgroup := by
    ext p
    simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  have hidx_comap :
      ((stabilizer (EllisSemigroup G X) x).subgroupOf S_U.toSubgroup).profiniteIndex =
        actionSteinitzOrder (holonomyGroup hU) U ⟨x, hxU⟩ := by
    rw [← hcomap_eq, actionSteinitzOrder]
    exact Subgroup.profiniteIndex_comap_of_surjective _ res hres_cont hres_surj
  have hmul : actionSteinitzOrder (holonomyGroup hU) U ⟨x, hxU⟩ *
      Supernatural.ofNat ⟨S_U.toSubgroup.index,
        Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩ =
      actionSteinitzOrder G X x := by
    rw [← hidx_comap, ← OpenSubgroup.profiniteIndex_eq_ofNat_index S_U]
    exact Subgroup.profiniteIndex_subgroupOf_mul_profiniteIndex _ _ hD_le S_U.isClosed
  refine ⟨1, ⟨S_U.toSubgroup.index, Nat.zero_lt_of_ne_zero Subgroup.index_ne_zero_of_finite⟩, ?_⟩
  rw [Supernatural.ofNat_one, one_mul, mul_comm, hmul]

end EquicontinuousInvariants

/-- Isomorphic minimal uniformly equicontinuous actions on compact Hausdorff spaces have identical
Steinitz orders. -/
theorem AreIsomorphic.actionSteinitzOrder_eq {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [T2Space X₁]
    [CompactSpace X₂] [T2Space X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    [IsMinimal G₁ X₁] [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    (his : AreIsomorphic G₁ X₁ G₂ X₂) (x₁ : X₁) (x₂ : X₂) :
    actionSteinitzOrder G₁ X₁ x₁ = actionSteinitzOrder G₂ X₂ x₂ := by
  have hmin₂ : IsMinimal G₂ X₂ := his.isMinimal_iff.mp ‹_›
  obtain ⟨h, θ, heq⟩ := (areIsomorphic_iff _ _ _ _).mp his
  have hmap := AreIsomorphic.map_stabilizer_ellisSemigroupContinuousMulEquiv h θ heq x₁
  have heqv := Subgroup.profiniteIndex_map_equiv (stabilizer (EllisSemigroup G₁ X₁) x₁)
    (AreIsomorphic.ellisSemigroupContinuousMulEquiv h θ heq)
  have hbase : actionSteinitzOrder G₁ X₁ x₁ = actionSteinitzOrder G₂ X₂ (h x₁) := by
    rw [actionSteinitzOrder, actionSteinitzOrder, ← hmap]
    exact heqv.symm
  exact hbase.trans (actionSteinitzOrder_eq_of_isMinimal (G := G₂) (h x₁) x₂)

/-- Return-equivalent minimal uniformly equicontinuous actions on compact Hausdorff totally
disconnected spaces have the same Baer–Steinitz type. -/
theorem AreReturnEquivalent.actionSteinitzType_eq {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [T2Space X₁]
    [TotallyDisconnectedSpace X₁] [CompactSpace X₂] [T2Space X₂] [TotallyDisconnectedSpace X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂] [IsMinimal G₁ X₁] [IsMinimal G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    (hre : AreReturnEquivalent G₁ X₁ G₂ X₂) (x₁ : X₁) (x₂ : X₂) :
    actionSteinitzType G₁ X₁ x₁ = actionSteinitzType G₂ X₂ x₂ := by
  obtain ⟨U₁, U₂, h₁, h₂, his⟩ := (areReturnEquivalent_iff _ _ _ _).mp hre
  have h1c := h₁.compactSpace_subtype
  have h2c := h₂.compactSpace_subtype
  have h1m := h₁.isMinimal_holonomyGroup
  have h1ue := h₁.isUniformEquicontinuous_holonomyGroup
  have h2ue := h₂.isUniformEquicontinuous_holonomyGroup
  obtain ⟨y₁, hy₁⟩ := h₁.nonempty
  obtain ⟨y₂, hy₂⟩ := h₂.nonempty
  have hae₁ : PaperLib.NumberTheory.Supernatural.AsymptoticEquiv (actionSteinitzOrder G₁ X₁ x₁)
      (actionSteinitzOrder (holonomyGroup h₁) U₁ ⟨y₁, hy₁⟩) := by
    rw [actionSteinitzOrder_eq_of_isMinimal (G := G₁) x₁ y₁]
    exact h₁.actionSteinitzOrder_holonomy_asymptoticEquiv hy₁
  have hae₂ : PaperLib.NumberTheory.Supernatural.AsymptoticEquiv (actionSteinitzOrder G₂ X₂ x₂)
      (actionSteinitzOrder (holonomyGroup h₂) U₂ ⟨y₂, hy₂⟩) := by
    rw [actionSteinitzOrder_eq_of_isMinimal (G := G₂) x₂ y₂]
    exact h₂.actionSteinitzOrder_holonomy_asymptoticEquiv hy₂
  have heq_iso : actionSteinitzOrder (holonomyGroup h₁) U₁ ⟨y₁, hy₁⟩ =
      actionSteinitzOrder (holonomyGroup h₂) U₂ ⟨y₂, hy₂⟩ :=
    his.actionSteinitzOrder_eq ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
  rw [actionSteinitzType, actionSteinitzType, PaperLib.NumberTheory.BaerType.mk_eq_mk_iff]
  exact PaperLib.NumberTheory.Supernatural.asymptoticEquiv_trans hae₁
    (heq_iso ▸ PaperLib.NumberTheory.Supernatural.asymptoticEquiv_symm hae₂)

/-- Non-return-equivalence criterion: if `actionSteinitzOrder G₁ X₁ x₁` and
`actionSteinitzOrder G₂ X₂ x₂` are not asymptotically equivalent, then `(X₁, G₁)` and `(X₂, G₂)`
are not return equivalent. -/
theorem not_areReturnEquivalent_of_not_asymptoticEquiv {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [T2Space X₁]
    [TotallyDisconnectedSpace X₁] [CompactSpace X₂] [T2Space X₂] [TotallyDisconnectedSpace X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂] [IsMinimal G₁ X₁] [IsMinimal G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    {x₁ : X₁} {x₂ : X₂}
    (hnae : ¬ PaperLib.NumberTheory.Supernatural.AsymptoticEquiv (actionSteinitzOrder G₁ X₁ x₁)
      (actionSteinitzOrder G₂ X₂ x₂)) :
    ¬ AreReturnEquivalent G₁ X₁ G₂ X₂ := by
  intro hre
  apply hnae
  rw [← PaperLib.NumberTheory.BaerType.mk_eq_mk_iff]
  exact hre.actionSteinitzType_eq x₁ x₂

/-- Distinct infinite prime spectra of Steinitz orders forbid return equivalence. -/
theorem not_areReturnEquivalent_of_infinitePrimeSpectrum_ne {G₁ X₁ G₂ X₂ : Type*} [Group G₁]
    [Group G₂] [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [T2Space X₁]
    [TotallyDisconnectedSpace X₁] [CompactSpace X₂] [T2Space X₂] [TotallyDisconnectedSpace X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂] [IsMinimal G₁ X₁] [IsMinimal G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    {x₁ : X₁} {x₂ : X₂}
    (hne : PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum
        (actionSteinitzOrder G₁ X₁ x₁) ≠
      PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum
        (actionSteinitzOrder G₂ X₂ x₂)) :
    ¬ AreReturnEquivalent G₁ X₁ G₂ X₂ :=
  not_areReturnEquivalent_of_not_asymptoticEquiv fun hae ↦
    hne hae.infinitePrimeSpectrum_eq

end ActionSteinitz

end PaperLib.MulAction

/-! ### Section 3: Prime-Power and Square-Free Odometer Separation Witnesses -/

namespace PaperLib.Dynamics

/-- The $p$-adic subgroup chain `ℓ ↦ (p ^ ℓ • ℤ)` in `Multiplicative ℤ`. -/
def primePowerSubgroupChain (p : Nat.Primes) (ℓ : ℕ) : Subgroup (Multiplicative ℤ) :=
  (AddSubgroup.zmultiples (((p : ℕ) : ℤ) ^ ℓ)).toSubgroup

theorem primePowerSubgroupChain_def (p : Nat.Primes) (ℓ : ℕ) :
    primePowerSubgroupChain p ℓ =
      (AddSubgroup.zmultiples (((p : ℕ) : ℤ) ^ ℓ)).toSubgroup := by
  rfl

theorem primePowerSubgroupChain_antitone (p : Nat.Primes) :
    Antitone (primePowerSubgroupChain p) := by
  intro i j hij x hx
  change Multiplicative.toAdd x ∈ AddSubgroup.zmultiples (((p : ℕ) : ℤ) ^ j) at hx
  change Multiplicative.toAdd x ∈ AddSubgroup.zmultiples (((p : ℕ) : ℤ) ^ i)
  rw [AddSubgroup.mem_zmultiples_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k * ((p : ℕ) : ℤ) ^ (j - i), ?_⟩
  rw [← hk, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij]

instance instFiniteIndexPrimePowerSubgroupChain (p : Nat.Primes) (ℓ : ℕ) :
    (primePowerSubgroupChain p ℓ).FiniteIndex := by
  have hidx : (primePowerSubgroupChain p ℓ).index = (p : ℕ) ^ ℓ := by
    change (AddSubgroup.zmultiples (((p : ℕ) : ℤ) ^ ℓ)).index = (p : ℕ) ^ ℓ
    rw [Int.index_zmultiples]
    exact_mod_cast Int.natAbs_natCast ((p : ℕ) ^ ℓ)
  exact Subgroup.finiteIndex_iff.mpr (hidx ▸ pow_ne_zero ℓ p.prop.ne_zero)

@[simp]
theorem index_primePowerSubgroupChain (p : Nat.Primes) (ℓ : ℕ) :
    (primePowerSubgroupChain p ℓ).index = (p : ℕ) ^ ℓ := by
  change (AddSubgroup.zmultiples (((p : ℕ) : ℤ) ^ ℓ)).index = (p : ℕ) ^ ℓ
  rw [Int.index_zmultiples]
  exact_mod_cast Int.natAbs_natCast ((p : ℕ) ^ ℓ)

@[simp]
theorem chainSteinitzOrder_primePowerSubgroupChain (p : Nat.Primes) :
    PaperLib.MulAction.chainSteinitzOrder (primePowerSubgroupChain p) =
      TauCeti.Supernatural.primePower p ⊤ := by
  ext q
  rw [PaperLib.MulAction.chainSteinitzOrder_apply]
  by_cases hqp : q = p
  · subst hqp
    rw [TauCeti.Supernatural.primePower_apply_self]
    have : Fact (q : ℕ).Prime := ⟨q.prop⟩
    simp only [index_primePowerSubgroupChain, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    exact (ENat.iSup_natCast_eq_top (f := id)).mpr fun ⟨m, hm⟩ ↦
      Nat.not_succ_le_self m (hm ⟨m + 1, rfl⟩)
  · rw [TauCeti.Supernatural.primePower_apply_of_ne hqp]
    simp only [index_primePowerSubgroupChain]
    refine le_antisymm (iSup_le fun ℓ ↦ ?_) bot_le
    have hndvd : ¬ (q : ℕ) ∣ (p : ℕ) ^ ℓ := fun hdvd ↦
      hqp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
        (q.prop.dvd_of_dvd_pow hdvd)))
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
    rfl

/-- The square-free primorial subgroup chain `ℓ ↦ (∏ q < ℓ prime, q) • ℤ` in `Multiplicative ℤ`. -/
def squareFreeSubgroupChain (ℓ : ℕ) : Subgroup (Multiplicative ℤ) :=
  (AddSubgroup.zmultiples
    (((∏ q ∈ (Finset.range ℓ).filter Nat.Prime, q : ℕ) : ℤ))).toSubgroup

theorem squareFreeSubgroupChain_def (ℓ : ℕ) :
    squareFreeSubgroupChain ℓ = (AddSubgroup.zmultiples
      (((∏ q ∈ (Finset.range ℓ).filter Nat.Prime, q : ℕ) : ℤ))).toSubgroup := by
  rfl

theorem squareFreeSubgroupChain_antitone : Antitone squareFreeSubgroupChain := by
  intro i j hij x hx
  change Multiplicative.toAdd x ∈ AddSubgroup.zmultiples _ at hx
  change Multiplicative.toAdd x ∈ AddSubgroup.zmultiples _
  rw [AddSubgroup.mem_zmultiples_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  have hdvd : ∏ q ∈ (Finset.range i).filter Nat.Prime, q ∣
      ∏ q ∈ (Finset.range j).filter Nat.Prime, q :=
    Finset.prod_dvd_prod_of_subset _ _ id
      (Finset.filter_subset_filter _ (Finset.range_mono hij))
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨k * (c : ℤ), ?_⟩
  rw [← hk, zsmul_eq_mul, zsmul_eq_mul]
  push_cast [hc]
  ring

private lemma prod_primes_pos (ℓ : ℕ) :
    0 < ∏ q ∈ (Finset.range ℓ).filter Nat.Prime, q :=
  Finset.prod_pos fun _ hq ↦ (Finset.mem_filter.mp hq).2.pos

instance instFiniteIndexSquareFreeSubgroupChain (ℓ : ℕ) :
    (squareFreeSubgroupChain ℓ).FiniteIndex := by
  have hidx : (squareFreeSubgroupChain ℓ).index =
      ∏ q ∈ (Finset.range ℓ).filter Nat.Prime, q := by
    change (AddSubgroup.zmultiples
      (((∏ q ∈ (Finset.range ℓ).filter Nat.Prime, q : ℕ) : ℤ))).index = _
    rw [Int.index_zmultiples, Int.natAbs_natCast]
  exact Subgroup.finiteIndex_iff.mpr (hidx ▸ (prod_primes_pos ℓ).ne')

@[simp]
theorem index_squareFreeSubgroupChain (ℓ : ℕ) :
    (squareFreeSubgroupChain ℓ).index = ∏ q ∈ (Finset.range ℓ).filter Nat.Prime, q := by
  change (AddSubgroup.zmultiples
    (((∏ q ∈ (Finset.range ℓ).filter Nat.Prime, q : ℕ) : ℤ))).index = _
  rw [Int.index_zmultiples, Int.natAbs_natCast]

@[simp]
theorem chainSteinitzOrder_squareFreeSubgroupChain :
    PaperLib.MulAction.chainSteinitzOrder squareFreeSubgroupChain =
      TauCeti.Supernatural.ofFun (fun _ ↦ 1) := by
  ext p
  rw [PaperLib.MulAction.chainSteinitzOrder_apply, TauCeti.Supernatural.ofFun_apply]
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  apply le_antisymm
  · refine iSup_le fun ℓ ↦ ?_
    rw [index_squareFreeSubgroupChain, Nat.padicValNat_def,
      ← Nat.factorization_def _ p.prop,
      Nat.factorization_prod_apply fun q hq ↦ (Finset.mem_filter.mp hq).2.ne_zero]
    by_cases hp : (p : ℕ) ∈ (Finset.range ℓ).filter Nat.Prime
    · have hsum : ∑ q ∈ (Finset.range ℓ).filter Nat.Prime,
          q.factorization (p : ℕ) = 1 := by
        rw [Finset.sum_eq_single (p : ℕ)]
        · exact p.prop.factorization_self
        · intro q hq hqp
          exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
            hqp ((Nat.prime_dvd_prime_iff_eq p.prop (Finset.mem_filter.mp hq).2).mp hdvd).symm
        · intro hmem
          exact False.elim (hmem hp)
      rw [hsum]
      exact le_rfl
    · have hsum : ∑ q ∈ (Finset.range ℓ).filter Nat.Prime,
          q.factorization (p : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          hp ((Nat.prime_dvd_prime_iff_eq p.prop (Finset.mem_filter.mp hq).2).mp hdvd ▸ hq)
      rw [hsum]
      exact zero_le_one
  · have hp_mem : (p : ℕ) ∈ (Finset.range (p + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), p.prop⟩
    have hval : padicValNat (p : ℕ) (squareFreeSubgroupChain (p + 1)).index = 1 := by
      rw [index_squareFreeSubgroupChain, Nat.padicValNat_def,
        ← Nat.factorization_def _ p.prop,
        Nat.factorization_prod_apply fun q hq ↦ (Finset.mem_filter.mp hq).2.ne_zero,
        Finset.sum_eq_single (p : ℕ)]
      · exact p.prop.factorization_self
      · intro q hq hqp
        exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          hqp ((Nat.prime_dvd_prime_iff_eq p.prop (Finset.mem_filter.mp hq).2).mp hdvd).symm
      · intro hmem
        exact False.elim (hmem hp_mem)
    have hval_cast : (1 : ℕ∞) =
        (padicValNat (p : ℕ) (squareFreeSubgroupChain (p + 1)).index : ℕ∞) := by
      rw [hval]
      rfl
    exact hval_cast ▸ le_iSup (fun ℓ : ℕ ↦ (padicValNat (p : ℕ)
      (squareFreeSubgroupChain ℓ).index : ℕ∞)) (p + 1)

/-- Positive `[Nontrivial]` prime-power Cantor odometer witness of Steinitz order `p ^ ⊤`:
`Multiplicative ℤ` acting on `CosetChainLimit (primePowerSubgroupChain p)` is minimal, uniformly
equicontinuous, stable, and has Steinitz order `primePower p ⊤`. -/
private theorem odometerPrimeChain_witness (p : Nat.Primes) :
    let X := PaperLib.MulAction.CosetChainLimit (primePowerSubgroupChain p)
      (primePowerSubgroupChain_antitone p)
    Nontrivial X ∧
      MulAction.IsMinimal (Multiplicative ℤ) X ∧
      MulAction.IsUniformEquicontinuous (Multiplicative ℤ) X ∧
      PaperLib.MulAction.IsStableAction (Multiplicative ℤ) X ∧
      PaperLib.MulAction.actionSteinitzOrder (Multiplicative ℤ) X
        (PaperLib.MulAction.CosetChainLimit.basepoint (primePowerSubgroupChain p)
          (primePowerSubgroupChain_antitone p)) =
        TauCeti.Supernatural.primePower p ⊤ := by
  intro X
  let b := PaperLib.MulAction.CosetChainLimit.adaptedBasis (primePowerSubgroupChain p)
    (primePowerSubgroupChain_antitone p)
  have hord : PaperLib.MulAction.actionSteinitzOrder (Multiplicative ℤ) X
      (PaperLib.MulAction.CosetChainLimit.basepoint (primePowerSubgroupChain p)
        (primePowerSubgroupChain_antitone p)) =
      TauCeti.Supernatural.primePower p ⊤ := by
    rw [b.actionSteinitzOrder_eq]
    have heq : PaperLib.MulAction.chainSteinitzOrder b.stabilizerChain =
        PaperLib.MulAction.chainSteinitzOrder (primePowerSubgroupChain p) := by
      ext q
      simp only [PaperLib.MulAction.chainSteinitzOrder_apply]
      refine iSup_congr fun ℓ ↦ ?_
      rw [PaperLib.MulAction.CosetChainLimit.stabilizerChain_adaptedBasis]
    rw [heq, chainSteinitzOrder_primePowerSubgroupChain]
  have hnt : Nontrivial X := by
    let y : X := (Multiplicative.ofAdd (1 : ℤ)) • PaperLib.MulAction.CosetChainLimit.basepoint _ _
    refine ⟨⟨y, PaperLib.MulAction.CosetChainLimit.basepoint _ _, fun h ↦ ?_⟩⟩
    have h1 := congrArg (PaperLib.MulAction.CosetChainLimit.proj 1) h
    rw [PaperLib.MulAction.CosetChainLimit.proj_smul_basepoint,
      PaperLib.MulAction.CosetChainLimit.proj_basepoint, QuotientGroup.eq, mul_one,
      Subgroup.inv_mem_iff] at h1
    change (1 : ℤ) ∈ AddSubgroup.zmultiples (((p : ℕ) : ℤ) ^ 1) at h1
    rw [pow_one, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hdvd : ((p : ℕ) : ℤ) ∣ 1 := ⟨k, by rw [mul_comm]; simpa [zsmul_eq_mul] using hk.symm⟩
    exact p.prop.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  have hstab : PaperLib.MulAction.IsStableAction (Multiplicative ℤ) X := by
    let instComm : CommGroup (MulAction.EllisSemigroup (Multiplicative ℤ) X) :=
      MulAction.EllisSemigroup.instCommGroup
    have hfree : @MulAction.IsTopologicallyFree (MulAction.EllisSemigroup (Multiplicative ℤ) X) X
        _ _ inferInstance := by
      refine ⟨fun q hq ↦ ?_⟩
      have hfix_empty : MulAction.fixedBy X q = ∅ := by
        ext z
        simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false]
        intro hz
        have huniv : MulAction.fixedBy X q = Set.univ := by
          ext w
          simp only [Set.mem_univ, iff_true]
          obtain ⟨r, rfl⟩ :=
            (PaperLib.MulAction.EllisSemigroup.isPretransitive_of_isMinimal
              (G := Multiplicative ℤ) (X := X)).exists_smul_eq z w
          change q • (r • z) = r • z
          rw [← mul_smul, mul_comm, mul_smul, hz]
        apply hq
        refine DFunLike.ext q 1 fun w ↦ ?_
        have hw : w ∈ MulAction.fixedBy X q := huniv.symm ▸ Set.mem_univ w
        exact hw
      rw [hfix_empty, interior_empty]
    rw [PaperLib.MulAction.isStableAction_iff]
    exact @PaperLib.MulAction.IsLocallyQuasiAnalytic.of_isTopologicallyFree _ X _ _
      inferInstance hfree
  exact ⟨hnt, inferInstance, inferInstance, hstab, hord⟩

/-- Distinct-primes odometer separation: for distinct primes `p ≠ q`, the `p`-adic and `q`-adic
Cantor odometers are not return equivalent. -/
theorem odometerPrimeChain_not_areReturnEquivalent {p q : Nat.Primes} (hpq : p ≠ q) :
    ¬ PaperLib.MulAction.AreReturnEquivalent (Multiplicative ℤ)
      (PaperLib.MulAction.CosetChainLimit (primePowerSubgroupChain p)
        (primePowerSubgroupChain_antitone p))
      (Multiplicative ℤ)
      (PaperLib.MulAction.CosetChainLimit (primePowerSubgroupChain q)
        (primePowerSubgroupChain_antitone q)) := by
  have hord_p := (odometerPrimeChain_witness p).2.2.2.2
  have hord_q := (odometerPrimeChain_witness q).2.2.2.2
  refine PaperLib.MulAction.not_areReturnEquivalent_of_infinitePrimeSpectrum_ne
    (x₁ := PaperLib.MulAction.CosetChainLimit.basepoint _ _)
    (x₂ := PaperLib.MulAction.CosetChainLimit.basepoint _ _) ?_
  rw [hord_p, hord_q, PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum_primePower_top,
    PaperLib.NumberTheory.Supernatural.infinitePrimeSpectrum_primePower_top]
  intro h
  exact hpq (Set.singleton_eq_singleton_iff.mp h)

/-- Dyadic vs square-free odometer separation: the dyadic odometer of Steinitz order `2^⊤` and the
square-free odometer of Steinitz order `allOnes` are not return equivalent. -/
theorem odometerPrime_not_areReturnEquivalent_squareFree :
    ¬ PaperLib.MulAction.AreReturnEquivalent (Multiplicative ℤ)
      (PaperLib.MulAction.CosetChainLimit (primePowerSubgroupChain ⟨2, Nat.prime_two⟩)
        (primePowerSubgroupChain_antitone ⟨2, Nat.prime_two⟩))
      (Multiplicative ℤ)
      (PaperLib.MulAction.CosetChainLimit squareFreeSubgroupChain
        squareFreeSubgroupChain_antitone) := by
  have _ : ∀ ℓ, (primePowerSubgroupChain ⟨2, Nat.prime_two⟩ ℓ).FiniteIndex :=
    fun ℓ ↦ instFiniteIndexPrimePowerSubgroupChain ⟨2, Nat.prime_two⟩ ℓ
  let bsf := PaperLib.MulAction.CosetChainLimit.adaptedBasis squareFreeSubgroupChain
    squareFreeSubgroupChain_antitone
  have h₂ := (odometerPrimeChain_witness ⟨2, Nat.prime_two⟩).2.2.2.2
  have hsf : PaperLib.MulAction.actionSteinitzOrder (Multiplicative ℤ)
      (PaperLib.MulAction.CosetChainLimit squareFreeSubgroupChain squareFreeSubgroupChain_antitone)
      (PaperLib.MulAction.CosetChainLimit.basepoint squareFreeSubgroupChain
        squareFreeSubgroupChain_antitone) =
      TauCeti.Supernatural.ofFun (fun _ ↦ 1) := by
    rw [bsf.actionSteinitzOrder_eq]
    calc PaperLib.MulAction.chainSteinitzOrder bsf.stabilizerChain
        = PaperLib.MulAction.chainSteinitzOrder squareFreeSubgroupChain := by
          ext q
          simp only [PaperLib.MulAction.chainSteinitzOrder_apply]
          refine iSup_congr fun ℓ ↦ ?_
          rw [PaperLib.MulAction.CosetChainLimit.stabilizerChain_adaptedBasis]
      _ = TauCeti.Supernatural.ofFun (fun _ ↦ 1) := chainSteinitzOrder_squareFreeSubgroupChain
  refine PaperLib.MulAction.not_areReturnEquivalent_of_not_asymptoticEquiv
    (x₁ := PaperLib.MulAction.CosetChainLimit.basepoint _ _)
    (x₂ := PaperLib.MulAction.CosetChainLimit.basepoint _ _) ?_
  rw [h₂, hsf]
  exact PaperLib.NumberTheory.not_asymptoticEquiv_two_top_allOnes

end PaperLib.Dynamics
