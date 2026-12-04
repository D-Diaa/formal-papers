module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.IwahoriHecke
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Action

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Mod-`p` Spherical Satake Isomorphism

Establishes the Herzig–Henniart–Vignéras mod-`p` spherical Satake isomorphism for a
`ChevalleyDatum D` over a non-Archimedean local field `F` of residue characteristic `p`:

1. **Spherical-to-Iwahori embedding** (`sphericalToIwahori`): maps each spherical double coset
   `[K g K]` to the sum of the Iwahori double cosets `[I x I]` partitioning `K g K`. Using
   `[K : I] ≡ 1 (mod p)` (`cast_relIndex_iwahoriSubgroup_eq_one`) and the left-coset module
   pullback `leftCosetPullback`, we prove that `sphericalToIwahori` is an injective,
   multiplicative `ZMod p`-linear map `𝕋 ⊤ K (ZMod p) →ₗ[ZMod p] 𝕋 ⊤ I (ZMod p)`.
2. **Lusztig–Kato elements and Demazure identification** (`sphericalToIwahori_sum_upperInterval`):
   for each anti-dominant coweight `μ ∈ X_*(T)_-`, the spherical Lusztig–Kato sum
   `∑_{lam ≥ μ} [K lam(π) K]` maps under `sphericalToIwahori` to the extended Demazure basis
   element `D_{w₀ t_{-μ}} ∈ 𝕋 ⊤ I (ZMod p)`.
3. **Mod-`p` Satake isomorphism** (`modPSatakeAlgEquiv`): from the Demazure multiplication law
   `D_{w₀ t_{-μ}} * D_{w₀ t_{-ν}} = D_{w₀ t_{-(μ+ν)}}` and upper-triangularity for coroot
   dominance, `AddMonoidAlgebra (ZMod p) D.antiDomSubmonoid →ₐ[ZMod p] 𝕋 ⊤ K (ZMod p)` is a
   `ZMod p`-algebra isomorphism whose inverse is the mod-`p` Satake transform `𝒮`.
-/

public section

open AlgebraicGeometry.Parahoric
open scoped HeckeCosetModule Pointwise ValuativeRel

namespace TauCeti.DynkinType.ChevalleyDatum

universe u

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### Part 1: Spherical-to-Iwahori Embedding and Multiplicativity -/

section SphericalEmbedding

private theorem heckeCosetModule_ext {G : Type*} [Group G] {Δ : Submonoid G}
    {H₁ H₂ : Subgroup G} {R : Type*} [Zero R] {f g : HeckeCosetModule Δ H₁ H₂ R}
    (h : ∀ A : HeckeCoset Δ H₁ H₂, f A = g A) : f = g :=
  Finsupp.ext h

private theorem heckeCosetModule_sum_apply {G : Type*} [Group G] {Δ : Submonoid G}
    {H₁ H₂ : Subgroup G} {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → HeckeCosetModule Δ H₁ H₂ R) (A : HeckeCoset Δ H₁ H₂) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HeckeCosetModule.add_apply, ih]

private theorem leftCosetModule_sum_apply {G : Type*} [Group G] {Δ : Submonoid G}
    {H : Subgroup G} {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → LeftCosetModule Δ H R) (q : HeckeCoset Δ ⊥ H) :
    (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private theorem sum_single_one_leftCoset_apply {G : Type*} [Group G] {Δ : Submonoid G}
    {H : Subgroup G} {R : Type*} [Semiring R] (s : Finset (HeckeCoset Δ ⊥ H))
    (q : HeckeCoset Δ ⊥ H) [Decidable (q ∈ s)] :
    (∑ i ∈ s, (Finsupp.single i (1 : R) : LeftCosetModule Δ H R)) q =
      if q ∈ s then 1 else 0 := by
  classical
  rw [leftCosetModule_sum_apply]
  have hterm : ∀ i, (Finsupp.single i (1 : R) : LeftCosetModule Δ H R) q =
      if i = q then 1 else 0 := fun i => Finsupp.single_apply
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' s q (fun _ => (1 : R))]
  split_ifs <;> rfl

private theorem eq_of_op_smul_single_one_eq {G : Type*} [Group G] {Δ : Submonoid G}
    {H : Subgroup G} [IsHeckeTriple Δ H H] {R : Type*} [Semiring R] {t₁ t₂ : 𝕋 Δ H R}
    (h : MulOpposite.op t₁ • (Finsupp.single (1 : HeckeCoset Δ ⊥ H) (1 : R)) =
      MulOpposite.op t₂ • (Finsupp.single (1 : HeckeCoset Δ ⊥ H) (1 : R))) :
    t₁ = t₂ := by
  classical
  have hread : ∀ (f : 𝕋 Δ H R) (A : HeckeCoset Δ H H),
      (MulOpposite.op f • (Finsupp.single (1 : HeckeCoset Δ ⊥ H) (1 : R)))
        (HeckeCoset.mk ⊥ H A.rep) = f A := by
    intro f A
    rw [LeftCosetModule.smul_eq_sum, HeckeCosetModule.sum_def]
    have hinner : ∀ (B : HeckeCoset Δ H H) (b : R),
        (Finsupp.single (1 : HeckeCoset Δ ⊥ H) (1 : R)).sum (fun q c =>
          ∑ i ∈ HeckeCoset.smulOrbit H B.rep q.rep, Finsupp.single i (c * b)) =
        ∑ i ∈ HeckeCoset.smulOrbit H B.rep (1 : HeckeCoset Δ ⊥ H).rep,
          Finsupp.single i b := by
      intro B b
      rw [Finsupp.sum_single_index (by simp)]
      simp only [one_mul]
    rw [Finset.sum_congr rfl (fun B _ => hinner B (f B)), leftCosetModule_sum_apply]
    have hmemA : HeckeCoset.mk ⊥ H A.rep ∈
        HeckeCoset.smulOrbit H A.rep (1 : HeckeCoset Δ ⊥ H).rep := by
      have h1 : HeckeCoset.mk ⊥ H (1 : HeckeCoset Δ ⊥ H).rep =
          HeckeCoset.mk ⊥ H ⟨1, Δ.one_mem⟩ :=
        (HeckeCoset.mk_rep 1).trans HeckeCoset.one_bot_def
      rw [HeckeCoset.smulOrbit_congr A.rep h1, HeckeCoset.mk_bot_mem_smulOrbit_iff]
      simp only [inv_one, one_mul]
      exact DoubleCoset.mem_doubleCoset_self H H A.rep.1
    have hterm : ∀ (B : HeckeCoset Δ H H) (b : R),
        (∑ i ∈ HeckeCoset.smulOrbit H B.rep (1 : HeckeCoset Δ ⊥ H).rep,
          (Finsupp.single i b : LeftCosetModule Δ H R)) (HeckeCoset.mk ⊥ H A.rep) =
        if B = A then b else 0 := by
      intro B b
      rw [leftCosetModule_sum_apply]
      by_cases hBA : B = A
      · subst hBA
        rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem (HeckeCoset.mk ⊥ H B.rep) hmemA]
        · exact Finsupp.single_eq_same
        · intro i _ hne
          exact Finsupp.single_eq_of_ne hne.symm
      · rw [ite_eq_right hBA]
        refine Finset.sum_eq_zero fun i hi => Finsupp.single_apply_eq_zero.mpr fun heq => ?_
        have hne' : HeckeCoset.mk H H B.rep ≠ HeckeCoset.mk H H A.rep := by
          simpa only [HeckeCoset.mk_rep] using hBA
        exact False.elim
          (Finset.disjoint_left.mp (HeckeCoset.smulOrbit_disjoint _ hne') (heq ▸ hi) hmemA)
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' f.support A (fun B => f B)]
    split_ifs with hAs
    · rfl
    · exact (HeckeCosetModule.notMem_support_iff.mp hAs).symm
  refine heckeCosetModule_ext fun A => ?_
  have hA := congrArg (fun m : LeftCosetModule Δ H R => m (HeckeCoset.mk ⊥ H A.rep)) h
  rwa [hread t₁ A, hread t₂ A] at hA

private theorem finite_quotient_iwahori (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Finite ((D.integralPointsHom F).range ⧸
      (D.iwahoriSubgroup F).subgroupOf (D.integralPointsHom F).range) := by
  have hne : (D.iwahoriSubgroup F).relIndex (D.integralPointsHom F).range ≠ 0 :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp
      (D.commensurable_iwahoriSubgroup_integralRange F).1
  rw [Subgroup.relIndex, Subgroup.index] at hne
  exact Nat.finite_of_card_ne_zero hne

private noncomputable def iwahoriQuotFinset (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Finset ((D.integralPointsHom F).range ⧸
      (D.iwahoriSubgroup F).subgroupOf (D.integralPointsHom F).range) :=
  let _ : Finite _ := D.finite_quotient_iwahori F
  Set.finite_univ.toFinset

private theorem mem_iwahoriQuotFinset (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : (D.integralPointsHom F).range ⧸
      (D.iwahoriSubgroup F).subgroupOf (D.integralPointsHom F).range) :
    r ∈ D.iwahoriQuotFinset F := by
  let _ : Finite _ := D.finite_quotient_iwahori F
  exact Set.Finite.mem_toFinset _ |>.mpr trivial

private theorem card_iwahoriQuotFinset (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    (D.iwahoriQuotFinset F).card =
      (D.iwahoriSubgroup F).relIndex (D.integralPointsHom F).range := by
  let Q := (D.integralPointsHom F).range ⧸
    (D.iwahoriSubgroup F).subgroupOf (D.integralPointsHom F).range
  let _ : Finite Q := D.finite_quotient_iwahori F
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  have hEq : D.iwahoriQuotFinset F = Finset.univ := by
    ext r
    simp only [D.mem_iwahoriQuotFinset F r, Finset.mem_univ]
  rw [hEq, Finset.card_univ]

/-- The finite set of Iwahori double cosets `I g I` contained in a spherical double coset
`D_K = K h K`. -/
noncomputable def iwahoriCellsOf (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (D_K : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range) :
    Finset (HeckeCoset (⊤ : Submonoid (D.points F))
      (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)) := by
  classical
  let _ : Finite (t.rationalRootSystem ht).weylGroup :=
    RootPairing.finite_weylGroup (t.rationalRootSystem ht)
  let _ : Fintype (t.rationalRootSystem ht).weylGroup :=
    Fintype.ofFinite (t.rationalRootSystem ht).weylGroup
  let x := (D.existsUnique_mem_iwahoriBruhatCell F D_K.rep.1).choose
  exact (Finset.univ ×ˢ Finset.univ).image fun p :
      (t.rationalRootSystem ht).weylGroup × (t.rationalRootSystem ht).weylGroup =>
    HeckeCoset.mk (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)
      ⟨(D.extWeylRep F (D.finWeylAff p.1 * x * D.finWeylAff p.2) : D.points F),
        Submonoid.mem_top _⟩

theorem mem_iwahoriCellsOf_iff (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (D_K : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range)
    (D_I : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)) :
    D_I ∈ D.iwahoriCellsOf F D_K ↔ D_I.rep.1 ∈ D_K.toSet := by
  classical
  let K := (D.integralPointsHom F).range
  let I := D.iwahoriSubgroup F
  let x := (D.existsUnique_mem_iwahoriBruhatCell F D_K.rep.1).choose
  have hx : D_K.rep.1 ∈ DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F) I I :=
    (D.existsUnique_mem_iwahoriBruhatCell F D_K.rep.1).choose_spec.1
  have hKeq : D_K.toSet = DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F) K K := by
    rw [HeckeCoset.toSet_eq_doubleCoset_rep]
    obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hx
    exact DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.mpr
      ⟨i₁, D.iwahoriSubgroup_le_integralRange F hi₁,
        i₂, D.iwahoriSubgroup_le_integralRange F hi₂, heq⟩)
  rw [hKeq, D.doubleCoset_integralRange_eq_iUnion_iwahori F x]
  simp only [iwahoriCellsOf, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_self, true_and, Prod.exists, Set.mem_iUnion]
  constructor
  · rintro ⟨w₁, w₂, rfl⟩
    dsimp only [x]
    exact ⟨w₁, w₂, HeckeCoset.rep_mk_mem_doubleCoset (Δ := (⊤ : Submonoid (D.points F)))
      (H₁ := D.iwahoriSubgroup F) (H₂ := D.iwahoriSubgroup F)
      ⟨(D.extWeylRep F (D.finWeylAff w₁ *
          (D.existsUnique_mem_iwahoriBruhatCell F D_K.rep.1).choose *
          D.finWeylAff w₂) : D.points F), Submonoid.mem_top _⟩⟩
  · rintro ⟨w₁, w₂, hmem⟩
    refine ⟨w₁, w₂, ?_⟩
    rw [← HeckeCoset.mk_rep D_I]
    exact (HeckeCoset.mk_eq_mk_of_mem hmem).symm

theorem mem_iwahoriCellsOf_iff_mk_eq (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (D_K : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range)
    (D_I : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)) :
    D_I ∈ D.iwahoriCellsOf F D_K ↔
      HeckeCoset.mk (D.integralPointsHom F).range (D.integralPointsHom F).range D_I.rep = D_K := by
  rw [D.mem_iwahoriCellsOf_iff F D_K D_I, HeckeCoset.mem_toSet_iff]

/-- Underlying function of the spherical-to-Iwahori map
`𝕋 ⊤ K (ZMod p) → 𝕋 ⊤ I (ZMod p)`. -/
noncomputable def sphericalToIwahoriFun (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    (f : 𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p)) :
    𝕋 (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (ZMod p) :=
  f.sum fun D_K c =>
    c • ∑ D_I ∈ D.iwahoriCellsOf F D_K, HeckeCosetModule.single (ZMod p) D_I 1

theorem sphericalToIwahoriFun_apply (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ)
    (f : 𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p))
    (D_I : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)) :
    D.sphericalToIwahoriFun F p f D_I =
      f (HeckeCoset.mk (D.integralPointsHom F).range (D.integralPointsHom F).range D_I.rep) := by
  classical
  rw [sphericalToIwahoriFun, HeckeCosetModule.sum_apply, HeckeCosetModule.sum_def]
  have hterm : ∀ D_K : HeckeCoset (⊤ : Submonoid (D.points F))
        (D.integralPointsHom F).range (D.integralPointsHom F).range,
      (f D_K • ∑ D_I' ∈ D.iwahoriCellsOf F D_K,
          HeckeCosetModule.single (ZMod p) D_I' 1) D_I =
        if HeckeCoset.mk (D.integralPointsHom F).range (D.integralPointsHom F).range D_I.rep = D_K
          then f D_K else 0 := by
    intro D_K
    rw [HeckeCosetModule.smul_apply, heckeCosetModule_sum_apply]
    simp only [HeckeCosetModule.single_apply]
    rw [Finset.sum_ite_eq' (D.iwahoriCellsOf F D_K) D_I (fun _ => (1 : ZMod p))]
    simp only [D.mem_iwahoriCellsOf_iff_mk_eq F D_K D_I]
    split_ifs <;> simp
  simp_rw [hterm]
  let D_K0 := HeckeCoset.mk (D.integralPointsHom F).range (D.integralPointsHom F).range D_I.rep
  rw [Finset.sum_ite_eq f.support D_K0 (fun D_K => f D_K)]
  split_ifs with hmem
  · rfl
  · exact (HeckeCosetModule.notMem_support_iff.mp hmem).symm

/-- The `ZMod p`-linear spherical-to-Iwahori embedding
`𝕋 ⊤ K (ZMod p) →ₗ[ZMod p] 𝕋 ⊤ I (ZMod p)`. -/
noncomputable def sphericalToIwahori (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) :
    𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p) →ₗ[ZMod p]
      𝕋 (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (ZMod p) where
  toFun := D.sphericalToIwahoriFun F p
  map_add' f g := by
    refine heckeCosetModule_ext fun D_I => ?_
    simp only [D.sphericalToIwahoriFun_apply, HeckeCosetModule.add_apply]
  map_smul' c f := by
    refine heckeCosetModule_ext fun D_I => ?_
    simp only [D.sphericalToIwahoriFun_apply, HeckeCosetModule.smul_apply, RingHom.id_apply]

@[simp]
theorem sphericalToIwahori_apply (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ)
    (f : 𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p))
    (D_I : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)) :
    D.sphericalToIwahori F p f D_I =
      f (HeckeCoset.mk (D.integralPointsHom F).range (D.integralPointsHom F).range D_I.rep) :=
  D.sphericalToIwahoriFun_apply F p f D_I

theorem sphericalToIwahori_single (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ)
    (D_K : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range) :
    D.sphericalToIwahori F p (HeckeCosetModule.single (ZMod p) D_K 1) =
      ∑ D_I ∈ D.iwahoriCellsOf F D_K, HeckeCosetModule.single (ZMod p) D_I 1 := by
  classical
  refine heckeCosetModule_ext fun D_I => ?_
  rw [D.sphericalToIwahori_apply, HeckeCosetModule.single_apply, heckeCosetModule_sum_apply]
  simp only [HeckeCosetModule.single_apply]
  rw [Finset.sum_ite_eq' (D.iwahoriCellsOf F D_K) D_I (fun _ => (1 : ZMod p))]
  simp only [D.mem_iwahoriCellsOf_iff_mk_eq F D_K D_I]
  by_cases h :
      D_K = HeckeCoset.mk (D.integralPointsHom F).range (D.integralPointsHom F).range D_I.rep
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem sphericalToIwahori_injective (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) :
    Function.Injective (D.sphericalToIwahori F p) := by
  intro f g h
  refine heckeCosetModule_ext fun D_K => ?_
  let K := (D.integralPointsHom F).range
  let I := D.iwahoriSubgroup F
  let D_I : HeckeCoset (⊤ : Submonoid (D.points F)) I I := HeckeCoset.mk I I D_K.rep
  have hmk : HeckeCoset.mk K K D_I.rep = D_K := by
    rw [← D.mem_iwahoriCellsOf_iff_mk_eq F D_K D_I, D.mem_iwahoriCellsOf_iff F D_K D_I,
      HeckeCoset.toSet_eq_doubleCoset_rep]
    obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp
      (HeckeCoset.rep_mk_mem_doubleCoset (H₁ := I) (H₂ := I) D_K.rep)
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨i₁, D.iwahoriSubgroup_le_integralRange F hi₁,
        i₂, D.iwahoriSubgroup_le_integralRange F hi₂, heq⟩
  dsimp only [K] at hmk
  have hval := congrArg (fun t => t D_I) h
  simpa only [D.sphericalToIwahori_apply, hmk] using hval

private noncomputable def leftCosetPullbackFun (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    (m : LeftCosetModule (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p)) :
    LeftCosetModule (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (ZMod p) :=
  m.sum fun q_K c =>
    c • ∑ r ∈ D.iwahoriQuotFinset F,
      Finsupp.single (HeckeCoset.mk ⊥ (D.iwahoriSubgroup F)
        ⟨q_K.rep.1 * (r.out : (D.integralPointsHom F).range).1, Submonoid.mem_top _⟩) 1

private theorem leftCosetPullbackFun_apply (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    (m : LeftCosetModule (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p))
    (ξ : (⊤ : Submonoid (D.points F))) :
    D.leftCosetPullbackFun F p m (HeckeCoset.mk ⊥ (D.iwahoriSubgroup F) ξ) =
      m (HeckeCoset.mk ⊥ (D.integralPointsHom F).range ξ) := by
  classical
  let K := (D.integralPointsHom F).range
  let I := D.iwahoriSubgroup F
  rw [leftCosetPullbackFun, Finsupp.sum_apply, Finsupp.sum]
  have hterm : ∀ q_K : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ K,
      (m q_K • ∑ r ∈ D.iwahoriQuotFinset F,
          (Finsupp.single (HeckeCoset.mk ⊥ I
            ⟨q_K.rep.1 * (r.out : K).1, Submonoid.mem_top _⟩) (1 : ZMod p) :
            LeftCosetModule (⊤ : Submonoid (D.points F)) I (ZMod p)))
        (HeckeCoset.mk ⊥ I ξ) =
      if q_K = HeckeCoset.mk ⊥ K ξ then m q_K else 0 := by
    intro q_K
    rw [Finsupp.smul_apply, smul_eq_mul, leftCosetModule_sum_apply]
    have hsingle : ∀ r : K ⧸ I.subgroupOf K,
        (Finsupp.single (HeckeCoset.mk ⊥ I
          ⟨q_K.rep.1 * (r.out : K).1, Submonoid.mem_top _⟩) (1 : ZMod p) :
          LeftCosetModule (⊤ : Submonoid (D.points F)) I (ZMod p))
        (HeckeCoset.mk ⊥ I ξ) =
        if HeckeCoset.mk ⊥ I ⟨q_K.rep.1 * (r.out : K).1, Submonoid.mem_top _⟩ =
            HeckeCoset.mk ⊥ I ξ
          then 1 else 0 := fun _ => Finsupp.single_apply
    simp_rw [hsingle]
    by_cases hq : q_K = HeckeCoset.mk ⊥ K ξ
    · rw [ite_eq_left hq]
      have hmemK : q_K.rep.1⁻¹ * ξ.1 ∈ K := by
        have h' : HeckeCoset.mk ⊥ K q_K.rep = HeckeCoset.mk ⊥ K ξ :=
          (HeckeCoset.mk_rep q_K).trans hq
        exact HeckeCoset.mk_bot_eq_mk_bot.mp h'
      let r₀ : K ⧸ I.subgroupOf K := QuotientGroup.mk ⟨q_K.rep.1⁻¹ * ξ.1, hmemK⟩
      have hr₀_eq : HeckeCoset.mk ⊥ I ⟨q_K.rep.1 * (r₀.out : K).1, Submonoid.mem_top _⟩ =
          HeckeCoset.mk ⊥ I ξ := by
        rw [HeckeCoset.mk_bot_eq_mk_bot]
        change (q_K.rep.1 * (r₀.out : K).1)⁻¹ * ξ.1 ∈ I
        have hout : r₀.out⁻¹ * ⟨q_K.rep.1⁻¹ * ξ.1, hmemK⟩ ∈ I.subgroupOf K :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' r₀)
        have hout' : ((r₀.out : K).1)⁻¹ * (q_K.rep.1⁻¹ * ξ.1) ∈ I := hout
        rwa [mul_inv_rev, mul_assoc]
      have hsum1 : ∑ r ∈ D.iwahoriQuotFinset F,
          (if HeckeCoset.mk ⊥ I ⟨q_K.rep.1 * (r.out : K).1, Submonoid.mem_top _⟩ =
              HeckeCoset.mk ⊥ I ξ
            then (1 : ZMod p) else 0) = 1 := by
        rw [Finset.sum_eq_single_of_mem r₀ (D.mem_iwahoriQuotFinset F r₀)]
        · rw [ite_eq_left hr₀_eq]
        · intro r _ hne
          rw [ite_eq_right]
          intro heq
          apply hne
          have hbot := HeckeCoset.mk_bot_eq_mk_bot.mp (heq.trans hr₀_eq.symm)
          change (q_K.rep.1 * (r.out : K).1)⁻¹ * (q_K.rep.1 * (r₀.out : K).1) ∈ I at hbot
          have hI : ((r.out : K).1)⁻¹ * (r₀.out : K).1 ∈ I := by
            have hshape : (q_K.rep.1 * (r.out : K).1)⁻¹ * (q_K.rep.1 * (r₀.out : K).1) =
                ((r.out : K).1)⁻¹ * (r₀.out : K).1 := by group
            rwa [hshape] at hbot
          have hqeq : QuotientGroup.mk r.out = QuotientGroup.mk r₀.out :=
            QuotientGroup.eq.mpr (show r.out⁻¹ * r₀.out ∈ I.subgroupOf K from hI)
          rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hqeq
      rw [hsum1, mul_one]
    · rw [ite_eq_right hq]
      have hsum0 : ∑ r ∈ D.iwahoriQuotFinset F,
          (if HeckeCoset.mk ⊥ I ⟨q_K.rep.1 * (r.out : K).1, Submonoid.mem_top _⟩ =
              HeckeCoset.mk ⊥ I ξ
            then (1 : ZMod p) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [ite_eq_right]
        intro heq
        apply hq
        have hbot : (q_K.rep.1 * (r.out : K).1)⁻¹ * ξ.1 ∈ I :=
          HeckeCoset.mk_bot_eq_mk_bot.mp heq
        have hK : q_K.rep.1⁻¹ * ξ.1 ∈ K := by
          have h1 : q_K.rep.1⁻¹ * ξ.1 =
              (r.out : K).1 * ((q_K.rep.1 * (r.out : K).1)⁻¹ * ξ.1) := by group
          rw [h1]
          exact mul_mem (r.out : K).2 (D.iwahoriSubgroup_le_integralRange F hbot)
        rw [← HeckeCoset.mk_rep q_K]
        exact HeckeCoset.mk_bot_eq_mk_bot.mpr hK
      rw [hsum0, mul_zero]
  rw [Finset.sum_congr rfl fun q_K _ => hterm q_K]
  rw [Finset.sum_ite_eq' m.support (HeckeCoset.mk ⊥ K ξ) (fun q => m q)]
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

private noncomputable def leftCosetPullback (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) :
    LeftCosetModule (⊤ : Submonoid (D.points F))
        (D.integralPointsHom F).range (ZMod p) →ₗ[ZMod p]
      LeftCosetModule (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (ZMod p) where
  toFun := D.leftCosetPullbackFun F p
  map_add' m₁ m₂ := by
    refine Finsupp.ext fun q => ?_
    rw [← HeckeCoset.mk_rep q, Finsupp.add_apply, D.leftCosetPullbackFun_apply,
      D.leftCosetPullbackFun_apply, D.leftCosetPullbackFun_apply, Finsupp.add_apply]
  map_smul' c m := by
    refine Finsupp.ext fun q => ?_
    rw [← HeckeCoset.mk_rep q, RingHom.id_apply, Finsupp.smul_apply, D.leftCosetPullbackFun_apply,
      D.leftCosetPullbackFun_apply, Finsupp.smul_apply]

private theorem leftCosetPullback_apply (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    (m : LeftCosetModule (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p))
    (ξ : (⊤ : Submonoid (D.points F))) :
    D.leftCosetPullback F p m (HeckeCoset.mk ⊥ (D.iwahoriSubgroup F) ξ) =
      m (HeckeCoset.mk ⊥ (D.integralPointsHom F).range ξ) :=
  D.leftCosetPullbackFun_apply F p m ξ

private theorem leftCosetPullback_single (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    (q_K : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ (D.integralPointsHom F).range) :
    D.leftCosetPullback F p (Finsupp.single q_K 1) =
      ∑ r ∈ D.iwahoriQuotFinset F,
        Finsupp.single (HeckeCoset.mk ⊥ (D.iwahoriSubgroup F)
          ⟨q_K.rep.1 * (r.out : (D.integralPointsHom F).range).1, Submonoid.mem_top _⟩) 1 := by
  change D.leftCosetPullbackFun F p (Finsupp.single q_K 1) = _
  rw [leftCosetPullbackFun, Finsupp.sum_single_index (by simp), one_smul]

private theorem sum_iwahoriCellsOf_indicator (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    (D_K : HeckeCoset (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range)
    (g : D.points F)
    [∀ D_I : HeckeCoset (⊤ : Submonoid (D.points F))
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F),
      Decidable (g ∈ DoubleCoset.doubleCoset D_I.rep.1
        ((D.iwahoriSubgroup F : Subgroup (D.points F)) : Set (D.points F))
        (D.iwahoriSubgroup F))]
    [Decidable (g ∈ DoubleCoset.doubleCoset D_K.rep.1
      (((D.integralPointsHom F).range : Subgroup (D.points F)) : Set (D.points F))
      (D.integralPointsHom F).range)] :
    ∑ D_I ∈ D.iwahoriCellsOf F D_K,
        (if g ∈ DoubleCoset.doubleCoset D_I.rep.1
            ((D.iwahoriSubgroup F : Subgroup (D.points F)) : Set (D.points F))
            (D.iwahoriSubgroup F)
          then (1 : ZMod p) else 0) =
      if g ∈ DoubleCoset.doubleCoset D_K.rep.1
          (((D.integralPointsHom F).range : Subgroup (D.points F)) : Set (D.points F))
          (D.integralPointsHom F).range
        then 1 else 0 := by
  classical
  let K := (D.integralPointsHom F).range
  let I := D.iwahoriSubgroup F
  have hmem_iff : ∀ D_I : HeckeCoset (⊤ : Submonoid (D.points F)) I I,
      g ∈ DoubleCoset.doubleCoset D_I.rep.1 (I : Set (D.points F)) I ↔
        D_I = HeckeCoset.mk I I ⟨g, Submonoid.mem_top g⟩ := by
    intro D_I
    rw [← HeckeCoset.toSet_eq_doubleCoset_rep,
      show g = (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid (D.points F))).1 from rfl,
      HeckeCoset.mem_toSet_iff, eq_comm]
  let D_Ig : HeckeCoset (⊤ : Submonoid (D.points F)) I I :=
    HeckeCoset.mk I I ⟨g, Submonoid.mem_top g⟩
  have hiff : D_Ig ∈ D.iwahoriCellsOf F D_K ↔
      g ∈ DoubleCoset.doubleCoset D_K.rep.1 (K : Set (D.points F)) K := by
    rw [D.mem_iwahoriCellsOf_iff F D_K D_Ig, HeckeCoset.toSet_eq_doubleCoset_rep]
    have hrep := HeckeCoset.rep_mk_mem_doubleCoset (H₁ := I) (H₂ := I)
      (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid (D.points F)))
    obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hrep
    have hk₁ : i₁ ∈ K := D.iwahoriSubgroup_le_integralRange F hi₁
    have hk₂ : i₂ ∈ K := D.iwahoriSubgroup_le_integralRange F hi₂
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.mp h
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨i₁⁻¹ * a, mul_mem (inv_mem hk₁) ha, b * i₂⁻¹,
          mul_mem hb (inv_mem hk₂), ?_⟩
      have h1 : i₁ * g * i₂ = a * D_K.rep.1 * b := heq.symm.trans hab
      calc g = i₁⁻¹ * (i₁ * g * i₂) * i₂⁻¹ := by group
        _ = i₁⁻¹ * (a * D_K.rep.1 * b) * i₂⁻¹ := by rw [h1]
        _ = i₁⁻¹ * a * D_K.rep.1 * (b * i₂⁻¹) := by group
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.mp h
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨i₁ * a, mul_mem hk₁ ha, b * i₂, mul_mem hb hk₂, ?_⟩
      calc D_Ig.rep.1 = i₁ * g * i₂ := heq
        _ = i₁ * (a * D_K.rep.1 * b) * i₂ := by rw [hab]
        _ = i₁ * a * D_K.rep.1 * (b * i₂) := by group
  by_cases h : g ∈ DoubleCoset.doubleCoset D_K.rep.1 (K : Set (D.points F)) K
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem D_Ig (hiff.mpr h)]
    · rw [ite_eq_left ((hmem_iff D_Ig).mpr rfl)]
    · intro D_I _ hne
      rw [ite_eq_right (mt (hmem_iff D_I).mp hne)]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun D_I hDI => ?_
    rw [ite_eq_right]
    intro hmem
    have hEq : D_I = D_Ig := (hmem_iff D_I).mp hmem
    rw [hEq] at hDI
    exact h (hiff.mp hDI)

private theorem sphericalToIwahori_op_smul_leftCosetPullback (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime]
    [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (f : 𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p))
    (m : LeftCosetModule (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p)) :
    MulOpposite.op (D.sphericalToIwahori F p f) • D.leftCosetPullback F p m =
      D.leftCosetPullback F p (MulOpposite.op f • m) := by
  classical
  let K := (D.integralPointsHom F).range
  let I := D.iwahoriSubgroup F
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd f₁ f₂ ih₁ ih₂ =>
    rw [map_add, MulOpposite.op_add, LeftCosetModule.add_smul, ih₁, ih₂, ← map_add,
      ← LeftCosetModule.add_smul, ← MulOpposite.op_add]
  | hsingle D_K c =>
    rw [← HeckeCosetModule.smul_single_one (ZMod p) D_K c, map_smul, MulOpposite.op_smul,
      smul_assoc, MulOpposite.op_smul, smul_assoc, map_smul]
    congr 1
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m₁ m₂ ih₁ ih₂ =>
      rw [map_add, smul_add, ih₁, ih₂, ← map_add, ← smul_add]
    | single q_K b =>
      rw [← Finsupp.smul_single_one q_K b, LinearMap.map_smul,
        smul_comm (MulOpposite.op _) b, smul_comm (MulOpposite.op _) b, LinearMap.map_smul]
      congr 1
      refine Finsupp.ext fun q => ?_
      rw [← HeckeCoset.mk_rep q, D.leftCosetPullback_apply, LeftCosetModule.single_smul_single,
        mul_one, sum_single_one_leftCoset_apply]
      simp only [HeckeCoset.mk_bot_mem_smulOrbit_iff]
      rw [D.sphericalToIwahori_single, D.leftCosetPullback_single]
      have hsmul_sum : ∀ (s : Finset (HeckeCoset (⊤ : Submonoid (D.points F)) I I))
          (t : LeftCosetModule (⊤ : Submonoid (D.points F)) I (ZMod p)),
          MulOpposite.op (∑ D_I ∈ s, HeckeCosetModule.single (ZMod p) D_I 1) • t =
            ∑ D_I ∈ s, MulOpposite.op (HeckeCosetModule.single (ZMod p) D_I 1) • t := by
        intro s t
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, MulOpposite.op_add,
            LeftCosetModule.add_smul, ih]
      rw [hsmul_sum, leftCosetModule_sum_apply]
      have hterm : ∀ D_I ∈ D.iwahoriCellsOf F D_K,
          (MulOpposite.op (HeckeCosetModule.single (ZMod p) D_I 1) •
            ∑ r ∈ D.iwahoriQuotFinset F,
              Finsupp.single (HeckeCoset.mk ⊥ I
                ⟨q_K.rep.1 * (r.out : K).1, Submonoid.mem_top _⟩) 1)
            (HeckeCoset.mk ⊥ I q.rep) =
          ∑ r ∈ D.iwahoriQuotFinset F,
            if ((r.out : K).1)⁻¹ * (q_K.rep.1⁻¹ * q.rep.1) ∈
                DoubleCoset.doubleCoset D_I.rep.1 (I : Set (D.points F)) I
              then (1 : ZMod p) else 0 := by
        intro D_I _
        rw [Finset.smul_sum, leftCosetModule_sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [LeftCosetModule.single_smul_single, mul_one, sum_single_one_leftCoset_apply,
          HeckeCoset.smulOrbit_congr D_I.rep (HeckeCoset.mk_rep _)]
        dsimp only [I]
        simp only [HeckeCoset.mk_bot_mem_smulOrbit_iff]
        have hshape : (q_K.rep.1 * (r.out : K).1)⁻¹ * q.rep.1 =
            ((r.out : K).1)⁻¹ * (q_K.rep.1⁻¹ * q.rep.1) := by group
        simp only [hshape]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hinner : ∀ r ∈ D.iwahoriQuotFinset F,
          ∑ D_I ∈ D.iwahoriCellsOf F D_K,
            (if ((r.out : K).1)⁻¹ * (q_K.rep.1⁻¹ * q.rep.1) ∈
                DoubleCoset.doubleCoset D_I.rep.1 (I : Set (D.points F)) I
              then (1 : ZMod p) else 0) =
          if q_K.rep.1⁻¹ * q.rep.1 ∈
              DoubleCoset.doubleCoset D_K.rep.1 (K : Set (D.points F)) K
            then 1 else 0 := by
        intro r _
        rw [D.sum_iwahoriCellsOf_indicator F p D_K]
        have hK_iff : ((r.out : K).1)⁻¹ * (q_K.rep.1⁻¹ * q.rep.1) ∈
              DoubleCoset.doubleCoset D_K.rep.1 (K : Set (D.points F)) K ↔
            q_K.rep.1⁻¹ * q.rep.1 ∈
              DoubleCoset.doubleCoset D_K.rep.1 (K : Set (D.points F)) K := by
          constructor
          · intro h
            obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.mp h
            refine DoubleCoset.mem_doubleCoset.mpr
              ⟨(r.out : K).1 * a, mul_mem (r.out : K).2 ha, b, hb, ?_⟩
            calc q_K.rep.1⁻¹ * q.rep.1
                = (r.out : K).1 * (((r.out : K).1)⁻¹ * (q_K.rep.1⁻¹ * q.rep.1)) := by group
              _ = (r.out : K).1 * (a * D_K.rep.1 * b) := by rw [hab]
              _ = (r.out : K).1 * a * D_K.rep.1 * b := by group
          · intro h
            obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.mp h
            refine DoubleCoset.mem_doubleCoset.mpr
              ⟨((r.out : K).1)⁻¹ * a, mul_mem (inv_mem (r.out : K).2) ha, b, hb, ?_⟩
            calc ((r.out : K).1)⁻¹ * (q_K.rep.1⁻¹ * q.rep.1)
                = ((r.out : K).1)⁻¹ * (a * D_K.rep.1 * b) := by rw [hab]
              _ = ((r.out : K).1)⁻¹ * a * D_K.rep.1 * b := by group
        by_cases h : q_K.rep.1⁻¹ * q.rep.1 ∈
            DoubleCoset.doubleCoset D_K.rep.1 (K : Set (D.points F)) K
        · rw [ite_eq_left (hK_iff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hK_iff.mp h), ite_eq_right h]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
        D.card_iwahoriQuotFinset F, D.cast_relIndex_iwahoriSubgroup_eq_one F p, one_mul]

private theorem sphericalToIwahori_op_smul_single_one (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (f : 𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p)) :
    MulOpposite.op (D.sphericalToIwahori F p f) •
        (Finsupp.single (1 : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ (D.iwahoriSubgroup F))
          (1 : ZMod p)) =
      D.leftCosetPullback F p
        (MulOpposite.op f •
          (Finsupp.single
            (1 : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ (D.integralPointsHom F).range)
            (1 : ZMod p))) := by
  classical
  let K := (D.integralPointsHom F).range
  let I := D.iwahoriSubgroup F
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd f₁ f₂ ih₁ ih₂ =>
    rw [map_add, MulOpposite.op_add, LeftCosetModule.add_smul, ih₁, ih₂, ← map_add,
      ← LeftCosetModule.add_smul, ← MulOpposite.op_add]
  | hsingle D_K c =>
    rw [← HeckeCosetModule.smul_single_one (ZMod p) D_K c, map_smul, MulOpposite.op_smul,
      smul_assoc, MulOpposite.op_smul, smul_assoc, map_smul]
    congr 1
    refine Finsupp.ext fun q => ?_
    rw [← HeckeCoset.mk_rep q, D.leftCosetPullback_apply, LeftCosetModule.single_smul_single,
      mul_one, sum_single_one_leftCoset_apply, D.sphericalToIwahori_single]
    have h1K : HeckeCoset.mk ⊥ K (1 : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ K).rep =
        HeckeCoset.mk ⊥ K ⟨1, Submonoid.mem_top 1⟩ :=
      (HeckeCoset.mk_rep 1).trans HeckeCoset.one_bot_def
    dsimp only [K] at h1K
    rw [HeckeCoset.smulOrbit_congr D_K.rep h1K]
    simp only [HeckeCoset.mk_bot_mem_smulOrbit_iff, inv_one, one_mul]
    have hsmul_sum : ∀ (s : Finset (HeckeCoset (⊤ : Submonoid (D.points F)) I I)),
        MulOpposite.op (∑ D_I ∈ s, HeckeCosetModule.single (ZMod p) D_I 1) •
            (Finsupp.single (1 : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ I) (1 : ZMod p)) =
          ∑ D_I ∈ s, MulOpposite.op (HeckeCosetModule.single (ZMod p) D_I 1) •
            (Finsupp.single
              (1 : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ I) (1 : ZMod p)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, MulOpposite.op_add,
          LeftCosetModule.add_smul, ih]
    rw [hsmul_sum, leftCosetModule_sum_apply]
    have h1I : HeckeCoset.mk ⊥ I (1 : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ I).rep =
        HeckeCoset.mk ⊥ I ⟨1, Submonoid.mem_top 1⟩ :=
      (HeckeCoset.mk_rep 1).trans HeckeCoset.one_bot_def
    have hterm : ∀ D_I ∈ D.iwahoriCellsOf F D_K,
        (MulOpposite.op (HeckeCosetModule.single (ZMod p) D_I 1) •
          (Finsupp.single (1 : HeckeCoset (⊤ : Submonoid (D.points F)) ⊥ I) (1 : ZMod p)))
          (HeckeCoset.mk ⊥ I q.rep) =
        if q.rep.1 ∈ DoubleCoset.doubleCoset D_I.rep.1 (I : Set (D.points F)) I
          then (1 : ZMod p) else 0 := by
      intro D_I _
      rw [LeftCosetModule.single_smul_single, mul_one, sum_single_one_leftCoset_apply,
        HeckeCoset.smulOrbit_congr D_I.rep h1I]
      simp only [HeckeCoset.mk_bot_mem_smulOrbit_iff, inv_one, one_mul]
    rw [Finset.sum_congr rfl hterm]
    exact D.sum_iwahoriCellsOf_indicator F p D_K q.rep.1

/-- **Multiplicativity of the mod-`p` spherical-to-Iwahori embedding**:
`ι (f * g) = ι f * ι g` in `𝕋 ⊤ I (ZMod p)`. -/
theorem sphericalToIwahori_mul (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (f g : 𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p)) :
    D.sphericalToIwahori F p (f * g) =
      D.sphericalToIwahori F p f * D.sphericalToIwahori F p g := by
  apply eq_of_op_smul_single_one_eq
  let eI : LeftCosetModule (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (ZMod p) :=
    Finsupp.single 1 1
  let eK : LeftCosetModule (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (ZMod p) :=
    Finsupp.single 1 1
  calc MulOpposite.op (D.sphericalToIwahori F p (f * g)) • eI
      = D.leftCosetPullback F p (MulOpposite.op (f * g) • eK) :=
        D.sphericalToIwahori_op_smul_single_one F p (f * g)
    _ = D.leftCosetPullback F p (MulOpposite.op g • (MulOpposite.op f • eK)) := by
        rw [MulOpposite.op_mul, mul_smul]
    _ = MulOpposite.op (D.sphericalToIwahori F p g) •
          D.leftCosetPullback F p (MulOpposite.op f • eK) :=
        (D.sphericalToIwahori_op_smul_leftCosetPullback F p g _).symm
    _ = MulOpposite.op (D.sphericalToIwahori F p g) •
          (MulOpposite.op (D.sphericalToIwahori F p f) • eI) := by
        rw [D.sphericalToIwahori_op_smul_single_one F p f]
    _ = MulOpposite.op (D.sphericalToIwahori F p f * D.sphericalToIwahori F p g) • eI := by
        rw [MulOpposite.op_mul, mul_smul]

end SphericalEmbedding

/-! ### Part 2: Lusztig–Kato Elements and Mod-`p` Satake Isomorphism -/

section ModPSatakeIso

/-- Anti-dominant coweight submonoid `X_*(T)_-` of `D`. -/
noncomputable def antiDomSubmonoid : AddSubmonoid (Fin t.rank → ℤ) where
  carrier := {μ | ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ ≤ 0}
  zero_mem' i := by simp
  add_mem' hμ hν i := by rw [dotProduct_add]; exact add_nonpos (hμ i) (hν i)

@[simp]
theorem mem_antiDomSubmonoid_iff (μ : Fin t.rank → ℤ) :
    μ ∈ D.antiDomSubmonoid ↔
      ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ ≤ 0 := Iff.rfl

private theorem twoRhoRat_dotProduct_coweightEmbed_pos_of_mem_posCorootCone_ne_zero
    {x : Fin t.rank → ℤ} (hx : x ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord))
    (hne : x ≠ 0) :
    0 < twoRhoRat (ht := ht) ⬝ᵥ D.coweightEmbed x := by
  obtain ⟨c, rfl⟩ := (D.mem_posCorootCone_iff_exists_nat_sum x).mp hx
  have hsum : twoRhoRat (ht := ht) ⬝ᵥ
      D.coweightEmbed (∑ i : Fin t.rank, (c i : ℤ) • D.simpleCorootCoord i) =
      2 * ∑ i : Fin t.rank, (c i : ℚ) := by
    rw [map_sum, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, D.coweightEmbed_simpleCorootCoord, dotProduct_smul, zsmul_eq_mul,
      twoRhoRat_dotProduct_simpleCoroot, mul_comm]
    norm_cast
  have hex : ∃ i : Fin t.rank, 0 < c i := by
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Nat.eq_zero_of_le_zero (hall i)]
    simp
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : (0 : ℚ) < ∑ i : Fin t.rank, (c i : ℚ) :=
    Finset.sum_pos' (fun i _ => Nat.cast_nonneg (c i))
      ⟨i₀, Finset.mem_univ i₀, by exact_mod_cast hi₀⟩
  linarith

private theorem posCorootCone_antisymm {x : Fin t.rank → ℤ}
    (hx : x ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord))
    (hneg : -x ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord)) : x = 0 := by
  by_contra hne
  have h1 := D.twoRhoRat_dotProduct_coweightEmbed_pos_of_mem_posCorootCone_ne_zero hx hne
  have h2 := D.twoRhoRat_dotProduct_coweightEmbed_pos_of_mem_posCorootCone_ne_zero hneg
    (neg_ne_zero.mpr hne)
  rw [map_neg, dotProduct_neg] at h2
  linarith

private theorem antiDominant_upperInterval_zero {lam : Fin t.rank → ℤ}
    (hlam : ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ lam ≤ 0)
    (hdom : lam ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord)) : lam = 0 := by
  by_contra hne
  have h1 := D.twoRhoRat_dotProduct_coweightEmbed_pos_of_mem_posCorootCone_ne_zero hdom hne
  have h2 := D.twoRhoRat_dotProduct_coweightEmbed_nonpos_of_antiDominant hlam
  linarith

private theorem finite_antiDomUpperSet (μ : D.antiDomSubmonoid) :
    {lam : D.antiDomSubmonoid |
      lam.1 - μ.1 ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord)}.Finite := by
  refine ((D.finite_antiDominant_upperInterval μ.1).preimage
    Subtype.val_injective.injOn).subset ?_
  intro lam hlam
  exact ⟨lam.2, hlam⟩

/-- Finite upper coroot-dominance interval `{lam ∈ X_*(T)_- | lam - μ ∈ Q_+^∨}`. -/
noncomputable def antiDomUpperInterval (μ : D.antiDomSubmonoid) :
    Finset D.antiDomSubmonoid :=
  (D.finite_antiDomUpperSet μ).toFinset

@[simp]
theorem mem_antiDomUpperInterval (μ lam : D.antiDomSubmonoid) :
    lam ∈ D.antiDomUpperInterval μ ↔
      lam.1 - μ.1 ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) :=
  Set.Finite.mem_toFinset _

theorem mem_antiDomUpperInterval_self (μ : D.antiDomSubmonoid) :
    μ ∈ D.antiDomUpperInterval μ := by
  rw [D.mem_antiDomUpperInterval, sub_self]
  exact zero_mem _

theorem antiDomUpperInterval_zero :
    D.antiDomUpperInterval 0 = {0} := by
  ext lam
  simp only [D.mem_antiDomUpperInterval, ZeroMemClass.coe_zero, sub_zero, Finset.mem_singleton]
  constructor
  · intro h
    exact Subtype.ext (D.antiDominant_upperInterval_zero lam.2 h)
  · rintro rfl
    exact zero_mem _

theorem card_antiDomUpperInterval_lt {μ lam : D.antiDomSubmonoid}
    (hmem : lam ∈ D.antiDomUpperInterval μ) (hne : lam ≠ μ) :
    (D.antiDomUpperInterval lam).card < (D.antiDomUpperInterval μ).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro ν hν
    rw [D.mem_antiDomUpperInterval] at hmem hν ⊢
    rw [show ν.1 - μ.1 = (ν.1 - lam.1) + (lam.1 - μ.1) by abel]
    exact add_mem hν hmem
  · intro heq
    have hμ : μ ∈ D.antiDomUpperInterval lam := heq ▸ D.mem_antiDomUpperInterval_self μ
    rw [D.mem_antiDomUpperInterval] at hmem hμ
    have h0 := D.posCorootCone_antisymm hmem (by simpa only [neg_sub] using hμ)
    exact hne (Subtype.ext (sub_eq_zero.mp h0))

/-- Cartan double-coset basis element `[K μ(u) K] ∈ 𝕋 ⊤ K (ZMod p)` for `K = G(𝒪_F)`. -/
noncomputable def cartanBasis (F : Type u) [Field F] [ValuativeRel F] (p : ℕ)
    (u : Fˣ) (μ : Fin t.rank → ℤ) :
    𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p) :=
  HeckeCosetModule.single (ZMod p)
    (HeckeCoset.mk (D.integralPointsHom F).range (D.integralPointsHom F).range
      ⟨D.torusPoints F fun k => u ^ μ k, Submonoid.mem_top _⟩) 1

theorem cartanBasis_def (F : Type u) [Field F] [ValuativeRel F] (p : ℕ)
    (u : Fˣ) (μ : Fin t.rank → ℤ) :
    D.cartanBasis F p u μ =
      HeckeCosetModule.single (ZMod p)
        (HeckeCoset.mk (D.integralPointsHom F).range (D.integralPointsHom F).range
          ⟨D.torusPoints F fun k => u ^ μ k, Submonoid.mem_top _⟩) 1 := (rfl)

theorem cartanBasis_zero (F : Type u) [Field F] [ValuativeRel F] (p : ℕ) (u : Fˣ) :
    D.cartanBasis F p u 0 = 1 := by
  rw [cartanBasis_def, HeckeCosetModule.one_def]
  congr 1
  have h1 : (D.torusPoints F fun k => u ^ (0 : Fin t.rank → ℤ) k) = 1 := by
    rw [show (fun k : Fin t.rank => u ^ (0 : Fin t.rank → ℤ) k) = 1 from
      funext fun _ => by simp, map_one]
  exact HeckeCoset.eq_iff.mpr (by rw [h1])

/-- Longest Weyl involution `w₀` acting on coweights via `D.weylActCoweight`. -/
noncomputable abbrev longestWeylAct : (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ) :=
  D.weylActCoweight (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht))

theorem longestWeylAct_apply_self (μ : Fin t.rank → ℤ) :
    D.longestWeylAct (D.longestWeylAct μ) = μ := by
  rw [← D.weylActCoweight_mul, ← sq, TauCeti.longestElement_sq, D.weylActCoweight_one]

theorem longestWeylAct_trans_self :
    D.longestWeylAct.trans D.longestWeylAct = AddEquiv.refl (Fin t.rank → ℤ) :=
  AddEquiv.ext fun μ => D.longestWeylAct_apply_self μ

theorem longestWeylAct_simpleCorootCoord (i : Fin t.rank) :
    ∃ j : Fin t.rank, D.longestWeylAct (D.simpleCorootCoord i) = -D.simpleCorootCoord j := by
  obtain ⟨j, hj⟩ := exists_longestElement_simpleIndex_eq_neg (ht := ht) i
  refine ⟨j, D.coweightEmbed_injective ?_⟩
  rw [map_neg, D.coweightEmbed_simpleCorootCoord, D.weylActCoweight_simpleCorootCoord, hj,
    (t.rationalRootSystem ht).coroot_reflectionPerm,
    (t.rationalRootSystem ht).coreflection_apply_self]

theorem longestWeylAct_dominant_iff (μ : Fin t.rank → ℤ) :
    (∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ) ↔
      (∀ i : Fin t.rank,
        D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.longestWeylAct μ ≤ 0) := by
  let P := t.rationalRootSystem ht
  have hstep : ∀ ν : Fin t.rank → ℤ,
      (∀ i, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν) →
      (∀ i, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.longestWeylAct ν ≤ 0) := by
    intro ν hν i
    rw [D.coordinateRoot_dotProduct_weylActCoweight, TauCeti.longestElement_inv]
    obtain ⟨j, hj⟩ := exists_longestElement_simpleIndex_eq_neg (ht := ht) i
    rw [hj]
    have hq : ((D.coordinateRoot (P.reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j)) ⬝ᵥ
        ν : ℤ) : ℚ) = -((D.coordinateRoot (t.simpleIndex ht j) ⬝ᵥ ν : ℤ) : ℚ) := by
      rw [← D.root'_coweightEmbed, ← D.root'_coweightEmbed,
        RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply]
    have hz : D.coordinateRoot (P.reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j)) ⬝ᵥ
        ν = -(D.coordinateRoot (t.simpleIndex ht j) ⬝ᵥ ν) := by exact_mod_cast hq
    rw [hz]
    linarith [hν j]
  refine ⟨hstep μ, fun h i => ?_⟩
  have h1 := hstep (-D.longestWeylAct μ) (fun j => by
    rw [dotProduct_neg]; linarith [h j]) i
  rw [map_neg, dotProduct_neg, D.longestWeylAct_apply_self] at h1
  linarith

theorem longestWeylAct_posCorootCone_iff (μ lam : Fin t.rank → ℤ) :
    lam - μ ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) ↔
      D.longestWeylAct μ - D.longestWeylAct lam ∈
        AddSubmonoid.closure (Set.range D.simpleCorootCoord) := by
  have himg : ∀ x ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord),
      -D.longestWeylAct x ∈ AddSubmonoid.closure (Set.range D.simpleCorootCoord) := by
    intro x hx
    refine AddSubmonoid.closure_induction (fun y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, neg_add]; exact add_mem ha hb) hx
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨j, hj⟩ := D.longestWeylAct_simpleCorootCoord i
    rw [hj, neg_neg]
    exact AddSubmonoid.subset_closure ⟨j, rfl⟩
  constructor
  · intro h
    have h' := himg (lam - μ) h
    rwa [map_sub, neg_sub] at h'
  · intro h
    have h' := himg (D.longestWeylAct μ - D.longestWeylAct lam) h
    rwa [map_sub, D.longestWeylAct_apply_self, D.longestWeylAct_apply_self, neg_sub] at h'

theorem cartanBasis_longestWeylAct (F : Type u) [Field F] [ValuativeRel F] (p : ℕ)
    (u : Fˣ) (μ : Fin t.rank → ℤ) :
    D.cartanBasis F p u (D.longestWeylAct μ) = D.cartanBasis F p u μ := by
  rw [cartanBasis_def, cartanBasis_def]
  congr 1
  exact HeckeCoset.eq_iff.mpr (D.doubleCoset_cocharacter_weylAct F
    (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)) u μ)

private theorem cartanHeckeCoset_antiDom_injective (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    Function.Injective fun μ : D.antiDomSubmonoid =>
      HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F)))
        (D.integralPointsHom F).range (D.integralPointsHom F).range
        ⟨D.torusPoints F fun k => π ^ μ.1 k, Submonoid.mem_top _⟩ := by
  intro μ ν h
  have hset := (HeckeCoset.eq_iff (Δ := (⊤ : Submonoid (D.points F)))).mp h
  have hmem : D.torusPoints F (fun k => π ^ μ.1 k) ∈
      DoubleCoset.doubleCoset (D.torusPoints F fun k => π ^ ν.1 k)
        (D.integralPointsHom F).range (D.integralPointsHom F).range := by
    rw [← hset]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  have huniq := D.existsUnique_antiDominant_mem_cartanCell F hπ
    (D.torusPoints F fun k => π ^ μ.1 k)
  let μ' : {γ : Fin t.rank → ℤ //
      ∀ i, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ γ ≤ 0} := ⟨μ.1, μ.2⟩
  let ν' : {γ : Fin t.rank → ℤ //
      ∀ i, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ γ ≤ 0} := ⟨ν.1, ν.2⟩
  have hμ' := huniq.unique (y₁ := μ') (y₂ := ν')
    (DoubleCoset.mem_doubleCoset_self _ _ _) hmem
  exact Subtype.ext (congrArg Subtype.val hμ')

/-- **Lusztig–Kato–Demazure identification**: under the spherical-to-Iwahori embedding,
the Lusztig–Kato sum `∑_{lam ≥ μ} [K lam(π) K]` equals the extended Demazure basis element
`D_{w₀ t_{-μ}} ∈ 𝕋 ⊤ I (ZMod p)`. -/
theorem sphericalToIwahori_sum_upperInterval (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (μ : D.antiDomSubmonoid) :
    D.sphericalToIwahori F p (∑ lam ∈ D.antiDomUpperInterval μ, D.cartanBasis F p π lam.1) =
      D.iwahoriDemazureBasis F p
        (D.finWeylAff (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)) *
          D.transAff (-μ.1)) := by
  classical
  let K := (D.integralPointsHom F).range
  let I := D.iwahoriSubgroup F
  let w₀ := TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)
  refine heckeCosetModule_ext fun D_I => ?_
  obtain ⟨x, hx, hx_uniq⟩ := D.existsUnique_mem_iwahoriBruhatCell F D_I.rep.1
  have hDI_eq : D_I = HeckeCoset.mk I I
      ⟨(D.extWeylRep F x : D.points F), Submonoid.mem_top _⟩ := by
    rw [← HeckeCoset.mk_rep D_I]
    exact HeckeCoset.mk_eq_mk_of_mem hx
  rw [D.sphericalToIwahori_apply, heckeCosetModule_sum_apply, D.iwahoriDemazureBasis_def,
    heckeCosetModule_sum_apply]
  have hLHS : ∑ lam ∈ D.antiDomUpperInterval μ,
      D.cartanBasis F p π lam.1 (HeckeCoset.mk K K D_I.rep) =
      if ∃ lam ∈ D.antiDomUpperInterval μ,
        HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F))) K K
          ⟨D.torusPoints F fun k => π ^ lam.1 k, Submonoid.mem_top _⟩ =
            HeckeCoset.mk K K D_I.rep
      then 1 else 0 := by
    simp only [cartanBasis_def, HeckeCosetModule.single_apply]
    split_ifs with hex
    · obtain ⟨lam₀, hlam₀, hEq₀⟩ := hex
      rw [Finset.sum_eq_single_of_mem lam₀ hlam₀]
      · rw [ite_eq_left hEq₀]
      · intro lam _ hne
        rw [ite_eq_right]
        intro hEq
        exact hne (D.cartanHeckeCoset_antiDom_injective F hπ (hEq.trans hEq₀.symm))
    · push Not at hex
      exact Finset.sum_eq_zero fun lam hlam => ite_eq_right (hex lam hlam)
  have hRHS : ∑ y ∈ D.extBruhatIicFinset (D.finWeylAff w₀ * D.transAff (-μ.1)),
      D.iwahoriHeckeBasis F p y D_I =
      if D.ExtBruhatLE x (D.finWeylAff w₀ * D.transAff (-μ.1)) then 1 else 0 := by
    have hterm_rhs : ∀ y : D.extAffineWeylSubgroup,
        D.iwahoriHeckeBasis F p y D_I = if y = x then 1 else 0 := by
      intro y
      rw [D.iwahoriHeckeBasis_def, HeckeCosetModule.single_apply, hDI_eq]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (D.heckeCoset_iwahori_injective F h1) h2
      · exact absurd (h3 ▸ rfl) h1
      · rfl
    rw [Finset.sum_congr rfl fun y _ => hterm_rhs y,
      Finset.sum_ite_eq' (D.extBruhatIicFinset _) x (fun _ => (1 : ZMod p))]
    simp only [D.mem_extBruhatIicFinset]
  rw [hLHS, hRHS]
  have hiff : (∃ lam ∈ D.antiDomUpperInterval μ,
      HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F))) K K
        ⟨D.torusPoints F fun k => π ^ lam.1 k, Submonoid.mem_top _⟩ =
          HeckeCoset.mk K K D_I.rep) ↔
      D.ExtBruhatLE x (D.finWeylAff w₀ * D.transAff (-μ.1)) := by
    have hbr := D.extBruhatLE_longest_transAff_iff_antiDominant μ.2 x
    dsimp only at hbr
    rw [hbr]
    constructor
    · rintro ⟨lam, hlam, hEq⟩
      have hmemK : D_I.rep.1 ∈
          DoubleCoset.doubleCoset (D.torusPoints F fun k => π ^ lam.1 k) K K := by
        rw [(HeckeCoset.eq_iff (Δ := (⊤ : Submonoid (D.points F)))).mp hEq]
        exact DoubleCoset.mem_doubleCoset_self _ _ _
      rw [D.doubleCoset_integralRange_cocharacter_eq_iUnion_iwahori F hπ lam.1] at hmemK
      obtain ⟨w₁, hmemK⟩ := Set.mem_iUnion.mp hmemK
      obtain ⟨w₂, hmemK⟩ := Set.mem_iUnion.mp hmemK
      exact ⟨lam.1, lam.2, (D.mem_antiDomUpperInterval μ lam).mp hlam, w₁, w₂,
        (hx_uniq _ hmemK).symm⟩
    · rintro ⟨lam, hlam, hdom, w₁, w₂, hxw⟩
      refine ⟨⟨lam, hlam⟩, (D.mem_antiDomUpperInterval μ ⟨lam, hlam⟩).mpr hdom, ?_⟩
      have hmemK : D_I.rep.1 ∈
          DoubleCoset.doubleCoset (D.torusPoints F fun k => π ^ lam k) K K := by
        rw [D.doubleCoset_integralRange_cocharacter_eq_iUnion_iwahori F hπ lam]
        exact Set.mem_iUnion.mpr ⟨w₁, Set.mem_iUnion.mpr ⟨w₂, hxw ▸ hx⟩⟩
      exact (HeckeCoset.mk_eq_mk_of_mem hmemK).symm
  by_cases h : D.ExtBruhatLE x (D.finWeylAff w₀ * D.transAff (-μ.1))
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

theorem sum_upperInterval_zero (F : Type u) [Field F] [ValuativeRel F] (p : ℕ) (π : Fˣ) :
    ∑ lam ∈ D.antiDomUpperInterval 0, D.cartanBasis F p π lam.1 = 1 := by
  rw [D.antiDomUpperInterval_zero, Finset.sum_singleton]
  exact D.cartanBasis_zero F p π

/-- **Multiplicativity of the Lusztig–Kato basis** in `𝕋 ⊤ K (ZMod p)`:
`(∑_{lam ≥ μ} τ_lam) * (∑_{lam ≥ ν} τ_lam) = ∑_{lam ≥ μ + ν} τ_lam`. -/
theorem sum_upperInterval_mul (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range]
    (μ ν : D.antiDomSubmonoid) :
    (∑ lam ∈ D.antiDomUpperInterval μ, D.cartanBasis F p π lam.1) *
      (∑ lam ∈ D.antiDomUpperInterval ν, D.cartanBasis F p π lam.1) =
    ∑ lam ∈ D.antiDomUpperInterval (μ + ν), D.cartanBasis F p π lam.1 := by
  let _ : IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) :=
    D.isHeckeTriple_iwahoriSubgroup F
  apply D.sphericalToIwahori_injective F p
  rw [D.sphericalToIwahori_mul F p,
    D.sphericalToIwahori_sum_upperInterval F p hπ μ,
    D.sphericalToIwahori_sum_upperInterval F p hπ ν,
    D.sphericalToIwahori_sum_upperInterval F p hπ (μ + ν),
    D.iwahoriDemazureBasis_mul F p]
  congr 1
  have hμ : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (-μ.1) :=
    fun i => by rw [dotProduct_neg]; linarith [μ.2 i]
  have hν : ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ (-ν.1) :=
    fun i => by rw [dotProduct_neg]; linarith [ν.2 i]
  have hmul := D.extDemazureMul_longest_transAff_of_dominant hμ hν
  dsimp only at hmul
  rw [hmul]
  have hneg : -μ.1 + -ν.1 = -(μ + ν).1 := by
    change -μ.1 + -ν.1 = -(μ.1 + ν.1)
    abel
  rw [hneg]

/-- Inverse mod-`p` Satake algebra homomorphism
`AddMonoidAlgebra (ZMod p) D.antiDomSubmonoid →ₐ[ZMod p] 𝕋 ⊤ K (ZMod p)` sending
`single μ 1` to `∑_{lam ≥ μ} [K lam(π) K]`. -/
noncomputable def satakeInvHom (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range] :
    AddMonoidAlgebra (ZMod p) D.antiDomSubmonoid →ₐ[ZMod p]
      𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p) :=
  AddMonoidAlgebra.lift (ZMod p)
    (𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p))
    D.antiDomSubmonoid
    { toFun := fun μ =>
        ∑ lam ∈ D.antiDomUpperInterval (Multiplicative.toAdd μ), D.cartanBasis F p π lam.1
      map_one' := D.sum_upperInterval_zero F p π
      map_mul' := fun μ ν =>
        (D.sum_upperInterval_mul F p hπ
          (Multiplicative.toAdd μ) (Multiplicative.toAdd ν)).symm }

@[simp]
theorem satakeInvHom_single (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range]
    (μ : D.antiDomSubmonoid) :
    D.satakeInvHom F p hπ (AddMonoidAlgebra.single μ 1) =
      ∑ lam ∈ D.antiDomUpperInterval μ, D.cartanBasis F p π lam.1 := by
  simp only [satakeInvHom, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, one_smul]

theorem satakeInvHom_bijective (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range] :
    Function.Bijective (D.satakeInvHom F p hπ) := by
  classical
  let K := (D.integralPointsHom F).range
  constructor
  · -- Injectivity via an element of maximal upper-interval cardinality in the support
    intro f g hfg
    have hdiff : D.satakeInvHom F p hπ (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    by_contra hne
    have hsub_ne : (f - g).coeff ≠ 0 := by
      intro h0
      apply hne
      apply sub_eq_zero.mp
      exact AddMonoidAlgebra.coeff_injective (by simpa only [AddMonoidAlgebra.coeff_zero] using h0)
    have hsupp_ne : (f - g).coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hsub_ne
    obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ :=
      Finset.exists_max_image (f - g).coeff.support (fun μ => (D.antiDomUpperInterval μ).card)
        hsupp_ne
    let D₀ : HeckeCoset (⊤ : Submonoid (D.points F)) K K :=
      HeckeCoset.mk K K ⟨D.torusPoints F fun k => π ^ μ₀.1 k, Submonoid.mem_top _⟩
    have heval0 : (D.satakeInvHom F p hπ (f - g)) D₀ = 0 := by
      rw [hdiff, HeckeCosetModule.zero_apply]
    have heval : (D.satakeInvHom F p hπ (f - g)) D₀ = (f - g).coeff μ₀ := by
      rw [satakeInvHom, AddMonoidAlgebra.lift_apply, Finsupp.sum, heckeCosetModule_sum_apply]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      have hterm : ∀ μ ∈ (f - g).coeff.support,
          ((f - g).coeff μ •
            ∑ lam ∈ D.antiDomUpperInterval μ, D.cartanBasis F p π lam.1) D₀ =
          if μ = μ₀ then (f - g).coeff μ else 0 := by
        intro μ hμ_mem
        rw [HeckeCosetModule.smul_apply, heckeCosetModule_sum_apply]
        have hsingle : ∀ lam : D.antiDomSubmonoid,
            D.cartanBasis F p π lam.1 D₀ = if lam = μ₀ then 1 else 0 := by
          intro lam
          rw [cartanBasis_def, HeckeCosetModule.single_apply]
          split_ifs with h1 h2 h3
          · rfl
          · exact absurd (D.cartanHeckeCoset_antiDom_injective F hπ h1) h2
          · exact absurd (h3 ▸ rfl) h1
          · rfl
        rw [Finset.sum_congr rfl fun lam _ => hsingle lam,
          Finset.sum_ite_eq' (D.antiDomUpperInterval μ) μ₀ (fun _ => (1 : ZMod p))]
        by_cases hEq : μ = μ₀
        · subst hEq
          rw [ite_eq_left (D.mem_antiDomUpperInterval_self μ), ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hEq]
          have hnot : μ₀ ∉ D.antiDomUpperInterval μ := by
            intro hmem
            have hlt := D.card_antiDomUpperInterval_lt hmem (Ne.symm hEq)
            exact not_lt_of_ge (hμ₀_max μ hμ_mem) hlt
          rw [ite_eq_right hnot, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ μ₀ (fun μ => (f - g).coeff μ),
        ite_eq_left hμ₀_mem]
    exact Finsupp.mem_support_iff.mp hμ₀_mem (heval.symm.trans heval0)
  · -- Surjectivity by strong induction on `(D.antiDomUpperInterval μ).card`
    have hbasis : ∀ n : ℕ, ∀ μ : D.antiDomSubmonoid,
        (D.antiDomUpperInterval μ).card = n →
        D.cartanBasis F p π μ.1 ∈ (D.satakeInvHom F p hπ).range := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro μ hcard
        have hsum_mem : ∑ lam ∈ D.antiDomUpperInterval μ, D.cartanBasis F p π lam.1 ∈
            (D.satakeInvHom F p hπ).range :=
          ⟨AddMonoidAlgebra.single μ 1, D.satakeInvHom_single F p hπ μ⟩
        have herase_mem :
            ∑ lam ∈ (D.antiDomUpperInterval μ).erase μ, D.cartanBasis F p π lam.1 ∈
              (D.satakeInvHom F p hπ).range := by
          refine sum_mem fun lam hlam => ?_
          have hlt : (D.antiDomUpperInterval lam).card < n := by
            rw [← hcard]
            exact D.card_antiDomUpperInterval_lt (Finset.mem_of_mem_erase hlam)
              (Finset.ne_of_mem_erase hlam)
          exact ih _ hlt lam rfl
        have hsplit := Finset.add_sum_erase (D.antiDomUpperInterval μ)
          (fun lam => D.cartanBasis F p π lam.1) (D.mem_antiDomUpperInterval_self μ)
        have hsub : D.cartanBasis F p π μ.1 =
            (∑ lam ∈ D.antiDomUpperInterval μ, D.cartanBasis F p π lam.1) -
              ∑ lam ∈ (D.antiDomUpperInterval μ).erase μ, D.cartanBasis F p π lam.1 := by
          rw [← hsplit, add_sub_cancel_right]
        rw [hsub]
        exact sub_mem hsum_mem herase_mem
    intro y
    have hy_mem : y ∈ (D.satakeInvHom F p hπ).range := by
      induction y using HeckeCosetModule.induction_linear with
      | h0 => exact zero_mem _
      | hadd f₁ f₂ ih₁ ih₂ => exact add_mem ih₁ ih₂
      | hsingle D_K c =>
        rw [← HeckeCosetModule.smul_single_one (ZMod p) D_K c]
        refine Subalgebra.smul_mem _ ?_ c
        obtain ⟨μ, hμ, -⟩ := D.existsUnique_antiDominant_mem_cartanCell F hπ D_K.rep.1
        have hDK_eq : D_K =
            HeckeCoset.mk K K ⟨D.torusPoints F fun k => π ^ μ.1 k, Submonoid.mem_top _⟩ := by
          rw [← HeckeCoset.mk_rep D_K]
          exact HeckeCoset.mk_eq_mk_of_mem hμ
        rw [hDK_eq]
        exact hbasis _ ⟨μ.1, μ.2⟩ rfl
    exact hy_mem

/-- **Herzig–Henniart–Vignéras Mod-`p` Spherical Satake Isomorphism**:
`𝕋 ⊤ G(𝒪_F) (ZMod p) ≃ₐ[ZMod p] AddMonoidAlgebra (ZMod p) D.antiDomSubmonoid`. -/
noncomputable def modPSatakeAlgEquiv (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range] :
    𝕋 (⊤ : Submonoid (D.points F)) (D.integralPointsHom F).range (ZMod p) ≃ₐ[ZMod p]
      AddMonoidAlgebra (ZMod p) D.antiDomSubmonoid :=
  (AlgEquiv.ofBijective (D.satakeInvHom F p hπ) (D.satakeInvHom_bijective F p hπ)).symm

theorem modPSatakeAlgEquiv_symm_single (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range]
    (μ : D.antiDomSubmonoid) :
    (D.modPSatakeAlgEquiv F p hπ).symm (AddMonoidAlgebra.single μ 1) =
      ∑ lam ∈ D.antiDomUpperInterval μ, D.cartanBasis F p π lam.1 :=
  D.satakeInvHom_single F p hπ μ

end ModPSatakeIso

end TauCeti.DynkinType.ChevalleyDatum
