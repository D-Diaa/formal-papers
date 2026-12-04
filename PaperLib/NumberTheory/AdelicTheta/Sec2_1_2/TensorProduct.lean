module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_2.AdeleRestrictedProduct
public import PaperLib.Analysis.LocallyConvex.FinestTopology
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# Tensor Product Factorization and Finite-Adele Away-from-`S` Decomposition

This module establishes the algebraic and topological tensor-product factorization of local
Schwartz--Bruhat spaces on products of locally profinite topological additive groups, together with
the topological additive decomposition of the finite adele ring `FiniteAdeleRing (𝓞 F) F` along a
finite set $S$ of finite places of a number field $F$:

1. For topological spaces $G_1, G_2$, pointwise multiplication of local Schwartz--Bruhat functions
   defines an injective $\mathbb{C}$-linear map
   `localSchwartzProdTensorMap : TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂ →ₗ[ℂ]
   TauCeti.localSchwartz (G₁ × G₂)`.
2. When $G_1, G_2$ are locally compact Hausdorff totally disconnected topological additive groups,
   `localSchwartzProdTensorMap` is surjective and yields both a $\mathbb{C}$-linear equivalence
   `localSchwartzProdTensorEquiv` and a continuous linear equivalence
   `localSchwartzProdTensorContinuousEquiv` with respect to `TauCeti.finestLocallyConvexTopology`.
3. For a number field $F$ and a finite set $S$ of finite places,
   `adelesAwayEmptyEquivFiniteAdeleRing` identifies
   `adelesAway F ∅ ≃ₜ+ FiniteAdeleRing (𝓞 F) F`, `finiteAdeleRingEquivProdAdelesAway` identifies
   `FiniteAdeleRing (𝓞 F) F ≃ₜ+ ((v : S) → v.1.adicCompletion F) × adelesAway F S`, and
   `localSchwartzFiniteAdeleRingEquivTensor` factors
   `TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)` as
   `TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) ⊗[ℂ]
   TauCeti.localSchwartz (adelesAway F S)`.

## Main declarations

* `AdelicTheta.prod_mul_mem_localSchwartz`, `AdelicTheta.localSchwartzProdBilin`,
  `AdelicTheta.localSchwartzProdTensorMap`, `AdelicTheta.localSchwartzProdTensorMap_tmul`,
  `AdelicTheta.localSchwartzProdTensorMap_injective`,
  `AdelicTheta.localSchwartzProdTensorMap_surjective`: bilinear multiplication map, tensor lift,
  injectivity, and surjectivity on locally profinite additive groups.
* `AdelicTheta.localSchwartzProdTensorEquiv`,
  `AdelicTheta.localSchwartzProdTensorEquiv_tmul`,
  `AdelicTheta.localSchwartzProdTensorContinuousEquiv`: linear and topological linear isomorphisms
  $C_c^\infty(G_1) \otimes_{\mathbb{C}} C_c^\infty(G_2) \simeq C_c^\infty(G_1 \times G_2)$.
* `AdelicTheta.localSchwartzCompHomeomorphEquiv`,
  `AdelicTheta.adelesAwayEmptyEquivFiniteAdeleRing`,
  `AdelicTheta.finiteAdeleRingEquivProdAdelesAway`,
  `AdelicTheta.localSchwartzFiniteAdeleRingEquivTensor`: finite-adele topological decompositions
  and induced Schwartz--Bruhat tensor factorization along $S$.
-/

@[expose] public section

open Filter Set Topology
open scoped NumberField Pointwise RestrictedProduct TensorProduct

namespace AdelicTheta

open PaperLib.LocallyConvex

section ProductTensorFactorization

section BilinearAndInjective

variable (G₁ G₂ : Type*) [TopologicalSpace G₁] [TopologicalSpace G₂]

/-- The pointwise product `(x₁, x₂) ↦ f₁ x₁ * f₂ x₂` of two local Schwartz--Bruhat functions lies
in `TauCeti.localSchwartz (G₁ × G₂)`. -/
theorem prod_mul_mem_localSchwartz {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ}
    (hf₁ : f₁ ∈ TauCeti.localSchwartz G₁) (hf₂ : f₂ ∈ TauCeti.localSchwartz G₂) :
    (fun p : G₁ × G₂ ↦ f₁ p.1 * f₂ p.2) ∈ TauCeti.localSchwartz (G₁ × G₂) := by
  rw [TauCeti.mem_localSchwartz_iff] at hf₁ hf₂ ⊢
  refine ⟨(hf₁.1.comp_continuous continuous_fst).mul (hf₂.1.comp_continuous continuous_snd), ?_⟩
  have hsub : tsupport (fun p : G₁ × G₂ ↦ f₁ p.1 * f₂ p.2) ⊆ tsupport f₁ ×ˢ tsupport f₂ := by
    rw [tsupport, tsupport, tsupport, ← closure_prod_eq]
    refine closure_mono fun p hp ↦ ?_
    have h1 : f₁ p.1 ≠ 0 := fun h0 ↦ hp (by simp [h0])
    have h2 : f₂ p.2 ≠ 0 := fun h0 ↦ hp (by simp [h0])
    exact ⟨h1, h2⟩
  exact (hf₁.2.isCompact.prod hf₂.2.isCompact).of_isClosed_subset (isClosed_tsupport _) hsub

/-- Pointwise product bilinear map
`TauCeti.localSchwartz G₁ →ₗ[ℂ] TauCeti.localSchwartz G₂ →ₗ[ℂ] TauCeti.localSchwartz (G₁ × G₂)`. -/
def localSchwartzProdBilin :
    TauCeti.localSchwartz G₁ →ₗ[ℂ]
      TauCeti.localSchwartz G₂ →ₗ[ℂ] TauCeti.localSchwartz (G₁ × G₂) where
  toFun f₁ :=
    { toFun := fun f₂ ↦
        ⟨fun p ↦ (f₁ : G₁ → ℂ) p.1 * (f₂ : G₂ → ℂ) p.2, prod_mul_mem_localSchwartz G₁ G₂ f₁.2 f₂.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by
        simp [mul_left_comm]) }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ add_mul _ _ _)
  map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ by
    simp [mul_assoc])

/-- Canonical $\mathbb{C}$-linear map from the algebraic tensor product
`TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂` into `TauCeti.localSchwartz (G₁ × G₂)`. -/
noncomputable def localSchwartzProdTensorMap :
    TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂ →ₗ[ℂ]
      TauCeti.localSchwartz (G₁ × G₂) :=
  TensorProduct.lift (localSchwartzProdBilin G₁ G₂)

variable {G₁ G₂}

/-- Evaluation of `localSchwartzProdTensorMap` on pure tensors. -/
@[simp, grind =]
theorem localSchwartzProdTensorMap_tmul (f₁ : TauCeti.localSchwartz G₁)
    (f₂ : TauCeti.localSchwartz G₂) (p : G₁ × G₂) :
    ((localSchwartzProdTensorMap G₁ G₂ (f₁ ⊗ₜ[ℂ] f₂) : TauCeti.localSchwartz (G₁ × G₂)) :
        G₁ × G₂ → ℂ) p =
      (f₁ : G₁ → ℂ) p.1 * (f₂ : G₂ → ℂ) p.2 :=
  rfl

/-- `localSchwartzProdTensorMap G₁ G₂` is injective for arbitrary topological spaces `G₁, G₂`. -/
theorem localSchwartzProdTensorMap_injective :
    Function.Injective (localSchwartzProdTensorMap G₁ G₂) := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex ℂ (TauCeti.localSchwartz G₂)
  let b : Module.Basis ι ℂ (TauCeti.localSchwartz G₂) :=
    Module.Basis.ofVectorSpace ℂ (TauCeti.localSchwartz G₂)
  let e : TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂ ≃ₗ[ℂ]
      (ι →₀ TauCeti.localSchwartz G₁) :=
    (LinearEquiv.lTensor (TauCeti.localSchwartz G₁) b.repr).trans
      (TensorProduct.finsuppScalarRight ℂ ℂ (TauCeti.localSchwartz G₁) ι)
  rw [injective_iff_map_eq_zero]
  intro t ht
  have ht_decomp : t = ∑ i ∈ (e t).support, (e t i) ⊗ₜ[ℂ] (b i) := by
    apply e.injective
    rw [map_sum]
    refine Finsupp.ext fun i ↦ ?_
    change e t i = Finsupp.applyAddHom i (∑ j ∈ (e t).support, e ((e t j) ⊗ₜ[ℂ] b j))
    rw [map_sum]
    have hterm : ∀ j : ι,
        Finsupp.applyAddHom i (e ((e t j) ⊗ₜ[ℂ] b j)) = Finsupp.single j (e t j) i := fun j ↦ by
      simp [e, LinearEquiv.lTensor_tmul, b.repr_self, Finsupp.single_apply]
    simp_rw [hterm]
    by_cases hi : i ∈ (e t).support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact Finsupp.single_eq_of_ne hji.symm
      · intro hi'
        exact (hi' hi).elim
    · rw [Finset.sum_eq_zero fun j hj ↦ ?_]
      · exact Finsupp.notMem_support_iff.mp hi
      · exact Finsupp.single_eq_of_ne fun hji ↦ hi (hji ▸ hj)
  have hzero_coeff : ∀ i ∈ (e t).support, e t i = 0 := by
    intro i hi
    refine Subtype.ext (funext fun x₁ ↦ ?_)
    have hlin : ∑ j ∈ (e t).support, ((e t j : G₁ → ℂ) x₁) • b j = 0 := by
      refine Subtype.ext (funext fun x₂ ↦ ?_)
      have hpt : ((localSchwartzProdTensorMap G₁ G₂ t : TauCeti.localSchwartz (G₁ × G₂)) :
          G₁ × G₂ → ℂ) (x₁, x₂) = 0 := by
        rw [ht]
        rfl
      rw [ht_decomp, map_sum] at hpt
      have hsum_apply :
          ((∑ j ∈ (e t).support, localSchwartzProdTensorMap G₁ G₂ ((e t j) ⊗ₜ[ℂ] b j) :
            TauCeti.localSchwartz (G₁ × G₂)) : G₁ × G₂ → ℂ) (x₁, x₂) =
            ∑ j ∈ (e t).support, ((e t j : G₁ → ℂ) x₁) * ((b j : G₂ → ℂ) x₂) := by
        simp [Finset.sum_apply]
      rw [hsum_apply] at hpt
      simpa [Finset.sum_apply] using hpt
    have hcoeff := congrArg (b.coord i) hlin
    simp only [map_sum, map_smul, map_zero, Module.Basis.coord_apply, b.repr_self,
      smul_eq_mul, Finsupp.single_apply] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      simp [hji]
    · intro hi'
      exact (hi' hi).elim
  rw [ht_decomp]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hzero_coeff i hi, TensorProduct.zero_tmul]

private lemma indicator_prod_eq_tmul [T2Space G₁] [T2Space G₂] (s₁ : Set G₁) (s₂ : Set G₂)
    (hs₁_comp : IsCompact s₁) (hs₁_open : IsOpen s₁)
    (hs₂_comp : IsCompact s₂) (hs₂_open : IsOpen s₂) :
    localSchwartzProdTensorMap G₁ G₂
        (⟨s₁.indicator (fun _ ↦ (1 : ℂ)),
            TauCeti.localSchwartz_indicator_isCompact_isOpen hs₁_comp hs₁_open 1⟩ ⊗ₜ[ℂ]
          ⟨s₂.indicator (fun _ ↦ (1 : ℂ)),
            TauCeti.localSchwartz_indicator_isCompact_isOpen hs₂_comp hs₂_open 1⟩) =
      ⟨(s₁ ×ˢ s₂).indicator (fun _ ↦ (1 : ℂ)),
        TauCeti.localSchwartz_indicator_isCompact_isOpen (hs₁_comp.prod hs₂_comp)
          (hs₁_open.prod hs₂_open) 1⟩ := by
  classical
  refine Subtype.ext (funext fun p ↦ ?_)
  rw [localSchwartzProdTensorMap_tmul]
  by_cases h1 : p.1 ∈ s₁ <;> by_cases h2 : p.2 ∈ s₂
  · simp [h1, h2]
  · have hp : p ∉ s₁ ×ˢ s₂ := fun h ↦ h2 h.2
    simp [h1, h2, hp]
  · have hp : p ∉ s₁ ×ˢ s₂ := fun h ↦ h1 h.1
    simp [h1, h2, hp]
  · have hp : p ∉ s₁ ×ˢ s₂ := fun h ↦ h1 h.1
    simp [h1, h2, hp]

end BilinearAndInjective

section SurjectiveAndEquiv

variable {G₁ G₂ : Type*} [AddGroup G₁] [TopologicalSpace G₁] [IsTopologicalAddGroup G₁]
  [T2Space G₁] [LocallyCompactSpace G₁] [TotallyDisconnectedSpace G₁]
  [AddGroup G₂] [TopologicalSpace G₂] [IsTopologicalAddGroup G₂]
  [T2Space G₂] [LocallyCompactSpace G₂] [TotallyDisconnectedSpace G₂]

/-- `localSchwartzProdTensorMap G₁ G₂` is surjective whenever `G₁` and `G₂` are locally compact
Hausdorff totally disconnected topological additive groups. -/
theorem localSchwartzProdTensorMap_surjective :
    Function.Surjective (localSchwartzProdTensorMap G₁ G₂) := by
  classical
  intro f
  have hf_span : (f : G₁ × G₂ → ℂ) ∈ Submodule.span ℂ
      {g : G₁ × G₂ → ℂ | ∃ (a : G₁ × G₂) (K : OpenAddSubgroup (G₁ × G₂)),
        IsCompact (K : Set (G₁ × G₂)) ∧ g = (a +ᵥ (K : Set (G₁ × G₂))).indicator (fun _ ↦ 1)} :=
    (mem_localSchwartz_iff_mem_span_coset_indicators (G := G₁ × G₂)).mp f.2
  have hmem_range : ∀ g : G₁ × G₂ → ℂ,
      (∃ (a : G₁ × G₂) (K : OpenAddSubgroup (G₁ × G₂)),
        IsCompact (K : Set (G₁ × G₂)) ∧ g = (a +ᵥ (K : Set (G₁ × G₂))).indicator (fun _ ↦ 1)) →
      ∃ t, (localSchwartzProdTensorMap G₁ G₂ t : G₁ × G₂ → ℂ) = g := by
    rintro _ ⟨a, K, hK_comp, rfl⟩
    have hK_nhds : (K : Set (G₁ × G₂)) ∈ 𝓝 (0 : G₁ × G₂) := K.isOpen.mem_nhds K.zero_mem
    rw [nhds_prod_eq] at hK_nhds
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp hK_nhds
    obtain ⟨K₁, hK₁_comp, hK₁_sub⟩ := exists_compact_open_addSubgroup_subset hU₁
    obtain ⟨K₂, hK₂_comp, hK₂_sub⟩ := exists_compact_open_addSubgroup_subset hU₂
    let Kprod : OpenAddSubgroup (G₁ × G₂) :=
      ⟨K₁.toAddSubgroup.prod K₂.toAddSubgroup, K₁.isOpen.prod K₂.isOpen⟩
    have hKprod_le : Kprod ≤ K := fun p hp ↦ hU_sub ⟨hK₁_sub hp.1, hK₂_sub hp.2⟩
    have hcov_sets : ∀ b : G₁ × G₂,
        b +ᵥ (Kprod : Set (G₁ × G₂)) = (b.1 +ᵥ (K₁ : Set G₁)) ×ˢ (b.2 +ᵥ (K₂ : Set G₂)) := by
      intro b
      ext p
      simp only [Set.mem_vadd_set, Set.mem_prod, SetLike.mem_coe, vadd_eq_add, Prod.exists,
        Prod.ext_iff]
      constructor
      · rintro ⟨x₁, x₂, ⟨hx₁, hx₂⟩, h1, h2⟩
        exact ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩
      · rintro ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩
        exact ⟨x₁, x₂, ⟨hx₁, hx₂⟩, h1, h2⟩
    let q : G₁ × G₂ → (G₁ × G₂) ⧸ Kprod.toAddSubgroup := QuotientAddGroup.mk
    have _ : DiscreteTopology ((G₁ × G₂) ⧸ Kprod.toAddSubgroup) :=
      QuotientAddGroup.discreteTopology Kprod.isOpen
    have hfin : (q '' (a +ᵥ (K : Set (G₁ × G₂)))).Finite :=
      ((hK_comp.vadd a).image QuotientAddGroup.continuous_mk).finite_of_discrete
    have hrep_ex : ∀ c ∈ hfin.toFinset, ∃ b ∈ a +ᵥ (K : Set (G₁ × G₂)), q b = c := fun c hc ↦
      hfin.mem_toFinset.mp hc
    choose rep hrep_mem hrep_q using fun c : hfin.toFinset ↦ hrep_ex c.1 c.2
    let s : Finset (G₁ × G₂) := hfin.toFinset.attach.image rep
    have hdisj : ∀ b ∈ s, ∀ c ∈ s, b ≠ c →
        Disjoint (b +ᵥ (Kprod : Set (G₁ × G₂))) (c +ᵥ (Kprod : Set (G₁ × G₂))) := by
      intro b hb c hc hbc
      rw [Set.disjoint_left]
      intro p hpb hpc
      rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨cc, _, rfl⟩
      rcases hpb with ⟨kb, hkb, hpb⟩
      rcases hpc with ⟨kc, hkc, hpc⟩
      have hq_eq : q (rep cb) = q (rep cc) := by
        have h1 : q (rep cb) = q (rep cb + kb) :=
          (QuotientAddGroup.eq.mpr (by simpa using hkb)).symm
        have h2 : q (rep cc) = q (rep cc + kc) :=
          (QuotientAddGroup.eq.mpr (by simpa using hkc)).symm
        exact h1.trans ((congrArg q (hpb.trans hpc.symm)).trans h2.symm)
      rw [hrep_q cb, hrep_q cc] at hq_eq
      exact hbc (congrArg rep (Subtype.ext hq_eq))
    have hset_eq : a +ᵥ (K : Set (G₁ × G₂)) = ⋃ b ∈ s, (b +ᵥ (Kprod : Set (G₁ × G₂))) := by
      ext p
      simp only [Set.mem_iUnion]
      constructor
      · intro hp
        have hqp : q p ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨p, hp, rfl⟩
        let c : hfin.toFinset := ⟨q p, hqp⟩
        refine ⟨rep c, Finset.mem_image_of_mem rep (Finset.mem_attach _ c), ?_⟩
        have hdiff : -(rep c) + p ∈ Kprod := QuotientAddGroup.eq.mp (hrep_q c)
        exact ⟨-(rep c) + p, hdiff, add_neg_cancel_left (rep c) p⟩
      · rintro ⟨b, hb, k, hk, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨c, _, rfl⟩
        rcases hrep_mem c with ⟨y, hy, hyb⟩
        have hyb' : a + y = rep c := hyb
        refine ⟨y + k, K.add_mem hy (hKprod_le hk), ?_⟩
        change a + (y + k) = rep c + k
        rw [← add_assoc, hyb']
    have hind_eq : (a +ᵥ (K : Set (G₁ × G₂))).indicator (fun _ ↦ (1 : ℂ)) =
        ∑ b ∈ s, (b +ᵥ (Kprod : Set (G₁ × G₂))).indicator (fun _ ↦ (1 : ℂ)) := by
      ext p
      rw [Finset.sum_apply]
      by_cases hp : p ∈ a +ᵥ (K : Set (G₁ × G₂))
      · rw [Set.indicator_of_mem hp]
        rw [hset_eq, Set.mem_iUnion₂] at hp
        rcases hp with ⟨b, hb, hpb⟩
        rw [Finset.sum_eq_single b]
        · exact (Set.indicator_of_mem hpb (fun _ ↦ (1 : ℂ))).symm
        · intro c hc hcb
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj b hb c hc hcb.symm) hpb) _
        · exact fun hb' ↦ (hb' hb).elim
      · rw [Set.indicator_of_notMem hp]
        refine (Finset.sum_eq_zero fun b hb ↦ Set.indicator_of_notMem ?_ _).symm
        intro hpb
        exact hp (hset_eq.symm ▸ Set.mem_iUnion₂.mpr ⟨b, hb, hpb⟩)
    let term : G₁ × G₂ → TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂ := fun b ↦
      ⟨(b.1 +ᵥ (K₁ : Set G₁)).indicator (fun _ ↦ (1 : ℂ)),
          TauCeti.localSchwartz_indicator_isCompact_isOpen (hK₁_comp.vadd b.1)
            (K₁.isOpen.vadd b.1) 1⟩ ⊗ₜ[ℂ]
        ⟨(b.2 +ᵥ (K₂ : Set G₂)).indicator (fun _ ↦ (1 : ℂ)),
          TauCeti.localSchwartz_indicator_isCompact_isOpen (hK₂_comp.vadd b.2)
            (K₂.isOpen.vadd b.2) 1⟩
    refine ⟨∑ b ∈ s, term b, ?_⟩
    rw [map_sum, Submodule.coe_sum, hind_eq]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hprod := indicator_prod_eq_tmul (b.1 +ᵥ (K₁ : Set G₁)) (b.2 +ᵥ (K₂ : Set G₂))
      (hK₁_comp.vadd b.1) (K₁.isOpen.vadd b.1) (hK₂_comp.vadd b.2) (K₂.isOpen.vadd b.2)
    have hval := congrArg (fun u : TauCeti.localSchwartz (G₁ × G₂) ↦ (u : G₁ × G₂ → ℂ)) hprod
    simpa [term, hcov_sets b] using hval
  have hsub : Submodule.span ℂ
      {g : G₁ × G₂ → ℂ | ∃ (a : G₁ × G₂) (K : OpenAddSubgroup (G₁ × G₂)),
        IsCompact (K : Set (G₁ × G₂)) ∧ g = (a +ᵥ (K : Set (G₁ × G₂))).indicator (fun _ ↦ 1)} ≤
      LinearMap.range ((TauCeti.localSchwartz (G₁ × G₂)).subtype.comp
        (localSchwartzProdTensorMap G₁ G₂)) := by
    rw [Submodule.span_le]
    intro g hg
    obtain ⟨t, ht⟩ := hmem_range g hg
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hsub hf_span
  exact ⟨t, Subtype.ext ht⟩

variable (G₁ G₂) in
/-- Canonical $\mathbb{C}$-linear isomorphism
$C_c^\infty(G_1) \otimes_{\mathbb{C}} C_c^\infty(G_2) \simeq_{\mathbb{C}}
C_c^\infty(G_1 \times G_2)$ for locally compact Hausdorff totally disconnected topological additive
groups $G_1, G_2$. -/
noncomputable def localSchwartzProdTensorEquiv :
    TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂ ≃ₗ[ℂ]
      TauCeti.localSchwartz (G₁ × G₂) :=
  LinearEquiv.ofBijective (localSchwartzProdTensorMap G₁ G₂)
    ⟨localSchwartzProdTensorMap_injective, localSchwartzProdTensorMap_surjective⟩

/-- Evaluation of `localSchwartzProdTensorEquiv` on pure tensors. -/
@[simp, grind =]
theorem localSchwartzProdTensorEquiv_tmul (f₁ : TauCeti.localSchwartz G₁)
    (f₂ : TauCeti.localSchwartz G₂) (p : G₁ × G₂) :
    ((localSchwartzProdTensorEquiv G₁ G₂ (f₁ ⊗ₜ[ℂ] f₂) : TauCeti.localSchwartz (G₁ × G₂)) :
        G₁ × G₂ → ℂ) p =
      (f₁ : G₁ → ℂ) p.1 * (f₂ : G₂ → ℂ) p.2 :=
  rfl

variable (G₁ G₂) in
/-- Topological linear isomorphism
$C_c^\infty(G_1) \otimes_{\mathbb{C}} C_c^\infty(G_2) \simeq_L C_c^\infty(G_1 \times G_2)$
when both spaces carry their finest locally convex topologies. -/
noncomputable def localSchwartzProdTensorContinuousEquiv :
    let _ : TopologicalSpace (TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂) :=
      TauCeti.finestLocallyConvexTopology _
    let _ : TopologicalSpace (TauCeti.localSchwartz (G₁ × G₂)) :=
      TauCeti.finestLocallyConvexTopology _
    (TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂) ≃L[ℂ]
      TauCeti.localSchwartz (G₁ × G₂) :=
  let _ : TopologicalSpace (TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂) :=
    TauCeti.finestLocallyConvexTopology _
  let _ : TopologicalSpace (TauCeti.localSchwartz (G₁ × G₂)) :=
    TauCeti.finestLocallyConvexTopology _
  have : IsTopologicalAddGroup (TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂) :=
    finestLocallyConvex_isTopologicalAddGroup
  have : ContinuousSMul ℂ (TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂) :=
    finestLocallyConvex_continuousSMul
  have : LocallyConvexSpace ℝ (TauCeti.localSchwartz G₁ ⊗[ℂ] TauCeti.localSchwartz G₂) :=
    finestLocallyConvex_locallyConvexSpace
  have : IsTopologicalAddGroup (TauCeti.localSchwartz (G₁ × G₂)) :=
    finestLocallyConvex_isTopologicalAddGroup
  have : ContinuousSMul ℂ (TauCeti.localSchwartz (G₁ × G₂)) :=
    finestLocallyConvex_continuousSMul
  have : LocallyConvexSpace ℝ (TauCeti.localSchwartz (G₁ × G₂)) :=
    finestLocallyConvex_locallyConvexSpace
  { toLinearEquiv := localSchwartzProdTensorEquiv G₁ G₂
    continuous_toFun :=
      finestLocallyConvex_continuous_linearMap (localSchwartzProdTensorEquiv G₁ G₂).toLinearMap
    continuous_invFun :=
      finestLocallyConvex_continuous_linearMap
        (localSchwartzProdTensorEquiv G₁ G₂).symm.toLinearMap }

end SurjectiveAndEquiv

end ProductTensorFactorization

section FiniteAdeleAwayDecomposition

/-- Transport of `TauCeti.localSchwartz` along a homeomorphism `e : X ≃ₜ Y`. -/
def localSchwartzCompHomeomorphEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    TauCeti.localSchwartz Y ≃ₗ[ℂ] TauCeti.localSchwartz X where
  toFun f := ⟨fun x ↦ (f : Y → ℂ) (e x), TauCeti.localSchwartz_comp_homeomorph f.2 e⟩
  invFun g := ⟨fun y ↦ (g : X → ℂ) (e.symm y), TauCeti.localSchwartz_comp_homeomorph g.2 e.symm⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  left_inv f := Subtype.ext (funext fun y ↦ by simp)
  right_inv g := Subtype.ext (funext fun x ↦ by simp)

@[simp, grind =]
theorem localSchwartzCompHomeomorphEquiv_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (f : TauCeti.localSchwartz Y) (x : X) :
    ((localSchwartzCompHomeomorphEquiv e f : TauCeti.localSchwartz X) : X → ℂ) x =
      (f : Y → ℂ) (e x) :=
  rfl

@[simp, grind =]
theorem localSchwartzCompHomeomorphEquiv_symm_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (g : TauCeti.localSchwartz X) (y : Y) :
    (((localSchwartzCompHomeomorphEquiv e).symm g : TauCeti.localSchwartz Y) : Y → ℂ) y =
      (g : X → ℂ) (e.symm y) :=
  rfl

variable (F : Type*) [Field F] [NumberField F]

/-- Canonical identification of `TauCeti.RestrictedProductAddGroup` for the local integer rings
with `IsDedekindDomain.FiniteAdeleRing (𝓞 F) F`. -/
noncomputable def restrictedProductAddGroupEquivFiniteAdeleRing :
    TauCeti.RestrictedProductAddGroup
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
          (v.adicCompletionIntegers F).toAddSubgroup) ≃ₜ+
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- Topological additive group isomorphism `adelesAway F ∅ ≃ₜ+ FiniteAdeleRing (𝓞 F) F`. -/
noncomputable def adelesAwayEmptyEquivFiniteAdeleRing :
    adelesAway F ∅ ≃ₜ+ IsDedekindDomain.FiniteAdeleRing (𝓞 F) F :=
  let eIdx : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) //
      v ∉ ((∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
        Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))} ≃
      IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    Equiv.subtypeUnivEquiv fun _ ↦ by simp
  let U := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
    (v.adicCompletionIntegers F).toAddSubgroup
  let e1 : adelesAway F ∅ ≃ₜ+ TauCeti.RestrictedProductAddGroup U :=
    { toAddEquiv := TauCeti.addRestrictedProductCongrLeft U eIdx
      continuous_toFun := TauCeti.continuous_addRestrictedProductCongrLeft U eIdx
      continuous_invFun := TauCeti.continuous_addRestrictedProductCongrLeft_symm U eIdx }
  e1.trans (restrictedProductAddGroupEquivFiniteAdeleRing F)

/-- Coordinate evaluation of `adelesAwayEmptyEquivFiniteAdeleRing`. -/
@[simp, grind =]
theorem adelesAwayEmptyEquivFiniteAdeleRing_apply (x : adelesAway F ∅)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    adelesAwayEmptyEquivFiniteAdeleRing F x v =
      x ⟨v, by simp⟩ := by
  let eIdx : {w : IsDedekindDomain.HeightOneSpectrum (𝓞 F) //
      w ∉ ((∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
        Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))} ≃
      IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    Equiv.subtypeUnivEquiv fun _ ↦ by simp
  let U := fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
    (w.adicCompletionIntegers F).toAddSubgroup
  have h := TauCeti.addRestrictedProductCongrLeft_apply_apply U eIdx x ⟨v, by simp⟩
  exact h

variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

/-- Topological additive group decomposition of the finite adele ring along a finite set $S$ of
finite places: `FiniteAdeleRing (𝓞 F) F ≃ₜ+ ((v : S) → v.1.adicCompletion F) × adelesAway F S`. -/
noncomputable def finiteAdeleRingEquivProdAdelesAway :
    IsDedekindDomain.FiniteAdeleRing (𝓞 F) F ≃ₜ+
      ((v : S) → v.1.adicCompletion F) × adelesAway F S :=
  let U := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
    (v.adicCompletionIntegers F).toAddSubgroup
  let d := TauCeti.addAwayDecomposition (S : Set _) S.finite_toSet U
  let eDec : TauCeti.RestrictedProductAddGroup U ≃ₜ+
      ((v : S) → v.1.adicCompletion F) × adelesAway F S :=
    { toAddEquiv := d
      continuous_toFun := TauCeti.continuous_addAwayDecomposition (S : Set _) S.finite_toSet U
      continuous_invFun :=
        TauCeti.continuous_addAwayDecomposition_symm (S : Set _) S.finite_toSet U
          fun _ _ ↦ Valued.isOpen_valuationSubring _ }
  (restrictedProductAddGroupEquivFiniteAdeleRing F).symm.trans eDec

/-- First-component evaluation of `finiteAdeleRingEquivProdAdelesAway`. -/
@[simp, grind =]
theorem finiteAdeleRingEquivProdAdelesAway_fst (x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
    (v : S) :
    (finiteAdeleRingEquivProdAdelesAway F S x).1 v = x v.1 := by
  let U := fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
    (w.adicCompletionIntegers F).toAddSubgroup
  exact TauCeti.addAwayDecomposition_fst (S : Set _) S.finite_toSet U
    ((restrictedProductAddGroupEquivFiniteAdeleRing F).symm x) v

/-- Second-component evaluation of `finiteAdeleRingEquivProdAdelesAway`. -/
@[simp, grind =]
theorem finiteAdeleRingEquivProdAdelesAway_snd (x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
    (v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    (finiteAdeleRingEquivProdAdelesAway F S x).2 v = x v.1 := by
  let U := fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
    (w.adicCompletionIntegers F).toAddSubgroup
  exact TauCeti.addAwayDecomposition_snd (S : Set _) S.finite_toSet U
    ((restrictedProductAddGroupEquivFiniteAdeleRing F).symm x) v

/-- Factorization of the finite-adele local Schwartz--Bruhat space along a finite set $S$ of finite
places: $C_c^\infty(\mathbb{A}_{F, f}) \simeq_{\mathbb{C}} C_c^\infty(\prod_{v \in S} F_v)
\otimes_{\mathbb{C}} C_c^\infty(\mathbb{A}_{F, f}^S)$. -/
noncomputable def localSchwartzFiniteAdeleRingEquivTensor :
    TauCeti.localSchwartz (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ≃ₗ[ℂ]
      TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) ⊗[ℂ]
        TauCeti.localSchwartz (adelesAway F S) :=
  have _ : Finite S := S.finite_toSet.to_subtype
  have _ : LocallyCompactSpace ((v : S) → v.1.adicCompletion F) :=
    Pi.locallyCompactSpace_of_finite
  have _ : TotallyDisconnectedSpace ((v : S) → v.1.adicCompletion F) :=
    Pi.totallyDisconnectedSpace
  (localSchwartzCompHomeomorphEquiv
    (finiteAdeleRingEquivProdAdelesAway F S).toHomeomorph.symm).trans
    (localSchwartzProdTensorEquiv _ _).symm

end FiniteAdeleAwayDecomposition

end AdelicTheta
