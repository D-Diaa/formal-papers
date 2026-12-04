module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedCoproduct
public import TauCeti.Algebra.Coalgebra.Comodule.Transport

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Yetter–Drinfeld Transport, Maschke Splitting, and Transposition Bound

Three foundational results for the Heckenberger–Schneider simplicity theorem:
1. Transport of group Yetter–Drinfeld structures across arbitrary `K`-linear equivalences
   (used to lower universes to `Type u` via a finite basis).
2. Maschke splitting of Yetter–Drinfeld submodules over finite groups in characteristic zero.
3. The transposition bound (`m ≥ 2`): for a finite-dimensional Nichols algebra of a product
   `M₁ × M₂` of nontrivial YD modules over a nonabelian finite simple group in characteristic
   zero, the iterated braided adjoint `ydAdTwo` does not vanish identically.

## Main declarations

- `NicholsAlgebra.ydTransportModule`, `NicholsAlgebra.ydTransportComodule`,
  `NicholsAlgebra.ydTransportYetterDrinfeld`, `NicholsAlgebra.ydTransportNicholsEquiv`.
- `NicholsAlgebra.exists_isCompl_ydSubmodule`, `NicholsAlgebra.ydProdEquivOfIsCompl`,
  `NicholsAlgebra.ydProdNicholsEquivOfIsCompl`.
- `NicholsAlgebra.ydAdOne`, `NicholsAlgebra.ydAdTwo`,
  `NicholsAlgebra.exists_ydAdTwo_ne_zero`.
-/

@[expose] public section

open scoped TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace)

namespace NicholsAlgebra

open scoped YDNichols

private lemma single_one_mul_smul {K G V : Type*} [CommSemiring K] [Group G]
    [AddCommMonoid V] [Module (MonoidAlgebra K G) V] (a b : G) (v : V) :
    MonoidAlgebra.single a (1 : K) • MonoidAlgebra.single b (1 : K) • v =
      MonoidAlgebra.single (a * b) (1 : K) • v := by
  rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

/-! ### 1. Transport of Yetter–Drinfeld Modules Across Linear Equivalences -/

section YDTransportModule

variable {K G V W : Type*} [CommRing K] [Group G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [AddCommGroup W] [Module K W]

variable (K G) in
/-- Transported `MonoidAlgebra K G`-module structure across a `K`-linear equivalence. -/
@[implicit_reducible]
noncomputable def ydTransportModule (e : V ≃ₗ[K] W) : Module (MonoidAlgebra K G) W where
  smul a w := e (a • e.symm w)
  one_smul w := by change e ((1 : MonoidAlgebra K G) • e.symm w) = w; simp
  mul_smul a b w := by
    change e ((a * b) • e.symm w) = e (a • e.symm (e (b • e.symm w)))
    simp [mul_smul]
  smul_zero a := by change e (a • e.symm 0) = 0; simp
  smul_add a w₁ w₂ := by
    change e (a • e.symm (w₁ + w₂)) = e (a • e.symm w₁) + e (a • e.symm w₂)
    simp [smul_add]
  add_smul a b w := by
    change e ((a + b) • e.symm w) = e (a • e.symm w) + e (b • e.symm w)
    simp [add_smul]
  zero_smul w := by change e ((0 : MonoidAlgebra K G) • e.symm w) = 0; simp

@[simp] theorem ydTransportModule_smul (e : V ≃ₗ[K] W) (a : MonoidAlgebra K G) (w : W) :
    let _ := ydTransportModule K G e
    a • w = e (a • e.symm w) := by
  let _ := ydTransportModule K G e
  rfl

variable (K G) in
/-- Scalar tower compatibility for the transported `MonoidAlgebra K G`-module structure. -/
lemma ydTransportIsScalarTower [IsScalarTower K (MonoidAlgebra K G) V] (e : V ≃ₗ[K] W) :
    let _ := ydTransportModule K G e
    IsScalarTower K (MonoidAlgebra K G) W := by
  let _ := ydTransportModule K G e
  exact ⟨fun r a w ↦ by
    change e ((r • a) • e.symm w) = r • e (a • e.symm w)
    rw [smul_assoc, map_smul]⟩

end YDTransportModule

section YDTransportComodule

variable {K G V W : Type*} [CommRing K]
variable [AddCommGroup V] [Module K V] [TauCeti.Comodule K (MonoidAlgebra K G) V]
variable [AddCommGroup W] [Module K W]

variable (K G) in
/-- Transported right `K[G]`-comodule structure via `TauCeti.Comodule.Transport`. -/
@[implicit_reducible]
noncomputable def ydTransportComodule (e : V ≃ₗ[K] W) :
    TauCeti.Comodule K (MonoidAlgebra K G) W :=
  TauCeti.Comodule.Transport e

/-- Weight spaces of a transported YD module correspond under `e`. -/
theorem mem_weightSpace_ydTransport_iff (e : V ≃ₗ[K] W) {g : G} {w : W} :
    let _ := ydTransportComodule K G e
    w ∈ weightSpace K G W g ↔ e.symm w ∈ weightSpace K G V g := by
  let _ := ydTransportComodule K G e
  have hcoact : TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) w =
      TensorProduct.map e.toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (e.symm w)) :=
    TauCeti.Comodule.transport_coact_apply e w
  constructor
  · intro hw
    rw [mem_weightSpace] at hw ⊢
    have h1 := congr_arg (TensorProduct.map e.symm.toLinearMap LinearMap.id) (hcoact.symm.trans hw)
    simpa [TensorProduct.map_map] using h1
  · intro hv
    rw [mem_weightSpace] at hv ⊢
    rw [hcoact, hv, TensorProduct.map_tmul]
    simp

/-- Weight projections on a transported YD module correspond under `e`. -/
theorem weightProj_ydTransport (e : V ≃ₗ[K] W) (g : G) (w : W) :
    let _ := ydTransportComodule K G e
    weightProj K G W g w = e (weightProj K G V g (e.symm w)) := by
  let _ := ydTransportComodule K G e
  have hwt : ∀ (k : G) {v : V}, v ∈ weightSpace K G V k →
      e.toLinearMap v ∈ weightSpace K G W k := fun k v hv ↦
    (mem_weightSpace_ydTransport_iff e).mpr (by simpa using hv)
  have h := (TauCeti.Comodule.Hom.ofMapWeightSpace e.toLinearMap hwt).map_weightProj g (e.symm w)
  rw [← TauCeti.Comodule.Hom.coe_toLinearMap,
    TauCeti.Comodule.Hom.ofMapWeightSpace_toLinearMap] at h
  simpa using h.symm

/-- Support of a transported YD module agrees with the source support. -/
theorem ydSupport_ydTransport (e : V ≃ₗ[K] W) :
    let _ := ydTransportComodule K G e
    ydSupport K G W = ydSupport K G V := by
  let _ := ydTransportComodule K G e
  ext g
  constructor
  · intro hg hbot
    apply hg
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hv := (mem_weightSpace_ydTransport_iff e).mp hw
    rw [hbot, Submodule.mem_bot] at hv
    exact e.symm.injective (by simpa using hv)
  · intro hg hbot
    apply hg
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hw : e v ∈ weightSpace K G W g :=
      (mem_weightSpace_ydTransport_iff e).mpr (by simpa using hv)
    rw [hbot, Submodule.mem_bot] at hw
    exact e.injective (by simpa using hw)

end YDTransportComodule

section YDTransport

variable {K G V W : Type*} [CommRing K] [Group G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
variable [AddCommGroup W] [Module K W]

variable (K G) in
/-- Transported Yetter–Drinfeld module structure across a `K`-linear equivalence. -/
lemma ydTransportYetterDrinfeld (e : V ≃ₗ[K] W) :
    let _ := ydTransportModule K G e
    let _ := ydTransportIsScalarTower K G e
    let _ := ydTransportComodule K G e
    YetterDrinfeldModule K G W := by
  let _ := ydTransportModule K G e
  let _ := ydTransportIsScalarTower K G e
  let _ := ydTransportComodule K G e
  refine ⟨fun g h w hw ↦ ?_⟩
  have hw' := (mem_weightSpace_ydTransport_iff e).mp hw
  refine (mem_weightSpace_ydTransport_iff e).mpr ?_
  change e.symm (e (MonoidAlgebra.single g (1 : K) • e.symm w)) ∈ _
  rw [e.symm_apply_apply]
  exact ydAct_mem_weightSpace g h hw'

omit [IsScalarTower K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V] in
/-- Simplicity is preserved under transport of Yetter–Drinfeld structure. -/
theorem isSimpleYDModule_ydTransport_iff (e : V ≃ₗ[K] W) :
    let _ := ydTransportModule K G e
    let _ := ydTransportComodule K G e
    IsSimpleYDModule K G W ↔ IsSimpleYDModule K G V := by
  let _ := ydTransportModule K G e
  let _ := ydTransportComodule K G e
  have hmap : ∀ S : Submodule K V, IsYDSubmodule K G S → IsYDSubmodule K G (S.map e.toLinearMap) :=
    fun S hS ↦ ⟨fun g w ⟨v, hv, hvw⟩ ↦ ⟨MonoidAlgebra.single g (1 : K) • v, hS.1 g hv, by
        subst hvw
        change e (MonoidAlgebra.single g (1 : K) • v) =
          e (MonoidAlgebra.single g (1 : K) • e.symm (e v))
        simp⟩,
      fun g w ⟨v, hv, hvw⟩ ↦ ⟨weightProj K G V g v, hS.2 g hv, by
        subst hvw
        have hw := weightProj_ydTransport e g (e v)
        simpa using hw.symm⟩⟩
  have hcomap : ∀ T : Submodule K W, IsYDSubmodule K G T →
      IsYDSubmodule K G (T.comap e.toLinearMap) :=
    fun T hT ↦ ⟨fun g v hv ↦ by
        change e (MonoidAlgebra.single g (1 : K) • v) ∈ T
        have h1 : MonoidAlgebra.single g (1 : K) • e v ∈ T := hT.1 g hv
        have h2 : MonoidAlgebra.single g (1 : K) • e v =
            e (MonoidAlgebra.single g (1 : K) • v) := by
          change e (MonoidAlgebra.single g (1 : K) • e.symm (e v)) = _
          simp
        rwa [h2] at h1,
      fun g v hv ↦ by
        change e (weightProj K G V g v) ∈ T
        have h1 : weightProj K G W g (e v) ∈ T := hT.2 g hv
        have h2 := weightProj_ydTransport e g (e v)
        simpa [h2] using h1⟩
  constructor
  · rintro ⟨⟨w₁, w₂, hne⟩, hsimW⟩
    refine ⟨⟨e.symm w₁, e.symm w₂, e.symm.injective.ne hne⟩, fun S hS ↦ ?_⟩
    rcases hsimW (S.map e.toLinearMap) (hmap S hS) with hbot | htop
    · left; rw [Submodule.eq_bot_iff]
      intro v hv
      have : e v ∈ (⊥ : Submodule K W) := hbot ▸ ⟨v, hv, rfl⟩
      exact e.injective (by simpa using this)
    · right; rw [Submodule.eq_top_iff']
      intro v
      have : e v ∈ S.map e.toLinearMap := htop ▸ Submodule.mem_top
      rcases this with ⟨v', hv', hvv'⟩
      exact (e.injective hvv') ▸ hv'
  · rintro ⟨⟨v₁, v₂, hne⟩, hsimV⟩
    refine ⟨⟨e v₁, e v₂, e.injective.ne hne⟩, fun T hT ↦ ?_⟩
    rcases hsimV (T.comap e.toLinearMap) (hcomap T hT) with hbot | htop
    · left; rw [Submodule.eq_bot_iff]
      intro w hw
      have hv : e.symm w ∈ (⊥ : Submodule K V) := hbot ▸ (by simpa using hw)
      exact e.symm.injective (by simpa using hv)
    · right; rw [Submodule.eq_top_iff']
      intro w
      have hv : e.symm w ∈ T.comap e.toLinearMap := htop ▸ Submodule.mem_top
      simpa using hv

end YDTransport

section YDTransportField

variable {K G V W : Type*} [Field K] [Group G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
variable [AddCommGroup W] [Module K W]

/-- The linear equivalence `e` is braided with respect to the transported YD structure. -/
theorem isBraidedLinearMap_ydTransport (e : V ≃ₗ[K] W) :
    let _ := ydTransportModule K G e
    let _ := ydTransportIsScalarTower K G e
    let _ := ydTransportComodule K G e
    let _ := ydTransportYetterDrinfeld K G e
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G W
    IsBraidedLinearMap K e.toLinearMap := by
  let _ := ydTransportModule K G e
  let _ := ydTransportIsScalarTower K G e
  let _ := ydTransportComodule K G e
  let _ := ydTransportYetterDrinfeld K G e
  refine isBraidedLinearMap_of_ydHom e.toLinearMap (fun g v ↦ ?_)
    (fun g v hv ↦ (mem_weightSpace_ydTransport_iff e).mpr (by simpa using hv))
  change e (MonoidAlgebra.single g (1 : K) • v) =
    e (MonoidAlgebra.single g (1 : K) • e.symm (e v))
  simp

/-- Transporting a YD structure along `e` yields an algebra equivalence of Nichols algebras. -/
noncomputable def ydTransportNicholsEquiv (e : V ≃ₗ[K] W) :
    let _ := ydTransportModule K G e
    let _ := ydTransportIsScalarTower K G e
    let _ := ydTransportComodule K G e
    let _ := ydTransportYetterDrinfeld K G e
    YDNicholsAlgebra K G V ≃ₐ[K] YDNicholsAlgebra K G W :=
  let _ := ydTransportModule K G e
  let _ := ydTransportIsScalarTower K G e
  let _ := ydTransportComodule K G e
  let _ := ydTransportYetterDrinfeld K G e
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G W
  BraidedNicholsAlgebra.mapEquiv e (isBraidedLinearMap_ydTransport e)

end YDTransportField

/-! ### 2. Maschke Splitting for Yetter–Drinfeld Submodules -/

private theorem sum_weightProj_eq_self {K G M : Type*} [CommSemiring K] [Fintype G]
    [AddCommMonoid M] [Module K M] [TauCeti.Comodule K (MonoidAlgebra K G) M] (m : M) :
    ∑ g : G, weightProj K G M g m = m := by
  conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) m, Finsupp.sum]
  simp_rw [weightDecomposition_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ by
    simpa [Finsupp.mem_support_iff, weightDecomposition_apply] using hg).symm

section MaschkeSplitting

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Finite G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

/-- Maschke's theorem for group Yetter–Drinfeld modules: over a characteristic-zero field and a
finite group, every YD submodule admits a complementary YD submodule. -/
theorem exists_isCompl_ydSubmodule {S : Submodule K V} (hS : IsYDSubmodule K G S) :
    ∃ T : Submodule K V, IsYDSubmodule K G T ∧ IsCompl S T := by
  let _ := Fintype.ofFinite G
  let _ := hS.toModule
  let _ := hS.toIsScalarTower
  let _ := hS.toComodule
  let _ := hS.toYetterDrinfeldModule
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hp_id : ∀ s : S, p s.1 = s := fun s ↦ LinearMap.congr_fun hp s
  let p₀ : V →ₗ[K] S := ∑ g : G, (weightProj K G S g ∘ₗ p ∘ₗ weightProj K G V g)
  have hp₀_id : ∀ s : S, p₀ s.1 = s := fun s ↦ by
    simp only [p₀, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, weightProj K G S g (p (weightProj K G V g s.1)) =
        weightProj K G S g s := fun g ↦ by
      rw [← hS.coe_weightProj g s, hp_id, weightProj_of_mem (weightProj_mem_weightSpace g s)]
    simp_rw [hterm]
    exact sum_weightProj_eq_self s
  have hp₀_wt : ∀ (h : G) {v : V}, v ∈ weightSpace K G V h →
      p₀ v ∈ weightSpace K G S h := fun h v hv ↦ by
    simp only [p₀, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_eq_single h
      (fun g _ hgh ↦ by rw [weightProj_of_mem_of_ne hgh hv, map_zero, map_zero])
      (fun hm ↦ absurd (Finset.mem_univ h) hm), weightProj_of_mem hv]
    exact weightProj_mem_weightSpace h (p v)
  let c : K := (Fintype.card G : K)
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P : V →ₗ[K] S := c⁻¹ • ∑ a : G,
    ((ydActEquiv K G S a).toLinearMap ∘ₗ p₀ ∘ₗ (ydActEquiv K G V a⁻¹).toLinearMap)
  have hP_id : ∀ s : S, P s.1 = s := fun s ↦ by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ydActEquiv_apply]
    have hterm : ∀ a : G, MonoidAlgebra.single a (1 : K) •
        p₀ (MonoidAlgebra.single a⁻¹ (1 : K) • s.1) = s := fun a ↦ by
      have hs : MonoidAlgebra.single a⁻¹ (1 : K) • s.1 =
          ((MonoidAlgebra.single a⁻¹ (1 : K) • s : S) : V) := rfl
      rw [hs, hp₀_id, single_one_mul_smul, mul_inv_cancel, single_one_one_smul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]
  have hP_act : ∀ (b : G) (v : V),
      P (MonoidAlgebra.single b (1 : K) • v) = MonoidAlgebra.single b (1 : K) • P v := fun b v ↦ by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ydActEquiv_apply]
    rw [smul_comm (MonoidAlgebra.single b (1 : K)) c⁻¹]
    congr 1
    rw [Finset.smul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun x ↦ ?_
    simp only [Equiv.coe_mulLeft, single_one_mul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel,
      mul_one]
  have hP_wt : ∀ (h : G) {v : V}, v ∈ weightSpace K G V h →
      P v ∈ weightSpace K G S h := fun h v hv ↦ by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ydActEquiv_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ ?_)
    have h1 := ydAct_mem_weightSpace a⁻¹ h hv
    have h2 := hp₀_wt (conjAct a⁻¹ h) h1
    have h3 := ydAct_mem_weightSpace a (conjAct a⁻¹ h) h2
    have hconj : conjAct a (conjAct a⁻¹ h) = h := by rw [conjAct_apply, conjAct_apply]; group
    rwa [hconj] at h3
  have hP_proj : ∀ (g : G) (v : V), P (weightProj K G V g v) = weightProj K G S g (P v) :=
    fun g v ↦ by
      have h := (TauCeti.Comodule.Hom.ofMapWeightSpace P hP_wt).map_weightProj g v
      rwa [← TauCeti.Comodule.Hom.coe_toLinearMap,
        TauCeti.Comodule.Hom.ofMapWeightSpace_toLinearMap] at h
  refine ⟨LinearMap.ker P, ⟨fun g v hv ↦ ?_, fun g v hv ↦ ?_⟩, ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [hP_act, hv, smul_zero]
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [hP_proj, hv, map_zero]
  · rw [Submodule.disjoint_def]
    intro v hvS hvT
    have := hP_id ⟨v, hvS⟩
    rw [LinearMap.mem_ker.mp hvT] at this
    exact congr_arg Subtype.val this.symm
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro v
    exact ⟨(P v).1, v - (P v).1, (P v).2, by simp [LinearMap.mem_ker, hP_id (P v)], by abel⟩

end MaschkeSplitting

section ComplProdEquiv

variable {K G V : Type*} [Field K] [Group G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

/-- Linear equivalence `(S × T) ≃ₗ[K] V` associated to complementary YD submodules `S` and `T`. -/
noncomputable def ydProdEquivOfIsCompl {S T : Submodule K V} (hST : IsCompl S T) :
    (S × T) ≃ₗ[K] V :=
  LinearEquiv.ofBijective (S.subtype.coprod T.subtype)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨s, t⟩ hst
      simp only [LinearMap.mem_ker, LinearMap.coprod_apply, Submodule.coe_subtype] at hst
      have hs0 : s.1 ∈ S ⊓ T := ⟨s.2, by
        have : s.1 = -t.1 := eq_neg_of_add_eq_zero_left hst
        rw [this]; exact T.neg_mem t.2⟩
      rw [hST.inf_eq_bot, Submodule.mem_bot] at hs0
      have ht0 : t.1 = 0 := by simpa [hs0] using hst
      exact Prod.ext (Subtype.ext hs0) (Subtype.ext ht0),
     fun v ↦ by
      obtain ⟨s, t, hs, ht, hst⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hST.codisjoint v
      exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), hst⟩⟩

@[simp] theorem ydProdEquivOfIsCompl_apply {S T : Submodule K V} (hST : IsCompl S T)
    (x : S × T) : ydProdEquivOfIsCompl hST x = x.1.1 + x.2.1 := rfl

/-- Complementary YD submodules `S, T ≤ V` induce a braided equivalence `S × T ≃ₗ[K] V`. -/
theorem isBraidedLinearMap_ydProdEquivOfIsCompl {S T : Submodule K V}
    (hS : IsYDSubmodule K G S) (hT : IsYDSubmodule K G T) (hST : IsCompl S T) :
    let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
    let _ := hS.toYetterDrinfeldModule
    let _ := hT.toModule; let _ := hT.toIsScalarTower; let _ := hT.toComodule
    let _ := hT.toYetterDrinfeldModule
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (S × T)
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    IsBraidedLinearMap K (ydProdEquivOfIsCompl hST).toLinearMap := by
  let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
  let _ := hS.toYetterDrinfeldModule
  let _ := hT.toModule; let _ := hT.toIsScalarTower; let _ := hT.toComodule
  let _ := hT.toYetterDrinfeldModule
  refine isBraidedLinearMap_of_ydHom (ydProdEquivOfIsCompl hST).toLinearMap
    (fun g x ↦ by
      simp only [LinearEquiv.coe_coe, ydProdEquivOfIsCompl_apply, Prod.smul_fst, Prod.smul_snd]
      exact (smul_add (MonoidAlgebra.single g (1 : K)) x.1.1 x.2.1).symm)
    (fun g x hx ↦ ?_)
  rw [mem_weightSpace_prod_iff] at hx
  exact Submodule.add_mem _ (hS.mem_weightSpace_iff.mp hx.1) (hT.mem_weightSpace_iff.mp hx.2)

/-- Complementary YD submodules yield an algebra equivalence `ℬ(S × T) ≃ₐ[K] ℬ(V)`. -/
noncomputable def ydProdNicholsEquivOfIsCompl {S T : Submodule K V}
    (hS : IsYDSubmodule K G S) (hT : IsYDSubmodule K G T) (hST : IsCompl S T) :
    let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
    let _ := hS.toYetterDrinfeldModule
    let _ := hT.toModule; let _ := hT.toIsScalarTower; let _ := hT.toComodule
    let _ := hT.toYetterDrinfeldModule
    YDNicholsAlgebra K G (S × T) ≃ₐ[K] YDNicholsAlgebra K G V :=
  let _ := hS.toModule; let _ := hS.toIsScalarTower; let _ := hS.toComodule
  let _ := hS.toYetterDrinfeldModule
  let _ := hT.toModule; let _ := hT.toIsScalarTower; let _ := hT.toComodule
  let _ := hT.toYetterDrinfeldModule
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (S × T)
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  BraidedNicholsAlgebra.mapEquiv (ydProdEquivOfIsCompl hST)
    (isBraidedLinearMap_ydProdEquivOfIsCompl hS hT hST)

end ComplProdEquiv

/-! ### 3. Braided Adjoints `ydAdOne`, `ydAdTwo` and Exact Differentials -/

section BraidedAdjoints

variable {K G M₁ M₂ V : Type*} [Field K] [Group G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

/-- Left multiplication by `a` as a `K`-linear map on `YDNicholsAlgebra K G V`. -/
noncomputable def ydMulLeft (a : YDNicholsAlgebra K G V) :
    YDNicholsAlgebra K G V →ₗ[K] YDNicholsAlgebra K G V where
  toFun b := a * b
  map_add' b c := mul_add a b c
  map_smul' r b := by simp [Algebra.mul_smul_comm]

@[simp] theorem ydMulLeft_apply (a b : YDNicholsAlgebra K G V) : ydMulLeft a b = a * b := rfl

/-- Left braided differential of `ydι v * b` for a weight-`g` element `v`. -/
theorem ydLeftDiff_ι_mul_of_mem_weightSpace {g : G} {v : V} (hv : v ∈ weightSpace K G V g)
    (b : YDNicholsAlgebra K G V) :
    ydLeftDiff K G V (ydι K G V v * b) =
      v ⊗ₜ[K] b +
        TensorProduct.map (ydActEquiv K G V g).toLinearMap
          (ydMulLeft (ydι K G V v)) (ydLeftDiff K G V b) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  rw [ydLeftDiff_ι_mul]
  congr 1
  induction ydLeftDiff K G V b using TensorProduct.inductionOn with
  | tmul w c =>
    rw [braidStepAlg_tmul]
    change ((mulLeftAlg (ydι K G V)).lTensor V)
      (TensorProduct.assoc K V V _ (ydBraid K G V (v ⊗ₜ[K] w) ⊗ₜ[K] c)) = _
    rw [ydBraid_tmul_of_mem_weightSpace hv]
    simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem ydLeftDiff_ι_mul_ι_of_mem_weightSpace {g : G} {v : V}
    (hv : v ∈ weightSpace K G V g) (w : V) :
    ydLeftDiff K G V (ydι K G V v * ydι K G V w) =
      v ⊗ₜ[K] ydι K G V w + (MonoidAlgebra.single g (1 : K) • w) ⊗ₜ[K] ydι K G V v := by
  rw [ydLeftDiff_ι_mul_of_mem_weightSpace hv, ydLeftDiff_ι, TensorProduct.map_tmul]
  simp

private theorem ydLeftDiff_ι_mul_ι_mul_ι {g₁ g₂ : G} {u₁ u₂ : V}
    (h₁ : u₁ ∈ weightSpace K G V g₁) (h₂ : u₂ ∈ weightSpace K G V g₂) (u₃ : V) :
    ydLeftDiff K G V (ydι K G V u₁ * ydι K G V u₂ * ydι K G V u₃) =
      u₁ ⊗ₜ[K] (ydι K G V u₂ * ydι K G V u₃) +
        (MonoidAlgebra.single g₁ (1 : K) • u₂) ⊗ₜ[K] (ydι K G V u₁ * ydι K G V u₃) +
        (MonoidAlgebra.single (g₁ * g₂) (1 : K) • u₃) ⊗ₜ[K] (ydι K G V u₁ * ydι K G V u₂) := by
  rw [mul_assoc, ydLeftDiff_ι_mul_of_mem_weightSpace h₁,
    ydLeftDiff_ι_mul_ι_of_mem_weightSpace h₂, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul]
  simp only [LinearEquiv.coe_coe, ydActEquiv_apply, ydMulLeft_apply,
    single_one_mul_smul, add_assoc]

variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

variable (K G) in
/-- First homogeneous braided adjoint `ad_c(x)(y) = x y - (g • y) x` in `ℬ(M₁ × M₂)`. -/
noncomputable def ydAdOne (g : G) (x : M₁) (y : M₂) : YDNicholsAlgebra K G (M₁ × M₂) :=
  ydι K G (M₁ × M₂) (x, 0) * ydι K G (M₁ × M₂) (0, y) -
    ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g (1 : K) • y) * ydι K G (M₁ × M₂) (x, 0)

@[simp] theorem ydAdOne_def (g : G) (x : M₁) (y : M₂) :
    ydAdOne K G g x y =
      ydι K G (M₁ × M₂) (x, 0) * ydι K G (M₁ × M₂) (0, y) -
        ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g (1 : K) • y) * ydι K G (M₁ × M₂) (x, 0) :=
  rfl

variable (K G) in
/-- Second homogeneous braided adjoint `ad_c(x₁)(ad_c(x₂)(y))` in `ℬ(M₁ × M₂)`. -/
noncomputable def ydAdTwo (g₁ g₂ : G) (x₁ x₂ : M₁) (y : M₂) : YDNicholsAlgebra K G (M₁ × M₂) :=
  ydι K G (M₁ × M₂) (x₁, 0) * ydAdOne K G g₂ x₂ y -
    (MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y) * ydι K G (M₁ × M₂) (x₁, 0)

@[simp] theorem ydAdTwo_def (g₁ g₂ : G) (x₁ x₂ : M₁) (y : M₂) :
    ydAdTwo K G g₁ g₂ x₁ x₂ y =
      ydι K G (M₁ × M₂) (x₁, 0) * ydAdOne K G g₂ x₂ y -
        (MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y) * ydι K G (M₁ × M₂) (x₁, 0) :=
  rfl

theorem ydAdOne_mem_weightSpace {g h : G} {x : M₁} {y : M₂}
    (hx : x ∈ weightSpace K G M₁ g) (hy : y ∈ weightSpace K G M₂ h) :
    ydAdOne K G g x y ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g * h) := by
  have hx' : (x, (0 : M₂)) ∈ weightSpace K G (M₁ × M₂) g :=
    mem_weightSpace_prod_iff.mpr ⟨hx, Submodule.zero_mem _⟩
  have hy' : ((0 : M₁), y) ∈ weightSpace K G (M₁ × M₂) h :=
    mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, hy⟩
  have hgy' : ((0 : M₁), MonoidAlgebra.single g (1 : K) • y) ∈
      weightSpace K G (M₁ × M₂) (g * h * g⁻¹) :=
    mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _,
      by simpa [conjAct_apply] using ydAct_mem_weightSpace g h hy⟩
  refine Submodule.sub_mem _
    (IsYDAlgebra.mul_mem_weightSpace (ydι_mem_weightSpace hx') (ydι_mem_weightSpace hy')) ?_
  have h2 := IsYDAlgebra.mul_mem_weightSpace (ydι_mem_weightSpace hgy') (ydι_mem_weightSpace hx')
  rwa [mul_assoc, inv_mul_cancel, mul_one] at h2

theorem ydAdOne_mem_ydBidegSpace (g : G) (x : M₁) (y : M₂) :
    ydAdOne K G g x y ∈ ydBidegSpace K G M₁ M₂ 1 1 := by
  rw [ydAdOne_def]
  refine Submodule.sub_mem _ ?_ ?_
  · exact mul_mem_ydBidegSpace (ydι_inl_mem_ydBidegSpace (K := K) (G := G) (M₂ := M₂) x)
      (ydι_inr_mem_ydBidegSpace (K := K) (G := G) (M₁ := M₁) y)
  · exact mul_mem_ydBidegSpace
      (ydι_inr_mem_ydBidegSpace (K := K) (G := G) (M₁ := M₁)
        (MonoidAlgebra.single g (1 : K) • y))
      (ydι_inl_mem_ydBidegSpace (K := K) (G := G) (M₂ := M₂) x)

theorem ydAdTwo_mem_ydBidegSpace (g₁ g₂ : G) (x₁ x₂ : M₁) (y : M₂) :
    ydAdTwo K G g₁ g₂ x₁ x₂ y ∈ ydBidegSpace K G M₁ M₂ 2 1 := by
  have h1 := ydAdOne_mem_ydBidegSpace (K := K) (G := G) g₂ x₂ y
  have h1' : MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y ∈ ydBidegSpace K G M₁ M₂ 1 1 :=
    single_one_smul_mem_ydBidegSpace g₁ h1
  rw [ydAdTwo_def]
  refine Submodule.sub_mem _ ?_ ?_
  · exact mul_mem_ydBidegSpace (ydι_inl_mem_ydBidegSpace (K := K) (G := G) (M₂ := M₂) x₁) h1
  · exact mul_mem_ydBidegSpace h1' (ydι_inl_mem_ydBidegSpace (K := K) (G := G) (M₂ := M₂) x₁)

theorem ydAdOne_single_one_smul (a g : G) (x : M₁) (y : M₂) :
    MonoidAlgebra.single a (1 : K) • ydAdOne K G g x y =
      ydAdOne K G (a * g * a⁻¹)
        (MonoidAlgebra.single a (1 : K) • x) (MonoidAlgebra.single a (1 : K) • y) := by
  simp only [ydAdOne_def, smul_sub, IsYDAlgebra.smul_mul, yd_single_one_smul_ι,
    Prod.smul_mk, smul_zero, single_one_mul_smul, inv_mul_cancel_right]

/-- Exact left braided differential of `ydAdOne g x y`. -/
theorem ydLeftDiff_ydAdOne {g h : G} {x : M₁} {y : M₂}
    (hx : x ∈ weightSpace K G M₁ g) (hy : y ∈ weightSpace K G M₂ h) :
    ydLeftDiff K G (M₁ × M₂) (ydAdOne K G g x y) =
      (x, (0 : M₂)) ⊗ₜ[K] ydι K G (M₁ × M₂) (0, y) -
        (MonoidAlgebra.single (g * h * g⁻¹) (1 : K) • x, (0 : M₂)) ⊗ₜ[K]
          ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g (1 : K) • y) := by
  have hx' : (x, (0 : M₂)) ∈ weightSpace K G (M₁ × M₂) g :=
    mem_weightSpace_prod_iff.mpr ⟨hx, Submodule.zero_mem _⟩
  have hgy' : ((0 : M₁), MonoidAlgebra.single g (1 : K) • y) ∈
      weightSpace K G (M₁ × M₂) (g * h * g⁻¹) :=
    mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _,
      by simpa [conjAct_apply] using ydAct_mem_weightSpace g h hy⟩
  rw [ydAdOne_def, map_sub, ydLeftDiff_ι_mul_ι_of_mem_weightSpace hx',
    ydLeftDiff_ι_mul_ι_of_mem_weightSpace hgy']
  simp only [Prod.smul_mk, smul_zero]
  abel

private theorem yd_tmul_sub (v : M₁ × M₂) (a b : YDNicholsAlgebra K G (M₁ × M₂)) :
    v ⊗ₜ[K] (a - b) = v ⊗ₜ[K] a - v ⊗ₜ[K] b := by
  apply eq_sub_of_add_eq
  rw [← TensorProduct.tmul_add, sub_add_cancel]

/-- Exact four-term left braided differential of `ydAdTwo g₁ g₂ x₁ x₂ y`. -/
theorem ydLeftDiff_ydAdTwo {g₁ g₂ h : G} {x₁ x₂ : M₁} {y : M₂}
    (hx₁ : x₁ ∈ weightSpace K G M₁ g₁) (hx₂ : x₂ ∈ weightSpace K G M₁ g₂)
    (hy : y ∈ weightSpace K G M₂ h) :
    ydLeftDiff K G (M₁ × M₂) (ydAdTwo K G g₁ g₂ x₁ x₂ y) =
      (x₁, (0 : M₂)) ⊗ₜ[K] ydAdOne K G g₂ x₂ y +
        (MonoidAlgebra.single g₁ (1 : K) • x₂, (0 : M₂)) ⊗ₜ[K] ydAdOne K G g₁ x₁ y -
        (MonoidAlgebra.single (g₁ * g₂ * h * g₂⁻¹) (1 : K) • x₂, (0 : M₂)) ⊗ₜ[K]
          ydAdOne K G g₁ x₁ (MonoidAlgebra.single g₂ (1 : K) • y) -
        (MonoidAlgebra.single (g₁ * g₂ * h * g₁⁻¹) (1 : K) • x₁, (0 : M₂)) ⊗ₜ[K]
          (MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y) := by
  have hx₁' : (x₁, (0 : M₂)) ∈ weightSpace K G (M₁ × M₂) g₁ :=
    mem_weightSpace_prod_iff.mpr ⟨hx₁, Submodule.zero_mem _⟩
  have hgx₂' : (MonoidAlgebra.single g₁ (1 : K) • x₂, (0 : M₂)) ∈
      weightSpace K G (M₁ × M₂) (g₁ * g₂ * g₁⁻¹) :=
    mem_weightSpace_prod_iff.mpr ⟨by simpa [conjAct_apply] using ydAct_mem_weightSpace g₁ g₂ hx₂,
      Submodule.zero_mem _⟩
  have hgy₁' : ((0 : M₁), MonoidAlgebra.single g₁ (1 : K) • y) ∈
      weightSpace K G (M₁ × M₂) (g₁ * h * g₁⁻¹) :=
    mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _,
      by simpa [conjAct_apply] using ydAct_mem_weightSpace g₁ h hy⟩
  have hgy₁₂' : ((0 : M₁), MonoidAlgebra.single (g₁ * g₂) (1 : K) • y) ∈
      weightSpace K G (M₁ × M₂) (g₁ * g₂ * h * g₂⁻¹ * g₁⁻¹) := by
    refine mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, ?_⟩
    have hmem := ydAct_mem_weightSpace (g₁ * g₂) h hy
    simpa [conjAct_apply, mul_inv_rev, mul_assoc] using hmem
  have h1 : ydLeftDiff K G (M₁ × M₂) (ydι K G (M₁ × M₂) (x₁, 0) * ydAdOne K G g₂ x₂ y) =
      (x₁, (0 : M₂)) ⊗ₜ[K] ydAdOne K G g₂ x₂ y +
        (MonoidAlgebra.single g₁ (1 : K) • x₂, (0 : M₂)) ⊗ₜ[K]
          (ydι K G (M₁ × M₂) (x₁, 0) * ydι K G (M₁ × M₂) (0, y)) -
        (MonoidAlgebra.single (g₁ * g₂ * h * g₂⁻¹) (1 : K) • x₂, (0 : M₂)) ⊗ₜ[K]
          (ydι K G (M₁ × M₂) (x₁, 0) *
            ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g₂ (1 : K) • y)) := by
    rw [ydLeftDiff_ι_mul_of_mem_weightSpace hx₁', ydLeftDiff_ydAdOne hx₂ hy, map_sub,
      TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp only [LinearEquiv.coe_coe, ydActEquiv_apply, ydMulLeft_apply,
      Prod.smul_mk, smul_zero, single_one_mul_smul, mul_assoc, add_sub_assoc]
  have h2 : ydLeftDiff K G (M₁ × M₂)
      ((MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y) * ydι K G (M₁ × M₂) (x₁, 0)) =
      (MonoidAlgebra.single g₁ (1 : K) • x₂, (0 : M₂)) ⊗ₜ[K]
        (ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g₁ (1 : K) • y) *
          ydι K G (M₁ × M₂) (x₁, 0)) -
      (MonoidAlgebra.single (g₁ * g₂ * h * g₂⁻¹) (1 : K) • x₂, (0 : M₂)) ⊗ₜ[K]
        (ydι K G (M₁ × M₂) (0, MonoidAlgebra.single (g₁ * g₂) (1 : K) • y) *
          ydι K G (M₁ × M₂) (x₁, 0)) +
      (MonoidAlgebra.single (g₁ * g₂ * h * g₁⁻¹) (1 : K) • x₁, (0 : M₂)) ⊗ₜ[K]
        (MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y) := by
    have hsmul : MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y =
        ydι K G (M₁ × M₂) (MonoidAlgebra.single g₁ (1 : K) • x₂, 0) *
          ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g₁ (1 : K) • y) -
        ydι K G (M₁ × M₂) (0, MonoidAlgebra.single (g₁ * g₂) (1 : K) • y) *
          ydι K G (M₁ × M₂) (MonoidAlgebra.single g₁ (1 : K) • x₂, 0) := by
      rw [ydAdOne_single_one_smul, ydAdOne_def, single_one_mul_smul, inv_mul_cancel_right]
    rw [hsmul, sub_mul, map_sub, ydLeftDiff_ι_mul_ι_mul_ι hgx₂' hgy₁',
      ydLeftDiff_ι_mul_ι_mul_ι hgy₁₂' hgx₂']
    have heq1 : (g₁ * g₂ * g₁⁻¹) * g₁ = g₁ * g₂ := by group
    have heq2 : (g₁ * g₂ * g₁⁻¹) * (g₁ * h * g₁⁻¹) = g₁ * g₂ * h * g₁⁻¹ := by group
    have heq3 : (g₁ * g₂ * h * g₂⁻¹ * g₁⁻¹) * g₁ = g₁ * g₂ * h * g₂⁻¹ := by group
    have heq4 : (g₁ * g₂ * h * g₂⁻¹ * g₁⁻¹) * (g₁ * g₂ * g₁⁻¹) = g₁ * g₂ * h * g₁⁻¹ := by group
    simp only [Prod.smul_mk, smul_zero, single_one_mul_smul, heq1, heq2, heq3, heq4, yd_tmul_sub]
    abel
  rw [ydAdTwo_def, map_sub, h1, h2]
  simp only [ydAdOne_def, single_one_mul_smul, yd_tmul_sub]
  abel

end BraidedAdjoints

/-! ### 4. Linear Extraction Helpers and Transposition Bound (`m ≥ 2`) -/

section TranspositionBound

private theorem exists_dual_eq_one {K V : Type*} [Field K] [AddCommMonoid V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ φ : Module.Dual K V, φ v = 1 := by
  let _ := Module.addCommMonoidToAddCommGroup K (M := V)
  let f : K →ₗ[K] V := LinearMap.toSpanSingleton K V v
  have hf : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro r hr
    simp only [f, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_zero] at hr
    exact hr.resolve_right hv
  obtain ⟨φ, hφ⟩ := f.exists_leftInverse_of_injective hf
  exact ⟨φ, by simpa [f] using LinearMap.congr_fun hφ 1⟩

private theorem tmul_ne_zero_of_ne_zero {K V W : Type*} [Field K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[K] w ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one (K := K) hv
  obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) hw
  intro h0
  let F : V ⊗[K] W →ₗ[K] K := (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ ψ
  have h1 : F (v ⊗ₜ[K] w) = 1 := by simp [F, hφ, hψ]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

private theorem exists_smul_eq_of_tmul_eq_tmul {K V W : Type*} [Field K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    {v₁ v₂ : V} {w₁ w₂ : W} (hv₁ : v₁ ≠ 0) (heq : v₁ ⊗ₜ[K] w₁ = v₂ ⊗ₜ[K] w₂) :
    ∃ c : K, w₁ = c • w₂ := by
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one (K := K) hv₁
  let F : V ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ φ.rTensor W
  have h := congr_arg F heq
  simp only [F, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, hφ, one_smul] at h
  exact ⟨φ v₂, h⟩

private theorem perm_comm_of_le_two {α : Type*} (h2 : ∀ x y z : α, x = y ∨ x = z ∨ y = z)
    (p q : Equiv.Perm α) : p * q = q * p := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hpx : p x = x
  · by_cases hqx : q x = x
    · rw [hpx, hqx, hpx]
    · have hpqx : p (q x) = q x := by
        rcases h2 x (q x) (p (q x)) with h | h | h
        · exact absurd h.symm hqx
        · exact absurd (p.injective (hpx.trans h).symm) hqx
        · exact h.symm
      rw [hpqx, hpx]
  · by_cases hqx : q x = x
    · have hqpx : q (p x) = p x := by
        rcases h2 x (p x) (q (p x)) with h | h | h
        · exact absurd h.symm hpx
        · exact absurd (q.injective (hqx.trans h).symm) hpx
        · exact h.symm
      rw [hqx, hqpx]
    · have hpq : p x = q x := by
        rcases h2 x (p x) (q x) with h | h | h
        · exact absurd h.symm hpx
        · exact absurd h.symm hqx
        · exact h
      have hpp : p (p x) = x := by
        rcases h2 x (p x) (p (p x)) with h | h | h
        · exact absurd h.symm hpx
        · exact h.symm
        · exact absurd (p.injective h.symm) hpx
      have hqq : q (q x) = x := by
        rcases h2 x (q x) (q (q x)) with h | h | h
        · exact absurd h.symm hqx
        · exact h.symm
        · exact absurd (q.injective h.symm) hqx
      rw [← hpq, hpp, hpq, hqq]

private theorem isMulCommutative_of_conj_perm_le_two {G : Type*} [Group G] [IsSimpleGroup G]
    (S : Set G) (h2 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x = y ∨ x = z ∨ y = z)
    (hstab : ∀ (g : G) {s : G}, s ∈ S → g * s * g⁻¹ ∈ S)
    (hnontriv : ∃ (g : G), ∃ s ∈ S, g * s * g⁻¹ ≠ s) : IsMulCommutative G := by
  let φ : G →* Equiv.Perm S :=
    { toFun := fun g ↦
        { toFun := fun s ↦ ⟨g * s.1 * g⁻¹, hstab g s.2⟩
          invFun := fun s ↦ ⟨g⁻¹ * s.1 * g, by simpa using hstab g⁻¹ s.2⟩
          left_inv := fun s ↦ Subtype.ext (by group)
          right_inv := fun s ↦ Subtype.ext (by group) }
      map_one' := by ext s; simp
      map_mul' := fun a b ↦ by ext s; simp [mul_assoc] }
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    rcases hnontriv with ⟨g, s, hs, hne⟩
    have hg : φ g = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)
    have hs' := congr_arg (fun p : Equiv.Perm S ↦ (p ⟨s, hs⟩).1) hg
    exact hne hs'
  have hker_bot : φ.ker = ⊥ :=
    (φ.normal_ker).eq_bot_or_eq_top.resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  refine ⟨⟨fun a b ↦ hinj ?_⟩⟩
  rw [map_mul, map_mul]
  exact perm_comm_of_le_two (fun x y z ↦ by
    rcases h2 x.1 x.2 y.1 y.2 z.1 z.2 with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))) (φ a) (φ b)

private theorem center_eq_bot_of_isSimpleGroup {G : Type*} [Group G] [IsSimpleGroup G]
    (hnonab : ¬ IsMulCommutative G) : Subgroup.center G = ⊥ := by
  have hnorm : (Subgroup.center G).Normal := inferInstance
  refine hnorm.eq_bot_or_eq_top.resolve_right fun htop ↦ hnonab ?_
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have ha : a ∈ Subgroup.center G := htop ▸ Subgroup.mem_top a
  exact (Subgroup.mem_center_iff.mp ha b).symm

private theorem proj_ydLeftDiff_ydAdOne {K G M₁ M₂ : Type*} [Field K] [Group G]
    [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
    [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
    [YetterDrinfeldModule K G M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
    [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
    [YetterDrinfeldModule K G M₂]
    {g h : G} {x : M₁} {y : M₂} (hx : x ∈ weightSpace K G M₁ g) (hy : y ∈ weightSpace K G M₂ h)
    (hnc : g * h * g⁻¹ ≠ h) :
    ((weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) h).lTensor (M₁ × M₂))
      (ydLeftDiff K G (M₁ × M₂) (ydAdOne K G g x y)) =
        (x, (0 : M₂)) ⊗ₜ[K] ydι K G (M₁ × M₂) (0, y) := by
  have hy' : ((0 : M₁), y) ∈ weightSpace K G (M₁ × M₂) h :=
    mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, hy⟩
  have hgy' : ((0 : M₁), MonoidAlgebra.single g (1 : K) • y) ∈
      weightSpace K G (M₁ × M₂) (g * h * g⁻¹) :=
    mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _,
      by simpa [conjAct_apply] using ydAct_mem_weightSpace g h hy⟩
  rw [ydLeftDiff_ydAdOne hx hy, map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    weightProj_of_mem (ydι_mem_weightSpace hy'),
    weightProj_of_mem_of_ne hnc.symm (ydι_mem_weightSpace hgy'),
    TensorProduct.tmul_zero, sub_zero]

/-- If `x ∈ (M₁)_g`, `y ∈ (M₂)_h` are nonzero and `g h ≠ h g`, then `ydAdOne g x y ≠ 0`. -/
theorem ydAdOne_ne_zero_of_not_comm {K G M₁ M₂ : Type*} [Field K] [Group G]
    [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
    [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
    [YetterDrinfeldModule K G M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
    [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
    [YetterDrinfeldModule K G M₂]
    {g h : G} {x : M₁} {y : M₂} (hx : x ∈ weightSpace K G M₁ g) (hy : y ∈ weightSpace K G M₂ h)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hnc : g * h ≠ h * g) :
    ydAdOne K G g x y ≠ 0 := by
  have hconj : g * h * g⁻¹ ≠ h := fun hc ↦ hnc (by simpa [mul_assoc] using congr_arg (· * g) hc)
  intro h0
  have hp := proj_ydLeftDiff_ydAdOne hx hy hconj
  rw [h0, map_zero, map_zero] at hp
  have hx0' : (x, (0 : M₂)) ≠ 0 := fun h' ↦ hx0 (congr_arg Prod.fst h')
  have hy0' : ydι K G (M₁ × M₂) (0, y) ≠ 0 := fun h' ↦ hy0 <| congr_arg Prod.snd <|
    ydι_injective (K := K) (G := G) (V := M₁ × M₂) (h'.trans (map_zero _).symm)
  exact tmul_ne_zero_of_ne_zero hx0' hy0' hp.symm

private theorem adTwo_zero_dichotomy {K G M₁ M₂ : Type*} [Field K] [Group G]
    [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
    [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
    [YetterDrinfeldModule K G M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
    [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
    [YetterDrinfeldModule K G M₂]
    {g₁ g₂ h : G} {x₁ x₂ : M₁} {y : M₂}
    (hx₁ : x₁ ∈ weightSpace K G M₁ g₁) (hx₂ : x₂ ∈ weightSpace K G M₁ g₂)
    (hy : y ∈ weightSpace K G M₂ h) (hx₁0 : x₁ ≠ 0) (hx₂0 : x₂ ≠ 0) (hy0 : y ≠ 0)
    (hne : g₁ ≠ g₂) (hnc₂ : g₂ * h ≠ h * g₂)
    (hzero : ydAdTwo K G g₁ g₂ x₁ x₂ y = 0) :
    g₁⁻¹ * h * g₁ = g₂ * h * g₂⁻¹ ∨ (g₁ * h = h * g₁ ∧ g₁ * g₂ = g₂ * g₁) := by
  have hconj₂ : g₂ * h * g₂⁻¹ ≠ h := fun hc ↦
    hnc₂ (by simpa [mul_assoc] using congr_arg (· * g₂) hc)
  have hproj_ad1_ne : ((weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) h).lTensor (M₁ × M₂))
      (ydLeftDiff K G (M₁ × M₂) (ydAdOne K G g₂ x₂ y)) ≠ 0 := by
    rw [proj_ydLeftDiff_ydAdOne hx₂ hy hconj₂]
    have hx₂' : (x₂, (0 : M₂)) ≠ 0 := fun h' ↦ hx₂0 (congr_arg Prod.fst h')
    have hy' : ydι K G (M₁ × M₂) (0, y) ≠ 0 := fun h' ↦ hy0 <| congr_arg Prod.snd <|
      ydι_injective (K := K) (G := G) (V := M₁ × M₂) (h'.trans (map_zero _).symm)
    exact tmul_ne_zero_of_ne_zero hx₂' hy'
  have hw1 : ydAdOne K G g₂ x₂ y ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₂ * h) :=
    ydAdOne_mem_weightSpace hx₂ hy
  have hw2 : ydAdOne K G g₁ x₁ y ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₁ * h) :=
    ydAdOne_mem_weightSpace hx₁ hy
  have hw3 : ydAdOne K G g₁ x₁ (MonoidAlgebra.single g₂ (1 : K) • y) ∈
      weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₁ * (g₂ * h * g₂⁻¹)) :=
    ydAdOne_mem_weightSpace hx₁ (by simpa [conjAct_apply] using ydAct_mem_weightSpace g₂ h hy)
  have hw4 : MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y ∈
      weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₁ * (g₂ * h) * g₁⁻¹) := by
    have h4 := ydAct_mem_weightSpace g₁ (g₂ * h) hw1
    rwa [conjAct_apply] at h4
  have h12 : g₁ * h ≠ g₂ * h := fun hc ↦ hne (mul_right_cancel hc)
  have hdiff0 := congr_arg
    ((weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₂ * h)).lTensor (M₁ × M₂))
    (by rw [← ydLeftDiff_ydAdTwo hx₁ hx₂ hy, hzero, map_zero] :
      (x₁, (0 : M₂)) ⊗ₜ[K] ydAdOne K G g₂ x₂ y +
        (MonoidAlgebra.single g₁ (1 : K) • x₂, (0 : M₂)) ⊗ₜ[K] ydAdOne K G g₁ x₁ y -
        (MonoidAlgebra.single (g₁ * g₂ * h * g₂⁻¹) (1 : K) • x₂, (0 : M₂)) ⊗ₜ[K]
          ydAdOne K G g₁ x₁ (MonoidAlgebra.single g₂ (1 : K) • y) -
        (MonoidAlgebra.single (g₁ * g₂ * h * g₁⁻¹) (1 : K) • x₁, (0 : M₂)) ⊗ₜ[K]
          (MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y) = 0)
  simp only [map_sub, map_add, map_zero, LinearMap.lTensor_tmul] at hdiff0
  rw [weightProj_of_mem hw1, weightProj_of_mem_of_ne h12.symm hw2, TensorProduct.tmul_zero,
    add_zero] at hdiff0
  by_cases h3 : g₁ * (g₂ * h * g₂⁻¹) = g₂ * h
  · have h4 : g₁ * (g₂ * h) * g₁⁻¹ ≠ g₂ * h := by
      intro h4eq
      have : g₁ * g₂ * h * g₂⁻¹ = g₁ * g₂ * h * g₁⁻¹ := by
        calc g₁ * g₂ * h * g₂⁻¹ = g₁ * (g₂ * h * g₂⁻¹) := by group
          _ = g₂ * h := h3
          _ = g₁ * (g₂ * h) * g₁⁻¹ := h4eq.symm
          _ = g₁ * g₂ * h * g₁⁻¹ := by group
      exact hne (inv_injective (mul_left_cancel this)).symm
    have hw3' : ydAdOne K G g₁ x₁ (MonoidAlgebra.single g₂ (1 : K) • y) ∈
        weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₂ * h) := h3 ▸ hw3
    rw [weightProj_of_mem hw3', weightProj_of_mem_of_ne h4.symm hw4,
      TensorProduct.tmul_zero, sub_zero, sub_eq_zero] at hdiff0
    obtain ⟨c, hc⟩ := exists_smul_eq_of_tmul_eq_tmul (fun h' ↦ hx₁0 (congr_arg Prod.fst h')) hdiff0
    left
    by_contra hneq
    have hconj12 : g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹ ≠ h := fun heq ↦ hneq (by
      have := congr_arg (g₁⁻¹ * · * g₁) heq; simpa [mul_assoc] using this.symm)
    have hgy₂ : MonoidAlgebra.single g₂ (1 : K) • y ∈ weightSpace K G M₂ (g₂ * h * g₂⁻¹) := by
      simpa [conjAct_apply] using ydAct_mem_weightSpace g₂ h hy
    have hrhs0 : ((weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) h).lTensor (M₁ × M₂))
        (ydLeftDiff K G (M₁ × M₂)
          (ydAdOne K G g₁ x₁ (MonoidAlgebra.single g₂ (1 : K) • y))) = 0 := by
      rw [ydLeftDiff_ydAdOne hx₁ hgy₂, map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      have ha : ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g₂ (1 : K) • y) ∈
          weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₂ * h * g₂⁻¹) :=
        ydι_mem_weightSpace (mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, hgy₂⟩)
      have hb : ydι K G (M₁ × M₂)
            (0, MonoidAlgebra.single g₁ (1 : K) • MonoidAlgebra.single g₂ (1 : K) • y) ∈
          weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹) :=
        ydι_mem_weightSpace (mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _,
          by simpa [conjAct_apply] using ydAct_mem_weightSpace g₁ (g₂ * h * g₂⁻¹) hgy₂⟩)
      rw [weightProj_of_mem_of_ne hconj₂.symm ha, weightProj_of_mem_of_ne hconj12.symm hb,
        TensorProduct.tmul_zero, TensorProduct.tmul_zero, sub_self]
    apply hproj_ad1_ne
    rw [hc, map_smul, map_smul, hrhs0, smul_zero]
  · by_cases h4 : g₁ * (g₂ * h) * g₁⁻¹ = g₂ * h
    · have hw4' : MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y ∈
          weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₂ * h) := h4 ▸ hw4
      rw [weightProj_of_mem_of_ne (Ne.symm h3) hw3, weightProj_of_mem hw4',
        TensorProduct.tmul_zero, sub_zero, sub_eq_zero] at hdiff0
      obtain ⟨c, hc⟩ :=
        exists_smul_eq_of_tmul_eq_tmul (fun h' ↦ hx₁0 (congr_arg Prod.fst h')) hdiff0
      by_cases hcomm1 : g₁ * h = h * g₁
      · right
        refine ⟨hcomm1, ?_⟩
        have h4' : g₁ * g₂ * h = g₂ * h * g₁ := by
          simpa [mul_assoc] using congr_arg (· * g₁) h4
        have h4'' : g₁ * g₂ * h = g₂ * g₁ * h := by
          calc g₁ * g₂ * h = g₂ * h * g₁ := h4'
            _ = g₂ * (h * g₁) := by group
            _ = g₂ * (g₁ * h) := by rw [hcomm1]
            _ = g₂ * g₁ * h := by group
        exact mul_right_cancel h4''
      · left
        have hconj1 : g₁ * h * g₁⁻¹ ≠ h := fun heq ↦ hcomm1 (by
          simpa [mul_assoc] using congr_arg (· * g₁) heq)
        by_contra hneq
        have hconj12 : g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹ ≠ h := fun heq ↦ hneq (by
          have := congr_arg (g₁⁻¹ * · * g₁) heq; simpa [mul_assoc] using this.symm)
        have hrhs0 : ((weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) h).lTensor (M₁ × M₂))
            (ydLeftDiff K G (M₁ × M₂)
              (MonoidAlgebra.single g₁ (1 : K) • ydAdOne K G g₂ x₂ y)) = 0 := by
          rw [ydLeftDiff_single_one_smul, ydLeftDiff_ydAdOne hx₂ hy, map_sub,
            TensorProduct.map_tmul, TensorProduct.map_tmul, map_sub,
            LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
          simp only [LinearEquiv.coe_coe, ydActEquiv_apply]
          have ha0 : ydι K G (M₁ × M₂) (0, y) ∈
              weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) h :=
            ydι_mem_weightSpace (mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, hy⟩)
          have ha : MonoidAlgebra.single g₁ (1 : K) • ydι K G (M₁ × M₂) (0, y) ∈
              weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₁ * h * g₁⁻¹) := by
            have h' := ydAct_mem_weightSpace g₁ h ha0
            have hconj : conjAct g₁ h = g₁ * h * g₁⁻¹ := conjAct_apply g₁ h
            rwa [hconj] at h'
          have hgy₂ : MonoidAlgebra.single g₂ (1 : K) • y ∈
              weightSpace K G M₂ (g₂ * h * g₂⁻¹) := by
            simpa [conjAct_apply] using ydAct_mem_weightSpace g₂ h hy
          have hb0 : ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g₂ (1 : K) • y) ∈
              weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₂ * h * g₂⁻¹) :=
            ydι_mem_weightSpace (mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, hgy₂⟩)
          have hb : MonoidAlgebra.single g₁ (1 : K) •
                ydι K G (M₁ × M₂) (0, MonoidAlgebra.single g₂ (1 : K) • y) ∈
              weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹) := by
            have h' := ydAct_mem_weightSpace g₁ (g₂ * h * g₂⁻¹) hb0
            have hconj : conjAct g₁ (g₂ * h * g₂⁻¹) = g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹ :=
              conjAct_apply g₁ (g₂ * h * g₂⁻¹)
            rwa [hconj] at h'
          rw [weightProj_of_mem_of_ne hconj1.symm ha, weightProj_of_mem_of_ne hconj12.symm hb,
            TensorProduct.tmul_zero, TensorProduct.tmul_zero, sub_self]
        apply hproj_ad1_ne
        rw [hc, map_smul, map_smul, hrhs0, smul_zero]
    · rw [weightProj_of_mem_of_ne (Ne.symm h3) hw3, weightProj_of_mem_of_ne (Ne.symm h4) hw4,
        TensorProduct.tmul_zero, TensorProduct.tmul_zero, sub_zero, sub_zero] at hdiff0
      exact absurd hdiff0 (tmul_ne_zero_of_ne_zero (fun h' ↦ hx₁0 (congr_arg Prod.fst h'))
        (ydAdOne_ne_zero_of_not_comm hx₂ hy hx₂0 hy0 hnc₂))

/-- Transposition bound (`m ≥ 2`): if `G` is a nonabelian simple group and `M₁, M₂` are nontrivial
Yetter–Drinfeld modules over a characteristic-zero field `K` with `Module.Finite K ℬ(M₁ × M₂)`,
then some iterated braided adjoint `ydAdTwo g₁ g₂ x₁ x₂ y` is nonzero. -/
theorem exists_ydAdTwo_ne_zero {K G M₁ M₂ : Type*} [Field K] [CharZero K]
    [Group G] [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G)
    [AddCommGroup M₁] [Module K M₁] [Nontrivial M₁] [Module (MonoidAlgebra K G) M₁]
    [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
    [YetterDrinfeldModule K G M₁]
    [AddCommGroup M₂] [Module K M₂] [Nontrivial M₂] [Module (MonoidAlgebra K G) M₂]
    [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
    [YetterDrinfeldModule K G M₂]
    (hfin : Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))) :
    ∃ (g₁ g₂ h : G) (x₁ x₂ : M₁) (y : M₂),
      x₁ ∈ weightSpace K G M₁ g₁ ∧ x₂ ∈ weightSpace K G M₁ g₂ ∧ y ∈ weightSpace K G M₂ h ∧
      ydAdTwo K G g₁ g₂ x₁ x₂ y ≠ 0 := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G M₁
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G M₂
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
  have hfin₁ : Module.Finite K (YDNicholsAlgebra K G M₁) := by
    have _ : Module.Finite K (BraidedNicholsAlgebra K (M₁ × M₂)) := hfin
    have hinl : IsBraidedLinearMap K (LinearMap.inl K M₁ M₂) :=
      isBraidedLinearMap_of_ydHom (LinearMap.inl K M₁ M₂)
        (fun g x ↦ by simp [Prod.smul_mk])
        (fun g x hx ↦ mem_weightSpace_prod_iff.mpr ⟨hx, Submodule.zero_mem _⟩)
    exact finite_of_injective_braided hinl (fun _ _ h ↦ congr_arg Prod.fst h)
  have hfin₂ : Module.Finite K (YDNicholsAlgebra K G M₂) := by
    have _ : Module.Finite K (BraidedNicholsAlgebra K (M₁ × M₂)) := hfin
    have hinr : IsBraidedLinearMap K (LinearMap.inr K M₁ M₂) :=
      isBraidedLinearMap_of_ydHom (LinearMap.inr K M₁ M₂)
        (fun g y ↦ by simp [Prod.smul_mk])
        (fun g y hy ↦ mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, hy⟩)
    exact finite_of_injective_braided hinr (fun _ _ h ↦ congr_arg Prod.snd h)
  have h1_not₁ : (1 : G) ∉ ydSupport K G M₁ := one_notMem_ydSupport_of_finite_nichols hfin₁
  have hgen₁ : Subgroup.closure (ydSupport K G M₁) = ⊤ :=
    hasGeneratingYDSupport_of_isSimpleGroup_of_finite_nichols hfin₁
  have hcenter : Subgroup.center G = ⊥ := center_eq_bot_of_isSimpleGroup hnonab
  obtain ⟨h, hh_sup, hh1⟩ := exists_ne_one_mem_ydSupport_of_finite_nichols hfin₂
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh_sup
  by_contra hcontra
  have hall : ∀ (g₁ g₂ : G) (x₁ x₂ : M₁),
      x₁ ∈ weightSpace K G M₁ g₁ → x₂ ∈ weightSpace K G M₁ g₂ →
      ydAdTwo K G g₁ g₂ x₁ x₂ y = 0 := by
    intro g₁ g₂ x₁ x₂ hx₁ hx₂
    by_contra hne0
    exact hcontra ⟨g₁, g₂, h, x₁, x₂, y, hx₁, hx₂, hy, hne0⟩
  let X₁ : Set G := ydSupport K G M₁
  let C : Set G := {g ∈ X₁ | g * h ≠ h * g}
  let D : Set G := {g ∈ X₁ | g * h = h * g}
  have hDC_comm : ∀ d ∈ D, ∀ c ∈ C, d * c = c * d := by
    intro d hd c hc
    obtain ⟨xd, hxd, hxd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd.1
    obtain ⟨xc, hxc, hxc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc.1
    have hne_dc : d ≠ c := fun h' ↦ hc.2 (h' ▸ hd.2)
    rcases adTwo_zero_dichotomy hxd hxc hy hxd0 hxc0 hy0 hne_dc hc.2
        (hall d c xd xc hxd hxc) with hconj | ⟨_, hcomm⟩
    · exfalso
      apply hc.2
      have hd' : d⁻¹ * h * d = h := by
        have := congr_arg (d⁻¹ * ·) hd.2.symm
        simpa [mul_assoc] using this
      have hc' : c * h * c⁻¹ = h := hconj.symm.trans hd'
      simpa [mul_assoc] using congr_arg (· * c) hc'
    · exact hcomm
  have hC_ne : C.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hh_cent : h ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ Subgroup.closure X₁ := hgen₁ ▸ Subgroup.mem_top g
      refine Subgroup.closure_induction (fun a ha ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by calc a * b * h = a * (b * h) := by group
          _ = a * (h * b) := by rw [hb]
          _ = (a * h) * b := by group
          _ = (h * a) * b := by rw [ha]
          _ = h * (a * b) := by group)
        (fun a _ ha ↦ by
          have := congr_arg (fun z ↦ a⁻¹ * z * a⁻¹) ha.symm
          simpa [mul_assoc] using this) hg
      by_contra hne
      have : a ∈ C := ⟨ha, hne⟩
      rw [hemp] at this
      exact this
    rw [hcenter, Subgroup.mem_bot] at hh_cent
    exact hh1 hh_cent
  have hC_norm : (Subgroup.closure C).Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    have hg : g ∈ Subgroup.closure X₁ := hgen₁ ▸ Subgroup.mem_top g
    have hstep : ∀ a ∈ X₁, ∀ z ∈ Subgroup.closure C,
        a * z * a⁻¹ ∈ Subgroup.closure C ∧ a⁻¹ * z * a ∈ Subgroup.closure C := by
      intro a ha z hz
      by_cases hca : a * h = h * a
      · have hda : a ∈ D := ⟨ha, hca⟩
        have hcomm_z : a * z = z * a := Subgroup.closure_induction
          (fun c hc ↦ hDC_comm a hda c hc) (by simp)
          (fun u v _ _ hu hv ↦ by calc a * (u * v) = (a * u) * v := by group
            _ = (u * a) * v := by rw [hu]
            _ = u * (a * v) := by group
            _ = u * (v * a) := by rw [hv]
            _ = u * v * a := by group)
          (fun u _ hu ↦ by
            have := congr_arg (fun t ↦ u⁻¹ * t * u⁻¹) hu.symm
            simpa [mul_assoc] using this) hz
        have hinv_z : a⁻¹ * z * a = z := by
          have h' := congr_arg (a⁻¹ * ·) hcomm_z.symm
          simpa [mul_assoc] using h'
        exact ⟨by rw [hcomm_z, mul_inv_cancel_right]; exact hz, by rw [hinv_z]; exact hz⟩
      · have hca' : a ∈ Subgroup.closure C := Subgroup.subset_closure ⟨ha, hca⟩
        exact ⟨mul_mem (mul_mem hca' hz) (inv_mem hca'),
          mul_mem (mul_mem (inv_mem hca') hz) hca'⟩
    have hboth : (∀ x ∈ Subgroup.closure C, g * x * g⁻¹ ∈ Subgroup.closure C) ∧
        (∀ x ∈ Subgroup.closure C, g⁻¹ * x * g ∈ Subgroup.closure C) :=
      Subgroup.closure_induction
        (fun a ha ↦ ⟨fun z hz ↦ (hstep a ha z hz).1, fun z hz ↦ (hstep a ha z hz).2⟩)
        ⟨fun z hz ↦ by simpa using hz, fun z hz ↦ by simpa using hz⟩
        (fun a b _ _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
          ⟨fun z hz ↦ by
              have : a * b * z * (a * b)⁻¹ = a * (b * z * b⁻¹) * a⁻¹ := by group
              rw [this]; exact ha1 _ (hb1 z hz),
           fun z hz ↦ by
              have : (a * b)⁻¹ * z * (a * b) = b⁻¹ * (a⁻¹ * z * a) * b := by group
              rw [this]; exact hb2 _ (ha2 z hz)⟩)
        (fun a _ ⟨ha1, ha2⟩ ↦ ⟨by simpa using ha2, by simpa using ha1⟩) hg
    exact hboth.1 x hx
  have hC_top : Subgroup.closure C = ⊤ := by
    refine hC_norm.eq_bot_or_eq_top.resolve_left fun hbot ↦ ?_
    obtain ⟨c, hc⟩ := hC_ne
    have hc1 : c = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure hc)
    exact h1_not₁ (hc1 ▸ hc.1)
  have hD_empty : ∀ g ∈ X₁, g * h ≠ h * g := by
    intro d hd hcomm
    have hdD : d ∈ D := ⟨hd, hcomm⟩
    have hd_cent : d ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ Subgroup.closure C := hC_top ▸ Subgroup.mem_top g
      have hdg : d * g = g * d := Subgroup.closure_induction (fun c hc ↦ hDC_comm d hdD c hc)
        (by simp)
        (fun u v _ _ hu hv ↦ by calc d * (u * v) = (d * u) * v := by group
          _ = (u * d) * v := by rw [hu]
          _ = u * (d * v) := by group
          _ = u * (v * d) := by rw [hv]
          _ = u * v * d := by group)
        (fun u _ hu ↦ by
          have := congr_arg (fun t ↦ u⁻¹ * t * u⁻¹) hu.symm
          simpa [mul_assoc] using this) hg
      exact hdg.symm
    rw [hcenter, Subgroup.mem_bot] at hd_cent
    exact h1_not₁ (hd_cent ▸ hd)
  have hpair : ∀ g₁ ∈ X₁, ∀ g₂ ∈ X₁, g₁ ≠ g₂ → g₁⁻¹ * h * g₁ = g₂ * h * g₂⁻¹ := by
    intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨x₁, hx₁, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg₁
    obtain ⟨x₂, hx₂, hx₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg₂
    rcases adTwo_zero_dichotomy hx₁ hx₂ hy hx₁0 hx₂0 hy0 hne (hD_empty g₂ hg₂)
        (hall g₁ g₂ x₁ x₂ hx₁ hx₂) with hconj | ⟨hcomm, _⟩
    · exact hconj
    · exact absurd hcomm (hD_empty g₁ hg₁)
  have hthree : ∃ a ∈ X₁, ∃ b ∈ X₁, ∃ c ∈ X₁, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    by_contra hle2
    have h2 : ∀ x ∈ X₁, ∀ y ∈ X₁, ∀ z ∈ X₁, x = y ∨ x = z ∨ y = z := by
      intro x hx y hy z hz
      by_contra hnot
      exact hle2 ⟨x, hx, y, hy, z, hz, fun hxy ↦ hnot (Or.inl hxy),
        fun hxz ↦ hnot (Or.inr (Or.inl hxz)), fun hyz ↦ hnot (Or.inr (Or.inr hyz))⟩
    obtain ⟨a, ha⟩ := hC_ne
    have hna : a ∉ Subgroup.center G := fun hc ↦ by
      rw [hcenter, Subgroup.mem_bot] at hc; exact h1_not₁ (hc ▸ ha.1)
    have hex_nc : ∃ g : G, g * a * g⁻¹ ≠ a := by
      by_contra hallc
      apply hna
      rw [Subgroup.mem_center_iff]
      intro g
      have hga : g * a * g⁻¹ = a := by
        by_contra hne; exact hallc ⟨g, hne⟩
      simpa [mul_assoc] using congr_arg (· * g) hga
    obtain ⟨g, hg⟩ := hex_nc
    exact hnonab (isMulCommutative_of_conj_perm_le_two X₁ h2
      (fun g _ hx ↦ by simpa [X₁, conjAct_apply] using conjAct_mem_ydSupport g hx)
      ⟨g, a, ha.1, hg⟩)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hthree
  let h' : G := a * h * a⁻¹
  have hh'_ne : h' ≠ h := fun heq ↦
    hD_empty a ha (by simpa [h', mul_assoc] using congr_arg (· * a) heq)
  have hgen_swap : ∀ g ∈ X₁, g * h * g⁻¹ = h' ∧ g * h' * g⁻¹ = h := by
    have h_a_inv : a⁻¹ * h * a = h' := by
      calc a⁻¹ * h * a = b * h * b⁻¹ := hpair a ha b hb hab
        _ = c⁻¹ * h * c := (hpair c hc b hb hbc.symm).symm
        _ = a * h * a⁻¹ := hpair c hc a ha hac.symm
    have h_b_inv : b⁻¹ * h * b = h' := hpair b hb a ha hab.symm
    intro g hg
    have hgh : g * h * g⁻¹ = h' := by
      by_cases hga : g = a
      · rw [hga]
      · exact (hpair a ha g hg (Ne.symm hga)).symm.trans h_a_inv
    have hgh_inv : g⁻¹ * h * g = h' := by
      by_cases hgb : g = b
      · rw [hgb, h_b_inv]
      · exact (hpair g hg b hb hgb).trans (hpair a ha b hb hab).symm |>.trans h_a_inv
    refine ⟨hgh, ?_⟩
    have := congr_arg (fun z ↦ g * z * g⁻¹) hgh_inv.symm
    simpa [mul_assoc] using this
  let S : Set G := {h, h'}
  have hS_stab : ∀ (g : G) {s : G}, s ∈ S → g * s * g⁻¹ ∈ S := by
    intro g
    have hg : g ∈ Subgroup.closure X₁ := hgen₁ ▸ Subgroup.mem_top g
    have h_both : (∀ s ∈ S, g * s * g⁻¹ ∈ S) ∧ (∀ s ∈ S, g⁻¹ * s * g ∈ S) := by
      refine Subgroup.closure_induction
        (fun x hx ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩)
        ⟨fun s hs ↦ by simpa using hs, fun s hs ↦ by simpa using hs⟩
        (fun u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦
          ⟨fun s hs ↦ by
              have : u * v * s * (u * v)⁻¹ = u * (v * s * v⁻¹) * u⁻¹ := by group
              rw [this]; exact hu1 _ (hv1 s hs),
           fun s hs ↦ by
              have : (u * v)⁻¹ * s * (u * v) = v⁻¹ * (u⁻¹ * s * u) * v := by group
              rw [this]; exact hv2 _ (hu2 s hs)⟩)
        (fun u _ ⟨hu1, hu2⟩ ↦ ⟨by simpa using hu2, by simpa using hu1⟩) hg
      · rcases hs with rfl | rfl
        · exact Or.inr (hgen_swap x hx).1
        · exact Or.inl (hgen_swap x hx).2
      · rcases hs with rfl | rfl
        · have := congr_arg (fun z ↦ x⁻¹ * z * x) (hgen_swap x hx).2.symm
          exact Or.inr (by simpa [mul_assoc] using this)
        · have := congr_arg (fun z ↦ x⁻¹ * z * x) (hgen_swap x hx).1.symm
          exact Or.inl (by simpa [mul_assoc] using this)
    exact fun {s} hs ↦ h_both.1 s hs
  exact hnonab (isMulCommutative_of_conj_perm_le_two S
    (fun x hx y hy z hz ↦ by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rcases hz with rfl | rfl <;> simp)
    hS_stab ⟨a, h, Or.inl rfl, hh'_ne⟩)

end TranspositionBound

end NicholsAlgebra
