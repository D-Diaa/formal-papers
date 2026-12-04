module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RadfordCoinvariants

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Coinvariant Bialgebra, Adjoint Action, and Bidegree Bounds

Continuing `RadfordCoinvariants`, this file establishes the graded Radford decomposition
(`ydRadfordBidegEquiv`, `finrank_ydBidegSpace_eq_sum`), the left braided `B₁`-adjoint action
(`ydAdAct`, `exists_max_ydCoinvBideg`, `ydCoinv_le_adjoin_q_one`, `ydCoinvBideg_eq_bot_of_gt`),
and the left `B₁`-coaction and braided coproduct on `R = ydCoinv K G M₁ M₂` (`ydCoinvCoact`,
`ydCoinvComul`, `ydCoinvBraid`, `ydCoinvComul_of_mem_q_one`, `ydCoinvComul_mul_of_mem_q_one`,
`btAssoc_btMapLin_ydCoinvComul`, `ydCoinvCoact_ydAdAct_max`).

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §3–§4.
-/

@[expose] public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace)

namespace NicholsAlgebra

open scoped YDNichols

section CoinvariantBialgebra

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

/-! ### 1. Graded Radford Equivalence on Bidegree Spaces -/

theorem ydBidegProj_ydRadfordProj (p q : ℕ) (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydBidegProj K G M₁ M₂ p q (ydRadfordProj K G M₁ M₂ b) =
      ydRadfordProj K G M₁ M₂ (ydBidegProj K G M₁ M₂ p q b) := by
  obtain ⟨s, _, hbs⟩ := exists_finset_sum_ydBidegProj b
  conv_lhs => rw [hbs, map_sum, map_sum]
  conv_rhs => rw [hbs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  by_cases hpq : pq = (p, q)
  · subst hpq
    rw [ydBidegProj_of_mem (ydRadfordProj_mem_ydBidegSpace (ydBidegProj_mem p q b)),
      ydBidegProj_of_mem (ydBidegProj_mem p q b)]
  · rw [ydBidegProj_of_mem_of_ne (Ne.symm hpq)
        (ydRadfordProj_mem_ydBidegSpace (ydBidegProj_mem pq.1 pq.2 b)),
      ydBidegProj_of_mem_of_ne (Ne.symm hpq) (ydBidegProj_mem pq.1 pq.2 b), map_zero]

variable (K G M₁ M₂) in
/-- Graded Radford equivalence on each `(p, q)`-bidegree space. -/
noncomputable def ydRadfordBidegEquiv (p q : ℕ) :
    ((i : Fin (p + 1)) → ydCoinvBideg K G M₁ M₂ i.1 q ⊗[K] ydDegSpace K G M₁ (p - i.1)) ≃ₗ[K]
      ydBidegSpace K G M₁ M₂ p q := by
  let mulI (i : Fin (p + 1)) :
      ydCoinvBideg K G M₁ M₂ i.1 q ⊗[K] ydDegSpace K G M₁ (p - i.1) →ₗ[K]
        ydBidegSpace K G M₁ M₂ p q :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun (r : ydCoinvBideg K G M₁ M₂ i.1 q) (u : ydDegSpace K G M₁ (p - i.1)) ↦
        ⟨r.1 * ydInlAlg K G M₁ M₂ u.1, by
          have hm := mul_mem_ydBidegSpace r.2.2 (ydInlAlg_mem_ydBidegSpace (M₂ := M₂) u.2)
          have hp : i.1 + (p - i.1) = p := by omega
          rwa [hp, add_zero] at hm⟩)
      (fun r₁ r₂ u ↦ Subtype.ext (add_mul r₁.1 r₂.1 _))
      (fun c r u ↦ Subtype.ext (smul_mul_assoc c r.1 _))
      (fun r u₁ u₂ ↦ Subtype.ext (by simp [map_add, mul_add]))
      (fun c r u ↦ Subtype.ext (by simp [map_smul])))
  let toF :
      ((i : Fin (p + 1)) → ydCoinvBideg K G M₁ M₂ i.1 q ⊗[K] ydDegSpace K G M₁ (p - i.1)) →ₗ[K]
        ydBidegSpace K G M₁ M₂ p q :=
    { toFun := fun f ↦ ∑ i : Fin (p + 1), mulI i (f i)
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.smul_sum] }
  let projR (i : Fin (p + 1)) :
      YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K] ydCoinvBideg K G M₁ M₂ i.1 q :=
    LinearMap.codRestrict (ydCoinvBideg K G M₁ M₂ i.1 q)
      (ydBidegProj K G M₁ M₂ i.1 q ∘ₗ ydRadfordProj K G M₁ M₂)
      (fun x ↦ ⟨ydBidegProj_mem_ydCoinv i.1 q (ydRadfordProj_mem_ydCoinv x),
        ydBidegProj_mem i.1 q _⟩)
  let projU (i : Fin (p + 1)) :
      YDNicholsAlgebra K G M₁ →ₗ[K] ydDegSpace K G M₁ (p - i.1) :=
    LinearMap.codRestrict (ydDegSpace K G M₁ (p - i.1))
      (ydDegProj K G M₁ (p - i.1)) (fun u ↦ ydDegProj_mem_ydDegSpace (p - i.1) u)
  let invF :
      ydBidegSpace K G M₁ M₂ p q →ₗ[K]
        ((i : Fin (p + 1)) → ydCoinvBideg K G M₁ M₂ i.1 q ⊗[K] ydDegSpace K G M₁ (p - i.1)) :=
    LinearMap.pi fun i ↦
      TensorProduct.map (projR i) (projU i) ∘ₗ
        (BraidedTensor.toTensorEquiv K G _ _).toLinearMap ∘ₗ
        (ydRightCoact K G M₁ M₂).toLinearMap ∘ₗ (ydBidegSpace K G M₁ M₂ p q).subtype
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · refine LinearMap.ext fun b ↦ Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_sum, invF, LinearMap.pi_apply, AlgHom.toLinearMap_apply,
      Submodule.coe_subtype]
    have hterm : ∀ (i : Fin (p + 1))
        (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)),
        (mulI i (TensorProduct.map (projR i) (projU i)
          ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap z))).1 =
        btmulMul (K := K) (G := G)
          (btMapLin (ydRadfordProj K G M₁ M₂) (ydInlAlg K G M₁ M₂).toLinearMap
            (btMapLin (ydBidegProj K G M₁ M₂ i.1 q) (ydDegProj K G M₁ (p - i.1)) z)) := by
      intro i z
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂]
      | btmul_case a u =>
        change ydBidegProj K G M₁ M₂ i.1 q (ydRadfordProj K G M₁ M₂ a) *
            ydInlAlg K G M₁ M₂ (ydDegProj K G M₁ (p - i.1) u) = _
        rw [ydBidegProj_ydRadfordProj, btMapLin_btmul, btMapLin_btmul, btmulMul_btmul,
          AlgHom.toLinearMap_apply]
    simp_rw [hterm]
    rw [← map_sum, ← map_sum, Fin.sum_univ_eq_sum_range
      (fun k ↦ btMapLin (ydBidegProj K G M₁ M₂ k q) (ydDegProj K G M₁ (p - k))
        (ydRightCoact K G M₁ M₂ b.1)),
      ← ydRightCoact_bidegSpace_sum b.2, ydRadfordProj_reconstruct]
  · refine LinearMap.ext fun f ↦ funext fun j ↦ ?_
    have hsplit : f = ∑ i : Fin (p + 1), Pi.single i (f i) := by
      ext k; simp
    conv_lhs => rw [hsplit, map_sum]
    conv_rhs => rw [hsplit]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hto : toF (Pi.single i (f i)) = mulI i (f i) := by
      simp only [toF, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by rw [Pi.single_eq_of_ne hki, map_zero])
        (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    rw [hto]
    induction f i using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add, map_add, Pi.add_apply, h₁, h₂, Pi.single_add, Pi.add_apply]
    | tmul r u =>
      simp only [invF, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply, mulI, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_mul, mem_ydCoinv_iff.mp r.2.1, ydRightCoact_ydInlAlg]
      have hstep : ∀ w : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
          TensorProduct.map (projR j) (projU j)
            ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap
              (BraidedTensor.btmul r.1 1 *
                btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id w)) =
          projR j r.1 ⊗ₜ[K] projU j (BraidedTensor.counitLeft (ydCounit K G M₁)
            (ydCounit_single_one_smul (K := K) (G := G)) w) := fun w ↦ by
        induction w using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, mul_add, TensorProduct.tmul_add, h₁, h₂]
        | btmul_case u₁ u₂ =>
          rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
            BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
              (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            single_one_one_smul, one_mul]
          change projR j (r.1 * ydInlAlg K G M₁ M₂ u₁) ⊗ₜ[K] projU j u₂ = _
          have hval : projR j (r.1 * ydInlAlg K G M₁ M₂ u₁) = ydCounit K G M₁ u₁ • projR j r.1 :=
            Subtype.ext (by
              change ydBidegProj K G M₁ M₂ j.1 q
                (ydRadfordProj K G M₁ M₂ (r.1 * ydInlAlg K G M₁ M₂ u₁)) =
                ydCounit K G M₁ u₁ • ydBidegProj K G M₁ M₂ j.1 q (ydRadfordProj K G M₁ M₂ r.1)
              rw [ydRadfordProj_mul_ydInlAlg, map_smul])
          rw [hval, TensorProduct.smul_tmul, BraidedTensor.counitLeft_btmul, map_smul]
      rw [hstep, counitLeft_ydComul]
      by_cases hij : j = i
      · subst hij
        rw [Pi.single_eq_same]
        have hr : projR j r.1 = r := Subtype.ext (by
          change ydBidegProj K G M₁ M₂ j.1 q (ydRadfordProj K G M₁ M₂ r.1) = r.1
          rw [ydRadfordProj_of_mem_ydCoinv r.2.1, ydBidegProj_of_mem r.2.2])
        have hu : projU j u.1 = u := Subtype.ext (by
          change ydDegProj K G M₁ (p - j.1) u.1 = u.1
          exact ydDegProj_of_mem u.2)
        rw [hr, hu]
      · rw [Pi.single_eq_of_ne hij]
        have hr0 : projR j r.1 = 0 := Subtype.ext (by
          change ydBidegProj K G M₁ M₂ j.1 q (ydRadfordProj K G M₁ M₂ r.1) = 0
          rw [ydRadfordProj_of_mem_ydCoinv r.2.1]
          exact ydBidegProj_of_mem_of_ne (fun h ↦ hij (Fin.ext (congrArg Prod.fst h))) r.2.2)
        rw [hr0, TensorProduct.zero_tmul]

theorem finrank_ydBidegSpace_eq_sum [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))]
    (p q : ℕ) :
    Module.finrank K (ydBidegSpace K G M₁ M₂ p q) =
      ∑ p₁ ∈ Finset.range (p + 1),
        Module.finrank K (ydCoinvBideg K G M₁ M₂ p₁ q) *
          Module.finrank K (ydDegSpace K G M₁ (p - p₁)) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  let _ : ∀ k : ℕ, Module.Finite K (ydCoinvBideg K G M₁ M₂ k q) := fun k ↦
    Module.Finite.of_surjective
      (LinearMap.codRestrict (ydCoinvBideg K G M₁ M₂ k q)
        (ydBidegProj K G M₁ M₂ k q ∘ₗ ydRadfordProj K G M₁ M₂)
        (fun x ↦ ⟨ydBidegProj_mem_ydCoinv k q (ydRadfordProj_mem_ydCoinv x),
          ydBidegProj_mem k q _⟩))
      (fun r ↦ ⟨r.1, Subtype.ext (by
        change ydBidegProj K G M₁ M₂ k q (ydRadfordProj K G M₁ M₂ r.1) = r.1
        rw [ydRadfordProj_of_mem_ydCoinv r.2.1, ydBidegProj_of_mem r.2.2])⟩)
  let _ : ∀ k : ℕ, Module.Finite K (ydDegSpace K G M₁ k) := fun k ↦
    Module.Finite.of_surjective
      (LinearMap.codRestrict (ydDegSpace K G M₁ k) (ydDegProj K G M₁ k)
        (fun u ↦ ydDegProj_mem_ydDegSpace k u))
      (fun u ↦ ⟨u.1, Subtype.ext (ydDegProj_of_mem u.2)⟩)
  let _ : ∀ i : Fin (p + 1), Module.Free K
      (ydCoinvBideg K G M₁ M₂ i.1 q ⊗[K] ydDegSpace K G M₁ (p - i.1)) := fun i ↦ by
    let _ : AddCommGroup (ydCoinvBideg K G M₁ M₂ i.1 q ⊗[K] ydDegSpace K G M₁ (p - i.1)) :=
      Module.addCommMonoidToAddCommGroup K
    exact Module.Free.of_divisionRing K _
  rw [← (ydRadfordBidegEquiv K G M₁ M₂ p q).finrank_eq, Module.finrank_pi_fintype,
    Fin.sum_univ_eq_sum_range (fun k ↦ Module.finrank K
      (ydCoinvBideg K G M₁ M₂ k q ⊗[K] ydDegSpace K G M₁ (p - k)))]
  exact Finset.sum_congr rfl fun _ _ ↦ finrank_tensorProduct_of_finite

/-! ### 4. Left Braided Adjoint Action, Maximal Degree `m`, and Generation of `R` -/

variable (K G M₁ M₂) in
/-- Left braided adjoint action `u ▸_ad r = Π(ι₁(u) * r)` of `ℬ(M₁)` on `ℬ(M₁ × M₂)`. -/
noncomputable def ydAdAct :
    YDNicholsAlgebra K G M₁ →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K] YDNicholsAlgebra K G (M₁ × M₂) :=
  LinearMap.mk₂ K
    (fun u r ↦ ydRadfordProj K G M₁ M₂ (ydInlAlg K G M₁ M₂ u * r))
    (fun u₁ u₂ r ↦ by rw [map_add, add_mul, map_add])
    (fun c u r ↦ by rw [map_smul, smul_mul_assoc, map_smul])
    (fun u r₁ r₂ ↦ by rw [mul_add, map_add])
    (fun c u r ↦ by rw [mul_smul_comm, map_smul])

@[simp] theorem ydAdAct_apply (u : YDNicholsAlgebra K G M₁) (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydAdAct K G M₁ M₂ u r = ydRadfordProj K G M₁ M₂ (ydInlAlg K G M₁ M₂ u * r) := rfl

theorem ydAdAct_mem_ydCoinv (u : YDNicholsAlgebra K G M₁) (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydAdAct K G M₁ M₂ u r ∈ ydCoinv K G M₁ M₂ :=
  ydRadfordProj_mem_ydCoinv _

theorem ydAdAct_one {r : YDNicholsAlgebra K G (M₁ × M₂)} (hr : r ∈ ydCoinv K G M₁ M₂) :
    ydAdAct K G M₁ M₂ 1 r = r := by
  rw [ydAdAct_apply, map_one, one_mul, ydRadfordProj_of_mem_ydCoinv hr]

theorem ydAdAct_mul (u v : YDNicholsAlgebra K G M₁) (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydAdAct K G M₁ M₂ (u * v) r = ydAdAct K G M₁ M₂ u (ydAdAct K G M₁ M₂ v r) := by
  rw [ydAdAct_apply, ydAdAct_apply, ydAdAct_apply, map_mul (ydInlAlg K G M₁ M₂), mul_assoc,
    ydRadfordProj_mul_right]

theorem ydAdAct_single_one_smul (g : G) (u : YDNicholsAlgebra K G M₁)
    (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    MonoidAlgebra.single g (1 : K) • ydAdAct K G M₁ M₂ u r =
      ydAdAct K G M₁ M₂ (MonoidAlgebra.single g (1 : K) • u)
        (MonoidAlgebra.single g (1 : K) • r) := by
  rw [ydAdAct_apply, ydAdAct_apply, ← ydRadfordProj_single_one_smul,
    IsYDAlgebra.smul_mul, ydInlAlg_single_one_smul]

theorem ydAdAct_mem_weightSpace {a b : G} {u : YDNicholsAlgebra K G M₁}
    {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hu : u ∈ weightSpace K G (YDNicholsAlgebra K G M₁) a)
    (hr : r ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) b) :
    ydAdAct K G M₁ M₂ u r ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (a * b) := by
  rw [ydAdAct_apply]
  exact ydRadfordProj_mem_weightSpace
    (IsYDAlgebra.mul_mem_weightSpace (ydInlAlg_mem_weightSpace (M₂ := M₂) hu) hr)

theorem ydAdAct_mem_ydBidegSpace {j k q : ℕ} {u : YDNicholsAlgebra K G M₁}
    {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hu : u ∈ ydDegSpace K G M₁ j) (hr : r ∈ ydBidegSpace K G M₁ M₂ k q) :
    ydAdAct K G M₁ M₂ u r ∈ ydBidegSpace K G M₁ M₂ (j + k) q := by
  rw [ydAdAct_apply]
  exact ydRadfordProj_mem_ydBidegSpace
    (zero_add q ▸ mul_mem_ydBidegSpace (ydInlAlg_mem_ydBidegSpace (M₂ := M₂) hu) hr)

theorem ydAdAct_ι_of_mem_weightSpace {g : G} {x : M₁} (hx : x ∈ weightSpace K G M₁ g)
    {r : YDNicholsAlgebra K G (M₁ × M₂)} (hr : r ∈ ydCoinv K G M₁ M₂) :
    ydAdAct K G M₁ M₂ (ydι K G M₁ x) r =
      ydι K G (M₁ × M₂) (x, 0) * r -
        (MonoidAlgebra.single g (1 : K) • r) * ydι K G (M₁ × M₂) (x, 0) := by
  rw [ydAdAct_apply, ydInlAlg_ι, ydRadfordProj_apply, map_mul, ydRightCoact_ι_inl,
    mem_ydCoinv_iff.mp hr, add_mul,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
      (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace (ydι_mem_weightSpace hx),
    single_one_one_smul, one_mul, one_mul, mul_one, map_add, map_add, btMapLin_btmul,
    btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, ydAntipode_one, ydAntipode_ι, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, map_one, map_neg, ydInlAlg_ι, btmulMul_btmul, btmulMul_btmul,
    mul_one, mul_neg, sub_eq_add_neg]

theorem ydAdAct_ι_mul_of_mem_weightSpace {g : G} {x : M₁} (hx : x ∈ weightSpace K G M₁ g)
    {r s : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) (hs : s ∈ ydCoinv K G M₁ M₂) :
    ydAdAct K G M₁ M₂ (ydι K G M₁ x) (r * s) =
      ydAdAct K G M₁ M₂ (ydι K G M₁ x) r * s +
        (MonoidAlgebra.single g (1 : K) • r) * ydAdAct K G M₁ M₂ (ydι K G M₁ x) s := by
  rw [ydAdAct_ι_of_mem_weightSpace hx ((ydCoinv K G M₁ M₂).mul_mem hr hs),
    ydAdAct_ι_of_mem_weightSpace hx hr, ydAdAct_ι_of_mem_weightSpace hx hs,
    IsYDAlgebra.smul_mul]
  rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]

theorem ydAdAct_ι_ydι_inr {g : G} {x : M₁} (hx : x ∈ weightSpace K G M₁ g) (y : M₂) :
    ydAdAct K G M₁ M₂ (ydι K G M₁ x) (ydι K G (M₁ × M₂) (0, y)) = ydAdOne K G g x y := by
  rw [ydAdAct_ι_of_mem_weightSpace hx (ydι_inr_mem_ydCoinv y), ydAdOne_def, yd_single_one_smul_ι,
    Prod.smul_mk, smul_zero]

theorem ydAdAct_ι_mul_ι_ydι_inr {g₁ g₂ : G} {x₁ x₂ : M₁}
    (hx₁ : x₁ ∈ weightSpace K G M₁ g₁) (hx₂ : x₂ ∈ weightSpace K G M₁ g₂) (y : M₂) :
    ydAdAct K G M₁ M₂ (ydι K G M₁ x₁ * ydι K G M₁ x₂) (ydι K G (M₁ × M₂) (0, y)) =
      ydAdTwo K G g₁ g₂ x₁ x₂ y := by
  rw [ydAdAct_mul, ydAdAct_ι_ydι_inr hx₂ y,
    ydAdAct_ι_of_mem_weightSpace hx₁ (ydAdAct_ι_ydι_inr hx₂ y ▸ ydAdAct_mem_ydCoinv _ _),
    ydAdTwo_def]

/-- Commutation formula `ι₁(u) * r = ∑ (u₁ ▸_ad (g_{u₂} • r)) * ι₁(u₂)` for `r ∈ R`. -/
theorem ydInlAlg_mul_eq_sum_ydAdAct (u : YDNicholsAlgebra K G M₁)
    {r : YDNicholsAlgebra K G (M₁ × M₂)} (hr : r ∈ ydCoinv K G M₁ M₂) :
    ydInlAlg K G M₁ M₂ u * r =
      TensorProduct.lift (LinearMap.mk₂ K
        (fun (u₁ u₂ : YDNicholsAlgebra K G M₁) ↦
          ∑ k ∈ (weightDecomposition K G (YDNicholsAlgebra K G M₁) u₂).support,
            ydAdAct K G M₁ M₂ u₁ (MonoidAlgebra.single k (1 : K) • r) *
              ydInlAlg K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) k u₂))
        (fun a₁ a₂ b ↦ by
          simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib])
        (fun c a b ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, Finset.smul_sum])
        (fun a b₁ b₂ ↦ sum_weightProj_add (fun k ↦
          ydMulLeft (ydAdAct K G M₁ M₂ a (MonoidAlgebra.single k (1 : K) • r)) ∘ₗ
            (ydInlAlg K G M₁ M₂).toLinearMap) b₁ b₂)
        (fun c a b ↦ sum_weightProj_smul (fun k ↦
          ydMulLeft (ydAdAct K G M₁ M₂ a (MonoidAlgebra.single k (1 : K) • r)) ∘ₗ
            (ydInlAlg K G M₁ M₂).toLinearMap) c b))
        ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap (ydComul K G M₁ u)) := by
  let rhsMap : YDNicholsAlgebra K G M₁ ⊗[K] YDNicholsAlgebra K G M₁ →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun (u₁ u₂ : YDNicholsAlgebra K G M₁) ↦
        ∑ k ∈ (weightDecomposition K G (YDNicholsAlgebra K G M₁) u₂).support,
          ydAdAct K G M₁ M₂ u₁ (MonoidAlgebra.single k (1 : K) • r) *
            ydInlAlg K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) k u₂))
      (fun a₁ a₂ b ↦ by
        simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c a b ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, Finset.smul_sum])
      (fun a b₁ b₂ ↦ sum_weightProj_add (fun k ↦
        ydMulLeft (ydAdAct K G M₁ M₂ a (MonoidAlgebra.single k (1 : K) • r)) ∘ₗ
          (ydInlAlg K G M₁ M₂).toLinearMap) b₁ b₂)
      (fun c a b ↦ sum_weightProj_smul (fun k ↦
        ydMulLeft (ydAdAct K G M₁ M₂ a (MonoidAlgebra.single k (1 : K) • r)) ∘ₗ
          (ydInlAlg K G M₁ M₂).toLinearMap) c b))
  conv_lhs => rw [← ydRadfordProj_reconstruct (ydInlAlg K G M₁ M₂ u * r)]
  rw [map_mul, ydRightCoact_ydInlAlg, mem_ydCoinv_iff.mp hr]
  have hstep : ∀ w : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
      btmulMul (K := K) (G := G)
        (btMapLin (ydRadfordProj K G M₁ M₂) (ydInlAlg K G M₁ M₂).toLinearMap
          (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id w *
            BraidedTensor.btmul r 1)) =
      rhsMap ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap w) := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
    | btmul_case u₁ u₂ =>
      rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply]
      conv_lhs =>
        rw [← weightDecomposition_sum (R := K) (G := G) u₂, Finsupp.sum,
          BraidedTensor.btmul_sum, Finset.sum_mul, map_sum, map_sum]
      simp only [LinearEquiv.coe_toLinearMap, BraidedTensor.toTensorEquiv_apply,
        BraidedTensor.toTensor_btmul, rhsMap, TensorProduct.lift.tmul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [weightDecomposition_apply]
      have hu₂ := weightProj_mem_weightSpace (R := K) (G := G) k u₂
      rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hu₂, mul_one, btMapLin_btmul,
        btmulMul_btmul, AlgHom.toLinearMap_apply, ydAdAct_apply]
  exact hstep (ydComul K G M₁ u)

theorem exists_ydDegSpace_eq_bot_of_finite {V : Type*} [AddCommGroup V] [Module K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) :
    {n : ℕ | ydDegSpace K G V n ≠ ⊥}.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ :=
    (Set.Infinite.exists_subset_card_eq hinf (Module.finrank K (YDNicholsAlgebra K G V) + 1))
  have hex : ∀ i : s, ∃ v : YDNicholsAlgebra K G V, v ∈ ydDegSpace K G V i.1 ∧ v ≠ 0 :=
    fun i ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hs i.2)
  choose v hv hv0 using hex
  have hli : LinearIndependent K v := fun l₁ l₂ hl ↦ by
    have hside : ∀ (i : s) (l : s →₀ K),
        ydDegProj K G V i.1 (Finsupp.linearCombination K v l) = l i • v i := fun i l ↦ by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      by_cases hi : i ∈ l.support
      · rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [map_smul, ydDegProj_of_mem_of_ne (fun h ↦ hji (Subtype.ext h.symm)) (hv j),
            smul_zero]) (fun h ↦ absurd hi h), map_smul, ydDegProj_of_mem (hv i)]
      · rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [map_smul, ydDegProj_of_mem_of_ne (fun h ↦ hi (by rwa [Subtype.ext h])) (hv j),
            smul_zero]
    ext i
    have hproj := congrArg (ydDegProj K G V i.1) hl
    rw [hside, hside] at hproj
    have h0 : (l₁ i + -l₂ i) • v i = 0 := by
      rw [add_smul, hproj, ← add_smul, add_neg_cancel, zero_smul]
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact (smul_eq_zero.mp h0).resolve_right (hv0 i))
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hcard] at hle; omega

theorem exists_max_ydCoinvBideg (hfin : Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂)))
    {m₀ : ℕ} (hm₀ : ydCoinvBideg K G M₁ M₂ m₀ 1 ≠ ⊥) :
    ∃ m : ℕ, m₀ ≤ m ∧ ydCoinvBideg K G M₁ M₂ m 1 ≠ ⊥ ∧
      ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥ := by
  have hfinS : {k : ℕ | ydCoinvBideg K G M₁ M₂ k 1 ≠ ⊥}.Finite := by
    have hfinD := exists_ydDegSpace_eq_bot_of_finite hfin
    refine (hfinD.preimage (add_left_injective 1).injOn).subset fun k hk ↦ ?_
    intro hbot
    apply hk
    rw [eq_bot_iff]
    intro x hx
    exact (eq_bot_iff.mp hbot) (ydBidegSpace_le_ydDegSpace k 1 hx.2)
  let S : Finset ℕ := hfinS.toFinset
  have hne : S.Nonempty := ⟨m₀, hfinS.mem_toFinset.mpr hm₀⟩
  refine ⟨S.max' hne, S.le_max' m₀ (hfinS.mem_toFinset.mpr hm₀),
    hfinS.mem_toFinset.mp (S.max'_mem hne), fun k hk ↦ ?_⟩
  by_contra hkne
  have hle := S.le_max' k (hfinS.mem_toFinset.mpr hkne)
  omega

theorem ydCoinv_le_adjoin_q_one {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) :
    ydCoinv K G M₁ M₂ ≤
      Algebra.adjoin K (⋃ k ∈ Finset.range (m + 1), (ydCoinvBideg K G M₁ M₂ k 1 : Set _)) := by
  let gen : Set (YDNicholsAlgebra K G (M₁ × M₂)) :=
    ⋃ k ∈ Finset.range (m + 1), (ydCoinvBideg K G M₁ M₂ k 1 : Set _)
  let S : Subalgebra K (YDNicholsAlgebra K G (M₁ × M₂)) := Algebra.adjoin K gen
  have hS_le : S ≤ ydCoinv K G M₁ M₂ := Algebra.adjoin_le fun x hx ↦ by
    simp only [gen, Set.mem_iUnion, SetLike.mem_coe] at hx; obtain ⟨_, _, hx⟩ := hx; exact hx.1
  have hS_act : ∀ (g : G) {s : YDNicholsAlgebra K G (M₁ × M₂)},
      s ∈ S → MonoidAlgebra.single g (1 : K) • s ∈ S := fun g s hs ↦
    Algebra.adjoin_induction
      (fun x hx ↦ Algebra.subset_adjoin (by
        simp only [gen, Set.mem_iUnion, SetLike.mem_coe] at hx ⊢
        obtain ⟨k, hk, hxk⟩ := hx; exact ⟨k, hk, (isYDSubmodule_ydCoinvBideg k 1).1 g hxk⟩))
      (fun c ↦ by rw [Algebra.algebraMap_eq_smul_one, smul_comm, IsYDAlgebra.smul_one,
        ← Algebra.algebraMap_eq_smul_one]; exact S.algebraMap_mem c)
      (fun _ _ _ _ ha hb ↦ by rw [smul_add]; exact S.add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [IsYDAlgebra.smul_mul]; exact S.mul_mem ha hb) hs
  have hS_ad : ∀ (g : G) {x : M₁} (_hx : x ∈ weightSpace K G M₁ g)
      {s : YDNicholsAlgebra K G (M₁ × M₂)},
      s ∈ S → ydAdAct K G M₁ M₂ (ydι K G M₁ x) s ∈ S := fun g x hx s hs ↦
    Algebra.adjoin_induction
      (fun r hr ↦ by
        simp only [gen, Set.mem_iUnion, SetLike.mem_coe] at hr
        obtain ⟨k, hk, hrk⟩ := hr
        have hmem : ydAdAct K G M₁ M₂ (ydι K G M₁ x) r ∈ ydCoinvBideg K G M₁ M₂ (1 + k) 1 :=
          ⟨ydAdAct_mem_ydCoinv _ _, ydAdAct_mem_ydBidegSpace (ydι_mem_ydDegSpace x) hrk.2⟩
        by_cases hlt : 1 + k ≤ m
        · exact Algebra.subset_adjoin (by
            simp only [gen, Set.mem_iUnion, SetLike.mem_coe]
            exact ⟨1 + k, Finset.mem_range.mpr (by omega), hmem⟩)
        · rw [hmax (1 + k) (by omega), Submodule.mem_bot] at hmem; rw [hmem]; exact S.zero_mem)
      (fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul,
          ydAdAct_ι_of_mem_weightSpace hx (ydCoinv K G M₁ M₂).one_mem,
          IsYDAlgebra.smul_one, mul_one, one_mul, sub_self, smul_zero]; exact S.zero_mem)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
      (fun _ _ haS hbS ha hb ↦ by
        rw [ydAdAct_ι_mul_of_mem_weightSpace hx (hS_le haS) (hS_le hbS)]
        exact S.add_mem (S.mul_mem ha hbS) (S.mul_mem (hS_act g haS) hb)) hs
  let A : Submodule K (YDNicholsAlgebra K G (M₁ × M₂)) :=
    Submodule.span K {b | ∃ s ∈ S, ∃ u : YDNicholsAlgebra K G M₁, b = s * ydInlAlg K G M₁ M₂ u}
  have h1A : (1 : YDNicholsAlgebra K G (M₁ × M₂)) ∈ A :=
    Submodule.subset_span ⟨1, S.one_mem, 1, by simp⟩
  have hmul_gen : ∀ (v : M₁ × M₂) {a : YDNicholsAlgebra K G (M₁ × M₂)},
      a ∈ A → ydι K G (M₁ × M₂) v * a ∈ A := fun v a ha ↦ by
    have hsplit : v = (v.1, (0 : M₂)) + ((0 : M₁), v.2) := by ext <;> simp
    rw [hsplit, map_add, add_mul]
    refine Submodule.add_mem A ?_ ?_
    · rw [← weightDecomposition_sum (R := K) (G := G) v.1, Finsupp.sum]
      have hmk : (∑ g ∈ (weightDecomposition K G M₁ v.1).support,
          weightDecomposition K G M₁ v.1 g, (0 : M₂)) =
          ∑ g ∈ (weightDecomposition K G M₁ v.1).support, (weightProj K G M₁ g v.1, (0 : M₂)) := by
        change LinearMap.inl K M₁ M₂ (∑ g ∈ (weightDecomposition K G M₁ v.1).support,
            weightDecomposition K G M₁ v.1 g) =
          ∑ g ∈ (weightDecomposition K G M₁ v.1).support,
            LinearMap.inl K M₁ M₂ (weightProj K G M₁ g v.1)
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by rw [weightDecomposition_apply]
      rw [hmk, map_sum, yd_sum_mul]
      refine Submodule.sum_mem A fun g _ ↦ ?_
      have hx := weightProj_mem_weightSpace (R := K) (G := G) g v.1
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hxA hyA ↦ by rw [mul_add]; exact Submodule.add_mem A hxA hyA)
        (fun c _ _ hxA ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem A c hxA) ha
      rintro _ ⟨s, hsS, u, rfl⟩
      have hcomm : ydι K G (M₁ × M₂) (weightProj K G M₁ g v.1, 0) * s =
          ydAdAct K G M₁ M₂ (ydι K G M₁ (weightProj K G M₁ g v.1)) s +
            (MonoidAlgebra.single g (1 : K) • s) *
              ydι K G (M₁ × M₂) (weightProj K G M₁ g v.1, 0) := by
        rw [ydAdAct_ι_of_mem_weightSpace hx (hS_le hsS), sub_add_cancel]
      rw [← mul_assoc, hcomm, add_mul, mul_assoc, ← ydInlAlg_ι, ← map_mul]
      exact Submodule.add_mem A (Submodule.subset_span ⟨_, hS_ad g hx hsS, u, rfl⟩)
        (Submodule.subset_span ⟨_, hS_act g hsS, _, rfl⟩)
    · have hyS : ydι K G (M₁ × M₂) (0, v.2) ∈ S := Algebra.subset_adjoin (by
        simp only [gen, Set.mem_iUnion, SetLike.mem_coe]
        exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos m),
          ydι_inr_mem_ydCoinv v.2, ydι_inr_mem_ydBidegSpace v.2⟩)
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hxA hyA ↦ by rw [mul_add]; exact Submodule.add_mem A hxA hyA)
        (fun c _ _ hxA ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem A c hxA) ha
      rintro _ ⟨s, hsS, u, rfl⟩
      rw [← mul_assoc]; exact Submodule.subset_span ⟨_, S.mul_mem hyS hsS, u, rfl⟩
  have hA_top : ∀ b : YDNicholsAlgebra K G (M₁ × M₂), b ∈ A := fun b ↦ by
    let M : Subalgebra K (YDNicholsAlgebra K G (M₁ × M₂)) :=
      { carrier := {x | ∀ a ∈ A, x * a ∈ A}
        mul_mem' := fun hx hy a ha ↦ by rw [mul_assoc]; exact hx _ (hy a ha)
        one_mem' := fun a ha ↦ by rwa [one_mul]
        add_mem' := fun hx hy a ha ↦ by rw [add_mul]; exact Submodule.add_mem A (hx a ha) (hy a ha)
        zero_mem' := fun _ _ ↦ by rw [zero_mul]; exact Submodule.zero_mem A
        algebraMap_mem' := fun c a ha ↦ by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          exact Submodule.smul_mem A c ha }
    have hbM : b ∈ M := by
      obtain ⟨w, rfl⟩ := ydMk_surjective b
      induction w using TensorAlgebra.induction with
      | algebraMap c => rw [AlgHom.commutes]; exact M.algebraMap_mem c
      | ι v => rw [ydMk_ι]; exact fun a ha ↦ hmul_gen v ha
      | mul _ _ hx hy => rw [map_mul]; exact M.mul_mem hx hy
      | add _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    simpa using hbM 1 h1A
  intro r hr
  rw [← ydRadfordProj_of_mem_ydCoinv hr]
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact S.zero_mem)
    (fun _ _ _ _ hxS hyS ↦ by rw [map_add]; exact S.add_mem hxS hyS)
    (fun c _ _ hxS ↦ by rw [map_smul]; exact S.smul_mem hxS c) (hA_top r)
  rintro _ ⟨s, hsS, u, rfl⟩
  rw [ydRadfordProj_mul_ydInlAlg, ydRadfordProj_of_mem_ydCoinv (hS_le hsS)]
  exact S.smul_mem hsS _

theorem ydCoinvBideg_eq_bot_of_gt {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) {k q : ℕ} (hgt : m * q < k) :
    ydCoinvBideg K G M₁ M₂ k q = ⊥ := by
  let T : Subalgebra K (YDNicholsAlgebra K G (M₁ × M₂)) :=
    { carrier := {b | ∀ k' q' : ℕ, m * q' < k' → ydBidegProj K G M₁ M₂ k' q' b = 0}
      mul_mem' := fun {x y} hx hy k' q' hlt ↦ by
        obtain ⟨sx, _, hxs⟩ := exists_finset_sum_ydBidegProj x
        obtain ⟨sy, _, hys⟩ := exists_finset_sum_ydBidegProj y
        have hxy : x * y = ∑ pq₁ ∈ sx, ∑ pq₂ ∈ sy,
            ydBidegProj K G M₁ M₂ pq₁.1 pq₁.2 x * ydBidegProj K G M₁ M₂ pq₂.1 pq₂.2 y := by
          conv_lhs => rw [hxs, yd_sum_mul]
          refine Finset.sum_congr rfl fun pq₁ _ ↦ ?_
          conv_lhs => rw [hys, yd_mul_sum]
        rw [hxy, map_sum]
        refine Finset.sum_eq_zero fun pq₁ _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun pq₂ _ ↦ ?_
        have hmem := mul_mem_ydBidegSpace (ydBidegProj_mem pq₁.1 pq₁.2 x)
          (ydBidegProj_mem pq₂.1 pq₂.2 y)
        by_cases hdeg : (pq₁.1 + pq₂.1, pq₁.2 + pq₂.2) = (k', q')
        · have hk' : pq₁.1 + pq₂.1 = k' := congrArg Prod.fst hdeg
          have hq' : pq₁.2 + pq₂.2 = q' := congrArg Prod.snd hdeg
          by_cases h1 : m * pq₁.2 < pq₁.1
          · rw [hx pq₁.1 pq₁.2 h1, zero_mul, map_zero]
          · have h2 : m * pq₂.2 < pq₂.1 := by
              have := Nat.mul_add m pq₁.2 pq₂.2; rw [hq'] at this; omega
            rw [hy pq₂.1 pq₂.2 h2, mul_zero, map_zero]
        · exact ydBidegProj_of_mem_of_ne (Ne.symm hdeg) hmem
      one_mem' := fun k' q' hlt ↦ ydBidegProj_of_mem_of_ne
        (fun h ↦ by have := congrArg Prod.fst h; omega) one_mem_ydBidegSpace
      add_mem' := fun hx hy k' q' hlt ↦ by rw [map_add, hx k' q' hlt, hy k' q' hlt, add_zero]
      zero_mem' := fun _ _ _ ↦ map_zero _
      algebraMap_mem' := fun c k' q' hlt ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, ydBidegProj_of_mem_of_ne
          (fun h ↦ by have := congrArg Prod.fst h; omega) one_mem_ydBidegSpace, smul_zero] }
  have hle : ydCoinv K G M₁ M₂ ≤ T :=
    le_trans (ydCoinv_le_adjoin_q_one hmax) (Algebra.adjoin_le fun x hx ↦ by
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx; obtain ⟨j, hj, hxj⟩ := hx
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact fun k' q' hlt ↦ ydBidegProj_of_mem_of_ne
        (fun h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega) hxj.2)
  rw [eq_bot_iff]; intro r hr; rw [Submodule.mem_bot, ← ydBidegProj_of_mem hr.2]
  exact hle hr.1 k q hgt

/-! ### 5. Left `B₁`-Coaction, Braided Coproduct on `R`, and `B₁`-YD Compatibility -/

variable (K G M₁ M₂) in
/-- Left `B₁`-coaction `δ_R = (π₁ ⊗ id) ∘ Δ : ℬ(M₁ × M₂) →ₐ[K] ℬ(M₁) ⊗_c ℬ(M₁ × M₂)`. -/
noncomputable def ydCoinvCoact :
    YDNicholsAlgebra K G (M₁ × M₂) →ₐ[K]
      BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)) :=
  (BraidedTensor.map (ydFstAlg K G M₁ M₂) (AlgHom.id K _)
    (fun g b ↦ ydFstAlg_single_one_smul g b) (fun _ _ hb ↦ by simpa using hb)).comp
    (ydComul K G (M₁ × M₂))

theorem ydCoinvCoact_apply (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvCoact K G M₁ M₂ b =
      btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id (ydComul K G (M₁ × M₂) b) := by
  dsimp only [ydCoinvCoact]; rw [AlgHom.comp_apply]
  induction ydComul K G (M₁ × M₂) b using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a c =>
    rw [BraidedTensor.map_btmul, AlgHom.id_apply, btMapLin_btmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply]

theorem ydCoinvCoact_ydInlAlg (u : YDNicholsAlgebra K G M₁) :
    ydCoinvCoact K G M₁ M₂ (ydInlAlg K G M₁ M₂ u) =
      btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap (ydComul K G M₁ u) := by
  rw [ydCoinvCoact_apply, ydComul_ydInlAlg]
  induction ydComul K G M₁ u using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a c => simp [ydFstAlg_ydInlAlg]

theorem ydCoinvCoact_single_one_smul (g : G) (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvCoact K G M₁ M₂ (MonoidAlgebra.single g (1 : K) • b) =
      MonoidAlgebra.single g (1 : K) • ydCoinvCoact K G M₁ M₂ b := by
  rw [ydCoinvCoact_apply, ydCoinvCoact_apply, ydComul_single_one_smul]
  induction ydComul K G (M₁ × M₂) b using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  | btmul_case a c =>
    rw [BraidedTensor.single_one_smul_btmul, btMapLin_btmul, btMapLin_btmul,
      BraidedTensor.single_one_smul_btmul, LinearMap.id_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ydFstAlg_single_one_smul]

theorem ydCoinvCoact_mem_weightSpace {g : G} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) g) :
    ydCoinvCoact K G M₁ M₂ b ∈
      weightSpace K G (BraidedTensor K G (YDNicholsAlgebra K G M₁)
        (YDNicholsAlgebra K G (M₁ × M₂))) g :=
  ydCoinvCoact_apply b ▸ btMapLin_mem_weightSpace (fun _ _ ha ↦ ydFstAlg_mem_weightSpace ha)
    (fun _ _ hc ↦ hc) (ydComul_mem_weightSpace hb)

theorem counitLeft_ydCoinvCoact (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor.counitLeft (ydCounit K G M₁) (ydCounit_single_one_smul (K := K) (G := G))
      (ydCoinvCoact K G M₁ M₂ b) = b := by
  rw [ydCoinvCoact_apply]
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂)),
      BraidedTensor.counitLeft (ydCounit K G M₁) (ydCounit_single_one_smul (K := K) (G := G))
        (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id z) =
      BraidedTensor.counitLeft (ydCounit K G (M₁ × M₂))
        (ydCounit_single_one_smul (K := K) (G := G)) z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c => simp [ydCounit_ydFstAlg]
  rw [hstep, counitLeft_ydComul]

theorem btAssoc_btMapLin_ydCoinvCoact (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    btAssoc K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)
        (YDNicholsAlgebra K G (M₁ × M₂))
      (btMapLin (ydComul K G M₁).toLinearMap LinearMap.id (ydCoinvCoact K G M₁ M₂ b)) =
      btMapLin LinearMap.id (ydCoinvCoact K G M₁ M₂).toLinearMap (ydCoinvCoact K G M₁ M₂ b) := by
  rw [ydCoinvCoact_apply]
  have hL : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂)),
      btAssoc K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)
          (YDNicholsAlgebra K G (M₁ × M₂))
        (btMapLin (ydComul K G M₁).toLinearMap LinearMap.id
          (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id z)) =
      btMapLin (ydFstAlg K G M₁ M₂).toLinearMap
        (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id)
        (btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))
          (YDNicholsAlgebra K G (M₁ × M₂))
          (btMapLin (ydComul K G (M₁ × M₂)).toLinearMap LinearMap.id z)) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c =>
      simp only [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, ydComul_ydFstAlg]
      induction ydComul K G (M₁ × M₂) a using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
      | btmul_case _ _ => simp
  rw [hL, btAssoc_btMapLin_ydComul]
  have hR : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂)),
      btMapLin (ydFstAlg K G M₁ M₂).toLinearMap
        (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id)
        (btMapLin LinearMap.id (ydComul K G (M₁ × M₂)).toLinearMap z) =
      btMapLin LinearMap.id (ydCoinvCoact K G M₁ M₂).toLinearMap
        (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id z) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c =>
      simp only [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, ydCoinvCoact_apply]
  exact hR (ydComul K G (M₁ × M₂) b)

private theorem btMapLin_ydRadfordProj_right_comp_ydComul {A : Type*} [AddCommMonoid A]
    [Module K A] (f : YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K] A)
    {r : YDNicholsAlgebra K G (M₁ × M₂)} (hr : r ∈ ydCoinv K G M₁ M₂) :
    btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
      (btMapLin f LinearMap.id (ydComul K G (M₁ × M₂) r)) =
      btMapLin f LinearMap.id (ydComul K G (M₁ × M₂) r) := by
  let g : YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K]
      BraidedTensor K G A (YDNicholsAlgebra K G (M₁ × M₂)) :=
    btMapLin f LinearMap.id ∘ₗ (ydComul K G (M₁ × M₂)).toLinearMap
  have hco : btMapLin LinearMap.id (ydRightCoact K G M₁ M₂).toLinearMap (g r) =
      btAssoc K G A (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
        (btMapLin g LinearMap.id (ydRightCoact K G M₁ M₂ r)) := by
    rw [ydRightCoact_apply]
    have hL : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
          (YDNicholsAlgebra K G (M₁ × M₂)),
        btMapLin LinearMap.id (ydRightCoact K G M₁ M₂).toLinearMap (btMapLin f LinearMap.id z) =
        btMapLin f (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap)
          (btMapLin LinearMap.id (ydComul K G (M₁ × M₂)).toLinearMap z) := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a c => simp [ydRightCoact_apply]
    change btMapLin LinearMap.id (ydRightCoact K G M₁ M₂).toLinearMap
      (btMapLin f LinearMap.id (ydComul K G (M₁ × M₂) r)) = _
    rw [hL, ← btAssoc_btMapLin_ydComul]
    have hR : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
          (YDNicholsAlgebra K G (M₁ × M₂)),
        btMapLin f (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap)
          (btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂))
            (btMapLin (ydComul K G (M₁ × M₂)).toLinearMap LinearMap.id z)) =
        btAssoc K G A (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
          (btMapLin g LinearMap.id
            (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap z)) := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a c =>
        simp only [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, g,
          LinearMap.comp_apply]
        induction ydComul K G (M₁ × M₂) a using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
        | btmul_case _ _ => simp
    exact hR (ydComul K G (M₁ × M₂) r)
  have h1 : btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂) (g r) =
      btMapLin LinearMap.id
        (btmulMul (K := K) (G := G) ∘ₗ
          btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁))
        (btMapLin LinearMap.id (ydRightCoact K G M₁ M₂).toLinearMap (g r)) := by
    induction g r using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case _ _ =>
      simp only [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        LinearMap.comp_apply, ydRadfordProj_apply]
  change btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂) (g r) = g r
  rw [h1, hco, mem_ydCoinv_iff.mp hr, btMapLin_btmul, LinearMap.id_apply]
  induction g r using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
  | btmul_case _ _ => simp [ydAntipode_one]

theorem btMapLin_ydRadfordProj_ydCoinvCoact {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) :
    btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂) (ydCoinvCoact K G M₁ M₂ r) =
      ydCoinvCoact K G M₁ M₂ r := by
  rw [ydCoinvCoact_apply]
  exact btMapLin_ydRadfordProj_right_comp_ydComul (ydFstAlg K G M₁ M₂).toLinearMap hr

theorem ydCoinvCoact_bidegSpace_sum {k q : ℕ} {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydBidegSpace K G M₁ M₂ k q) :
    ydCoinvCoact K G M₁ M₂ r =
      ∑ j ∈ Finset.range (k + 1),
        btMapLin (ydDegProj K G M₁ j) (ydBidegProj K G M₁ M₂ (k - j) q)
          (ydCoinvCoact K G M₁ M₂ r) := by
  have h1 : ydCoinvCoact K G M₁ M₂ r =
      ∑ j ∈ Finset.range (k + 1),
        btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id
          (bidegComp K G M₁ M₂ j 0 (k - j) q (ydComul K G (M₁ × M₂) r)) := by
    rw [ydCoinvCoact_apply]
    conv_lhs => rw [ydComul_bidegSpace_sum hr, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_eq_single 0]
    · rw [Nat.sub_zero]
    · intro q₁ _ hq1
      have hzero : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id
            (bidegComp K G M₁ M₂ j q₁ (k - j) (q - q₁) z) = 0 := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | btmul_case a c =>
          rw [bidegComp_btmul, btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
            ydFstAlg_eq_zero_of_mem_ydBidegSpace hq1 (ydBidegProj_mem j q₁ a),
            BraidedTensor.zero_btmul]
      exact hzero _
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) h0
  have hproj : ∀ j ∈ Finset.range (k + 1),
      btMapLin (ydDegProj K G M₁ j) (ydBidegProj K G M₁ M₂ (k - j) q)
        (ydCoinvCoact K G M₁ M₂ r) =
      btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id
        (bidegComp K G M₁ M₂ j 0 (k - j) q (ydComul K G (M₁ × M₂) r)) := by
    intro j hj
    rw [h1, map_sum, Finset.sum_eq_single j]
    · have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin (ydDegProj K G M₁ j) (ydBidegProj K G M₁ M₂ (k - j) q)
            (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id
              (bidegComp K G M₁ M₂ j 0 (k - j) q z)) =
          btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id
            (bidegComp K G M₁ M₂ j 0 (k - j) q z) := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        | btmul_case a c =>
          simp only [bidegComp_btmul, btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
            ydDegProj_of_mem (ydFstAlg_mem_ydDegSpace (ydBidegProj_mem j 0 a)),
            ydBidegProj_of_mem (ydBidegProj_mem (k - j) q c)]
      exact hstep _
    · intro j' _ hne
      have hzero : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin (ydDegProj K G M₁ j) (ydBidegProj K G M₁ M₂ (k - j) q)
            (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id
              (bidegComp K G M₁ M₂ j' 0 (k - j') q z)) = 0 := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | btmul_case a c =>
          rw [bidegComp_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply,
            AlgHom.toLinearMap_apply,
            ydDegProj_of_mem_of_ne (Ne.symm hne) (ydFstAlg_mem_ydDegSpace (ydBidegProj_mem j' 0 a)),
            BraidedTensor.zero_btmul]
      exact hzero _
    · intro h; exact absurd hj h
  conv_rhs => rw [Finset.sum_congr rfl fun j hj ↦ hproj j hj]
  exact h1

variable (K G M₁ M₂) in
/-- Braided coproduct `Δ_R = (Π ⊗ id) ∘ Δ` on `R = ydCoinv`. -/
noncomputable def ydCoinvComul :
    YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) :=
  btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id ∘ₗ (ydComul K G (M₁ × M₂)).toLinearMap

theorem ydCoinvComul_apply (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvComul K G M₁ M₂ b =
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id (ydComul K G (M₁ × M₂) b) := rfl

@[simp] theorem ydCoinvComul_one :
    ydCoinvComul K G M₁ M₂ 1 = BraidedTensor.btmul 1 1 := by
  rw [ydCoinvComul_apply, map_one, BraidedTensor.one_def, btMapLin_btmul, ydRadfordProj_one,
    LinearMap.id_apply]

theorem btMapLin_ydRadfordProj_left_ydCoinvComul (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id (ydCoinvComul K G M₁ M₂ b) =
      ydCoinvComul K G M₁ M₂ b := by
  rw [ydCoinvComul_apply]
  induction ydComul K G (M₁ × M₂) b using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a c =>
    simp [ydRadfordProj_of_mem_ydCoinv (ydRadfordProj_mem_ydCoinv a)]

theorem btMapLin_ydRadfordProj_right_ydCoinvComul {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) :
    btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂) (ydCoinvComul K G M₁ M₂ r) =
      ydCoinvComul K G M₁ M₂ r := by
  rw [ydCoinvComul_apply]
  exact btMapLin_ydRadfordProj_right_comp_ydComul (ydRadfordProj K G M₁ M₂) hr

theorem counitLeft_ydCoinvComul (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor.counitLeft (ydCounit K G (M₁ × M₂))
      (ydCounit_single_one_smul (K := K) (G := G)) (ydCoinvComul K G M₁ M₂ b) = b := by
  rw [ydCoinvComul_apply]
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂)),
      BraidedTensor.counitLeft (ydCounit K G (M₁ × M₂))
        (ydCounit_single_one_smul (K := K) (G := G))
        (btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id z) =
      BraidedTensor.counitLeft (ydCounit K G (M₁ × M₂))
        (ydCounit_single_one_smul (K := K) (G := G)) z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c => simp [ydCounit_ydRadfordProj]
  rw [hstep, counitLeft_ydComul]

theorem ydCoinvComul_ydRadfordProj (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvComul K G M₁ M₂ (ydRadfordProj K G M₁ M₂ b) =
      btMapLin (ydRadfordProj K G M₁ M₂) (ydRadfordProj K G M₁ M₂) (ydComul K G (M₁ × M₂) b) := by
  obtain ⟨t, rfl⟩ := (ydRadfordEquiv K G M₁ M₂).surjective b
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul r u =>
    rw [ydRadfordEquiv_tmul, ydRadfordProj_mul_ydInlAlg, ydRadfordProj_of_mem_ydCoinv r.2,
      map_smul, map_mul, ydComul_ydInlAlg,
      ← btMapLin_ydRadfordProj_right_ydCoinvComul r.2, ydCoinvComul_apply]
    have hstep : ∀ w : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
        btMapLin (ydRadfordProj K G M₁ M₂) (ydRadfordProj K G M₁ M₂)
          (ydComul K G (M₁ × M₂) r.1 *
            btMapLin (ydInlAlg K G M₁ M₂).toLinearMap (ydInlAlg K G M₁ M₂).toLinearMap w) =
        ydCounit K G M₁ (BraidedTensor.counitLeft (ydCounit K G M₁)
          (ydCounit_single_one_smul (K := K) (G := G)) w) •
          btMapLin (ydRadfordProj K G M₁ M₂) (ydRadfordProj K G M₁ M₂)
            (ydComul K G (M₁ × M₂) r.1) := fun w ↦ by
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, mul_add, add_smul, h₁, h₂]
      | btmul_case u₁ u₂ =>
        rw [btMapLin_btmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
          BraidedTensor.counitLeft_btmul, map_smul, smul_eq_mul]
        induction ydComul K G (M₁ × M₂) r.1 using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [add_mul, map_add, smul_add, h₁, h₂]
        | btmul_case a c =>
          rw [← weightDecomposition_sum (R := K) (G := G) c, Finsupp.sum,
            BraidedTensor.btmul_sum, Finset.sum_mul, map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [weightDecomposition_apply]
          have hc := weightProj_mem_weightSpace (R := K) (G := G) k c
          rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hc, btMapLin_btmul, btMapLin_btmul,
            ← ydInlAlg_single_one_smul, ydRadfordProj_mul_ydInlAlg, ydRadfordProj_mul_ydInlAlg,
            ydCounit_single_one_smul, BraidedTensor.smul_btmul, BraidedTensor.btmul_smul, smul_smul]
    rw [hstep, counitLeft_ydComul]
    congr 1
    simpa [btMapLin_comp] using (LinearMap.congr_fun
      (btMapLin_comp (G := G) LinearMap.id (ydRadfordProj K G M₁ M₂)
        (ydRadfordProj K G M₁ M₂) LinearMap.id) (ydComul K G (M₁ × M₂) r.1)).symm

theorem ydCoinvComul_of_mem_q_one {k : ℕ} {v : YDNicholsAlgebra K G (M₁ × M₂)}
    (hv : v ∈ ydCoinvBideg K G M₁ M₂ k 1) :
    ydCoinvComul K G M₁ M₂ v = BraidedTensor.btmul v 1 + BraidedTensor.btmul 1 v := by
  rw [ydCoinvComul_apply, ydComul_bidegSpace_sum hv.2, map_sum]
  have hsum2 : ∀ p₁ ∈ Finset.range (k + 1),
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
        (∑ q₁ ∈ Finset.range 2, bidegComp K G M₁ M₂ p₁ q₁ (k - p₁) (1 - q₁)
          (ydComul K G (M₁ × M₂) v)) =
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
        (bidegComp K G M₁ M₂ p₁ 0 (k - p₁) 1 (ydComul K G (M₁ × M₂) v)) +
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
        (bidegComp K G M₁ M₂ p₁ 1 (k - p₁) 0 (ydComul K G (M₁ × M₂) v)) := fun p₁ _ ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_one, map_add]
  rw [Finset.sum_congr rfl hsum2, Finset.sum_add_distrib]
  have hS1 : ∑ p₁ ∈ Finset.range (k + 1),
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
        (bidegComp K G M₁ M₂ p₁ 0 (k - p₁) 1 (ydComul K G (M₁ × M₂) v)) =
      BraidedTensor.btmul 1 v := by
    rw [Finset.sum_eq_single 0]
    · have h0 : bidegComp K G M₁ M₂ 0 0 k 1 (ydComul K G (M₁ × M₂) v) =
          BraidedTensor.btmul 1 v := by
        have hdeg := degComp_zero_ydComul (ydBidegSpace_le_ydDegSpace k 1 hv.2)
        have heq : bidegComp K G M₁ M₂ 0 0 k 1 (ydComul K G (M₁ × M₂) v) =
            bidegComp K G M₁ M₂ 0 0 k 1 (degComp K G (M₁ × M₂) 0 (k + 1)
              (ydComul K G (M₁ × M₂) v)) := by
          have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
                (YDNicholsAlgebra K G (M₁ × M₂)),
              bidegComp K G M₁ M₂ 0 0 k 1 (degComp K G (M₁ × M₂) 0 (k + 1) z) =
                bidegComp K G M₁ M₂ 0 0 k 1 z := fun z ↦ by
            induction z using BraidedTensor.inductionOn with
            | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
            | btmul_case a c =>
              rw [degComp_btmul, bidegComp_btmul, bidegComp_btmul]
              have hbd : ∀ (p' q' : ℕ) (x : YDNicholsAlgebra K G (M₁ × M₂)),
                  ydBidegProj K G M₁ M₂ p' q' (ydDegProj K G (M₁ × M₂) (p' + q') x) =
                    ydBidegProj K G M₁ M₂ p' q' x := fun p' q' x ↦ by
                obtain ⟨sx, _, hsx⟩ := exists_finset_sum_ydBidegProj x
                conv_lhs => rw [hsx, map_sum, map_sum]
                conv_rhs => rw [hsx, map_sum]
                refine Finset.sum_congr rfl fun pq _ ↦ ?_
                by_cases hsum : pq.1 + pq.2 = p' + q'
                · rw [ydDegProj_of_mem
                    (hsum ▸ ydBidegSpace_le_ydDegSpace pq.1 pq.2 (ydBidegProj_mem pq.1 pq.2 x))]
                · have hne : pq ≠ (p', q') := fun h ↦ hsum (by rw [h])
                  rw [ydDegProj_of_mem_of_ne (Ne.symm hsum)
                    (ydBidegSpace_le_ydDegSpace pq.1 pq.2 (ydBidegProj_mem pq.1 pq.2 x)),
                    map_zero, ydBidegProj_of_mem_of_ne (Ne.symm hne) (ydBidegProj_mem pq.1 pq.2 x)]
              rw [hbd 0 0 a, hbd k 1 c]
          exact (hstep _).symm
        rw [heq, hdeg, bidegComp_btmul, ydBidegProj_of_mem one_mem_ydBidegSpace,
          ydBidegProj_of_mem hv.2]
      rw [Nat.sub_zero, h0, btMapLin_btmul, ydRadfordProj_one, LinearMap.id_apply]
    · intro p₁ _ hp1
      have hzero : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
            (bidegComp K G M₁ M₂ p₁ 0 (k - p₁) 1 z) = 0 := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | btmul_case a c =>
          rw [bidegComp_btmul, btMapLin_btmul,
            ← ydInlAlg_ydFstAlg_of_mem_ydBidegSpace_zero (ydBidegProj_mem p₁ 0 a),
            ydRadfordProj_ydInlAlg,
            ydCounit_eq_zero_of_mem_ydDegSpace hp1
              (ydFstAlg_mem_ydDegSpace (ydBidegProj_mem p₁ 0 a)),
            map_zero, BraidedTensor.zero_btmul]
      exact hzero _
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  have hS2 : ∑ p₁ ∈ Finset.range (k + 1),
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
        (bidegComp K G M₁ M₂ p₁ 1 (k - p₁) 0 (ydComul K G (M₁ × M₂) v)) =
      BraidedTensor.btmul v 1 := by
    have hρ : ∑ p₁ ∈ Finset.range (k + 1),
        bidegComp K G M₁ M₂ p₁ 1 (k - p₁) 0 (ydComul K G (M₁ × M₂) v) =
        btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap (ydRightCoact K G M₁ M₂ v) := by
      conv_rhs => rw [ydRightCoact_apply, ydComul_bidegSpace_sum hv.2, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_range_succ, Finset.sum_range_one, map_add, map_add, Nat.sub_self]
      have h0 : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap
            (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
              (bidegComp K G M₁ M₂ p₁ 0 (k - p₁) 1 z)) = 0 := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | btmul_case a c =>
          rw [bidegComp_btmul, btMapLin_btmul, btMapLin_btmul, AlgHom.toLinearMap_apply,
            AlgHom.toLinearMap_apply,
            ydFstAlg_eq_zero_of_mem_ydBidegSpace one_ne_zero (ydBidegProj_mem (k - p₁) 1 c),
            map_zero, BraidedTensor.btmul_zero]
      have h1 : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap
            (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
              (bidegComp K G M₁ M₂ p₁ 1 (k - p₁) 0 z)) =
          bidegComp K G M₁ M₂ p₁ 1 (k - p₁) 0 z := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        | btmul_case a c =>
          rw [bidegComp_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply,
            LinearMap.id_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
            ydInlAlg_ydFstAlg_of_mem_ydBidegSpace_zero (ydBidegProj_mem (k - p₁) 0 c)]
      rw [h0, zero_add, h1]
    rw [← map_sum, hρ, mem_ydCoinv_iff.mp hv.1, btMapLin_btmul, btMapLin_btmul,
      LinearMap.id_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_one,
      ydRadfordProj_of_mem_ydCoinv hv.1]
  rw [hS1, hS2, add_comm]

theorem ydComul_eq_ydCoinvComul_coact (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydComul K G (M₁ × M₂) b =
      btMapLin (btmulMul (K := K) (G := G) ∘ₗ
          btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap) LinearMap.id
        ((btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
            (YDNicholsAlgebra K G (M₁ × M₂))).symm
          (btMapLin LinearMap.id (ydCoinvCoact K G M₁ M₂).toLinearMap
            (ydCoinvComul K G M₁ M₂ b))) := by
  have h1 : btMapLin LinearMap.id (ydCoinvCoact K G M₁ M₂).toLinearMap (ydCoinvComul K G M₁ M₂ b) =
      btMapLin (ydRadfordProj K G M₁ M₂) (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap LinearMap.id)
        (btMapLin LinearMap.id (ydComul K G (M₁ × M₂)).toLinearMap (ydComul K G (M₁ × M₂) b)) := by
    rw [ydCoinvComul_apply]
    induction ydComul K G (M₁ × M₂) b using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c => simp [ydCoinvCoact_apply]
  rw [h1, btAssoc_symm_btMapLin_gen, ← btAssoc_btMapLin_ydComul, LinearEquiv.symm_apply_apply]
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂)),
      btMapLin (btmulMul (K := K) (G := G) ∘ₗ
          btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap) LinearMap.id
        (btMapLin (btMapLin (ydRadfordProj K G M₁ M₂) (ydFstAlg K G M₁ M₂).toLinearMap) LinearMap.id
          (btMapLin (ydComul K G (M₁ × M₂)).toLinearMap LinearMap.id z)) = z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c =>
      rw [btMapLin_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
        LinearMap.id_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      congr 1
      have hrec := ydRadfordProj_reconstruct a
      rw [ydRightCoact_apply] at hrec
      have hcmp : btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap
          (btMapLin (ydRadfordProj K G M₁ M₂) (ydFstAlg K G M₁ M₂).toLinearMap
            (ydComul K G (M₁ × M₂) a)) =
          btMapLin (ydRadfordProj K G M₁ M₂) (ydInlAlg K G M₁ M₂).toLinearMap
            (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
              (ydComul K G (M₁ × M₂) a)) := by
        induction ydComul K G (M₁ × M₂) a using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        | btmul_case _ _ => simp
      rw [hcmp, hrec]
  exact (hstep (ydComul K G (M₁ × M₂) b)).symm

omit [Group G] in
variable (K G) in
/-- Left tensoring linear map `b ↦ a ⊗ b` into `BraidedTensor K G A B`. -/
noncomputable def btmulLeftLin {A B : Type*} [AddCommMonoid A] [Module K A]
    [AddCommMonoid B] [Module K B] (a : A) : B →ₗ[K] BraidedTensor K G A B where
  toFun b := BraidedTensor.btmul a b
  map_add' b₁ b₂ := BraidedTensor.btmul_add a b₁ b₂
  map_smul' c b := BraidedTensor.btmul_smul c a b

omit [Group G] in
@[simp] theorem btmulLeftLin_apply {A B : Type*} [AddCommMonoid A] [Module K A]
    [AddCommMonoid B] [Module K B] (a : A) (b : B) :
    btmulLeftLin K G a b = BraidedTensor.btmul a b := rfl

variable (K G M₁ M₂) in
/-- `B₁`-braiding map `c_{B₁}(a ⊗ b) = (Π ⊗ id)(((ι₁ ⊗ id)(δ_R a)) * (b ⊗ 1))` on `B ⊗_c B`. -/
noncomputable def ydCoinvBraid :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) :=
  btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id ∘ₗ
    btmulMul (K := K) (G := G) ∘ₗ
      btMapLin
        (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id ∘ₗ
          (ydCoinvCoact K G M₁ M₂).toLinearMap)
        { toFun := fun b ↦ BraidedTensor.btmul b (1 : YDNicholsAlgebra K G (M₁ × M₂))
          map_add' := fun b₁ b₂ ↦ BraidedTensor.add_btmul b₁ b₂ 1
          map_smul' := fun c b ↦ BraidedTensor.smul_btmul c b 1 }

@[simp]
theorem ydCoinvBraid_btmul (a b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvBraid K G M₁ M₂ (BraidedTensor.btmul a b) =
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
        (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id (ydCoinvCoact K G M₁ M₂ a) *
          BraidedTensor.btmul b 1) := by
  simp only [ydCoinvBraid, LinearMap.comp_apply, btMapLin_btmul, btmulMul_btmul,
    AlgHom.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk]

private theorem ydComul_of_mem_q_one {k : ℕ} {v : YDNicholsAlgebra K G (M₁ × M₂)}
    (hv : v ∈ ydCoinvBideg K G M₁ M₂ k 1) :
    ydComul K G (M₁ × M₂) v =
      BraidedTensor.btmul v 1 +
        btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id (ydCoinvCoact K G M₁ M₂ v) := by
  rw [ydComul_eq_ydCoinvComul_coact v, ydCoinvComul_of_mem_q_one hv, map_add, map_add, map_add,
    btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one, BraidedTensor.one_def]
  congr 1
  · rw [btAssoc_symm_btmul, btMapLin_btmul, LinearMap.comp_apply, btMapLin_btmul, btmulMul_btmul,
      LinearMap.id_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_one, mul_one]
  · induction ydCoinvCoact K G M₁ M₂ v using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.btmul_add, map_add, h₁, h₂]
    | btmul_case u a₀ =>
      rw [btAssoc_symm_btmul, btMapLin_btmul, LinearMap.comp_apply, btMapLin_btmul, btmulMul_btmul,
        LinearMap.id_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, one_mul, btMapLin_btmul,
        LinearMap.id_apply, AlgHom.toLinearMap_apply]

private theorem ydRadfordProj_btMapLin_mul_btmul
    (w : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)))
    (r₁ r₂ : YDNicholsAlgebra K G (M₁ × M₂)) :
    btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id (w * BraidedTensor.btmul r₁ r₂) =
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
        (w * BraidedTensor.btmul (ydRadfordProj K G M₁ M₂ r₁) 1) *
        BraidedTensor.btmul 1 r₂ := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | btmul_case x y =>
    rw [← weightDecomposition_sum (R := K) (G := G) y, Finsupp.sum,
      BraidedTensor.btmul_sum, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [weightDecomposition_apply]
    have hy := weightProj_mem_weightSpace (R := K) (G := G) h y
    rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hy,
      BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hy, mul_one, btMapLin_btmul,
      btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
      BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hy, IsYDAlgebra.smul_one, mul_one,
      ← ydRadfordProj_single_one_smul, ydRadfordProj_mul_right]

theorem ydCoinvComul_mul_of_mem_q_one {k : ℕ} {v : YDNicholsAlgebra K G (M₁ × M₂)}
    (hv : v ∈ ydCoinvBideg K G M₁ M₂ k 1) (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvComul K G M₁ M₂ (v * r) =
      btMapLin (ydMulLeft v) LinearMap.id (ydCoinvComul K G M₁ M₂ r) +
        btmulMul (K := K) (G := G)
          (btMapLin (ydCoinvBraid K G M₁ M₂) LinearMap.id
            (btMapLin (btmulLeftLin K G v)
              (btmulLeftLin K G (1 : YDNicholsAlgebra K G (M₁ × M₂)))
              (ydCoinvComul K G M₁ M₂ r))) := by
  have h1 : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
      (YDNicholsAlgebra K G (M₁ × M₂)),
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id (BraidedTensor.btmul v 1 * z) =
        btMapLin (ydMulLeft v) LinearMap.id
          (btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id z) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ ha hb => simp only [mul_add, map_add, ha, hb]
    | btmul_case r₁ r₂ =>
      rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
        (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
        single_one_one_smul, one_mul, btMapLin_btmul, btMapLin_btmul, btMapLin_btmul,
        LinearMap.id_apply, LinearMap.id_apply, ydMulLeft_apply,
        ydRadfordProj_mul_of_mem_ydCoinv hv.1]
  have h2 : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
      (YDNicholsAlgebra K G (M₁ × M₂)),
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
        (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id (ydCoinvCoact K G M₁ M₂ v) * z) =
        btmulMul (K := K) (G := G)
          (btMapLin (ydCoinvBraid K G M₁ M₂) LinearMap.id
            (btMapLin (btmulLeftLin K G v)
              (btmulLeftLin K G (1 : YDNicholsAlgebra K G (M₁ × M₂)))
              (btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id z))) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ ha hb => simp only [mul_add, map_add, ha, hb]
    | btmul_case r₁ r₂ =>
      rw [ydRadfordProj_btMapLin_mul_btmul, btMapLin_btmul, btMapLin_btmul, btMapLin_btmul,
        btmulMul_btmul, LinearMap.id_apply, LinearMap.id_apply, btmulLeftLin_apply,
        btmulLeftLin_apply, ydCoinvBraid_btmul]
  conv_lhs => rw [ydCoinvComul_apply, map_mul, ydComul_of_mem_q_one hv, add_mul, map_add, h1, h2]
  exact congrArg₂ (· + ·) (congrArg _ (ydCoinvComul_apply r).symm)
    (congrArg _ (congrArg _ (congrArg _ (ydCoinvComul_apply r).symm)))

private noncomputable def ydCoinvCoactMulOne (z : BraidedTensor K G (YDNicholsAlgebra K G M₁)
    (YDNicholsAlgebra K G (M₁ × M₂))) :
    YDNicholsAlgebra K G M₁ →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)) where
  toFun x := z * BraidedTensor.btmul x 1
  map_add' x₁ x₂ := by rw [BraidedTensor.add_btmul, mul_add]
  map_smul' c x := by rw [BraidedTensor.smul_btmul, mul_smul_comm]; rfl

private noncomputable def ydCoinvCoactAdRhs (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (u₁ u₂ : YDNicholsAlgebra K G M₁) ↦
      ∑ k ∈ (weightDecomposition K G (YDNicholsAlgebra K G M₁) u₂).support,
        btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
          (ydCoinvCoactMulOne (ydCoinvCoact K G M₁ M₂
            (ydAdAct K G M₁ M₂ u₁ (MonoidAlgebra.single k (1 : K) • r)))
            (weightProj K G (YDNicholsAlgebra K G M₁) k u₂)))
    (fun _ _ _ ↦ by
      simp only [ydCoinvCoactMulOne, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        LinearMap.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [ydCoinvCoactMulOne, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
        LinearMap.smul_apply, smul_mul_assoc, Finset.smul_sum])
    (fun a b₁ b₂ ↦ sum_weightProj_add (fun k ↦
      btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂) ∘ₗ
        ydCoinvCoactMulOne (ydCoinvCoact K G M₁ M₂
          (ydAdAct K G M₁ M₂ a (MonoidAlgebra.single k (1 : K) • r)))) b₁ b₂)
    (fun c a b ↦ sum_weightProj_smul (fun k ↦
      btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂) ∘ₗ
        ydCoinvCoactMulOne (ydCoinvCoact K G M₁ M₂
          (ydAdAct K G M₁ M₂ a (MonoidAlgebra.single k (1 : K) • r)))) c b)) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

private theorem ydCoinvCoactAdRhs_btmul (r : YDNicholsAlgebra K G (M₁ × M₂))
    (u₁ u₂ : YDNicholsAlgebra K G M₁) :
    ydCoinvCoactAdRhs r (BraidedTensor.btmul u₁ u₂) =
      ∑ k ∈ (weightDecomposition K G (YDNicholsAlgebra K G M₁) u₂).support,
        btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
          (ydCoinvCoact K G M₁ M₂ (ydAdAct K G M₁ M₂ u₁ (MonoidAlgebra.single k (1 : K) • r)) *
            BraidedTensor.btmul (weightProj K G (YDNicholsAlgebra K G M₁) k u₂) 1) := rfl

private theorem ydCoinvCoact_ydAdAct_eq (u : YDNicholsAlgebra K G M₁)
    {r : YDNicholsAlgebra K G (M₁ × M₂)} (hr : r ∈ ydCoinv K G M₁ M₂) :
    btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
      (btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap (ydComul K G M₁ u) *
        ydCoinvCoact K G M₁ M₂ r) =
      ydCoinvCoactAdRhs r (ydComul K G M₁ u) := by
  have hlhs : btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
      (btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap (ydComul K G M₁ u) *
        ydCoinvCoact K G M₁ M₂ r) =
      btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
        (ydCoinvCoact K G M₁ M₂ (ydInlAlg K G M₁ M₂ u * r)) := by
    rw [map_mul (ydCoinvCoact K G M₁ M₂), ydCoinvCoact_ydInlAlg]
  rw [hlhs]
  conv_lhs => rw [ydInlAlg_mul_eq_sum_ydAdAct u hr]
  have hmul_id : ∀ (s : YDNicholsAlgebra K G (M₁ × M₂)) (v : YDNicholsAlgebra K G M₁),
      s ∈ ydCoinv K G M₁ M₂ →
      btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
        (ydCoinvCoact K G M₁ M₂ (s * ydInlAlg K G M₁ M₂ v)) =
      btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
        (ydCoinvCoact K G M₁ M₂ s * BraidedTensor.btmul v 1) := by
    intro s v hs
    rw [map_mul (ydCoinvCoact K G M₁ M₂), ydCoinvCoact_ydInlAlg]
    have hstep : ∀ w : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
        btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
          (ydCoinvCoact K G M₁ M₂ s *
            btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap w) =
        btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
          (ydCoinvCoact K G M₁ M₂ s *
            BraidedTensor.btmul (BraidedTensor.counitRight (ydCounit K G M₁)
              (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb) w) 1) := fun w ↦ by
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, mul_add, BraidedTensor.add_btmul, h₁, h₂]
      | btmul_case v₁ v₂ =>
        rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
          BraidedTensor.counitRight_btmul, BraidedTensor.smul_btmul, mul_smul_comm, map_smul]
        induction ydCoinvCoact K G M₁ M₂ s using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [add_mul, map_add, smul_add, h₁, h₂]
        | btmul_case a b₀ =>
          rw [← weightDecomposition_sum (R := K) (G := G) b₀, Finsupp.sum,
            BraidedTensor.btmul_sum, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [weightDecomposition_apply]
          have hb₀ := weightProj_mem_weightSpace (R := K) (G := G) k b₀
          rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hb₀,
            BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hb₀, mul_one, btMapLin_btmul,
            btMapLin_btmul, LinearMap.id_apply, ydRadfordProj_mul_ydInlAlg,
            BraidedTensor.btmul_smul]
    rw [hstep, counitRight_ydComul]
  induction ydComul K G M₁ u using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case u₁ u₂ =>
    rw [ydCoinvCoactAdRhs_btmul]
    change btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂)
      (ydCoinvCoact K G M₁ M₂ (∑ k ∈ (weightDecomposition K G (YDNicholsAlgebra K G M₁) u₂).support,
        ydAdAct K G M₁ M₂ u₁ (MonoidAlgebra.single k (1 : K) • r) *
          ydInlAlg K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) k u₂))) = _
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hmul_id _ _ (ydAdAct_mem_ydCoinv _ _)

/-! ### 6. Additional Coinvariant Bidegree, Coproduct, and Maximal-Degree Identities -/

theorem ydCoinvBideg_zero_right {k : ℕ} (hk : k ≠ 0) :
    ydCoinvBideg K G M₁ M₂ k 0 = ⊥ := by
  rw [eq_bot_iff]; intro r hr; rw [Submodule.mem_bot]
  rw [← ydRadfordProj_of_mem_ydCoinv hr.1, ← ydInlAlg_ydFstAlg_of_mem_ydBidegSpace_zero hr.2,
    ydRadfordProj_ydInlAlg,
    ydCounit_eq_zero_of_mem_ydDegSpace hk (ydFstAlg_mem_ydDegSpace hr.2), map_zero]

theorem ydCoinvBideg_zero_zero {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinvBideg K G M₁ M₂ 0 0) :
    r = ydCounit K G (M₁ × M₂) r • (1 : YDNicholsAlgebra K G (M₁ × M₂)) := by
  conv_lhs => rw [← ydRadfordProj_of_mem_ydCoinv hr.1,
    ← ydInlAlg_ydFstAlg_of_mem_ydBidegSpace_zero hr.2, ydRadfordProj_ydInlAlg,
    Algebra.algebraMap_eq_smul_one, ydCounit_ydFstAlg]

theorem ydCoinvComul_single_one_smul (g : G) (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvComul K G M₁ M₂ (MonoidAlgebra.single g (1 : K) • b) =
      MonoidAlgebra.single g (1 : K) • ydCoinvComul K G M₁ M₂ b := by
  rw [ydCoinvComul_apply, ydCoinvComul_apply, ydComul_single_one_smul]
  induction ydComul K G (M₁ × M₂) b using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  | btmul_case a c =>
    rw [BraidedTensor.single_one_smul_btmul, btMapLin_btmul, btMapLin_btmul,
      BraidedTensor.single_one_smul_btmul, LinearMap.id_apply, LinearMap.id_apply,
      ydRadfordProj_single_one_smul]

theorem ydCoinvComul_mem_weightSpace {g : G} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) g) :
    ydCoinvComul K G M₁ M₂ b ∈
      weightSpace K G (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂))) g := by
  rw [ydCoinvComul_apply]
  exact btMapLin_mem_weightSpace (fun _ _ ha ↦ ydRadfordProj_mem_weightSpace ha) (fun _ _ hc ↦ hc)
    (ydComul_mem_weightSpace hb)

omit [Group G] in
private theorem btAssoc_btMapLin_three {A B C A' B' C' : Type*}
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B] [AddCommMonoid C] [Module K C]
    [AddCommMonoid A'] [Module K A'] [AddCommMonoid B'] [Module K B']
    [AddCommMonoid C'] [Module K C']
    (f : A →ₗ[K] A') (g : B →ₗ[K] B') (h : C →ₗ[K] C')
    (z : BraidedTensor K G (BraidedTensor K G A B) C) :
    btAssoc K G A' B' C' (btMapLin (btMapLin f g) h z) =
      btMapLin f (btMapLin g h) (btAssoc K G A B C z) := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case ab c =>
    induction ab using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
    | btmul_case a b => simp

theorem btAssoc_btMapLin_ydCoinvComul (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂))
      (btMapLin (ydCoinvComul K G M₁ M₂) LinearMap.id (ydCoinvComul K G M₁ M₂ b)) =
    btMapLin LinearMap.id (ydCoinvComul K G M₁ M₂) (ydCoinvComul K G M₁ M₂ b) := by
  have hcompL : btMapLin (G := G) (ydCoinvComul K G M₁ M₂)
      (LinearMap.id (R := K) (M := YDNicholsAlgebra K G (M₁ × M₂))) ∘ₗ
      btMapLin (G := G) (ydRadfordProj K G M₁ M₂) LinearMap.id =
    btMapLin (G := G) (btMapLin (ydRadfordProj K G M₁ M₂) (ydRadfordProj K G M₁ M₂)) LinearMap.id ∘ₗ
      btMapLin (G := G) (ydComul K G (M₁ × M₂)).toLinearMap LinearMap.id := by
    rw [← btMapLin_comp, ← btMapLin_comp]; congr 1; ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ydCoinvComul_ydRadfordProj,
      AlgHom.toLinearMap_apply]
  have hcompR : btMapLin (G := G)
      (LinearMap.id (R := K) (M := YDNicholsAlgebra K G (M₁ × M₂))) (ydCoinvComul K G M₁ M₂) ∘ₗ
      btMapLin (G := G) (ydRadfordProj K G M₁ M₂) LinearMap.id =
    btMapLin (G := G) (ydRadfordProj K G M₁ M₂) (btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id) ∘ₗ
      btMapLin (G := G) LinearMap.id (ydComul K G (M₁ × M₂)).toLinearMap := by
    rw [← btMapLin_comp, ← btMapLin_comp, LinearMap.id_comp, LinearMap.comp_id,
      LinearMap.comp_id, ydCoinvComul]
  rw [ydCoinvComul_apply, ← LinearMap.comp_apply, hcompL, LinearMap.comp_apply,
    btAssoc_btMapLin_three, btAssoc_btMapLin_ydComul, ← LinearMap.comp_apply, ← hcompR,
    LinearMap.comp_apply]

theorem ydCoinvComul_bidegSpace_sum {p q : ℕ} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ ydBidegSpace K G M₁ M₂ p q) :
    ydCoinvComul K G M₁ M₂ b =
      ∑ p₁ ∈ Finset.range (p + 1), ∑ q₁ ∈ Finset.range (q + 1),
        bidegComp K G M₁ M₂ p₁ q₁ (p - p₁) (q - q₁) (ydCoinvComul K G M₁ M₂ b) := by
  have hcomm : ∀ (p₁ q₁ p₂ q₂ : ℕ)
      (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))),
      btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id (bidegComp K G M₁ M₂ p₁ q₁ p₂ q₂ z) =
        bidegComp K G M₁ M₂ p₁ q₁ p₂ q₂ (btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id z) := by
    intro p₁ q₁ p₂ q₂ z
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c =>
      rw [bidegComp_btmul, btMapLin_btmul, btMapLin_btmul, bidegComp_btmul,
        LinearMap.id_apply, LinearMap.id_apply, ydBidegProj_ydRadfordProj]
  conv_lhs => rw [ydCoinvComul_apply, ydComul_bidegSpace_sum hb, map_sum]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun q₁ _ ↦ by rw [hcomm, ← ydCoinvComul_apply]

theorem ydCoinvCoact_ydAdAct_max {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥)
    {a d : G} {u : YDNicholsAlgebra K G M₁} {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hu : u ∈ weightSpace K G (YDNicholsAlgebra K G M₁) a)
    (hr : r ∈ ydCoinvBideg K G M₁ M₂ m 1)
    (hrw : r ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) d) :
    btMapLin LinearMap.id (ydBidegProj K G M₁ M₂ m 1 ∘ₗ ydRadfordProj K G M₁ M₂)
      (btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap (ydComul K G M₁ u) *
        ydCoinvCoact K G M₁ M₂ r) =
    BraidedTensor.btmul (MonoidAlgebra.single (a * d * a⁻¹) (1 : K) • u)
      (MonoidAlgebra.single a (1 : K) • r) := by
  have hcomp : btMapLin (G := G) (LinearMap.id (R := K) (M := YDNicholsAlgebra K G M₁))
      (ydBidegProj K G M₁ M₂ m 1) ∘ₗ btMapLin (G := G) LinearMap.id (ydRadfordProj K G M₁ M₂) =
      btMapLin (G := G) LinearMap.id (ydBidegProj K G M₁ M₂ m 1 ∘ₗ ydRadfordProj K G M₁ M₂) := by
    rw [← btMapLin_comp, LinearMap.id_comp]
  have h1 := congrArg (btMapLin LinearMap.id (ydBidegProj K G M₁ M₂ m 1))
    (ydCoinvCoact_ydAdAct_eq u hr.1)
  rw [← LinearMap.comp_apply, hcomp] at h1
  rw [h1]
  have hzero_ad : ∀ (u₁ : YDNicholsAlgebra K G M₁) (k : G),
      ydAdAct K G M₁ M₂ u₁ (MonoidAlgebra.single k (1 : K) • r) =
        ydCounit K G M₁ u₁ • (MonoidAlgebra.single k (1 : K) • r) := fun u₁ k ↦ by
    obtain ⟨s, _, hs⟩ := exists_finset_sum_ydDegProj u₁
    have hkr := (isYDSubmodule_ydCoinvBideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) m 1).1 k hr
    conv_lhs => rw [hs, map_sum, LinearMap.sum_apply]
    conv_rhs => rw [hs, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0
      rw [ydDegProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one,
        map_smul (ydAdAct K G M₁ M₂), LinearMap.smul_apply, ydAdAct_apply, map_one, one_mul,
        ydRadfordProj_of_mem_ydCoinv hkr.1, map_smul, map_one, smul_eq_mul, mul_one]
    · have hmem : ydAdAct K G M₁ M₂ (ydDegProj K G M₁ j u₁)
          (MonoidAlgebra.single k (1 : K) • r) ∈ ydCoinvBideg K G M₁ M₂ (j + m) 1 :=
        ⟨ydAdAct_mem_ydCoinv _ _, ydAdAct_mem_ydBidegSpace (ydDegProj_mem_ydDegSpace j u₁) hkr.2⟩
      rw [hmax (j + m) (by omega), Submodule.mem_bot] at hmem
      rw [hmem, ydCounit_eq_zero_of_mem_ydDegSpace hj0 (ydDegProj_mem_ydDegSpace j u₁), zero_smul]
  let Fk (k : G) : YDNicholsAlgebra K G M₁ →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)) :=
    btMapLin LinearMap.id (ydBidegProj K G M₁ M₂ m 1 ∘ₗ ydRadfordProj K G M₁ M₂) ∘ₗ
      ydCoinvCoactMulOne (ydCoinvCoact K G M₁ M₂ (MonoidAlgebra.single k (1 : K) • r))
  have hstep : ∀ w : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
      btMapLin LinearMap.id (ydBidegProj K G M₁ M₂ m 1) (ydCoinvCoactAdRhs r w) =
      ∑ k ∈ (weightDecomposition K G (YDNicholsAlgebra K G M₁)
          (BraidedTensor.counitLeft (ydCounit K G M₁)
            (ydCounit_single_one_smul (K := K) (G := G)) w)).support,
        Fk k (weightProj K G (YDNicholsAlgebra K G M₁) k
          (BraidedTensor.counitLeft (ydCounit K G M₁)
            (ydCounit_single_one_smul (K := K) (G := G)) w)) := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ ha hb =>
      rw [map_add, map_add, ha, hb, map_add]; exact (sum_weightProj_add Fk _ _).symm
    | btmul_case u₁ u₂ =>
      rw [ydCoinvCoactAdRhs_btmul, BraidedTensor.counitLeft_btmul, map_sum,
        sum_weightProj_smul Fk, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fk, ydCoinvCoactMulOne, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hzero_ad u₁ k, map_smul, smul_mul_assoc, map_smul, map_smul, ← LinearMap.comp_apply,
        hcomp]
  rw [hstep (ydComul K G M₁ u), counitLeft_ydComul]
  have hsingle : ∑ k ∈ (weightDecomposition K G (YDNicholsAlgebra K G M₁) u).support,
      Fk k (weightProj K G (YDNicholsAlgebra K G M₁) k u) = Fk a u := by
    by_cases ha : a ∈ (weightDecomposition K G (YDNicholsAlgebra K G M₁) u).support
    · rw [Finset.sum_eq_single a (fun k _ hka ↦ by rw [weightProj_of_mem_of_ne hka hu, map_zero])
        (fun h ↦ absurd ha h), weightProj_of_mem hu]
    · have hu0 : u = 0 := by
        rw [← weightProj_of_mem hu, ← weightDecomposition_apply]
        exact Finsupp.notMem_support_iff.mp ha
      rw [hu0, map_zero, Finsupp.support_zero, Finset.sum_empty, map_zero]
  rw [hsingle]
  dsimp only [Fk, ydCoinvCoactMulOne, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have har := (isYDSubmodule_ydCoinvBideg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) m 1).1 a hr
  have harw : MonoidAlgebra.single a (1 : K) • r ∈
      weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (a * d * a⁻¹) := by
    simpa [conjAct_apply] using ydAct_mem_weightSpace a d hrw
  rw [ydCoinvCoact_bidegSpace_sum har.2, Finset.sum_mul, map_sum, Finset.sum_eq_single 0]
  · rw [Nat.sub_zero]
    have haux : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)),
        btMapLin (ydDegProj K G M₁ 0) (ydBidegProj K G M₁ M₂ m 1) z =
          BraidedTensor.btmul 1 (ydBidegProj K G M₁ M₂ m 1
            (BraidedTensor.counitLeft (ydCounit K G M₁)
              (ydCounit_single_one_smul (K := K) (G := G)) z)) := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, BraidedTensor.btmul_add, h₁, h₂]
      | btmul_case x y =>
        rw [btMapLin_btmul, ydDegProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one,
          BraidedTensor.counitLeft_btmul, map_smul, BraidedTensor.smul_btmul,
          BraidedTensor.btmul_smul]
    rw [haux, counitLeft_ydCoinvCoact, ydBidegProj_of_mem har.2,
      BraidedTensor.btmul_mul_btmul_of_mem_weightSpace harw, one_mul, mul_one, btMapLin_btmul,
      LinearMap.id_apply, LinearMap.comp_apply, ydRadfordProj_of_mem_ydCoinv har.1,
      ydBidegProj_of_mem har.2]
  · intro p₁ hp₁ hp1
    have hkill : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)),
        btMapLin LinearMap.id (ydBidegProj K G M₁ M₂ m 1 ∘ₗ ydRadfordProj K G M₁ M₂)
          (btMapLin (ydDegProj K G M₁ p₁) (ydBidegProj K G M₁ M₂ (m - p₁) 1) z *
            BraidedTensor.btmul u 1) = 0 := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂, add_zero]
      | btmul_case x y =>
        rw [btMapLin_btmul]
        set y' := ydBidegProj K G M₁ M₂ (m - p₁) 1 y
        rw [← weightDecomposition_sum (R := K) (G := G) y', Finsupp.sum,
          BraidedTensor.btmul_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [weightDecomposition_apply]
        have hy' := weightProj_mem_weightSpace (R := K) (G := G) k y'
        have hmem := ydRadfordProj_mem_ydBidegSpace
          (weightProj_mem_ydBidegSpace k (ydBidegProj_mem (m - p₁) 1 y))
        have hne : (m, 1) ≠ (m - p₁, 1) := fun h ↦ by
          have := congrArg Prod.fst h; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁); omega
        rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hy', mul_one, btMapLin_btmul,
          LinearMap.id_apply, LinearMap.comp_apply, ydBidegProj_of_mem_of_ne hne hmem,
          BraidedTensor.btmul_zero]
    exact hkill _
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

end CoinvariantBialgebra

end NicholsAlgebra
