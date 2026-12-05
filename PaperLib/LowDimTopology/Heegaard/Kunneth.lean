module

public import PaperLib.LowDimTopology.Heegaard.ConnectedSum.Homology

import PaperLib.LowDimTopology.Heegaard.ConnectedSum.DisjointSum
import PaperLib.LowDimTopology.Heegaard.SpincGrading.Basic
import PaperLib.LowDimTopology.Heegaard.SpincGrading.MaslovIntegrality
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Leibniz Chain Differential and Künneth Theorem for Nice Heegaard Diagrams

This module proves the hat-domain splitting, Leibniz tensor-product differential formula,
square-zero preservation, and algebraic `ZMod 2` Künneth isomorphism and dimension product formula
for disjoint and pointed connected sums of weakly admissible nice Heegaard region systems.

## Main declarations

- `TauCeti.HeegaardRegionSystem.disjointSumChainEquivTensor`,
  `TauCeti.HeegaardRegionSystem.connectedSumChainEquivTensor`: tensor hat-chain equivalences.
- `TauCeti.HeegaardRegionSystem.mem_hatDomains_disjointSum_iff`,
  `TauCeti.HeegaardRegionSystem.disjointSumChainEquivTensor_symm_comp_hatDifferential`,
  `TauCeti.HeegaardRegionSystem.connectedSumChainEquivTensor_symm_comp_hatDifferential`: hat-domain
  splitting and Leibniz tensor-product differential formulas.
- `TauCeti.HeegaardRegionSystem.hatDifferential_disjointSum_comp_self`,
  `TauCeti.HeegaardRegionSystem.hatDifferential_connectedSum_comp_self`,
  `TauCeti.HeegaardRegionSystem.hatHomologyDisjointSumEquivTensor`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_disjointSum`,
  `TauCeti.HeegaardRegionSystem.hatHomologyConnectedSumEquivTensor`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_connectedSum`: square-zero preservation,
  canonical `ZMod 2` Künneth homology isomorphisms, and dimension product formulas.
- `TauCeti.HeegaardRegionSystem.finrank_hatHomology_circleTimesSphere_connectedSum`,
  `TauCeti.HeegaardRegionSystem.hatDifferential_trefoil_connectedSum_circleTimesSphere_ne_zero`,
  `TauCeti.HeegaardRegionSystem.finrank_hatHomology_trefoil_connectedSum_circleTimesSphere`:
  genus-`2` evaluations and active non-zero differential Künneth witness.
-/

public section

open TensorProduct

private local instance instFactNatPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Algebraic Künneth isomorphism for square-zero endomorphisms over `ZMod 2` -/
section AlgebraicKunneth

private theorem zmodTwo_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, (by decide : (1 : ZMod 2) + 1 = 0), zero_smul]

private theorem zmodTwo_neg_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x :=
  (eq_neg_of_add_eq_zero_left (zmodTwo_add_self x)).symm

private abbrev endoHomology {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (d : V →ₗ[ZMod 2] V) :=
  LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

private noncomputable def endoHomologyMk {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (d : V →ₗ[ZMod 2] V) : LinearMap.ker d →ₗ[ZMod 2] endoHomology d :=
  ((LinearMap.range d).comap (LinearMap.ker d).subtype).mkQ

private theorem exists_sdr_of_comp_self_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {d : V →ₗ[ZMod 2] V} (hd : d ∘ₗ d = 0) :
    ∃ (r : V →ₗ[ZMod 2] endoHomology d) (jH : endoHomology d →ₗ[ZMod 2] LinearMap.ker d)
      (s : V →ₗ[ZMod 2] V), (∀ z : LinearMap.ker d, r z.1 = endoHomologyMk d z) ∧ r ∘ₗ d = 0 ∧
      endoHomologyMk d ∘ₗ jH = LinearMap.id ∧
      d ∘ₗ s + s ∘ₗ d = LinearMap.id - (LinearMap.ker d).subtype ∘ₗ jH ∘ₗ r := by
  let K := LinearMap.ker d; let B := LinearMap.range d; let B' := B.comap K.subtype
  have hBK : B ≤ K := by rintro _ ⟨v, rfl⟩; exact LinearMap.congr_fun hd v
  obtain ⟨C, hKC⟩ := K.exists_isCompl; obtain ⟨Hsub, hBH⟩ := B'.exists_isCompl
  let pK := K.projectionOnto C hKC; let r := endoHomologyMk d ∘ₗ pK
  let jH := Hsub.subtype ∘ₗ (B'.quotientEquivOfIsCompl Hsub hBH).toLinearMap
  let dC : C →ₗ[ZMod 2] B := (d ∘ₗ C.subtype).codRestrict B fun c ↦ ⟨c.1, rfl⟩
  have hdC_bij : Function.Bijective dC := ⟨fun c₁ c₂ h ↦ by
      have hd0 : d (c₁.1 - c₂.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
      have hmem0 : (c₁ - c₂ : C).1 ∈ K ⊓ C := ⟨hd0, (c₁ - c₂).2⟩
      rw [hKC.inf_eq_bot, Submodule.mem_bot] at hmem0; exact sub_eq_zero.mp (Subtype.ext hmem0),
    fun ⟨y, v, hv⟩ ↦ ⟨C.projectionOnto K hKC.symm v, Subtype.ext <| by
      change d ((C.projection K hKC.symm) v) = y
      rw [← K.projection_add_projection_eq_self hKC v, map_add,
        show d (K.projection C hKC v) = 0 from K.projection_apply_mem hKC v, zero_add] at hv
      exact hv⟩⟩
  let invDC : B ≃ₗ[ZMod 2] C := (LinearEquiv.ofBijective dC hdC_bij).symm
  let pB' := B'.projectionOnto Hsub hBH
  let toB : B' →ₗ[ZMod 2] B := (K.subtype ∘ₗ B'.subtype).codRestrict B fun x ↦ x.2
  let s : V →ₗ[ZMod 2] V := C.subtype ∘ₗ invDC.toLinearMap ∘ₗ toB ∘ₗ pB' ∘ₗ pK
  refine ⟨r, jH, s, fun z ↦ congrArg (endoHomologyMk d) (Submodule.projectionOnto_apply_left hKC z),
    LinearMap.ext fun v ↦ ?_, LinearMap.ext fun q ↦ B'.mk_quotientEquivOfIsCompl_apply hBH q,
    LinearMap.ext fun v ↦ ?_⟩
  · change endoHomologyMk d (pK (d v)) = 0
    rw [Submodule.projectionOnto_apply_left hKC ⟨d v, hBK ⟨v, rfl⟩⟩, endoHomologyMk,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨v, rfl⟩
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
    have hv_split : (pK v : V) + (C.projectionOnto K hKC.symm v : V) = v :=
      K.projection_add_projection_eq_self hKC v
    have hd_sv : d (s v) = ((pB' (pK v) : K) : V) := congrArg Subtype.val
      ((LinearEquiv.ofBijective dC hdC_bij).apply_symm_apply (toB (pB' (pK v))))
    have hdv_eq : d v = d (C.projectionOnto K hKC.symm v : V) := by
      nth_rw 1 [← hv_split, map_add]; rw [show d (pK v : V) = 0 from (pK v).2, zero_add]
    have hdvK : d v ∈ K := hBK ⟨v, rfl⟩; have hdvB' : (⟨d v, hdvK⟩ : K) ∈ B' := ⟨v, rfl⟩
    have hs_dv : s (d v) = (C.projectionOnto K hKC.symm v : V) := by
      dsimp only [s, LinearMap.comp_apply]
      rw [Submodule.projectionOnto_apply_left hKC ⟨d v, hdvK⟩,
        Submodule.projectionOnto_apply_left hBH ⟨⟨d v, hdvK⟩, hdvB'⟩,
        show toB ⟨⟨d v, hdvK⟩, hdvB'⟩ = dC (C.projectionOnto K hKC.symm v) from Subtype.ext hdv_eq,
        LinearEquiv.coe_coe,
        show invDC (dC (C.projectionOnto K hKC.symm v)) = C.projectionOnto K hKC.symm v from
          (LinearEquiv.ofBijective dC hdC_bij).symm_apply_apply _]; rfl
    rw [hd_sv, hs_dv,
      show (K.subtype (jH (r v)) : V) = ((Hsub.projectionOnto B' hBH.symm (pK v) : K) : V) from rfl,
      eq_sub_iff_add_eq]
    have hk_val : ((pB' (pK v) : K) : V) + ((Hsub.projectionOnto B' hBH.symm (pK v) : K) : V) =
        (pK v : V) := congrArg Subtype.val (B'.projection_add_projection_eq_self hBH (pK v))
    calc ((pB' (pK v) : K) : V) + (C.projectionOnto K hKC.symm v : V) +
          ((Hsub.projectionOnto B' hBH.symm (pK v) : K) : V)
        = (((pB' (pK v) : K) : V) + ((Hsub.projectionOnto B' hBH.symm (pK v) : K) : V)) +
            (C.projectionOnto K hKC.symm v : V) := by abel
      _ = (pK v : V) + (C.projectionOnto K hKC.symm v : V) := by rw [hk_val]
      _ = v := hv_split

section TwoSpaces
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
  [AddCommGroup V₂] [Module (ZMod 2) V₂]

private noncomputable def leibnizEndo (d₁ : V₁ →ₗ[ZMod 2] V₁) (d₂ : V₂ →ₗ[ZMod 2] V₂) :
    (V₁ ⊗[ZMod 2] V₂) →ₗ[ZMod 2] (V₁ ⊗[ZMod 2] V₂) :=
  TensorProduct.map d₁ LinearMap.id + TensorProduct.map LinearMap.id d₂

private theorem leibnizEndo_tmul (d₁ : V₁ →ₗ[ZMod 2] V₁) (d₂ : V₂ →ₗ[ZMod 2] V₂)
    (v₁ : V₁) (v₂ : V₂) : leibnizEndo d₁ d₂ (v₁ ⊗ₜ v₂) = d₁ v₁ ⊗ₜ v₂ + v₁ ⊗ₜ d₂ v₂ := rfl

private theorem leibnizEndo_tmul_of_ker {d₁ : V₁ →ₗ[ZMod 2] V₁} {d₂ : V₂ →ₗ[ZMod 2] V₂}
    {v₁ : V₁} {v₂ : V₂} (h₁ : d₁ v₁ = 0) (h₂ : d₂ v₂ = 0) :
    v₁ ⊗ₜ[ZMod 2] v₂ ∈ LinearMap.ker (leibnizEndo d₁ d₂) := by
  change leibnizEndo d₁ d₂ (v₁ ⊗ₜ v₂) = 0
  rw [leibnizEndo_tmul, h₁, h₂, zero_tmul, tmul_zero, add_zero]

private theorem leibnizEndo_comp_self {d₁ : V₁ →ₗ[ZMod 2] V₁} {d₂ : V₂ →ₗ[ZMod 2] V₂}
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0) : leibnizEndo d₁ d₂ ∘ₗ leibnizEndo d₁ d₂ = 0 :=
  TensorProduct.ext' fun v₁ v₂ ↦ by
    simp only [LinearMap.comp_apply, leibnizEndo_tmul, map_add, LinearMap.zero_apply]
    rw [show d₁ (d₁ v₁) = 0 from LinearMap.congr_fun hd₁ v₁,
      show d₂ (d₂ v₂) = 0 from LinearMap.congr_fun hd₂ v₂,
      zero_tmul, tmul_zero, zero_add, add_zero, zmodTwo_add_self]

private noncomputable def cycleCrossToHomology (d₁ : V₁ →ₗ[ZMod 2] V₁) (d₂ : V₂ →ₗ[ZMod 2] V₂) :
    LinearMap.ker d₁ ⊗[ZMod 2] LinearMap.ker d₂ →ₗ[ZMod 2] endoHomology (leibnizEndo d₁ d₂) :=
  endoHomologyMk (leibnizEndo d₁ d₂) ∘ₗ
    (TensorProduct.map (LinearMap.ker d₁).subtype (LinearMap.ker d₂).subtype).codRestrict
      (LinearMap.ker (leibnizEndo d₁ d₂)) fun t ↦
        t.inductionOn (fun z₁ z₂ ↦ leibnizEndo_tmul_of_ker z₁.2 z₂.2)
          (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)

private noncomputable def endoHomologyCross (d₁ : V₁ →ₗ[ZMod 2] V₁) (d₂ : V₂ →ₗ[ZMod 2] V₂) :
    endoHomology d₁ ⊗[ZMod 2] endoHomology d₂ →ₗ[ZMod 2] endoHomology (leibnizEndo d₁ d₂) :=
  (Submodule.liftQ _ (cycleCrossToHomology d₁ d₂) (sup_le_iff.mpr ⟨by
      rintro _ ⟨t, rfl⟩; refine t.inductionOn (fun b₁ z₂ ↦ ?_)
        (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      obtain ⟨v₁, hv₁⟩ := b₁.2
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v₁ ⊗ₜ z₂.1, by
        rw [leibnizEndo_tmul, show d₂ z₂.1 = 0 from z₂.2, tmul_zero, add_zero, hv₁]; rfl⟩,
    by
      rintro _ ⟨t, rfl⟩; refine t.inductionOn (fun z₁ b₂ ↦ ?_)
        (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      obtain ⟨v₂, hv₂⟩ := b₂.2
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z₁.1 ⊗ₜ v₂, by
        rw [leibnizEndo_tmul, show d₁ z₁.1 = 0 from z₁.2, zero_tmul, zero_add, hv₂]; rfl⟩⟩)) ∘ₗ
    (TensorProduct.quotientTensorQuotientEquiv
      ((LinearMap.range d₁).comap (LinearMap.ker d₁).subtype)
      ((LinearMap.range d₂).comap (LinearMap.ker d₂).subtype)).toLinearMap

private theorem endoHomologyCross_tmul_mk (d₁ : V₁ →ₗ[ZMod 2] V₁) (d₂ : V₂ →ₗ[ZMod 2] V₂)
    (z₁ : LinearMap.ker d₁) (z₂ : LinearMap.ker d₂) :
    endoHomologyCross d₁ d₂ (endoHomologyMk d₁ z₁ ⊗ₜ endoHomologyMk d₂ z₂) =
      endoHomologyMk (leibnizEndo d₁ d₂) ⟨z₁.1 ⊗ₜ z₂.1, leibnizEndo_tmul_of_ker z₁.2 z₂.2⟩ := by
  dsimp only [endoHomologyCross, endoHomologyMk, Submodule.mkQ_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [TensorProduct.quotientTensorQuotientEquiv_apply_tmul_mk_tmul_mk, Submodule.liftQ_apply]; rfl

private theorem bijective_endoHomologyCross {d₁ : V₁ →ₗ[ZMod 2] V₁} {d₂ : V₂ →ₗ[ZMod 2] V₂}
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0) :
    Function.Bijective (endoHomologyCross d₁ d₂) := by
  obtain ⟨r₁, jH₁, s₁, hr₁_ker, hr₁_d, hjH₁_mk, hsdr₁⟩ := exists_sdr_of_comp_self_eq_zero hd₁
  obtain ⟨r₂, jH₂, s₂, hr₂_ker, hr₂_d, hjH₂_mk, hsdr₂⟩ := exists_sdr_of_comp_self_eq_zero hd₂
  let j₁ := (LinearMap.ker d₁).subtype ∘ₗ jH₁; let j₂ := (LinearMap.ker d₂).subtype ∘ₗ jH₂
  let D := leibnizEndo d₁ d₂; let Rmap := TensorProduct.map r₁ r₂
  have hR_bdry : Rmap ∘ₗ D = 0 := TensorProduct.ext' fun v₁ v₂ ↦ by
    simp only [Rmap, D, leibnizEndo_tmul, LinearMap.comp_apply, TensorProduct.map_tmul, map_add,
      LinearMap.zero_apply]
    rw [show r₁ (d₁ v₁) = 0 from LinearMap.congr_fun hr₁_d v₁,
      show r₂ (d₂ v₂) = 0 from LinearMap.congr_fun hr₂_d v₂, zero_tmul, tmul_zero, add_zero]
  let invMap : endoHomology D →ₗ[ZMod 2] endoHomology d₁ ⊗[ZMod 2] endoHomology d₂ :=
    Submodule.liftQ _ (Rmap ∘ₗ (LinearMap.ker D).subtype) fun z ⟨b, hb⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        show (z : V₁ ⊗[ZMod 2] V₂) = D b from hb.symm]
      exact LinearMap.congr_fun hR_bdry b
  have hleft : invMap ∘ₗ endoHomologyCross d₁ d₂ = LinearMap.id :=
    TensorProduct.ext' fun q₁ q₂ ↦ by
      obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      change invMap (endoHomologyCross d₁ d₂ (endoHomologyMk d₁ z₁ ⊗ₜ endoHomologyMk d₂ z₂)) =
        endoHomologyMk d₁ z₁ ⊗ₜ endoHomologyMk d₂ z₂
      rw [endoHomologyCross_tmul_mk]; exact congrArg₂ (· ⊗ₜ ·) (hr₁_ker z₁) (hr₂_ker z₂)
  have hright : endoHomologyCross d₁ d₂ ∘ₗ invMap = LinearMap.id := by
    let S := TensorProduct.map s₁ LinearMap.id + TensorProduct.map (j₁ ∘ₗ r₁) s₂
    have hDS : D ∘ₗ S + S ∘ₗ D = LinearMap.id - TensorProduct.map (j₁ ∘ₗ r₁) (j₂ ∘ₗ r₂) :=
      TensorProduct.ext' fun v₁ v₂ ↦ by
        simp only [D, leibnizEndo_tmul, S, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.map_tmul, map_add]
        rw [show d₁ (j₁ (r₁ v₁)) = 0 from (jH₁ (r₁ v₁)).2,
          show r₁ (d₁ v₁) = 0 from LinearMap.congr_fun hr₁_d v₁, map_zero, zero_tmul]
        have hsub₁ : d₁ (s₁ v₁) + s₁ (d₁ v₁) = v₁ + j₁ (r₁ v₁) := by
          have hs := LinearMap.congr_fun hsdr₁ v₁
          simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.id_apply] at hs; rw [hs, sub_eq_add_neg, zmodTwo_neg_eq]; rfl
        have hsub₂ : d₂ (s₂ v₂) + s₂ (d₂ v₂) = v₂ + j₂ (r₂ v₂) := by
          have hs := LinearMap.congr_fun hsdr₂ v₂
          simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.id_apply] at hs; rw [hs, sub_eq_add_neg, zmodTwo_neg_eq]; rfl
        have hlhs :
            (d₁ (s₁ v₁) ⊗ₜ[ZMod 2] v₂ + s₁ v₁ ⊗ₜ[ZMod 2] d₂ v₂ +
                (0 + j₁ (r₁ v₁) ⊗ₜ[ZMod 2] d₂ (s₂ v₂))) +
              (s₁ (d₁ v₁) ⊗ₜ[ZMod 2] v₂ + 0 +
                (s₁ v₁ ⊗ₜ[ZMod 2] d₂ v₂ + j₁ (r₁ v₁) ⊗ₜ[ZMod 2] s₂ (d₂ v₂))) =
            (d₁ (s₁ v₁) + s₁ (d₁ v₁)) ⊗ₜ[ZMod 2] v₂ +
              (s₁ v₁ ⊗ₜ[ZMod 2] d₂ v₂ + s₁ v₁ ⊗ₜ[ZMod 2] d₂ v₂) +
              j₁ (r₁ v₁) ⊗ₜ[ZMod 2] (d₂ (s₂ v₂) + s₂ (d₂ v₂)) := by rw [add_tmul, tmul_add]; abel
        rw [hlhs, zmodTwo_add_self, add_zero, hsub₁, hsub₂, add_tmul, tmul_add, sub_eq_add_neg,
          zmodTwo_neg_eq]
        calc v₁ ⊗ₜ[ZMod 2] v₂ + j₁ (r₁ v₁) ⊗ₜ[ZMod 2] v₂ +
              (j₁ (r₁ v₁) ⊗ₜ[ZMod 2] v₂ + j₁ (r₁ v₁) ⊗ₜ[ZMod 2] j₂ (r₂ v₂))
            = v₁ ⊗ₜ[ZMod 2] v₂ + (j₁ (r₁ v₁) ⊗ₜ[ZMod 2] v₂ + j₁ (r₁ v₁) ⊗ₜ[ZMod 2] v₂) +
                j₁ (r₁ v₁) ⊗ₜ[ZMod 2] j₂ (r₂ v₂) := by abel
          _ = v₁ ⊗ₜ[ZMod 2] v₂ + j₁ (r₁ v₁) ⊗ₜ[ZMod 2] j₂ (r₂ v₂) := by
              rw [zmodTwo_add_self, add_zero]
    let Jcycle := (TensorProduct.map (j₁ ∘ₗ r₁) (j₂ ∘ₗ r₂)).codRestrict (LinearMap.ker D) fun t ↦
      t.inductionOn (fun v₁ v₂ ↦ leibnizEndo_tmul_of_ker (jH₁ (r₁ v₁)).2 (jH₂ (r₂ v₂)).2)
        (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    have hcross_R : endoHomologyCross d₁ d₂ ∘ₗ Rmap = endoHomologyMk D ∘ₗ Jcycle :=
      TensorProduct.ext' fun v₁ v₂ ↦ by
        simp only [Rmap, LinearMap.comp_apply, TensorProduct.map_tmul]
        have hm₁ : r₁ v₁ = endoHomologyMk d₁ (jH₁ (r₁ v₁)) :=
          (LinearMap.congr_fun hjH₁_mk (r₁ v₁)).symm
        have hm₂ : r₂ v₂ = endoHomologyMk d₂ (jH₂ (r₂ v₂)) :=
          (LinearMap.congr_fun hjH₂_mk (r₂ v₂)).symm
        nth_rw 1 [hm₁, hm₂]; rw [endoHomologyCross_tmul_mk]; rfl
    refine LinearMap.ext fun q ↦ ?_; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (endoHomologyCross d₁ d₂ ∘ₗ Rmap) z.1 = endoHomologyMk D z
    rw [hcross_R, LinearMap.comp_apply, endoHomologyMk, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    have hDS_z := LinearMap.congr_fun hDS z.1
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply] at hDS_z
    rw [show D z.1 = 0 from z.2, map_zero, add_zero] at hDS_z
    exact ⟨-S z.1, by rw [map_neg, hDS_z, neg_sub]; rfl⟩
  exact Function.bijective_iff_has_inverse.mpr
    ⟨invMap, LinearMap.congr_fun hleft, LinearMap.congr_fun hright⟩

end TwoSpaces

private noncomputable def endoHomologyEquivOfConj {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {dV : V →ₗ[ZMod 2] V} {dW : W →ₗ[ZMod 2] W} (e : V ≃ₗ[ZMod 2] W)
    (hconj : e.symm.toLinearMap ∘ₗ dW ∘ₗ e.toLinearMap = dV) :
    endoHomology dV ≃ₗ[ZMod 2] endoHomology dW := by
  have hcomm : ∀ v : V, dW (e v) = e (dV v) := fun v ↦
    (e.eq_symm_apply.mp (by simpa using (LinearMap.congr_fun hconj v).symm)).symm
  have hker : ∀ v : V, e v ∈ LinearMap.ker dW ↔ v ∈ LinearMap.ker dV := fun v ↦ by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hcomm v, LinearEquiv.map_eq_zero_iff]
  let eK : LinearMap.ker dV ≃ₗ[ZMod 2] LinearMap.ker dW :=
    { toFun := fun z ↦ ⟨e z.1, (hker z.1).mpr z.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      invFun := fun z ↦ ⟨e.symm z.1, (hker (e.symm z.1)).mp (by simp [z.2])⟩
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1) }
  refine Submodule.Quotient.equiv _ _ eK ?_; ext z
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.mem_range, LinearEquiv.coe_coe]
  exact ⟨fun ⟨w, ⟨b, hb⟩, hw⟩ ↦ ⟨e b, by subst hw; change dW (e b) = e w.1; rw [hcomm b, hb]⟩,
    fun ⟨b, hb⟩ ↦ ⟨eK.symm z, ⟨e.symm b, e.injective (by
      rw [← hcomm (e.symm b), e.apply_symm_apply, hb]; exact (e.apply_symm_apply z.1).symm)⟩,
      eK.apply_symm_apply z⟩⟩

end AlgebraicKunneth

namespace TauCeti.HeegaardRegionSystem

/-! ### Tensor chain isomorphisms, hat-domain splitting, and Leibniz differential -/
section DisjointSumChainTensor

variable {n₁ n₂ : ℕ} {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
  (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
  (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂) [Nonempty Point₁] [Nonempty Point₂]

/-- Canonical `ZMod 2`-linear isomorphism between the tensor product of the hat chain modules of
`H₁` and `H₂` and that of `H₁.disjointSum H₂`. -/
@[expose] noncomputable def disjointSumChainEquivTensor :
    (H₁.Generator →₀ ZMod 2) ⊗[ZMod 2] (H₂.Generator →₀ ZMod 2) ≃ₗ[ZMod 2]
      ((H₁.disjointSum H₂).Generator →₀ ZMod 2) :=
  finsuppTensorFinsupp' (ZMod 2) H₁.Generator H₂.Generator ≪≫ₗ
    Finsupp.domLCongr (H₁.disjointSumGeneratorEquiv H₂).symm

/-- Defining formula for `TauCeti.HeegaardRegionSystem.disjointSumChainEquivTensor`. -/
theorem disjointSumChainEquivTensor_def :
    H₁.disjointSumChainEquivTensor H₂ =
      (finsuppTensorFinsupp' (ZMod 2) H₁.Generator H₂.Generator ≪≫ₗ
        Finsupp.domLCongr (H₁.disjointSumGeneratorEquiv H₂).symm) := rfl

/-- Coordinate evaluation of `disjointSumChainEquivTensor (c₁ ⊗ₜ c₂)` at `(x₁, x₂)`. -/
@[simp, grind =] theorem disjointSumChainEquivTensor_tmul_apply (c₁ : H₁.Generator →₀ ZMod 2)
    (c₂ : H₂.Generator →₀ ZMod 2) (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    H₁.disjointSumChainEquivTensor H₂ (c₁ ⊗ₜ c₂)
        ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂)) = c₁ x₁ * c₂ x₂ := by
  simp [disjointSumChainEquivTensor, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]

/-- `disjointSumChainEquivTensor` sends `Finsupp.single x₁ a ⊗ₜ Finsupp.single x₂ b` to the
corresponding single generator chain with coefficient `a * b`. -/
@[simp, grind =] theorem disjointSumChainEquivTensor_single_tmul_single (x₁ : H₁.Generator)
    (a : ZMod 2) (x₂ : H₂.Generator) (b : ZMod 2) :
    H₁.disjointSumChainEquivTensor H₂ (Finsupp.single x₁ a ⊗ₜ Finsupp.single x₂ b) =
      Finsupp.single ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂)) (a * b) := by
  simp [disjointSumChainEquivTensor]

/-- Action of `(disjointSumChainEquivTensor).symm` on a single-generator chain. -/
@[simp, grind =] theorem disjointSumChainEquivTensor_symm_single
    (g : (H₁.disjointSum H₂).Generator) (c : ZMod 2) :
    (H₁.disjointSumChainEquivTensor H₂).symm (Finsupp.single g c) =
      Finsupp.single (H₁.disjointSumGeneratorEquiv H₂ g).1 c ⊗ₜ
        Finsupp.single (H₁.disjointSumGeneratorEquiv H₂ g).2 1 := by
  simp only [disjointSumChainEquivTensor, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Finsupp.domLCongr_symm, Equiv.symm_symm, Finsupp.domLCongr_single]
  exact finsuppTensorFinsupp'_symm_single_eq_tmul_single_one (ZMod 2) H₁.Generator H₂.Generator
    (H₁.disjointSumGeneratorEquiv H₂ g) c

end DisjointSumChainTensor

section ConnectedSumChainTensor

variable {n₁ n₂ : ℕ} {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
  (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
  (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂)
  (z₁ : Basepoint₁) (z₂ : Basepoint₂) [Nonempty Point₁] [Nonempty Point₂]

/-- Canonical `ZMod 2`-linear isomorphism between the tensor product of the hat chain modules of
`H₁` and `H₂` and that of `H₁.connectedSum H₂ z₁ z₂`. -/
@[expose] noncomputable def connectedSumChainEquivTensor :
    (H₁.Generator →₀ ZMod 2) ⊗[ZMod 2] (H₂.Generator →₀ ZMod 2) ≃ₗ[ZMod 2]
      ((H₁.connectedSum H₂ z₁ z₂).Generator →₀ ZMod 2) :=
  H₁.disjointSumChainEquivTensor H₂ ≪≫ₗ (H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂).symm

/-- Defining formula for `TauCeti.HeegaardRegionSystem.connectedSumChainEquivTensor`. -/
theorem connectedSumChainEquivTensor_def :
    H₁.connectedSumChainEquivTensor H₂ z₁ z₂ =
      (H₁.disjointSumChainEquivTensor H₂ ≪≫ₗ
        (H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂).symm) := rfl

/-- Composing `connectedSumChainEquivTensor` with `connectedSumChainEquivDisjointSum` recovers
`disjointSumChainEquivTensor`. -/
@[simp] theorem connectedSumChainEquivDisjointSum_comp_connectedSumChainEquivTensor :
    H₁.connectedSumChainEquivTensor H₂ z₁ z₂ ≪≫ₗ H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂ =
      H₁.disjointSumChainEquivTensor H₂ := by ext c g; simp [connectedSumChainEquivTensor]

/-- `connectedSumChainEquivTensor` sends `Finsupp.single x₁ a ⊗ₜ Finsupp.single x₂ b` to the
corresponding single generator chain with coefficient `a * b`. -/
@[simp, grind =] theorem connectedSumChainEquivTensor_single_tmul_single (x₁ : H₁.Generator)
    (a : ZMod 2) (x₂ : H₂.Generator) (b : ZMod 2) :
    H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (Finsupp.single x₁ a ⊗ₜ Finsupp.single x₂ b) =
      Finsupp.single ((H₁.connectedSumGeneratorEquiv H₂ z₁ z₂).symm (x₁, x₂)) (a * b) := by
  apply (H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂).injective
  simp only [connectedSumChainEquivTensor, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    disjointSumChainEquivTensor_single_tmul_single]
  exact ((Finsupp.domLCongr_single (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂)
    ((H₁.connectedSumGeneratorEquiv H₂ z₁ z₂).symm (x₁, x₂)) (a * b))).symm

/-- Action of `(connectedSumChainEquivTensor).symm` on a single-generator chain. -/
@[simp, grind =] theorem connectedSumChainEquivTensor_symm_single
    (g : (H₁.connectedSum H₂ z₁ z₂).Generator) (c : ZMod 2) :
    (H₁.connectedSumChainEquivTensor H₂ z₁ z₂).symm (Finsupp.single g c) =
      Finsupp.single (H₁.connectedSumGeneratorEquiv H₂ z₁ z₂ g).1 c ⊗ₜ
        Finsupp.single (H₁.connectedSumGeneratorEquiv H₂ z₁ z₂ g).2 1 := by
  simp only [connectedSumChainEquivTensor, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply]
  rw [show H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂ (Finsupp.single g c) =
      Finsupp.single (H₁.connectedSumEquivDisjointSumGen H₂ z₁ z₂ g) c from
    Finsupp.domLCongr_single _ g c, disjointSumChainEquivTensor_symm_single]; rfl

end ConnectedSumChainTensor

section HatHomologyEndoBridge

private noncomputable def hatHomologyEquivEndoHomology {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ) :
    H.hatHomology χ ≃ₗ[ZMod 2] endoHomology (H.hatDifferential χ) := by
  let eC : H.hatCycles χ ≃ₗ[ZMod 2] LinearMap.ker (H.hatDifferential χ) :=
    { toFun := fun z ↦ ⟨z.1, mem_hatCycles_iff.mp z.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun z ↦ ⟨z.1, mem_hatCycles_iff.mpr z.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine Submodule.Quotient.equiv (H.hatBoundariesInCycles χ)
    ((LinearMap.range (H.hatDifferential χ)).comap (LinearMap.ker (H.hatDifferential χ)).subtype)
    eC ?_; ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_hatBoundariesInCycles_iff,
    mem_hatBoundaries_iff, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ (congrArg Subtype.val heq) ▸ hw,
    fun hz ↦ ⟨eC.symm z, hz, Subtype.ext rfl⟩⟩

end HatHomologyEndoBridge

section DisjointSumDisjointBranches

variable {n₁ n₂ : ℕ} {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
  (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
  (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂)
  [Fintype Point₁] [Fintype Point₂] [DecidableEq Region₁] [DecidableEq Region₂]
  [Fintype Region₁] [Fintype Region₂]

/-- Left-moving and right-moving hat-domain branches on `H₁.disjointSum H₂` are disjoint. -/
theorem disjoint_hatDomains_disjointSum_branches (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ)
    (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator) :
    Disjoint
      {D : Region₁ ⊕ Region₂ → ℤ |
        D ∘ Sum.inl ∈ H₁.hatDomains χ₁ x₁ y₁ ∧ D ∘ Sum.inr = 0 ∧ x₂ = y₂}
      {D : Region₁ ⊕ Region₂ → ℤ |
        D ∘ Sum.inl = 0 ∧ x₁ = y₁ ∧ D ∘ Sum.inr ∈ H₂.hatDomains χ₂ x₂ y₂} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have hμ0 := (mem_hatDomains_iff.mp (h₂.1 ▸ h₁.1 : (0 : Region₁ → ℤ) ∈ _)).2.2.2
    rw [map_zero] at hμ0; exact zero_ne_one hμ0

end DisjointSumDisjointBranches

section DisjointSumLeibnizAndKunneth

variable {n₁ n₂ : ℕ} {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
  (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
  (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂)
  [Nonempty Point₁] [Nonempty Point₂] [Fintype Point₁] [Fintype Point₂]
  [DecidableEq Region₁] [DecidableEq Region₂] [Fintype Region₁] [Fintype Region₂]

/-- **Hat-domain splitting on weakly admissible nice disjoint sums**: `hatDomains` on
`H₁.disjointSum H₂` splits into left-moving `(D₁, 0)` (`x₂ = y₂`) and right-moving `(0, D₂)`
(`x₁ = y₁`) domains. -/
theorem mem_hatDomains_disjointSum_iff {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator)
    (D : Region₁ ⊕ Region₂ → ℤ) :
    D ∈ (H₁.disjointSum H₂).hatDomains (Sum.elim χ₁ χ₂)
        ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂))
        ((H₁.disjointSumGeneratorEquiv H₂).symm (y₁, y₂)) ↔
      (D ∘ Sum.inl ∈ H₁.hatDomains χ₁ x₁ y₁ ∧ D ∘ Sum.inr = 0 ∧ x₂ = y₂) ∨
        (D ∘ Sum.inl = 0 ∧ x₁ = y₁ ∧ D ∘ Sum.inr ∈ H₂.hatDomains χ₂ x₂ y₂) := by
  rw [mem_hatDomains_iff, H₁.isDomainBetween_disjointSum_iff H₂, H₁.maslovIndex_disjointSum H₂]
  refine ⟨fun ⟨⟨hdom₁, hdom₂⟩, hz, hD0, hμ⟩ ↦ ?_, ?_⟩
  · have hz₁ : ∀ z₁, (D ∘ Sum.inl) (H₁.basepoint z₁) = 0 := fun z₁ ↦ hz (Sum.inl z₁)
    have hz₂ : ∀ z₂, (D ∘ Sum.inr) (H₂.basepoint z₂) = 0 := fun z₂ ↦ hz (Sum.inr z₂)
    have hD0₁ : 0 ≤ D ∘ Sum.inl := fun r₁ ↦ hD0 (Sum.inl r₁)
    have hD0₂ : 0 ≤ D ∘ Sum.inr := fun r₂ ↦ hD0 (Sum.inr r₂)
    obtain ⟨m₁, hm₁⟩ := hdom₁.exists_int_maslovIndex_eq χ₁
    obtain ⟨m₂, hm₂⟩ := hdom₂.exists_int_maslovIndex_eq χ₂
    have hm₁_nn : 0 ≤ m₁ := by exact_mod_cast hm₁ ▸ hN₁.maslovIndex_nonneg (x := x₁) hD0₁ hz₁
    have hm₂_nn : 0 ≤ m₂ := by exact_mod_cast hm₂ ▸ hN₂.maslovIndex_nonneg (x := x₂) hD0₂ hz₂
    have hsum : m₁ + m₂ = 1 := by exact_mod_cast hm₁ ▸ hm₂ ▸ hμ
    rcases (by omega : (m₁ = 1 ∧ m₂ = 0) ∨ (m₁ = 0 ∧ m₂ = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hμ₂ : H₂.maslovIndex χ₂ x₂ y₂ (D ∘ Sum.inr) ≤ 0 := by rw [hm₂]; norm_num
      exact Or.inl ⟨mem_hatDomains_iff.mpr ⟨hdom₁, hz₁, hD0₁, by simpa using hm₁⟩,
        hN₂.eq_zero_of_maslovIndex_nonpos hW₂ hdom₂ hD0₂ hz₂ hμ₂,
        hN₂.eq_of_maslovIndex_nonpos hdom₂ hD0₂ hz₂ hμ₂⟩
    · have hμ₁ : H₁.maslovIndex χ₁ x₁ y₁ (D ∘ Sum.inl) ≤ 0 := by rw [hm₁]; norm_num
      exact Or.inr ⟨hN₁.eq_zero_of_maslovIndex_nonpos hW₁ hdom₁ hD0₁ hz₁ hμ₁,
        hN₁.eq_of_maslovIndex_nonpos hdom₁ hD0₁ hz₁ hμ₁,
        mem_hatDomains_iff.mpr ⟨hdom₂, hz₂, hD0₂, by simpa using hm₂⟩⟩
  · rintro (⟨h₁, h₂, rfl⟩ | ⟨h₁, rfl, h₂⟩)
    · obtain ⟨hdom₁, hz₁, hD0₁, hμ₁⟩ := mem_hatDomains_iff.mp h₁
      exact ⟨⟨hdom₁, h₂ ▸ H₂.isDomainBetween_zero x₂⟩,
        Sum.forall.mpr ⟨hz₁, fun z₂ ↦ congrFun h₂ (H₂.basepoint z₂)⟩,
        Sum.forall.mpr ⟨hD0₁, fun r₂ ↦ (congrFun h₂ r₂).symm.le⟩,
        by rw [hμ₁, h₂, map_zero, add_zero]⟩
    · obtain ⟨hdom₂, hz₂, hD0₂, hμ₂⟩ := mem_hatDomains_iff.mp h₂
      exact ⟨⟨h₁ ▸ H₁.isDomainBetween_zero x₁, hdom₂⟩,
        Sum.forall.mpr ⟨fun z₁ ↦ congrFun h₁ (H₁.basepoint z₁), hz₂⟩,
        Sum.forall.mpr ⟨fun r₁ ↦ (congrFun h₁ r₁).symm.le, hD0₂⟩,
        by rw [h₁, map_zero, zero_add, hμ₂]⟩

/-- Set-level union decomposition of `hatDomains` on nice weakly admissible disjoint sums. -/
theorem hatDomains_disjointSum_eq_union {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator) :
    (H₁.disjointSum H₂).hatDomains (Sum.elim χ₁ χ₂)
        ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂))
        ((H₁.disjointSumGeneratorEquiv H₂).symm (y₁, y₂)) =
      {D | D ∘ Sum.inl ∈ H₁.hatDomains χ₁ x₁ y₁ ∧ D ∘ Sum.inr = 0 ∧ x₂ = y₂} ∪
        {D | D ∘ Sum.inl = 0 ∧ x₁ = y₁ ∧ D ∘ Sum.inr ∈ H₂.hatDomains χ₂ x₂ y₂} :=
  Set.ext fun D ↦ H₁.mem_hatDomains_disjointSum_iff H₂ hW₁ hW₂ hN₁ hN₂ x₁ y₁ x₂ y₂ D

/-- **Kronecker-delta hat matrix coefficient formula on nice disjoint sums**:
`ĉ((x₁, x₂), (y₁, y₂)) = ĉ₁(x₁, y₁) δ_{x₂, y₂} + δ_{x₁, y₁} ĉ₂(x₂, y₂)`. -/
theorem hatCoefficient_disjointSum [DecidableEq H₁.Generator] [DecidableEq H₂.Generator]
    {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator) :
    (H₁.disjointSum H₂).hatCoefficient (Sum.elim χ₁ χ₂)
        ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂))
        ((H₁.disjointSumGeneratorEquiv H₂).symm (y₁, y₂)) =
      H₁.hatCoefficient χ₁ x₁ y₁ * (if x₂ = y₂ then 1 else 0) +
        (if x₁ = y₁ then 1 else 0) * H₂.hatCoefficient χ₂ x₂ y₂ := by
  let S₁ : Set (Region₁ ⊕ Region₂ → ℤ) :=
    {D | D ∘ Sum.inl ∈ H₁.hatDomains χ₁ x₁ y₁ ∧ D ∘ Sum.inr = 0 ∧ x₂ = y₂}
  let S₂ : Set (Region₁ ⊕ Region₂ → ℤ) :=
    {D | D ∘ Sum.inl = 0 ∧ x₁ = y₁ ∧ D ∘ Sum.inr ∈ H₂.hatDomains χ₂ x₂ y₂}
  have hS := H₁.hatDomains_disjointSum_eq_union H₂ hW₁ hW₂ hN₁ hN₂ x₁ y₁ x₂ y₂
  have hfin := ((H₁.weaklyAdmissible_disjointSum_iff H₂).mpr ⟨hW₁, hW₂⟩).finite_hatDomains
    (Sum.elim χ₁ χ₂) ((H₁.disjointSumGeneratorEquiv H₂).symm (x₁, x₂))
    ((H₁.disjointSumGeneratorEquiv H₂).symm (y₁, y₂))
  have hncard₁ : (S₁.ncard : ZMod 2) =
      H₁.hatCoefficient χ₁ x₁ y₁ * (if x₂ = y₂ then 1 else 0) := by
    split_ifs with hx₂
    · subst hx₂; rw [mul_one, hatCoefficient_def]; congr 1
      exact Set.ncard_congr (fun D _ ↦ D ∘ Sum.inl) (fun _ hD ↦ hD.1)
        (fun D E hD hE heq ↦ funext (Sum.forall.mpr
          ⟨congrFun heq, fun r₂ ↦ (congrFun hD.2.1 r₂).trans (congrFun hE.2.1 r₂).symm⟩))
        (fun D₁ hD₁ ↦ ⟨Sum.elim D₁ 0, ⟨by simpa using hD₁, rfl, rfl⟩, rfl⟩)
    · rw [mul_zero]; simp [show S₁ = ∅ from Set.eq_empty_of_forall_notMem fun _ hD ↦ hx₂ hD.2.2]
  have hncard₂ : (S₂.ncard : ZMod 2) =
      (if x₁ = y₁ then 1 else 0) * H₂.hatCoefficient χ₂ x₂ y₂ := by
    split_ifs with hx₁
    · subst hx₁; rw [one_mul, hatCoefficient_def]; congr 1
      exact Set.ncard_congr (fun D _ ↦ D ∘ Sum.inr) (fun _ hD ↦ hD.2.2)
        (fun D E hD hE heq ↦ funext (Sum.forall.mpr
          ⟨fun r₁ ↦ (congrFun hD.1 r₁).trans (congrFun hE.1 r₁).symm, congrFun heq⟩))
        (fun D₂ hD₂ ↦ ⟨Sum.elim 0 D₂, ⟨rfl, rfl, by simpa using hD₂⟩, rfl⟩)
    · rw [zero_mul]; simp [show S₂ = ∅ from Set.eq_empty_of_forall_notMem fun _ hD ↦ hx₁ hD.2.1]
  rw [hatCoefficient_def, hS,
    Set.ncard_union_eq (H₁.disjoint_hatDomains_disjointSum_branches H₂ χ₁ χ₂ x₁ y₁ x₂ y₂)
      (hfin.subset (hS ▸ Set.subset_union_left)) (hfin.subset (hS ▸ Set.subset_union_right)),
    Nat.cast_add, hncard₁, hncard₂]

/-- **Leibniz differential formula on nice disjoint sums**: conjugating `hatDifferential` on
`H₁.disjointSum H₂` by `disjointSumChainEquivTensor` yields `∂̂₁ ⊗ id + id ⊗ ∂̂₂`. -/
theorem disjointSumChainEquivTensor_symm_comp_hatDifferential {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) :
    (H₁.disjointSumChainEquivTensor H₂).symm.toLinearMap ∘ₗ
        (H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂) ∘ₗ
        (H₁.disjointSumChainEquivTensor H₂).toLinearMap =
      TensorProduct.map (H₁.hatDifferential χ₁) LinearMap.id +
        TensorProduct.map LinearMap.id (H₂.hatDifferential χ₂) := by
  classical
  refine TensorProduct.ext' fun c₁ c₂ ↦ (H₁.disjointSumChainEquivTensor H₂).injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.add_apply, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
  ext g; obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (H₁.disjointSumGeneratorEquiv H₂).symm.surjective g
  rw [Finsupp.add_apply, disjointSumChainEquivTensor_tmul_apply,
    disjointSumChainEquivTensor_tmul_apply, hatDifferential_apply, hatDifferential_apply,
    hatDifferential_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
    ← Equiv.sum_comp (H₁.disjointSumGeneratorEquiv H₂).symm, Fintype.sum_prod_type]
  simp_rw [disjointSumChainEquivTensor_tmul_apply,
    H₁.hatCoefficient_disjointSum H₂ hW₁ hW₂ hN₁ hN₂]
  have hdist : (∑ x₁ : H₁.Generator, ∑ x₂ : H₂.Generator, (c₁ x₁ * c₂ x₂) *
          (H₁.hatCoefficient χ₁ x₁ y₁ * (if x₂ = y₂ then 1 else 0) +
            (if x₁ = y₁ then 1 else 0) * H₂.hatCoefficient χ₂ x₂ y₂)) =
      (∑ x₁ : H₁.Generator, ∑ x₂ : H₂.Generator,
          (c₁ x₁ * H₁.hatCoefficient χ₁ x₁ y₁) * (if x₂ = y₂ then c₂ x₂ else 0)) +
        ∑ x₁ : H₁.Generator, ∑ x₂ : H₂.Generator,
          (if x₁ = y₁ then c₁ x₁ else 0) * (c₂ x₂ * H₂.hatCoefficient χ₂ x₂ y₂) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
  rw [hdist]; congr 1
  · simp_rw [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]

/-- Action of `hatDifferential` on a pure tensor image under `disjointSumChainEquivTensor`. -/
@[simp, grind =]
theorem disjointSumChainEquivTensor_hatDifferential_tmul {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (c₁ : H₁.Generator →₀ ZMod 2) (c₂ : H₂.Generator →₀ ZMod 2) :
    (H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂)
        (H₁.disjointSumChainEquivTensor H₂ (c₁ ⊗ₜ c₂)) =
      H₁.disjointSumChainEquivTensor H₂ (H₁.hatDifferential χ₁ c₁ ⊗ₜ c₂) +
        H₁.disjointSumChainEquivTensor H₂ (c₁ ⊗ₜ H₂.hatDifferential χ₂ c₂) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.apply_symm_apply, map_add] using
    congrArg (H₁.disjointSumChainEquivTensor H₂) (LinearMap.congr_fun
      (H₁.disjointSumChainEquivTensor_symm_comp_hatDifferential H₂ hW₁ hW₂ hN₁ hN₂) (c₁ ⊗ₜ c₂))

private theorem disjointSum_symm_comp_hatDifferential_eq_leibnizEndo
    {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) :
    (H₁.disjointSumChainEquivTensor H₂).symm.toLinearMap ∘ₗ
        (H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂) ∘ₗ
        (H₁.disjointSumChainEquivTensor H₂).toLinearMap =
      leibnizEndo (H₁.hatDifferential χ₁) (H₂.hatDifferential χ₂) :=
  H₁.disjointSumChainEquivTensor_symm_comp_hatDifferential H₂ hW₁ hW₂ hN₁ hN₂

/-- **Square-zero preservation on nice disjoint sums**. -/
theorem hatDifferential_disjointSum_comp_self {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (hd₁ : H₁.hatDifferential χ₁ ∘ₗ H₁.hatDifferential χ₁ = 0)
    (hd₂ : H₂.hatDifferential χ₂ ∘ₗ H₂.hatDifferential χ₂ = 0) :
    (H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂) ∘ₗ
      (H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂) = 0 := by
  let κ := H₁.disjointSumChainEquivTensor H₂
  have hleib := H₁.disjointSum_symm_comp_hatDifferential_eq_leibnizEndo H₂ hW₁ hW₂ hN₁ hN₂
  have hcomm : ∀ t, (H₁.disjointSum H₂).hatDifferential (Sum.elim χ₁ χ₂) (κ t) =
      κ (leibnizEndo (H₁.hatDifferential χ₁) (H₂.hatDifferential χ₂) t) := fun t ↦
    (κ.eq_symm_apply.mp (by simpa [κ] using (LinearMap.congr_fun hleib t).symm)).symm
  refine LinearMap.ext fun c ↦ ?_; obtain ⟨t, rfl⟩ := κ.surjective c
  rw [LinearMap.comp_apply, hcomm, hcomm, ← LinearMap.comp_apply, leibnizEndo_comp_self hd₁ hd₂,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- Canonical external homology cross-product map into `(H₁.disjointSum H₂).hatHomology`. -/
noncomputable def hatHomologyDisjointSumCross {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) :
    H₁.hatHomology χ₁ ⊗[ZMod 2] H₂.hatHomology χ₂ →ₗ[ZMod 2]
      (H₁.disjointSum H₂).hatHomology (Sum.elim χ₁ χ₂) :=
  (hatHomologyEquivEndoHomology (H₁.disjointSum H₂) (Sum.elim χ₁ χ₂)).symm.toLinearMap ∘ₗ
    (endoHomologyEquivOfConj (H₁.disjointSumChainEquivTensor H₂)
      (H₁.disjointSum_symm_comp_hatDifferential_eq_leibnizEndo H₂ hW₁ hW₂ hN₁ hN₂)).toLinearMap ∘ₗ
    endoHomologyCross (H₁.hatDifferential χ₁) (H₂.hatDifferential χ₂) ∘ₗ
    (TensorProduct.congr (hatHomologyEquivEndoHomology H₁ χ₁)
      (hatHomologyEquivEndoHomology H₂ χ₂)).toLinearMap

/-- The external tensor product of two hat cycles is a hat cycle on `H₁.disjointSum H₂`. -/
theorem disjointSumChainEquivTensor_mem_hatCycles {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (z₁ : H₁.hatCycles χ₁) (z₂ : H₂.hatCycles χ₂) :
    H₁.disjointSumChainEquivTensor H₂ (z₁.1 ⊗ₜ z₂.1) ∈
      (H₁.disjointSum H₂).hatCycles (Sum.elim χ₁ χ₂) := by
  rw [mem_hatCycles_iff, H₁.disjointSumChainEquivTensor_hatDifferential_tmul H₂ hW₁ hW₂ hN₁ hN₂,
    mem_hatCycles_iff.mp z₁.2, mem_hatCycles_iff.mp z₂.2, zero_tmul, tmul_zero, map_zero, add_zero]

/-- Evaluation of `hatHomologyDisjointSumCross` on a pure tensor of hat cycle homology classes. -/
@[simp] theorem hatHomologyDisjointSumCross_tmul_mk {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (z₁ : H₁.hatCycles χ₁) (z₂ : H₂.hatCycles χ₂) :
    H₁.hatHomologyDisjointSumCross H₂ hW₁ hW₂ hN₁ hN₂
        (H₁.hatHomologyMk χ₁ z₁ ⊗ₜ H₂.hatHomologyMk χ₂ z₂) =
      (H₁.disjointSum H₂).hatHomologyMk (Sum.elim χ₁ χ₂)
        ⟨H₁.disjointSumChainEquivTensor H₂ (z₁.1 ⊗ₜ z₂.1),
          H₁.disjointSumChainEquivTensor_mem_hatCycles H₂ hW₁ hW₂ hN₁ hN₂ z₁ z₂⟩ := by
  apply (hatHomologyEquivEndoHomology (H₁.disjointSum H₂) (Sum.elim χ₁ χ₂)).injective
  dsimp only [hatHomologyDisjointSumCross, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul,
    show hatHomologyEquivEndoHomology H₁ χ₁ (H₁.hatHomologyMk χ₁ z₁) =
      endoHomologyMk (H₁.hatDifferential χ₁) ⟨z₁.1, mem_hatCycles_iff.mp z₁.2⟩ from rfl,
    show hatHomologyEquivEndoHomology H₂ χ₂ (H₂.hatHomologyMk χ₂ z₂) =
      endoHomologyMk (H₂.hatDifferential χ₂) ⟨z₂.1, mem_hatCycles_iff.mp z₂.2⟩ from rfl,
    endoHomologyCross_tmul_mk]; rfl

/-- **Künneth isomorphism for hat Heegaard Floer homology on nice disjoint sums**. -/
noncomputable def hatHomologyDisjointSumEquivTensor {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (hd₁ : H₁.hatDifferential χ₁ ∘ₗ H₁.hatDifferential χ₁ = 0)
    (hd₂ : H₂.hatDifferential χ₂ ∘ₗ H₂.hatDifferential χ₂ = 0) :
    H₁.hatHomology χ₁ ⊗[ZMod 2] H₂.hatHomology χ₂ ≃ₗ[ZMod 2]
      (H₁.disjointSum H₂).hatHomology (Sum.elim χ₁ χ₂) :=
  LinearEquiv.ofBijective (H₁.hatHomologyDisjointSumCross H₂ hW₁ hW₂ hN₁ hN₂) <| by
    let e₁ := TensorProduct.congr (hatHomologyEquivEndoHomology H₁ χ₁)
      (hatHomologyEquivEndoHomology H₂ χ₂)
    let e₂ := endoHomologyEquivOfConj (H₁.disjointSumChainEquivTensor H₂)
      (H₁.disjointSum_symm_comp_hatDifferential_eq_leibnizEndo H₂ hW₁ hW₂ hN₁ hN₂)
    let e₃ := (hatHomologyEquivEndoHomology (H₁.disjointSum H₂) (Sum.elim χ₁ χ₂)).symm
    exact (e₃.bijective.comp (e₂.bijective.comp
      ((bijective_endoHomologyCross hd₁ hd₂).comp e₁.bijective) : _) : Function.Bijective
        (e₃ ∘ e₂ ∘ endoHomologyCross (H₁.hatDifferential χ₁) (H₂.hatDifferential χ₂) ∘ e₁))

/-- Evaluation of `hatHomologyDisjointSumEquivTensor` on a pure tensor of hat cycle homology
classes. -/
@[simp]
theorem hatHomologyDisjointSumEquivTensor_tmul_mk {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (hd₁ : H₁.hatDifferential χ₁ ∘ₗ H₁.hatDifferential χ₁ = 0)
    (hd₂ : H₂.hatDifferential χ₂ ∘ₗ H₂.hatDifferential χ₂ = 0)
    (z₁ : H₁.hatCycles χ₁) (z₂ : H₂.hatCycles χ₂) :
    H₁.hatHomologyDisjointSumEquivTensor H₂ hW₁ hW₂ hN₁ hN₂ hd₁ hd₂
        (H₁.hatHomologyMk χ₁ z₁ ⊗ₜ H₂.hatHomologyMk χ₂ z₂) =
      (H₁.disjointSum H₂).hatHomologyMk (Sum.elim χ₁ χ₂)
        ⟨H₁.disjointSumChainEquivTensor H₂ (z₁.1 ⊗ₜ z₂.1),
          H₁.disjointSumChainEquivTensor_mem_hatCycles H₂ hW₁ hW₂ hN₁ hN₂ z₁ z₂⟩ :=
  H₁.hatHomologyDisjointSumCross_tmul_mk H₂ hW₁ hW₂ hN₁ hN₂ z₁ z₂

/-- **Künneth dimension formula on nice disjoint sums**. -/
theorem finrank_hatHomology_disjointSum {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (hd₁ : H₁.hatDifferential χ₁ ∘ₗ H₁.hatDifferential χ₁ = 0)
    (hd₂ : H₂.hatDifferential χ₂ ∘ₗ H₂.hatDifferential χ₂ = 0) :
    Module.finrank (ZMod 2) ((H₁.disjointSum H₂).hatHomology (Sum.elim χ₁ χ₂)) =
      Module.finrank (ZMod 2) (H₁.hatHomology χ₁) *
        Module.finrank (ZMod 2) (H₂.hatHomology χ₂) := by
  rw [← (H₁.hatHomologyDisjointSumEquivTensor H₂ hW₁ hW₂ hN₁ hN₂ hd₁ hd₂).finrank_eq,
    Module.finrank_tensorProduct]

end DisjointSumLeibnizAndKunneth

/-! ### Leibniz differential and Künneth theorem on pointed connected sums -/
section ConnectedSumLeibnizAndKunneth

variable {n₁ n₂ : ℕ} {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
  (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
  (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂)
  (z₁ : Basepoint₁) (z₂ : Basepoint₂)
  [Nonempty Point₁] [Nonempty Point₂] [Fintype Point₁] [Fintype Point₂]
  [DecidableEq Region₁] [DecidableEq Region₂] [Fintype Region₁] [Fintype Region₂]

/-- **Kronecker-delta hat matrix coefficient formula on nice pointed connected sums**:
`ĉ_#((x₁, x₂), (y₁, y₂)) = ĉ₁(x₁, y₁) δ_{x₂, y₂} + δ_{x₁, y₁} ĉ₂(x₂, y₂)`. -/
theorem hatCoefficient_connectedSum [DecidableEq H₁.Generator] [DecidableEq H₂.Generator]
    {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (x₁ y₁ : H₁.Generator) (x₂ y₂ : H₂.Generator) :
    (H₁.connectedSum H₂ z₁ z₂).hatCoefficient (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂)
        ((H₁.connectedSumGeneratorEquiv H₂ z₁ z₂).symm (x₁, x₂))
        ((H₁.connectedSumGeneratorEquiv H₂ z₁ z₂).symm (y₁, y₂)) =
      H₁.hatCoefficient χ₁ x₁ y₁ * (if x₂ = y₂ then 1 else 0) +
        (if x₁ = y₁ then 1 else 0) * H₂.hatCoefficient χ₂ x₂ y₂ := by
  rw [H₁.hatCoefficient_connectedSum_eq_disjointSum H₂ z₁ z₂]
  exact H₁.hatCoefficient_disjointSum H₂ hW₁ hW₂ hN₁ hN₂ x₁ y₁ x₂ y₂

/-- **Leibniz differential formula on nice pointed connected sums**: conjugating `hatDifferential`
on `H₁.connectedSum H₂ z₁ z₂` by `connectedSumChainEquivTensor` yields `∂̂₁ ⊗ id + id ⊗ ∂̂₂`. -/
theorem connectedSumChainEquivTensor_symm_comp_hatDifferential {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) :
    (H₁.connectedSumChainEquivTensor H₂ z₁ z₂).symm.toLinearMap ∘ₗ
        (H₁.connectedSum H₂ z₁ z₂).hatDifferential (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) ∘ₗ
        (H₁.connectedSumChainEquivTensor H₂ z₁ z₂).toLinearMap =
      TensorProduct.map (H₁.hatDifferential χ₁) LinearMap.id +
        TensorProduct.map LinearMap.id (H₂.hatDifferential χ₂) := by
  rw [← H₁.disjointSumChainEquivTensor_symm_comp_hatDifferential H₂ hW₁ hW₂ hN₁ hN₂]
  refine LinearMap.ext fun t ↦ ?_
  simp only [connectedSumChainEquivTensor_def, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.coe_trans, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [H₁.connectedSumChainEquivDisjointSum_hatDifferential H₂ z₁ z₂, LinearEquiv.apply_symm_apply]

/-- Action of `hatDifferential` on a pure tensor image under `connectedSumChainEquivTensor`. -/
@[simp, grind =] theorem connectedSumChainEquivTensor_hatDifferential_tmul
    {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (c₁ : H₁.Generator →₀ ZMod 2) (c₂ : H₂.Generator →₀ ZMod 2) :
    (H₁.connectedSum H₂ z₁ z₂).hatDifferential (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂)
        (H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (c₁ ⊗ₜ c₂)) =
      H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (H₁.hatDifferential χ₁ c₁ ⊗ₜ c₂) +
        H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (c₁ ⊗ₜ H₂.hatDifferential χ₂ c₂) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.apply_symm_apply, map_add] using
    congrArg (H₁.connectedSumChainEquivTensor H₂ z₁ z₂) (LinearMap.congr_fun
      (H₁.connectedSumChainEquivTensor_symm_comp_hatDifferential H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂)
      (c₁ ⊗ₜ c₂))

/-- **Square-zero preservation on nice pointed connected sums**. -/
theorem hatDifferential_connectedSum_comp_self {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (hd₁ : H₁.hatDifferential χ₁ ∘ₗ H₁.hatDifferential χ₁ = 0)
    (hd₂ : H₂.hatDifferential χ₂ ∘ₗ H₂.hatDifferential χ₂ = 0) :
    (H₁.connectedSum H₂ z₁ z₂).hatDifferential (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) ∘ₗ
      (H₁.connectedSum H₂ z₁ z₂).hatDifferential (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) = 0 := by
  have hdisj := H₁.hatDifferential_disjointSum_comp_self H₂ hW₁ hW₂ hN₁ hN₂ hd₁ hd₂
  refine LinearMap.ext fun c ↦ (H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂).injective ?_
  rw [LinearMap.zero_apply, map_zero, LinearMap.comp_apply,
    H₁.connectedSumChainEquivDisjointSum_hatDifferential H₂ z₁ z₂,
    H₁.connectedSumChainEquivDisjointSum_hatDifferential H₂ z₁ z₂]
  exact LinearMap.congr_fun hdisj (H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂ c)

/-- Canonical external homology cross-product map into
`(H₁.connectedSum H₂ z₁ z₂).hatHomology`. -/
noncomputable def hatHomologyConnectedSumCross {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) :
    H₁.hatHomology χ₁ ⊗[ZMod 2] H₂.hatHomology χ₂ →ₗ[ZMod 2]
      (H₁.connectedSum H₂ z₁ z₂).hatHomology (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) :=
  (H₁.connectedSumHatHomologyEquivDisjointSum H₂ z₁ z₂ χ₁ χ₂).symm.toLinearMap ∘ₗ
    H₁.hatHomologyDisjointSumCross H₂ hW₁ hW₂ hN₁ hN₂

/-- The external tensor product of two hat cycles is a hat cycle on `H₁.connectedSum H₂ z₁ z₂`. -/
theorem connectedSumChainEquivTensor_mem_hatCycles {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (w₁ : H₁.hatCycles χ₁) (w₂ : H₂.hatCycles χ₂) :
    H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (w₁.1 ⊗ₜ w₂.1) ∈
      (H₁.connectedSum H₂ z₁ z₂).hatCycles (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) := by
  rw [mem_hatCycles_iff,
    H₁.connectedSumChainEquivTensor_hatDifferential_tmul H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂,
    mem_hatCycles_iff.mp w₁.2, mem_hatCycles_iff.mp w₂.2, zero_tmul, tmul_zero, map_zero, add_zero]

/-- Evaluation of `hatHomologyConnectedSumCross` on a pure tensor of hat cycle homology
classes. -/
@[simp] theorem hatHomologyConnectedSumCross_tmul_mk {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (w₁ : H₁.hatCycles χ₁) (w₂ : H₂.hatCycles χ₂) :
    H₁.hatHomologyConnectedSumCross H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂
        (H₁.hatHomologyMk χ₁ w₁ ⊗ₜ H₂.hatHomologyMk χ₂ w₂) =
      (H₁.connectedSum H₂ z₁ z₂).hatHomologyMk (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂)
        ⟨H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (w₁.1 ⊗ₜ w₂.1),
          H₁.connectedSumChainEquivTensor_mem_hatCycles H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂ w₁ w₂⟩ := by
  apply (H₁.connectedSumHatHomologyEquivDisjointSum H₂ z₁ z₂ χ₁ χ₂).injective
  simp only [hatHomologyConnectedSumCross, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, hatHomologyDisjointSumCross_tmul_mk]
  have hmem : H₁.connectedSumChainEquivDisjointSum H₂ z₁ z₂
      (H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (w₁.1 ⊗ₜ w₂.1)) ∈
      (H₁.disjointSum H₂).hatCycles (Sum.elim χ₁ χ₂) := by
    simpa [connectedSumChainEquivTensor_def] using
      H₁.disjointSumChainEquivTensor_mem_hatCycles H₂ hW₁ hW₂ hN₁ hN₂ w₁ w₂
  have hrhs : H₁.connectedSumHatHomologyEquivDisjointSum H₂ z₁ z₂ χ₁ χ₂
      ((H₁.connectedSum H₂ z₁ z₂).hatHomologyMk (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂)
        ⟨H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (w₁.1 ⊗ₜ w₂.1),
          H₁.connectedSumChainEquivTensor_mem_hatCycles H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂ w₁ w₂⟩) =
      (H₁.disjointSum H₂).hatHomologyMk (Sum.elim χ₁ χ₂) ⟨_, hmem⟩ := rfl
  rw [hrhs]
  exact congrArg ((H₁.disjointSum H₂).hatHomologyMk (Sum.elim χ₁ χ₂))
    (Subtype.ext (by simp [connectedSumChainEquivTensor_def]))

/-- **Künneth isomorphism for hat Heegaard Floer homology on nice pointed connected sums**. -/
noncomputable def hatHomologyConnectedSumEquivTensor {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (hd₁ : H₁.hatDifferential χ₁ ∘ₗ H₁.hatDifferential χ₁ = 0)
    (hd₂ : H₂.hatDifferential χ₂ ∘ₗ H₂.hatDifferential χ₂ = 0) :
    H₁.hatHomology χ₁ ⊗[ZMod 2] H₂.hatHomology χ₂ ≃ₗ[ZMod 2]
      (H₁.connectedSum H₂ z₁ z₂).hatHomology (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂) :=
  LinearEquiv.ofBijective (H₁.hatHomologyConnectedSumCross H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂) <| by
    let e₁ := H₁.hatHomologyDisjointSumEquivTensor H₂ hW₁ hW₂ hN₁ hN₂ hd₁ hd₂
    let e₂ := (H₁.connectedSumHatHomologyEquivDisjointSum H₂ z₁ z₂ χ₁ χ₂).symm
    exact (e₂.bijective.comp e₁.bijective : Function.Bijective (e₂ ∘ e₁))

/-- Evaluation of `hatHomologyConnectedSumEquivTensor` on a pure tensor of hat cycle homology
classes. -/
@[simp] theorem hatHomologyConnectedSumEquivTensor_tmul_mk {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (hd₁ : H₁.hatDifferential χ₁ ∘ₗ H₁.hatDifferential χ₁ = 0)
    (hd₂ : H₂.hatDifferential χ₂ ∘ₗ H₂.hatDifferential χ₂ = 0)
    (w₁ : H₁.hatCycles χ₁) (w₂ : H₂.hatCycles χ₂) :
    H₁.hatHomologyConnectedSumEquivTensor H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂ hd₁ hd₂
        (H₁.hatHomologyMk χ₁ w₁ ⊗ₜ H₂.hatHomologyMk χ₂ w₂) =
      (H₁.connectedSum H₂ z₁ z₂).hatHomologyMk (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂)
        ⟨H₁.connectedSumChainEquivTensor H₂ z₁ z₂ (w₁.1 ⊗ₜ w₂.1),
          H₁.connectedSumChainEquivTensor_mem_hatCycles H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂ w₁ w₂⟩ :=
  H₁.hatHomologyConnectedSumCross_tmul_mk H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂ w₁ w₂

/-- **Künneth dimension formula on nice pointed connected sums**. -/
theorem finrank_hatHomology_connectedSum {χ₁ : Region₁ → ℤ} {χ₂ : Region₂ → ℤ}
    (hW₁ : H₁.WeaklyAdmissible) (hW₂ : H₂.WeaklyAdmissible) (hN₁ : H₁.IsNice χ₁)
    (hN₂ : H₂.IsNice χ₂) (hd₁ : H₁.hatDifferential χ₁ ∘ₗ H₁.hatDifferential χ₁ = 0)
    (hd₂ : H₂.hatDifferential χ₂ ∘ₗ H₂.hatDifferential χ₂ = 0) :
    Module.finrank (ZMod 2)
        ((H₁.connectedSum H₂ z₁ z₂).hatHomology (H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂)) =
      Module.finrank (ZMod 2) (H₁.hatHomology χ₁) *
        Module.finrank (ZMod 2) (H₂.hatHomology χ₂) := by
  rw [← (H₁.hatHomologyConnectedSumEquivTensor H₂ z₁ z₂ hW₁ hW₂ hN₁ hN₂ hd₁ hd₂).finrank_eq,
    Module.finrank_tensorProduct]

end ConnectedSumLeibnizAndKunneth

/-! ### Active non-vacuity and non-zero differential Künneth witnesses -/
section Witnesses

/-- Active Künneth dimension evaluation: `dim HF̂((S¹ × S²) # (S¹ × S²)) = 2 * 2 = 4`. -/
theorem finrank_hatHomology_circleTimesSphere_connectedSum :
    Module.finrank (ZMod 2)
      (((circleTimesSphere 0).connectedSum (circleTimesSphere 0) () ()).hatHomology
        ((circleTimesSphere 0).connectedSumChi (circleTimesSphere 0) ![0, 1, 1] ![0, 1, 1]
          () ())) = 4 := by
  have hd0 : (circleTimesSphere 0).hatDifferential ![0, 1, 1] ∘ₗ
      (circleTimesSphere 0).hatDifferential ![0, 1, 1] = 0 := by
    rw [hatDifferential_circleTimesSphere_zero, LinearMap.zero_comp]
  rw [(circleTimesSphere 0).finrank_hatHomology_connectedSum (circleTimesSphere 0) () ()
    weaklyAdmissible_circleTimesSphere_zero weaklyAdmissible_circleTimesSphere_zero
    ((isNice_circleTimesSphere_iff 0).mpr rfl) ((isNice_circleTimesSphere_iff 0).mpr rfl) hd0 hd0,
    finrank_hatHomology_circleTimesSphere_zero]

private theorem isNice_trefoil_unit_zero : (trefoil (fun _ : Unit ↦ 0)).IsNice 1 := by
  rw [isNice_iff]; intro r hr; fin_cases r
  · have hbp := hr (); rw [trefoil_basepoint] at hbp; exact absurd rfl hbp
  all_goals simp [cornerCount_trefoil]

private theorem hatCoefficient_trefoil_unit_zero (a c : Fin 3) :
    (trefoil (fun _ : Unit ↦ 0)).hatCoefficient 1
      (trefoilGenerator _ a) (trefoilGenerator _ c) =
      if (a = 0 ∨ a = 1) ∧ c = 2 then 1 else 0 := by
  split_ifs with hac
  · rcases hac with ⟨rfl | rfl, rfl⟩
    · exact (hatCoefficient_eq_one_iff_of_periodicDomains_eq_bot periodicDomains_trefoil).mpr
        ⟨Pi.single 2 1, mem_hatDomains_iff.mpr ⟨isDomainBetween_trefoil_single_two,
          fun _ ↦ by rw [trefoil_basepoint]; decide,
          Pi.single_nonneg.mpr zero_le_one, maslovIndex_trefoil_single_two⟩⟩
    · exact (hatCoefficient_eq_one_iff_of_periodicDomains_eq_bot periodicDomains_trefoil).mpr
        ⟨Pi.single 1 1, mem_hatDomains_iff.mpr ⟨isDomainBetween_trefoil_single_one,
          fun _ ↦ by rw [trefoil_basepoint]; decide,
          Pi.single_nonneg.mpr zero_le_one, maslovIndex_trefoil_single_one⟩⟩
  · refine hatCoefficient_eq_zero_of_hatDomains_eq_empty
      (Set.eq_empty_of_forall_notMem fun D hD ↦ ?_)
    obtain ⟨hDom, hz, hD0, hμ⟩ := mem_hatDomains_iff.mp hD
    have hz0 : D 0 = 0 := by simpa only [trefoil_basepoint] using hz ()
    obtain ⟨hd0, hd1⟩ := (isDomainBetween_trefoil_iff a c D).mp hDom
    have h1 : 0 ≤ D 1 := hD0 1; have h2 : 0 ≤ D 2 := hD0 2
    have hzero : D 1 = 0 → D 2 = 0 → False := fun hD1 hD2 ↦ by
      rw [show D = 0 from funext fun r ↦ by fin_cases r <;> assumption, map_zero] at hμ
      exact zero_ne_one hμ
    fin_cases a <;> fin_cases c <;> dsimp at hd0 hd1 <;>
      first | omega | exact hzero (by omega) (by omega) | exact hac (by decide)

private theorem trefoilGenerator_unit_zero_ne {a c : Fin 3} (h : a ≠ c) :
    trefoilGenerator (fun _ : Unit ↦ 0) a ≠ trefoilGenerator _ c := fun heq ↦
  h (by simpa only [trefoilGenerator_point] using congrArg (fun g ↦ (trefoil _).point g 0) heq)

private theorem hatDifferential_trefoil_unit_zero_single (a : Fin 3) :
    (trefoil (fun _ : Unit ↦ 0)).hatDifferential 1 (Finsupp.single (trefoilGenerator _ a) 1) =
      if a = 0 ∨ a = 1 then Finsupp.single (trefoilGenerator _ 2) 1 else 0 := by
  ext y; rw [← trefoilGenerator_snd_zero y]; generalize (y.2 0 : Fin 3) = c
  rw [hatDifferential_single_apply, one_mul, hatCoefficient_trefoil_unit_zero]
  fin_cases a <;> fin_cases c <;>
    simp [Finsupp.single_eq_of_ne (trefoilGenerator_unit_zero_ne (by decide : (0 : Fin 3) ≠ 2)),
      Finsupp.single_eq_of_ne (trefoilGenerator_unit_zero_ne (by decide : (1 : Fin 3) ≠ 2))]

private theorem hatDifferential_trefoil_unit_zero_comp_self :
    (trefoil (fun _ : Unit ↦ 0)).hatDifferential 1 ∘ₗ
      (trefoil (fun _ : Unit ↦ 0)).hatDifferential 1 = 0 := by
  ext x y; rw [← trefoilGenerator_snd_zero x]; generalize (x.2 0 : Fin 3) = a
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [hatDifferential_trefoil_unit_zero_single]
  fin_cases a <;> simp [hatDifferential_trefoil_unit_zero_single]

private theorem finrank_hatHomology_trefoil_unit_zero :
    Module.finrank (ZMod 2) ((trefoil (fun _ : Unit ↦ 0)).hatHomology 1) = 1 := by
  have hrk := finrank_hatHomology_add_two_mul_finrank_hatBoundaries
    hatDifferential_trefoil_unit_zero_comp_self
  rw [card_generator_trefoil] at hrk
  have hne : (trefoil (fun _ : Unit ↦ 0)).hatBoundaries 1 ≠ ⊥ := by
    rw [hatBoundaries_def, Submodule.ne_bot_iff]
    refine ⟨_, ⟨Finsupp.single (trefoilGenerator _ 0) 1, rfl⟩, ?_⟩
    rw [hatDifferential_trefoil_unit_zero_single]; simp
  have hpos : 0 < Module.finrank (ZMod 2) ((trefoil (fun _ : Unit ↦ 0)).hatBoundaries 1) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  generalize Module.finrank (ZMod 2) ((trefoil (fun _ : Unit ↦ 0)).hatHomology 1) = dH at hrk ⊢
  generalize Module.finrank (ZMod 2) ((trefoil (fun _ : Unit ↦ 0)).hatBoundaries 1) = dB
    at hrk hpos
  omega

/-- **Active non-zero differential Künneth witness**: on `(trefoil (fun _ : Unit ↦ 0)).connectedSum
(circleTimesSphere 0) () ()`, the hat differential is non-zero (and squares to zero). -/
theorem hatDifferential_trefoil_connectedSum_circleTimesSphere_ne_zero :
    ((trefoil (fun _ : Unit ↦ 0)).connectedSum (circleTimesSphere 0) () ()).hatDifferential
      ((trefoil (fun _ : Unit ↦ 0)).connectedSumChi (circleTimesSphere 0) 1 ![0, 1, 1] () ()) ≠
      0 := by
  classical
  intro h0; let x₂ := circleTimesSphereGenerator 0 0
  have h1 := (hatDifferential_eq_zero_iff.mp h0)
    (((trefoil (fun _ : Unit ↦ 0)).connectedSumGeneratorEquiv (circleTimesSphere 0) () ()).symm
      (trefoilGenerator _ 0, x₂))
    (((trefoil (fun _ : Unit ↦ 0)).connectedSumGeneratorEquiv (circleTimesSphere 0) () ()).symm
      (trefoilGenerator _ 2, x₂))
  rw [(trefoil (fun _ : Unit ↦ 0)).hatCoefficient_connectedSum (circleTimesSphere 0) () ()
      weaklyAdmissible_trefoil weaklyAdmissible_circleTimesSphere_zero
      isNice_trefoil_unit_zero ((isNice_circleTimesSphere_iff 0).mpr rfl),
    hatCoefficient_trefoil_unit_zero, weaklyAdmissible_circleTimesSphere_zero.hatCoefficient_self]
    at h1
  simp at h1

/-- **Active non-zero differential Künneth dimension evaluation**: `dim HF̂(S³ # (S¹ × S²)) = 2`
on `(trefoil (fun _ : Unit ↦ 0)).connectedSum (circleTimesSphere 0) () ()`. -/
theorem finrank_hatHomology_trefoil_connectedSum_circleTimesSphere :
    Module.finrank (ZMod 2)
      (((trefoil (fun _ : Unit ↦ 0)).connectedSum (circleTimesSphere 0) () ()).hatHomology
        ((trefoil (fun _ : Unit ↦ 0)).connectedSumChi (circleTimesSphere 0) 1 ![0, 1, 1]
          () ())) = 2 := by
  have hd₂ : (circleTimesSphere 0).hatDifferential ![0, 1, 1] ∘ₗ
      (circleTimesSphere 0).hatDifferential ![0, 1, 1] = 0 := by
    rw [hatDifferential_circleTimesSphere_zero, LinearMap.zero_comp]
  rw [(trefoil (fun _ : Unit ↦ 0)).finrank_hatHomology_connectedSum (circleTimesSphere 0) () ()
      weaklyAdmissible_trefoil weaklyAdmissible_circleTimesSphere_zero
      isNice_trefoil_unit_zero ((isNice_circleTimesSphere_iff 0).mpr rfl)
      hatDifferential_trefoil_unit_zero_comp_self hd₂,
    finrank_hatHomology_trefoil_unit_zero, finrank_hatHomology_circleTimesSphere_zero, one_mul]

end Witnesses

end TauCeti.HeegaardRegionSystem

end
