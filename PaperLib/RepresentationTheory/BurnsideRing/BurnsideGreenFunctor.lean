module

public import PaperLib.RepresentationTheory.BurnsideRing.RomeroGreenFunctor

import Mathlib.Data.Finsupp.Basic

/-!
# The Burnside Green Biset Functor

This module constructs the canonical Burnside biset functor $G \mapsto A(G)$
(`burnsideBisetFunctor`) and Burnside Green biset functor (`burnsideGreenBisetFunctor`) over
$\mathbb{Z}$ via the additive identification $B(G, \mathrm{PUnit}) \simeq_+ A(G)$
(`BisetGroup.equivBurnsideRingPUnit`), proves that its induced Romero internal ring structure
coincides with the standard Burnside ring product on `BurnsideRing G`, and establishes
nontriviality and Frobenius reciprocity witnesses on $S_3$.

## Main declarations

- `BurnsideRing.BisetGroup.equivBurnsideRingPUnit`: canonical additive isomorphism
  $B(G, \mathrm{PUnit}) \simeq_+ A(G)$.
- `BurnsideRing.burnsideBisetMap`, `BurnsideRing.burnsideBisetFunctor`: canonical Burnside biset
  functor $G \mapsto A(G)$ over $\mathbb{Z}$.
- `BurnsideRing.burnsideExternalMul`, `BurnsideRing.burnsideGreenBisetFunctor`: canonical Burnside
  Green biset functor $G \mapsto A(G)$ over $\mathbb{Z}$.
- `BurnsideRing.burnsideGreenBisetFunctor_toRomero_mul`,
  `BurnsideRing.burnsideGreenBisetFunctor_toRomero_one`: agreement of the induced Romero ring
  structure on `burnsideGreenBisetFunctor.toRomero.obj G` with `BurnsideRing G`.
- `BurnsideRing.nontrivial_burnsideGreenBisetFunctor_perm_fin3`,
  `BurnsideRing.burnsideGreenBisetFunctor_perm_fin3_frobenius`: non-degeneracy and Frobenius
  reciprocity witnesses on `Equiv.Perm (Fin 3)`.
-/

public section

open CategoryTheory
open scoped Pointwise

universe u v

namespace BurnsideRing

section BurnsideGreenWitness

private lemma mem_conj_smul_map_iff {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (H₁ H₂ : Subgroup A) (g : A) (hg : MulAut.conj g • H₁ = H₂) :
    MulAut.conj (e g) • H₁.map e.toMonoidHom = H₂.map e.toMonoidHom := by
  ext y
  rw [← hg, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map_equiv,
    Subgroup.mem_map_equiv, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp

private def orbitTypeMulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    OrbitType A ≃ OrbitType B where
  toFun := Quotient.map (Subgroup.map e.toMonoidHom) fun H₁ H₂ ⟨g, hg⟩ ↦
    ⟨e g, mem_conj_smul_map_iff e H₁ H₂ g hg⟩
  invFun := Quotient.map (Subgroup.map e.symm.toMonoidHom) fun K₁ K₂ ⟨g, hg⟩ ↦
    ⟨e.symm g, mem_conj_smul_map_iff e.symm K₁ K₂ g hg⟩
  left_inv o := OrbitType.ind (fun H ↦ by
    change OrbitType.mk ((H.map e.toMonoidHom).map e.symm.toMonoidHom) = OrbitType.mk H
    congr 1; ext x; simp) o
  right_inv o := OrbitType.ind (fun K ↦ by
    change OrbitType.mk ((K.map e.symm.toMonoidHom).map e.toMonoidHom) = OrbitType.mk K
    congr 1; ext y; simp) o

private noncomputable def burnsideRingCongrAddEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) : BurnsideRing A ≃+ BurnsideRing B :=
  BurnsideRing.toFinsuppAddEquiv.trans
    ((Finsupp.domCongr (orbitTypeMulEquiv e)).trans BurnsideRing.toFinsuppAddEquiv.symm)

private lemma burnsideRingCongrAddEquiv_basis {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (H : Subgroup A) :
    burnsideRingCongrAddEquiv e (BurnsideRing.basis (OrbitType.mk H)) =
      BurnsideRing.basis (OrbitType.mk (H.map e.toMonoidHom)) := by
  refine BurnsideRing.ext_coeff fun o ↦ ?_
  classical
  rw [burnsideRingCongrAddEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
    BurnsideRing.coeff_def, BurnsideRing.toFinsuppAddEquiv_symm_apply]
  change ((Finsupp.domCongr (orbitTypeMulEquiv e))
    (BurnsideRing.toFinsuppAddEquiv (BurnsideRing.basis (OrbitType.mk H)))) o =
      (BurnsideRing.basis (OrbitType.mk (H.map e.toMonoidHom))).coeff o
  rw [BurnsideRing.toFinsuppAddEquiv_apply, BurnsideRing.toFinsupp_basis,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  change (Finsupp.single (OrbitType.mk (H.map e.toMonoidHom)) (1 : ℤ)) o = _
  rw [← BurnsideRing.toFinsupp_basis, ← BurnsideRing.coeff_def]

private lemma mark_burnsideRingCongrAddEquiv {A B : Type*} [Group A] [Finite A] [Group B]
    [Finite B] (e : A ≃* B) (L : Subgroup B) (a : BurnsideRing A) :
    BurnsideRing.mark (OrbitType.mk L) (burnsideRingCongrAddEquiv e a) =
      BurnsideRing.mark (OrbitType.mk (L.comap e.toMonoidHom)) a := by
  rw [← BurnsideRing.sum_coeff_smul_basis a]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  induction o using OrbitType.ind with | h H =>
  congr 1
  rw [burnsideRingCongrAddEquiv_basis, ← BurnsideRing.ofMulAction_quotient,
    ← BurnsideRing.ofMulAction_quotient, BurnsideRing.mark_ofMulAction,
    BurnsideRing.mark_ofMulAction]
  let eqv : (B ⧸ H.map e.toMonoidHom) ≃ (A ⧸ H) :=
    { toFun := fun q ↦ Quotient.liftOn' q (fun b ↦ QuotientGroup.mk (e.symm b)) fun b₁ b₂ h ↦ by
        have hrel : b₁⁻¹ * b₂ ∈ H.map e.toMonoidHom := (QuotientGroup.leftRel_apply).mp h
        obtain ⟨a, ha, haeq⟩ := Subgroup.mem_map.mp hrel
        apply QuotientGroup.eq.mpr
        have hinv : e.symm (b₁⁻¹ * b₂) = a := by rw [← haeq]; exact e.symm_apply_apply a
        rw [map_mul, map_inv] at hinv
        rwa [hinv]
      invFun := fun q ↦ Quotient.liftOn' q (fun a ↦ QuotientGroup.mk (e a)) fun a₁ a₂ h ↦ by
        have hrel : a₁⁻¹ * a₂ ∈ H := (QuotientGroup.leftRel_apply).mp h
        apply QuotientGroup.eq.mpr
        exact Subgroup.mem_map.mpr ⟨a₁⁻¹ * a₂, hrel, by simp⟩
      left_inv := Quotient.ind' fun b ↦ QuotientGroup.eq.mpr (by simp)
      right_inv := Quotient.ind' fun a ↦ QuotientGroup.eq.mpr (by simp) }
  let eF : MulAction.fixedPointsSet L (B ⧸ H.map e.toMonoidHom) ≃
      MulAction.fixedPointsSet (L.comap e.toMonoidHom) (A ⧸ H) :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨eqv q, fun a ha ↦ Quotient.inductionOn' q (fun b hq' ↦ by
        have hb : (QuotientGroup.mk (e a * b) : B ⧸ H.map e.toMonoidHom) = QuotientGroup.mk b :=
          hq' (e a) ha
        rw [QuotientGroup.eq, Subgroup.mem_map] at hb
        obtain ⟨x, hx, hxeq⟩ := hb
        change (QuotientGroup.mk (a * e.symm b) : A ⧸ H) = QuotientGroup.mk (e.symm b)
        rw [QuotientGroup.eq]
        have hx' : e.symm ((e a * b)⁻¹ * b) = x := by rw [← hxeq]; exact e.symm_apply_apply x
        rw [map_mul, map_inv, map_mul, e.symm_apply_apply] at hx'
        rwa [hx']) hq⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨eqv.symm q, fun b hb ↦ Quotient.inductionOn' q (fun a hq' ↦ by
        have ha : (QuotientGroup.mk (e.symm b * a) : A ⧸ H) = QuotientGroup.mk a :=
          hq' (e.symm b) (by simpa [Subgroup.mem_comap] using hb)
        rw [QuotientGroup.eq] at ha
        change (QuotientGroup.mk (b * e a) : B ⧸ H.map e.toMonoidHom) = QuotientGroup.mk (e a)
        rw [QuotientGroup.eq, Subgroup.mem_map]
        exact ⟨_, ha, by simp⟩) hq⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (eqv.symm_apply_apply q)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (eqv.apply_symm_apply q) }
  rw [Nat.card_congr eF]

/-- Canonical additive equivalence $B(G, \mathrm{PUnit}) \simeq^+ A(G)$. -/
noncomputable def BisetGroup.equivBurnsideRingPUnit (G : Type u) [Group G] :
    BisetGroup G PUnit.{v + 1} ≃+ BurnsideRing G :=
  BisetGroup.toBurnsideAddEquiv.trans
    (burnsideRingCongrAddEquiv (MulEquiv.prodUnique (M := G) (N := PUnit.{v + 1})))

/-- Evaluating `equivBurnsideRingPUnit` on a basis generator `basis (OrbitType.mk L)`. -/
@[simp] theorem BisetGroup.equivBurnsideRingPUnit_basis {G : Type u} [Group G]
    (L : Subgroup (G × PUnit.{v + 1})) :
    BisetGroup.equivBurnsideRingPUnit G (BisetGroup.basis (OrbitType.mk L)) =
      BurnsideRing.basis (OrbitType.mk (L.map
        (MulEquiv.prodUnique (M := G) (N := PUnit.{v + 1})).toMonoidHom)) := by
  have h0 : BisetGroup.toBurnsideAddEquiv (BisetGroup.basis (OrbitType.mk L)) =
      BurnsideRing.basis (OrbitType.mk L) := by
    rw [BisetGroup.toBurnsideAddEquiv_apply, BisetGroup.basis_def]
  change burnsideRingCongrAddEquiv _
    (BisetGroup.toBurnsideAddEquiv (BisetGroup.basis (OrbitType.mk L))) = _
  rw [h0, burnsideRingCongrAddEquiv_basis]

/-- Evaluating `(equivBurnsideRingPUnit G).symm` on `BurnsideRing.basis (OrbitType.mk H)`. -/
@[simp] theorem BisetGroup.equivBurnsideRingPUnit_symm_basis {G : Type u} [Group G]
    (H : Subgroup G) :
    (BisetGroup.equivBurnsideRingPUnit G).symm (BurnsideRing.basis (OrbitType.mk H)) =
      BisetGroup.basis (OrbitType.mk (H.comap
        (MulEquiv.prodUnique (M := G) (N := PUnit.{v + 1})).toMonoidHom)) := by
  apply (BisetGroup.equivBurnsideRingPUnit G).injective
  rw [AddEquiv.apply_symm_apply, BisetGroup.equivBurnsideRingPUnit_basis]
  congr 2; ext g; rw [Subgroup.mem_map_equiv, Subgroup.mem_comap]; simp

private lemma equivBurnsideRingPUnit_ofBiset_ofProdSet {G : Type u} [Group G] [Finite G]
    (X : Type*) [MulAction G X] [Finite X] :
    let _ : MulAction (G × PUnit.{v + 1}) X := MulAction.compHom X (MonoidHom.fst G PUnit.{v + 1})
    BisetGroup.equivBurnsideRingPUnit.{u, v} G
        (BisetGroup.ofBiset (H := G) (G := PUnit.{v + 1})
          (MulAction.OfProdSet G PUnit.{v + 1} X)) =
      BurnsideRing.ofMulAction X := by
  let _ : MulAction (G × PUnit.{v + 1}) X := MulAction.compHom X (MonoidHom.fst G PUnit.{v + 1})
  refine BurnsideRing.mark_injective fun oL ↦ OrbitType.ind (fun L ↦ ?_) oL
  dsimp only [BisetGroup.equivBurnsideRingPUnit]
  rw [AddEquiv.trans_apply, BisetGroup.toBurnsideAddEquiv_apply, BisetGroup.ofBiset_def,
    mark_burnsideRingCongrAddEquiv, BurnsideRing.mark_ofMulAction, BurnsideRing.mark_ofMulAction]
  let eF : MulAction.fixedPointsSet
      (L.comap (MulEquiv.prodUnique (M := G) (N := PUnit.{v + 1})).toMonoidHom)
      (MulAction.BisetProd G PUnit.{v + 1} (MulAction.OfProdSet G PUnit.{v + 1} X)) ≃
      MulAction.fixedPointsSet L X :=
    { toFun := fun ⟨⟨⟨x⟩⟩, hx⟩ ↦ ⟨x, fun g hg ↦ by
        have hx' := congrArg (fun p ↦ p.val.val) (hx (g, ⟨⟩) hg)
        change g • ((1 : G) • x) = x at hx'
        rwa [one_smul] at hx'⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨⟨x⟩⟩, fun ⟨g, ⟨⟩⟩ hp ↦ by
        apply MulAction.BisetProd.ext; apply MulAction.OfProdSet.ext
        change g • ((1 : G) • x) = x
        rw [one_smul]
        exact hx g hp⟩
      left_inv := fun ⟨⟨⟨_⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr eF]

/-- Biset action `BisetGroup H G →+ (BurnsideRing G →ₗ[ℤ] BurnsideRing H)`. -/
noncomputable def burnsideBisetMap {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] :
    BisetGroup H G →+ (BurnsideRing G →ₗ[ℤ] BurnsideRing H) where
  toFun u := AddMonoidHom.toIntLinearMap
    ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).toAddMonoidHom.comp
      ((BisetGroup.comp u).comp (BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm.toAddMonoidHom))
  map_zero' := LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Identity biset acts as the identity on `BurnsideRing G`. -/
theorem burnsideBisetMap_id (G : Type u) [Group G] [Finite G] :
    burnsideBisetMap (BisetGroup.id : BisetGroup G G) = LinearMap.id :=
  LinearMap.ext fun a ↦ by
    change BisetGroup.equivBurnsideRingPUnit.{u, u} G
      (BisetGroup.comp BisetGroup.id ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)) = a
    rw [BisetGroup.id_comp, AddEquiv.apply_symm_apply]

/-- Composition of bisets acts via composition of `burnsideBisetMap`. -/
theorem burnsideBisetMap_comp {K H G : Type u} [Group K] [Finite K] [Group H] [Finite H]
    [Group G] [Finite G] (v : BisetGroup K H) (u : BisetGroup H G) :
    burnsideBisetMap (BisetGroup.comp v u) = (burnsideBisetMap v).comp (burnsideBisetMap u) :=
  LinearMap.ext fun a ↦ by
    change BisetGroup.equivBurnsideRingPUnit.{u, u} K
      (BisetGroup.comp (BisetGroup.comp v u)
        ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)) =
      BisetGroup.equivBurnsideRingPUnit.{u, u} K (BisetGroup.comp v
        ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm
          (BisetGroup.equivBurnsideRingPUnit.{u, u} H
            (BisetGroup.comp u ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)))))
    rw [BisetGroup.comp_assoc, AddEquiv.symm_apply_apply]

/-- Canonical Burnside biset functor $G \mapsto A(G)$ over $\mathbb{Z}$. -/
@[expose] noncomputable def burnsideBisetFunctor : BisetFunctor.{0, u, u} ℤ where
  obj G := BurnsideRing G
  map := burnsideBisetMap
  map_id := burnsideBisetMap_id
  map_comp := burnsideBisetMap_comp

/-- Pointwise evaluation of `burnsideBisetFunctor.map u a` via `equivBurnsideRingPUnit`. -/
@[simp, grind =] theorem burnsideBisetFunctor_map_apply {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (u : BisetGroup H G) (a : BurnsideRing G) :
    burnsideBisetFunctor.map u a =
      BisetGroup.equivBurnsideRingPUnit.{u, u} H
        (BisetGroup.comp u ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)) := by rfl

private noncomputable def punitProdEquiv : PUnit.{u + 1} ≃* PUnit.{u + 1} × PUnit.{u + 1} :=
  (MulEquiv.prodUnique (M := PUnit.{u + 1}) (N := PUnit.{u + 1})).symm

/-- External Cartesian product `BurnsideRing G →ₗ[ℤ] BurnsideRing H →ₗ[ℤ] BurnsideRing (G × H)`. -/
noncomputable def burnsideExternalMul (G H : Type u) [Group G] [Finite G] [Group H] [Finite H] :
    BurnsideRing G →ₗ[ℤ] BurnsideRing H →ₗ[ℤ] BurnsideRing (G × H) where
  toFun a :=
    { toFun := fun b ↦ BisetGroup.equivBurnsideRingPUnit.{u, u} (G × H)
        (BisetGroup.comp
          (BisetGroup.cross ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
            ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b))
          (isoBiset punitProdEquiv))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r b ↦ by
        have h1 : (BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm (r • b) =
            r • (BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b :=
          map_zsmul (BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm.toAddMonoidHom r b
        have h2 :
            BisetGroup.cross ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
              (r • (BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b) =
            r • BisetGroup.cross ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
              ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b) :=
          map_zsmul (BisetGroup.cross ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)) r _
        have h3 :
            (BisetGroup.comp (r • BisetGroup.cross
              ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
              ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b)))
              (isoBiset punitProdEquiv) =
            r • (BisetGroup.comp (BisetGroup.cross
              ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
              ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b)))
              (isoBiset punitProdEquiv) :=
          congrArg (fun f : BisetGroup (PUnit.{u + 1} × PUnit.{u + 1}) PUnit.{u + 1} →+
              BisetGroup (G × H) PUnit.{u + 1} ↦ f (isoBiset punitProdEquiv))
            (map_zsmul BisetGroup.comp r _)
        change BisetGroup.equivBurnsideRingPUnit.{u, u} (G × H) _ =
          r • BisetGroup.equivBurnsideRingPUnit.{u, u} (G × H) _
        rw [h1, h2, h3, map_zsmul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' r a := LinearMap.ext fun b ↦ by
    have h1 : (BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm (r • a) =
        r • (BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a :=
      map_zsmul (BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm.toAddMonoidHom r a
    have h2 :
        BisetGroup.cross (r • (BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
          ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b) =
        r • BisetGroup.cross ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
          ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b) :=
      congrArg (fun f : BisetGroup H PUnit.{u + 1} →+
          BisetGroup (G × H) (PUnit.{u + 1} × PUnit.{u + 1}) ↦
          f ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b))
        (map_zsmul BisetGroup.cross r _)
    have h3 :
        (BisetGroup.comp (r • BisetGroup.cross
          ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
          ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b)))
          (isoBiset punitProdEquiv) =
        r • (BisetGroup.comp (BisetGroup.cross
          ((BisetGroup.equivBurnsideRingPUnit.{u, u} G).symm a)
          ((BisetGroup.equivBurnsideRingPUnit.{u, u} H).symm b)))
          (isoBiset punitProdEquiv) :=
      congrArg (fun f : BisetGroup (PUnit.{u + 1} × PUnit.{u + 1}) PUnit.{u + 1} →+
          BisetGroup (G × H) PUnit.{u + 1} ↦ f (isoBiset punitProdEquiv))
        (map_zsmul BisetGroup.comp r _)
    change BisetGroup.equivBurnsideRingPUnit.{u, u} (G × H) _ =
      r • BisetGroup.equivBurnsideRingPUnit.{u, u} (G × H) _
    rw [h1, h2, h3, map_zsmul]

private lemma burnsideExternalMul_basis {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (L₁ : Subgroup G) (L₂ : Subgroup H) :
    burnsideExternalMul G H (BurnsideRing.basis (OrbitType.mk L₁))
        (BurnsideRing.basis (OrbitType.mk L₂)) =
      BurnsideRing.basis (OrbitType.mk (L₁.prod L₂)) := by
  dsimp only [burnsideExternalMul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [BisetGroup.equivBurnsideRingPUnit_symm_basis, BisetGroup.equivBurnsideRingPUnit_symm_basis,
    BisetGroup.cross_basis_eq_basis, isoBiset_eq_rightHomBiset_symm,
    comp_basis_rightHomBiset, BisetGroup.equivBurnsideRingPUnit_basis]
  congr 2; ext ⟨g, h⟩
  simp only [Subgroup.mem_map, exists_exists_and_eq_and, Subgroup.mem_comap,
    MonoidHom.coe_prodMap, MulEquiv.coe_toMonoidHom, MulEquiv.prodUnique_apply,
    MulEquiv.prodProdProdComm_apply, Subgroup.mem_prod]
  refine ⟨fun ⟨⟨⟨g', h'⟩, _⟩, ⟨hg', hh'⟩, heq⟩ ↦ ?_,
    fun ⟨hg, hh⟩ ↦ ⟨((g, h), (⟨⟩, ⟨⟩)), ⟨hg, hh⟩, rfl⟩⟩
  have h1 : g' = g := congrArg Prod.fst heq
  have h2 : h' = h := congrArg Prod.snd heq
  exact ⟨h1 ▸ hg', h2 ▸ hh'⟩

private lemma burnsideBisetFunctor_isoMap_basis {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (e : G ≃* H) (L : Subgroup G) :
    burnsideBisetFunctor.map (isoBiset e) (BurnsideRing.basis (OrbitType.mk L)) =
      BurnsideRing.basis (OrbitType.mk (L.map e.toMonoidHom)) := by
  rw [burnsideBisetFunctor_map_apply, BisetGroup.equivBurnsideRingPUnit_symm_basis,
    isoBiset_def, comp_leftHomBiset_basis, BisetGroup.equivBurnsideRingPUnit_basis]
  congr 2; ext h
  simp only [Subgroup.mem_map, exists_exists_and_eq_and, Subgroup.mem_comap,
    MonoidHom.coe_prodMap, MulEquiv.coe_toMonoidHom, MulEquiv.prodUnique_apply]
  exact ⟨fun ⟨⟨g, _⟩, hg, heq⟩ ↦ ⟨g, hg, heq⟩,
    fun ⟨g, hg, heq⟩ ↦ ⟨(g, ⟨⟩), hg, heq⟩⟩

/-- Associativity of `burnsideExternalMul`. -/
theorem burnsideExternalMul_assoc {G H K : Type u} [Group G] [Finite G] [Group H] [Finite H]
    [Group K] [Finite K] (a : BurnsideRing G) (b : BurnsideRing H) (c : BurnsideRing K) :
    burnsideExternalMul (G × H) K (burnsideExternalMul G H a b) c =
      burnsideBisetFunctor.map
        (isoBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm)
        (burnsideExternalMul G (H × K) a (burnsideExternalMul H K b c)) := by
  change burnsideExternalMul (G × H) K (burnsideExternalMul G H a b) c =
    burnsideBisetMap (isoBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm)
      (burnsideExternalMul G (H × K) a (burnsideExternalMul H K b c))
  conv_lhs =>
    rw [← BurnsideRing.sum_coeff_smul_basis a, ← BurnsideRing.sum_coeff_smul_basis b,
      ← BurnsideRing.sum_coeff_smul_basis c]
  conv_rhs =>
    rw [← BurnsideRing.sum_coeff_smul_basis a, ← BurnsideRing.sum_coeff_smul_basis b,
      ← BurnsideRing.sum_coeff_smul_basis c]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun (o₁ : OrbitType K) _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun (o₂ : OrbitType H) _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun (o₃ : OrbitType G) _ ↦ ?_
  congr 1
  induction o₃ using OrbitType.ind with | h L₁ =>
  induction o₂ using OrbitType.ind with | h L₂ =>
  induction o₁ using OrbitType.ind with | h L₃ =>
  change burnsideExternalMul (G × H) K
      (burnsideExternalMul G H (BurnsideRing.basis (OrbitType.mk L₁))
        (BurnsideRing.basis (OrbitType.mk L₂)))
      (BurnsideRing.basis (OrbitType.mk L₃)) =
    burnsideBisetFunctor.map (isoBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm)
      (burnsideExternalMul G (H × K) (BurnsideRing.basis (OrbitType.mk L₁))
        (burnsideExternalMul H K (BurnsideRing.basis (OrbitType.mk L₂))
          (BurnsideRing.basis (OrbitType.mk L₃))))
  rw [burnsideExternalMul_basis, burnsideExternalMul_basis, burnsideExternalMul_basis,
    burnsideExternalMul_basis, burnsideBisetFunctor_isoMap_basis]
  congr 3; ext ⟨⟨g, h⟩, k⟩
  simp [Subgroup.mem_map, Subgroup.mem_prod, MulEquiv.prodAssoc, and_assoc]

/-- Left unit law for `burnsideExternalMul`. -/
theorem burnsideExternalMul_one_mul {G : Type u} [Group G] [Finite G] (a : BurnsideRing G) :
    burnsideBisetFunctor.map
        (isoBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})))
        (burnsideExternalMul PUnit.{u + 1} G 1 a) = a := by
  change burnsideBisetMap (isoBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})))
    (burnsideExternalMul PUnit.{u + 1} G 1 a) = a
  conv_lhs => rw [← BurnsideRing.sum_coeff_smul_basis a]
  conv_rhs => rw [← BurnsideRing.sum_coeff_smul_basis a]
  rw [BurnsideRing.one_def, OrbitType.top_def]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun (o : OrbitType G) _ ↦ ?_
  induction o using OrbitType.ind with | h L =>
  congr 1
  change burnsideBisetFunctor.map (isoBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})))
      (burnsideExternalMul PUnit.{u + 1} G (BurnsideRing.basis (OrbitType.mk ⊤))
        (BurnsideRing.basis (OrbitType.mk L))) =
    BurnsideRing.basis (OrbitType.mk L)
  rw [burnsideExternalMul_basis, burnsideBisetFunctor_isoMap_basis]
  congr 3; ext g; simp [Subgroup.mem_map, Subgroup.mem_prod]

/-- Right unit law for `burnsideExternalMul`. -/
theorem burnsideExternalMul_mul_one {G : Type u} [Group G] [Finite G] (a : BurnsideRing G) :
    burnsideBisetFunctor.map
        (isoBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})))
        (burnsideExternalMul G PUnit.{u + 1} a 1) = a := by
  change burnsideBisetMap (isoBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})))
    (burnsideExternalMul G PUnit.{u + 1} a 1) = a
  conv_lhs => rw [← BurnsideRing.sum_coeff_smul_basis a]
  conv_rhs => rw [← BurnsideRing.sum_coeff_smul_basis a]
  rw [BurnsideRing.one_def, OrbitType.top_def]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun (o : OrbitType G) _ ↦ ?_
  induction o using OrbitType.ind with | h L =>
  congr 1
  change burnsideBisetFunctor.map (isoBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})))
      (burnsideExternalMul G PUnit.{u + 1} (BurnsideRing.basis (OrbitType.mk L))
        (BurnsideRing.basis (OrbitType.mk ⊤))) =
    BurnsideRing.basis (OrbitType.mk L)
  rw [burnsideExternalMul_basis, burnsideBisetFunctor_isoMap_basis]
  congr 3; ext g; simp [Subgroup.mem_map, Subgroup.mem_prod]

/-- Functoriality of `burnsideExternalMul` under `BisetGroup.cross`. -/
theorem burnsideExternalMul_map_cross_mul {G' G H' H : Type u} [Group G'] [Finite G']
    [Group G] [Finite G] [Group H'] [Finite H'] [Group H] [Finite H]
    (φ : BisetGroup G' G) (ψ : BisetGroup H' H) (a : BurnsideRing G) (b : BurnsideRing H) :
    burnsideBisetFunctor.map (BisetGroup.cross φ ψ) (burnsideExternalMul G H a b) =
      burnsideExternalMul G' H' (burnsideBisetFunctor.map φ a) (burnsideBisetFunctor.map ψ b) := by
  rw [burnsideBisetFunctor_map_apply]
  dsimp only [burnsideExternalMul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [AddEquiv.symm_apply_apply, burnsideBisetFunctor_map_apply, burnsideBisetFunctor_map_apply,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ← BisetGroup.comp_assoc,
    BisetGroup.comp_cross_cross]

/-- Canonical Burnside Green biset functor $G \mapsto A(G)$ over $\mathbb{Z}$. -/
@[expose] noncomputable def burnsideGreenBisetFunctor : GreenBisetFunctor.{0, u, u} ℤ where
  toBisetFunctor := burnsideBisetFunctor.{u}
  mul {G H} := burnsideExternalMul G H
  one := (1 : BurnsideRing PUnit.{u + 1})
  mul_assoc a b c := burnsideExternalMul_assoc a b c
  one_mul a := burnsideExternalMul_one_mul a
  mul_one a := burnsideExternalMul_mul_one a
  map_cross_mul φ ψ a b := burnsideExternalMul_map_cross_mul φ ψ a b

/-- The internal ring multiplication on `burnsideGreenBisetFunctor.toRomero.obj G` agrees with the
standard Burnside ring multiplication on `BurnsideRing G`. -/
theorem burnsideGreenBisetFunctor_toRomero_mul {G : Type u} [Group G] [Finite G]
    (a b : BurnsideRing G) :
    @HMul.hMul (BurnsideRing G) (BurnsideRing G) (BurnsideRing G)
        (@instHMul _ (burnsideGreenBisetFunctor.{u}.toRomero.ring G).toMul) a b =
      (a * b : BurnsideRing G) := by
  have hmul :
      @HMul.hMul (BurnsideRing G) (BurnsideRing G) (BurnsideRing G)
          (@instHMul _ (burnsideGreenBisetFunctor.{u}.toRomero.ring G).toMul) a b =
        burnsideBisetMap (rightHomBiset (diagHom G)) (burnsideExternalMul G G a b) :=
    toRomero_mul_eq burnsideGreenBisetFunctor.{u} a b
  rw [hmul]
  conv_lhs => rw [← BurnsideRing.sum_coeff_smul_basis a, ← BurnsideRing.sum_coeff_smul_basis b]
  conv_rhs => rw [← BurnsideRing.sum_coeff_smul_basis a, ← BurnsideRing.sum_coeff_smul_basis b]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun (o₁ : OrbitType G) _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun (o₂ : OrbitType G) _ ↦ ?_
  congr 1
  induction o₂ using OrbitType.ind with | h L₁ =>
  induction o₁ using OrbitType.ind with | h L₂ =>
  change burnsideBisetFunctor.map (rightHomBiset (diagHom G))
      (burnsideExternalMul G G (BurnsideRing.basis (OrbitType.mk L₁))
        (BurnsideRing.basis (OrbitType.mk L₂))) =
    BurnsideRing.basis (OrbitType.mk L₁) * BurnsideRing.basis (OrbitType.mk L₂)
  rw [burnsideExternalMul_basis, burnsideBisetFunctor_map_apply,
    BisetGroup.equivBurnsideRingPUnit_symm_basis, ← BisetGroup.ofBiset_ofProdSet_quotient,
    rightHomBiset_def, BisetGroup.comp_ofBiset]
  let M : Subgroup ((G × G) × PUnit.{u + 1}) :=
    (L₁.prod L₂).comap (MulEquiv.prodUnique (M := G × G) (N := PUnit.{u + 1})).toMonoidHom
  let _ : MulAction (G × PUnit.{u + 1}) ((G ⧸ L₁) × (G ⧸ L₂)) :=
    MulAction.compHom _ (MonoidHom.fst G PUnit.{u + 1})
  let U := MulAction.AmalgamatedBiset (G × G) (MulAction.RightHomBiset (diagHom G))
    (MulAction.OfProdSet (G × G) PUnit.{u + 1} (((G × G) × PUnit.{u + 1}) ⧸ M))
  let _ : Finite U := Quotient.finite _
  have hm_iff : ∀ a₁ a₂ b₁ b₂ : G,
      ((a₁, a₂), (⟨⟩ : PUnit.{u + 1}))⁻¹ * ((b₁, b₂), ⟨⟩) ∈ M ↔
        a₁⁻¹ * b₁ ∈ L₁ ∧ a₂⁻¹ * b₂ ∈ L₂ := fun _ _ _ _ ↦ by
    simp [M, Subgroup.mem_comap, Subgroup.mem_prod]
  let e : U ≃ MulAction.OfProdSet G PUnit.{u + 1} ((G ⧸ L₁) × (G ⧸ L₂)) :=
    { toFun := Quotient.lift (fun p ↦ ⟨(Quotient.liftOn' p.2.val (fun q ↦
          (QuotientGroup.mk (p.1.val.1 * q.1.1), QuotientGroup.mk (p.1.val.2 * q.1.2)))
        fun ⟨⟨a₁, a₂⟩, _⟩ ⟨⟨b₁, b₂⟩, _⟩ h ↦ by
          have hrel : ((a₁, a₂), (⟨⟩ : PUnit.{u + 1}))⁻¹ * ((b₁, b₂), ⟨⟩) ∈ M :=
            (QuotientGroup.leftRel_apply).mp h
          rw [hm_iff] at hrel
          ext <;> simp only [QuotientGroup.eq]
          · simpa [mul_assoc] using hrel.1
          · simpa [mul_assoc] using hrel.2)⟩)
        fun a b ⟨s, hs1, hs2⟩ ↦ MulAction.OfProdSet.ext <| by
          rw [hs1, hs2, MulAction.OfProdSet.val_left_smul]
          induction a.2.val using Quotient.ind' with | _ q =>
          exact Prod.ext
            (QuotientGroup.eq.mpr (by simp [mul_assoc]))
            (QuotientGroup.eq.mpr (by simp [mul_assoc]))
      invFun := fun ⟨(q₁, q₂)⟩ ↦ Quotient.liftOn₂' q₁ q₂ (fun g₁ g₂ ↦
          MulAction.AmalgamatedBiset.mk (G × G) ⟨(1, 1)⟩ ⟨QuotientGroup.mk ((g₁, g₂), ⟨⟩)⟩)
        fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ by
          have h1 : a₁⁻¹ * b₁ ∈ L₁ := (QuotientGroup.leftRel_apply).mp h₁
          have h2 : a₂⁻¹ * b₂ ∈ L₂ := (QuotientGroup.leftRel_apply).mp h₂
          congr 2; exact QuotientGroup.eq.mpr ((hm_iff _ _ _ _).mpr ⟨h1, h2⟩)
      left_inv := MulAction.AmalgamatedBiset.ind fun ⟨x⟩ ⟨q⟩ ↦ by
        induction q using Quotient.ind' with | _ r =>
        refine (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨x, by ext <;> simp, ?_⟩
        ext; change (QuotientGroup.mk _ : ((G × G) × PUnit.{u + 1}) ⧸ M) = QuotientGroup.mk _
        rw [QuotientGroup.eq]; simp [M, Subgroup.mem_comap, Subgroup.mem_prod]
      right_inv := fun ⟨(q₁, q₂)⟩ ↦ by
        induction q₁ using Quotient.ind' with | _ g₁ =>
        induction q₂ using Quotient.ind' with | _ g₂ =>
        apply MulAction.OfProdSet.ext; apply Prod.ext
        · exact show QuotientGroup.mk (1 * g₁) = QuotientGroup.mk g₁ by rw [one_mul]
        · exact show QuotientGroup.mk (1 * g₂) = QuotientGroup.mk g₂ by rw [one_mul] }
  have he : MulAction.IsBisetEquiv G PUnit.{u + 1} e :=
    ⟨fun g ↦ MulAction.AmalgamatedBiset.ind fun ⟨x⟩ ⟨q⟩ ↦ by
        induction q using Quotient.ind' with | _ r =>
        rw [MulAction.AmalgamatedBiset.left_smul_mk]
        apply MulAction.OfProdSet.ext
        change (QuotientGroup.mk ((g • (⟨x⟩ : MulAction.RightHomBiset (diagHom G))).val.1 *
              r.1.1),
            QuotientGroup.mk ((g • (⟨x⟩ : MulAction.RightHomBiset (diagHom G))).val.2 *
              r.1.2)) =
          (QuotientGroup.mk (g * (x.1 * r.1.1)), QuotientGroup.mk (g * (x.2 * r.1.2)))
        ext <;> simp [MulAction.RightHomBiset.val_left_smul, diagHom_apply, mul_assoc],
     fun ⟨⟩ ↦ MulAction.AmalgamatedBiset.ind fun ⟨x⟩ ⟨q⟩ ↦ by
        apply MulAction.OfProdSet.ext
        rw [MulAction.AmalgamatedBiset.right_smul_mk]
        change (e (MulAction.AmalgamatedBiset.mk (G × G) ⟨x⟩
            ((1 : PUnit.{u + 1}ᵐᵒᵖ) • ⟨q⟩))).val =
          ((1 : PUnit.{u + 1}ᵐᵒᵖ) • e (MulAction.AmalgamatedBiset.mk (G × G) ⟨x⟩ ⟨q⟩)).val
        rw [one_smul, one_smul]⟩
  rw [BisetGroup.ofBiset_congr e he]
  have hact := equivBurnsideRingPUnit_ofBiset_ofProdSet (G := G) ((G ⧸ L₁) × (G ⧸ L₂))
  have hact' : BisetGroup.equivBurnsideRingPUnit.{u, u} G
      (BisetGroup.ofBiset (MulAction.OfProdSet G PUnit.{u + 1} ((G ⧸ L₁) × (G ⧸ L₂)))) =
      BurnsideRing.ofMulAction ((G ⧸ L₁) × (G ⧸ L₂)) := hact
  rw [hact', BurnsideRing.ofMulAction_prod, BurnsideRing.ofMulAction_quotient,
    BurnsideRing.ofMulAction_quotient]

/-- The internal ring identity on `burnsideGreenBisetFunctor.toRomero.obj G` agrees with
`(1 : BurnsideRing G)`. -/
theorem burnsideGreenBisetFunctor_toRomero_one (G : Type u) [Group G] [Finite G] :
    @OfNat.ofNat (BurnsideRing G) 1
        (@One.toOfNat1 _ (burnsideGreenBisetFunctor.{u}.toRomero.ring G).toOne) =
      (1 : BurnsideRing G) := by
  have hone :
      @OfNat.ofNat (BurnsideRing G) 1
          (@One.toOfNat1 _ (burnsideGreenBisetFunctor.{u}.toRomero.ring G).toOne) =
        burnsideBisetFunctor.map (rightHomBiset (1 : G →* PUnit.{u + 1}))
          (BurnsideRing.basis ⊤) := by
    have h0 := toRomero_one_eq burnsideGreenBisetFunctor.{u} G
    change @OfNat.ofNat (BurnsideRing G) 1
        (@One.toOfNat1 _ (burnsideGreenBisetFunctor.{u}.toRomero.ring G).toOne) =
      burnsideBisetFunctor.map (rightHomBiset (1 : G →* PUnit.{u + 1}))
        (1 : BurnsideRing PUnit.{u + 1}) at h0
    rwa [BurnsideRing.one_def] at h0
  rw [hone, BurnsideRing.one_def, burnsideBisetFunctor_map_apply, OrbitType.top_def,
    BisetGroup.equivBurnsideRingPUnit_symm_basis]
  have htop : (⊤ : Subgroup PUnit.{u + 1}).comap
      (MulEquiv.prodUnique (M := PUnit.{u + 1}) (N := PUnit.{u + 1})).toMonoidHom =
      (1 : PUnit.{u + 1} →* PUnit.{u + 1}).graph := by
    ext ⟨⟨⟩, ⟨⟩⟩; simp [MonoidHom.mem_graph]
  rw [htop, ← rightHomBiset_eq_basis, comp_rightHomBiset, rightHomBiset_eq_basis,
    BisetGroup.equivBurnsideRingPUnit_basis]
  congr 2; ext g; simp [MonoidHom.mem_graph]

/-- Non-triviality witness: `burnsideGreenBisetFunctor.obj (Equiv.Perm (Fin 3))` is nontrivial. -/
theorem nontrivial_burnsideGreenBisetFunctor_perm_fin3 :
    Nontrivial (burnsideGreenBisetFunctor.{0}.obj (Equiv.Perm (Fin 3))) :=
  BurnsideRing.instNontrivial

private lemma burnsideRing_subsingleton_eq_mark_top_smul_one {H : Type u} [Group H] [Finite H]
    [Subsingleton H] (a : BurnsideRing H) :
    a = BurnsideRing.mark ⊤ a • (1 : BurnsideRing H) := by
  have htop : ∀ o : OrbitType H, o = ⊤ := OrbitType.ind fun L ↦ by
    rw [OrbitType.top_def]; congr 1; ext x; simp [Subsingleton.elim x 1]
  have hsum := BurnsideRing.sum_coeff_smul_basis a
  rw [Finset.sum_eq_single (⊤ : OrbitType H) (fun o _ hne ↦ absurd (htop o) hne)
    (fun h ↦ absurd (Finset.mem_univ ⊤) h)] at hsum
  have hmark : BurnsideRing.mark ⊤ a = a.coeff ⊤ := by
    conv_lhs => rw [← hsum]
    rw [BurnsideRing.mark_zsmul, BurnsideRing.mark_basis_top, mul_one]
  conv_lhs => rw [← hsum]
  rw [hmark, ← BurnsideRing.one_def]

private lemma burnsideBisetFunctor_map_rightHomBiset_ofMulAction {K G : Type u} [Group K]
    [Finite K] [Group G] [Finite G] (α : K →* G) (X : Type u) [MulAction G X] [Finite X] :
    let _ : MulAction K X := MulAction.compHom X α
    burnsideBisetFunctor.map (rightHomBiset α) (BurnsideRing.ofMulAction X) =
      BurnsideRing.ofMulAction X := by
  let _ : MulAction K X := MulAction.compHom X α
  let _ : MulAction (G × PUnit.{u + 1}) X := MulAction.compHom X (MonoidHom.fst G PUnit.{u + 1})
  let _ : MulAction (K × PUnit.{u + 1}) X := MulAction.compHom X (MonoidHom.fst K PUnit.{u + 1})
  rw [burnsideBisetFunctor_map_apply, ← equivBurnsideRingPUnit_ofBiset_ofProdSet X,
    AddEquiv.symm_apply_apply, rightHomBiset_def, BisetGroup.comp_ofBiset]
  let U := MulAction.AmalgamatedBiset G (MulAction.RightHomBiset α)
    (MulAction.OfProdSet G PUnit.{u + 1} X)
  let _ : Finite U := Quotient.finite _
  let e : U ≃ MulAction.OfProdSet K PUnit.{u + 1} X :=
    { toFun := Quotient.lift (fun p ↦ ⟨p.1.val • p.2.val⟩) fun a b ⟨g, hg1, hg2⟩ ↦ by
        rw [hg1, hg2]; apply MulAction.OfProdSet.ext
        change a.1.val • a.2.val = (a.1.val * g) • (g⁻¹ • a.2.val)
        rw [mul_smul, smul_inv_smul]
      invFun := fun ⟨x⟩ ↦ MulAction.AmalgamatedBiset.mk G ⟨1⟩ ⟨x⟩
      left_inv := MulAction.AmalgamatedBiset.ind fun ⟨g⟩ ⟨x⟩ ↦
        (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
          ⟨g, by ext; simp, MulAction.OfProdSet.ext <| by
            rw [MulAction.OfProdSet.val_left_smul]
            change x = (g⁻¹, (1 : PUnit.{u + 1})) • (g • x)
            exact (inv_smul_smul g x).symm⟩
      right_inv := fun ⟨x⟩ ↦ MulAction.OfProdSet.ext (one_smul G x) }
  have he : MulAction.IsBisetEquiv K PUnit.{u + 1} e :=
    ⟨fun k ↦ MulAction.AmalgamatedBiset.ind fun ⟨g⟩ ⟨x⟩ ↦
        MulAction.OfProdSet.ext (mul_smul (α k) g x),
     fun ⟨⟩ ↦ MulAction.AmalgamatedBiset.ind fun ⟨g⟩ ⟨x⟩ ↦ by
       apply MulAction.OfProdSet.ext
       rw [MulAction.AmalgamatedBiset.right_smul_mk]
       change g • ((1 : G) • x) = (1 : K) • (g • x)
       rw [one_smul, one_smul]⟩
  rw [BisetGroup.ofBiset_congr e he, equivBurnsideRingPUnit_ofBiset_ofProdSet]

/-- Non-triviality Frobenius reciprocity and square witness on `Equiv.Perm (Fin 3)` inside
`burnsideGreenBisetFunctor`. -/
theorem burnsideGreenBisetFunctor_perm_fin3_frobenius :
    let G := Equiv.Perm (Fin 3)
    burnsideGreenBisetFunctor.indMap (⊥ : Subgroup G) (1 : BurnsideRing (⊥ : Subgroup G)) =
        BurnsideRing.basis (⊥ : OrbitType G) ∧
      burnsideGreenBisetFunctor.resMap (⊥ : Subgroup G) (BurnsideRing.basis (⊥ : OrbitType G)) =
        (6 : ℤ) • (1 : BurnsideRing (⊥ : Subgroup G)) ∧
      BurnsideRing.basis (⊥ : OrbitType G) * BurnsideRing.basis (⊥ : OrbitType G) =
        (6 : ℤ) • BurnsideRing.basis (⊥ : OrbitType G) := by
  dsimp only
  set G := Equiv.Perm (Fin 3)
  set H : Subgroup G := ⊥
  have hind : burnsideGreenBisetFunctor.indMap H (1 : BurnsideRing H) =
      BurnsideRing.basis (⊥ : OrbitType G) := by
    rw [BisetFunctor.indMap_def, indBiset_def, BurnsideRing.one_def, OrbitType.top_def]
    change burnsideBisetFunctor.map (leftHomBiset H.subtype) (BurnsideRing.basis (OrbitType.mk ⊤)) =
      _
    rw [burnsideBisetFunctor_map_apply, BisetGroup.equivBurnsideRingPUnit_symm_basis,
      comp_leftHomBiset_basis, BisetGroup.equivBurnsideRingPUnit_basis]
    congr 2; ext g
    simp only [Subgroup.mem_map, Subgroup.mem_comap, MonoidHom.coe_prodMap,
      MulEquiv.coe_toMonoidHom, MulEquiv.prodUnique_apply, Subgroup.mem_top, Subgroup.mem_bot]
    refine ⟨fun ⟨p, ⟨x, _, hxp⟩, hpg⟩ ↦ ?_, fun hg ↦ ?_⟩
    · have hx1 : (x.1 : G) = 1 := Subgroup.mem_bot.mp x.1.2
      have hpx : p.1 = (x.1 : G) := congrArg Prod.fst hxp.symm
      exact hpg.symm.trans (hpx.trans hx1)
    · subst hg
      exact ⟨((1 : G), (⟨⟩ : PUnit.{1})), ⟨((1 : H), (⟨⟩ : PUnit.{1})), trivial, rfl⟩, rfl⟩
  have hres : burnsideGreenBisetFunctor.resMap H (BurnsideRing.basis (⊥ : OrbitType G)) =
      (6 : ℤ) • (1 : BurnsideRing H) := by
    rw [BisetFunctor.resMap_def]
    change burnsideBisetFunctor.map (resBiset H) (BurnsideRing.basis (⊥ : OrbitType G)) = _
    rw [burnsideRing_subsingleton_eq_mark_top_smul_one
      (burnsideBisetFunctor.map (resBiset H) (BurnsideRing.basis (⊥ : OrbitType G)))]
    congr 1
    rw [resBiset_def, OrbitType.bot_def, ← BurnsideRing.ofMulAction_quotient (⊥ : Subgroup G)]
    let _ : MulAction H (G ⧸ (⊥ : Subgroup G)) := MulAction.compHom _ H.subtype
    rw [burnsideBisetFunctor_map_rightHomBiset_ofMulAction, OrbitType.top_def,
      BurnsideRing.mark_ofMulAction]
    let eQ : MulAction.fixedPointsSet (⊤ : Subgroup H) (G ⧸ (⊥ : Subgroup G)) ≃ G :=
      { toFun := fun x ↦ Quotient.out x.1
        invFun := fun g ↦ ⟨QuotientGroup.mk g, fun ⟨h, hh⟩ _ ↦ by
          have hh1 : h = 1 := hh; subst hh1
          change (1 : G) • (g : G ⧸ (⊥ : Subgroup G)) = _
          exact one_smul G _⟩
        left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (QuotientGroup.out_eq' q)
        right_inv := fun g ↦ by
          have heq : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G))) :
              G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk g := QuotientGroup.out_eq' _
          rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at heq
          exact heq }
    rw [Nat.card_congr eQ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨hind, hres, ?_⟩
  let a₀ : burnsideGreenBisetFunctor.{0}.toRomero.obj H := (1 : BurnsideRing H)
  let b₀ : burnsideGreenBisetFunctor.{0}.toRomero.obj G := BurnsideRing.basis (⊥ : OrbitType G)
  have hfro := burnsideGreenBisetFunctor.{0}.toRomero.left_frobenius H.subtype a₀ b₀
  have h1 : burnsideGreenBisetFunctor.{0}.toRomero.map (leftHomBiset H.subtype) a₀ =
      burnsideGreenBisetFunctor.indMap H (1 : BurnsideRing H) := by
    rw [BisetFunctor.indMap_def, indBiset_def]; rfl
  have h2 : burnsideGreenBisetFunctor.{0}.toRomero.map (rightHomBiset H.subtype) b₀ =
      burnsideGreenBisetFunctor.resMap H (BurnsideRing.basis (⊥ : OrbitType G)) := by
    rw [BisetFunctor.resMap_def, resBiset_def]; rfl
  have hL : burnsideGreenBisetFunctor.{0}.toRomero.map (leftHomBiset H.subtype) a₀ = b₀ :=
    h1.trans hind
  have hL_eq : burnsideGreenBisetFunctor.{0}.toRomero.map (leftHomBiset H.subtype) a₀ * b₀ =
      BurnsideRing.basis (⊥ : OrbitType G) * BurnsideRing.basis (⊥ : OrbitType G) := by
    rw [hL]
    exact burnsideGreenBisetFunctor_toRomero_mul (BurnsideRing.basis ⊥) (BurnsideRing.basis ⊥)
  let r₀ : BurnsideRing H :=
    burnsideGreenBisetFunctor.resMap H (BurnsideRing.basis (⊥ : OrbitType G))
  let r₀' : burnsideGreenBisetFunctor.{0}.toRomero.obj H := r₀
  have hR_mul : a₀ * burnsideGreenBisetFunctor.{0}.toRomero.map (rightHomBiset H.subtype) b₀ =
      (6 : ℤ) • a₀ := by
    have hstep1 : a₀ * burnsideGreenBisetFunctor.{0}.toRomero.map (rightHomBiset H.subtype) b₀ =
        a₀ * r₀' := congrArg (a₀ * ·) h2
    have hstep2 : a₀ * r₀' = (1 : BurnsideRing H) * r₀ :=
      burnsideGreenBisetFunctor_toRomero_mul (1 : BurnsideRing H) r₀
    have hstep3 : (1 : BurnsideRing H) * r₀ = (6 : ℤ) • a₀ := by
      rw [one_mul]; exact hres
    exact hstep1.trans (hstep2.trans hstep3)
  have hR_eq : burnsideGreenBisetFunctor.{0}.toRomero.map (leftHomBiset H.subtype)
      (a₀ * burnsideGreenBisetFunctor.{0}.toRomero.map (rightHomBiset H.subtype) b₀) =
      (6 : ℤ) • b₀ := by
    rw [hR_mul, map_zsmul, hL]
  exact hL_eq.symm.trans (hfro.trans hR_eq)

end BurnsideGreenWitness

end BurnsideRing
