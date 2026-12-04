/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenDual
public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenTheta

/-!
# Braided Category Structure on $U_q(\mathfrak{so}_{2r})$-Modules

This module constructs the quasi-$R$-matrix braiding $\beta_{X, Y} = \mathrm{flip} \circ
\Theta_{X, Y} \circ \Pi_{X, Y}$ on `SoEvenMod r hr t ht`, establishes invertibility, naturality,
and both hexagon axioms, and equips `SoEvenMod r hr t ht` with a `BraidedCategory` instance.

## Main declarations

* `CategoryTheory.SoEvenMod.braidingHom`, `CategoryTheory.SoEvenMod.braidingIso`: the
  $U_q(\mathfrak{so}_{2r})$-linear braiding isomorphism $X \otimes Y \cong Y \otimes X$.
* `CategoryTheory.SoEvenMod.instBraidedCategory`: `BraidedCategory (SoEvenMod r hr t ht)`.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.SoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

/-! ### Braiding Morphism and Isomorphism -/

private lemma comm_comp_tensorMap {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂] [Module ℂ N₂]
    (f : M₁ →ₗ[ℂ] N₁) (g : M₂ →ₗ[ℂ] N₂) :
    (TensorProduct.comm ℂ N₁ N₂).toLinearMap ∘ₗ TensorProduct.map f g =
      TensorProduct.map g f ∘ₗ (TensorProduct.comm ℂ M₁ M₂).toLinearMap := by
  apply TensorProduct.ext'; intro x y; simp

/-- The $U_q(\mathfrak{so}_{2r})$-linear braiding morphism $\beta_{X, Y} : X \otimes Y \to
Y \otimes X$ given by $\mathrm{flip} \circ \Theta_{X, Y} \circ \Pi_{X, Y}$. -/
noncomputable def braidingHom (X Y : SoEvenMod r hr t ht) :
    tensorMod X Y ⟶ tensorMod Y X where
  toLinearMap := (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
    thetaMap X Y ∘ₗ piMap X Y
  map_wtProj w := by
    change ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
        thetaMap X Y ∘ₗ piMap X Y) ∘ₗ tensorWtProj X Y w =
      tensorWtProj Y X w ∘ₗ ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
        thetaMap X Y ∘ₗ piMap X Y)
    have hcomm : (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ tensorWtProj X Y w =
        tensorWtProj Y X w ∘ₗ (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap := by
      rw [tensorWtProj_eq_sum_of_subset (Finset.Subset.refl _) (Finset.Subset.refl _),
        tensorWtProj_eq_sum_of_subset (Finset.Subset.refl _) (Finset.Subset.refl _),
        linearMap_comp_sum, linearMap_sum_comp]
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hsum⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by rw [add_comm]; exact hsum⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hprod, hsum⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by rw [add_comm]; exact hsum⟩,
          rfl⟩
      · intro p _; exact comm_comp_tensorMap (X.wtProj p.1) (Y.wtProj p.2)
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, piMap_comp_tensorWtProj,
      ← LinearMap.comp_assoc (piMap X Y), thetaMap_comp_tensorWtProj,
      LinearMap.comp_assoc (piMap X Y), ← LinearMap.comp_assoc, hcomm,
      LinearMap.comp_assoc]
  map_opE i := by
    change ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
        thetaMap X Y ∘ₗ piMap X Y) ∘ₗ tensorOpE X Y i =
      tensorOpE Y X i ∘ₗ ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
        thetaMap X Y ∘ₗ piMap X Y)
    have hflip : tensorOpE Y X i ∘ₗ (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap =
        (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
          (TensorProduct.map LinearMap.id (Y.opE i) +
            TensorProduct.map (X.opE i) (Y.opKInv i)) := by
      change (TensorProduct.map (Y.opE i) LinearMap.id +
          TensorProduct.map (Y.opKInv i) (X.opE i)) ∘ₗ
          (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap = _
      rw [LinearMap.add_comp, LinearMap.comp_add, comm_comp_tensorMap, comm_comp_tensorMap]
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, piMap_comp_tensorOpE,
      ← LinearMap.comp_assoc (piMap X Y), add_comm (TensorProduct.map (X.opE i) (Y.opK i)),
      ← opE_intertwine_thetaMap, LinearMap.comp_assoc (piMap X Y), ← LinearMap.comp_assoc,
      ← hflip, LinearMap.comp_assoc]
  map_opF i := by
    change ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
        thetaMap X Y ∘ₗ piMap X Y) ∘ₗ tensorOpF X Y i =
      tensorOpF Y X i ∘ₗ ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
        thetaMap X Y ∘ₗ piMap X Y)
    have hflip : tensorOpF Y X i ∘ₗ (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap =
        (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
          (TensorProduct.map (X.opF i) LinearMap.id +
            TensorProduct.map (X.opK i) (Y.opF i)) := by
      change (TensorProduct.map (Y.opF i) (X.opK i) +
          TensorProduct.map LinearMap.id (X.opF i)) ∘ₗ
          (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap = _
      rw [LinearMap.add_comp, LinearMap.comp_add, comm_comp_tensorMap, comm_comp_tensorMap,
        add_comm]
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, piMap_comp_tensorOpF,
      ← LinearMap.comp_assoc (piMap X Y), ← opF_intertwine_thetaMap,
      LinearMap.comp_assoc (piMap X Y), ← LinearMap.comp_assoc, ← hflip,
      LinearMap.comp_assoc]

/-- The braiding isomorphism $X \otimes Y \cong Y \otimes X$ in `SoEvenMod`. -/
noncomputable def braidingIso (X Y : SoEvenMod r hr t ht) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfBijective (braidingHom X Y)
    ((TensorProduct.comm ℂ X.carrier Y.carrier).bijective.comp
      ((thetaMap_bijective X Y).comp (piMap_bijective X Y)))

@[simp] lemma braidingIso_hom_toLinearMap (X Y : SoEvenMod r hr t ht) :
    (braidingIso X Y).hom.toLinearMap =
      (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ thetaMap X Y ∘ₗ piMap X Y := rfl

/-! ### Hexagon Identities and `BraidedCategory` Instance -/

private lemma sum_rCoprod_split_eq {ν : Fin r → ℕ} {A : Type*} [AddCommGroup A] [Module ℂ A]
    (f : Word r ν → ℂ) (G : ∀ (ν₁ ν₂ : Fin r → ℕ), Word r ν₁ → Word r ν₂ → A) :
    ∑ w : Word r ν, f w •
      ((rCoprod r t w.1).sum fun p c ↦
        c • G (wordDeg p.1) (wordDeg p.2) ⟨p.1, rfl⟩ ⟨p.2, rfl⟩) =
      ∑ d ∈ ((degBox r (∑ i, ν i)) ×ˢ (degBox r (∑ i, ν i))).filter (fun d ↦ d.1 + d.2 = ν),
        ∑ w : Word r ν, ∑ x : Word r d.1, ∑ y : Word r d.2,
          (f w * rCoprod r t w.1 (x.1, y.1)) • G d.1 d.2 x y := by
  classical
  have hG_cast : ∀ {ν₁ ν₁' ν₂ ν₂' : Fin r → ℕ} (h1 : ν₁ = ν₁') (h2 : ν₂ = ν₂')
      (x : Word r ν₁) (x' : Word r ν₁') (y : Word r ν₂) (y' : Word r ν₂'),
      x.1 = x'.1 → y.1 = y'.1 → G ν₁ ν₂ x y = G ν₁' ν₂' x' y' := by
    rintro ν₁ _ ν₂ _ rfl rfl ⟨x, hx⟩ ⟨_, _⟩ ⟨y, hy⟩ ⟨_, _⟩ rfl rfl; rfl
  let S := ((degBox r (∑ i, ν i)) ×ˢ (degBox r (∑ i, ν i))).filter fun d ↦ d.1 + d.2 = ν
  have hinner : ∀ w : Word r ν,
      ((rCoprod r t w.1).sum fun p c ↦
          c • G (wordDeg p.1) (wordDeg p.2) ⟨p.1, rfl⟩ ⟨p.2, rfl⟩) =
        ∑ d ∈ S, ∑ x : Word r d.1, ∑ y : Word r d.2,
          rCoprod r t w.1 (x.1, y.1) • G d.1 d.2 x y := by
    intro w
    rw [Finsupp.sum]
    have hsplit : ∀ p ∈ (rCoprod r t w.1).support, (wordDeg p.1, wordDeg p.2) ∈ S := by
      intro p hp
      have hd := rCoprod_support_deg hp
      rw [w.2] at hd
      have hsum : (∑ i, wordDeg p.1 i) + (∑ i, wordDeg p.2 i) = ∑ i, ν i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ congrFun hd i
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨mem_degBox.mpr (by dsimp only; omega),
          mem_degBox.mpr (by dsimp only; omega)⟩, hd⟩
    have hfiber : ∀ d ∈ S,
        (∑ p ∈ (rCoprod r t w.1).support.filter (fun p ↦ (wordDeg p.1, wordDeg p.2) = d),
            rCoprod r t w.1 p • G (wordDeg p.1) (wordDeg p.2) ⟨p.1, rfl⟩ ⟨p.2, rfl⟩) =
          ∑ x : Word r d.1, ∑ y : Word r d.2, rCoprod r t w.1 (x.1, y.1) • G d.1 d.2 x y := by
      intro ⟨ν₁, ν₂⟩ _
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij_ne_zero
        (fun p hp _ ↦ (⟨p.1, (Prod.mk.inj (Finset.mem_filter.mp hp).2).1⟩,
          ⟨p.2, (Prod.mk.inj (Finset.mem_filter.mp hp).2).2⟩))
        (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ _ _ p₂ _ _ h
        exact Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1)
          (congrArg Subtype.val (Prod.mk.inj h).2)
      · rintro ⟨x, y⟩ _ hnz
        have hsupp : (x.1, y.1) ∈ (rCoprod r t w.1).support :=
          Finsupp.mem_support_iff.mpr fun h0 ↦ hnz (by simp [h0])
        refine ⟨(x.1, y.1), Finset.mem_filter.mpr ⟨hsupp, Prod.ext x.2 y.2⟩, ?_, rfl⟩
        rw [hG_cast x.2 y.2 ⟨x.1, rfl⟩ x ⟨y.1, rfl⟩ y rfl rfl]; exact hnz
      · intro p hp _
        rcases Prod.mk.inj (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
        exact congrArg (rCoprod r t w.1 p • ·) (hG_cast h1 h2 ⟨p.1, rfl⟩ _ ⟨p.2, rfl⟩ _ rfl rfl)
    rw [← Finset.sum_fiberwise_of_maps_to hsplit]
    exact Finset.sum_congr rfl fun d hd ↦ hfiber d hd
  simp_rw [hinner, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

private lemma sum_degBox_split {N : ℕ} {A : Type*} [AddCommGroup A]
    (F : (Fin r → ℕ) → (Fin r → ℕ) → A)
    (hF : ∀ ν₁ ν₂, N < ∑ i, ν₁ i + ∑ i, ν₂ i → F ν₁ ν₂ = 0) :
    ∑ ν ∈ degBox r N,
        ∑ d ∈ ((degBox r (∑ i, ν i)) ×ˢ (degBox r (∑ i, ν i))).filter (fun d ↦ d.1 + d.2 = ν),
          F d.1 d.2 =
      ∑ ν₁ ∈ degBox r N, ∑ ν₂ ∈ degBox r N, F ν₁ ν₂ := by
  classical
  rw [← Finset.sum_product']
  have hsub : (degBox r N).biUnion (fun ν ↦
      ((degBox r (∑ i, ν i)) ×ˢ (degBox r (∑ i, ν i))).filter (fun d ↦ d.1 + d.2 = ν)) =
      ((degBox r N) ×ˢ (degBox r N)).filter (fun d ↦ ∑ i, (d.1 + d.2) i ≤ N) := by
    ext ⟨ν₁, ν₂⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, mem_degBox]
    constructor
    · rintro ⟨ν, hν, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨h1.trans hν, h2.trans hν⟩, hν⟩
    · rintro ⟨⟨_, _⟩, hle⟩
      have hsum : (∑ i, ν₁ i) + (∑ i, ν₂ i) = ∑ i, (ν₁ + ν₂) i := by
        rw [← Finset.sum_add_distrib]; rfl
      exact ⟨ν₁ + ν₂, hle, ⟨by omega, by omega⟩, rfl⟩
  rw [← Finset.sum_biUnion, hsub]
  · refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro ⟨ν₁, ν₂⟩ _ hnot
    have hgt : N < ∑ i, (ν₁ + ν₂) i := lt_of_not_ge fun hle ↦
      hnot (Finset.mem_filter.mpr ⟨‹_›, hle⟩)
    have hsum : ∑ i, (ν₁ + ν₂) i = ∑ i, ν₁ i + ∑ i, ν₂ i := Finset.sum_add_distrib
    exact hF ν₁ ν₂ (by omega)
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hda hdb
    exact hab ((Finset.mem_filter.mp hda).2.symm.trans (Finset.mem_filter.mp hdb).2)

lemma hexagon_forward_proof (X Y Z : SoEvenMod r hr t ht) :
    (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braidingIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braidingIso X Z).hom) := by
  apply SoEvenModHom.ext
  simp only [comp_toLinearMap, associator_hom_toLinearMap, whiskerRight_toLinearMap,
    whiskerLeft_toLinearMap, braidingIso_hom_toLinearMap]
  refine tensor3_left_ext_wt fun w₁ _ w₂ _ w₃ _ x y z hx hy hz ↦ ?_
  let N := max (X.wtHeightBound + (Y ⊗ Z).wtHeightBound)
    (X.wtHeightBound + Y.wtHeightBound + Z.wtHeightBound)
  have hN1 : min X.wtHeightBound (Y ⊗ Z).wtHeightBound ≤ N := by omega
  have hN2 : min X.wtHeightBound Y.wtHeightBound ≤ N := by omega
  have hN3 : min X.wtHeightBound Z.wtHeightBound ≤ N := by omega
  have hyz_wt : (Y ⊗ Z).wtProj (w₂ + w₃) (y ⊗ₜ[ℂ] z) = y ⊗ₜ[ℂ] z := by
    change tensorWtProj Y Z (w₂ + w₃) (y ⊗ₜ[ℂ] z) = y ⊗ₜ[ℂ] z
    by_cases hw₂ : w₂ ∈ Y.wtSupp
    · by_cases hw₃ : w₃ ∈ Z.wtSupp
      · rw [tensorWtProj_eq_sum_of_subset (Finset.Subset.refl _) (Finset.Subset.refl _),
          LinearMap.sum_apply, Finset.sum_eq_single (w₂, w₃)]
        · simp [TensorProduct.map_tmul, hy, hz]
        · intro p _ hp
          have hne : p.1 ≠ w₂ ∨ p.2 ≠ w₃ := by
            by_contra h
            exact hp (Prod.ext (by by_contra hc; exact h (Or.inl hc))
              (by by_contra hc; exact h (Or.inr hc)))
          rcases hne with h1 | h2
          · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne Y h1 hy]
          · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne Z h2 hz]
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₂, hw₃⟩, rfl⟩)).elim
      · have hz0 : z = 0 := by rw [← hz, Z.wtProj_eq_zero_of_notMem w₃ hw₃, LinearMap.zero_apply]
        simp [hz0]
    · have hy0 : y = 0 := by rw [← hy, Y.wtProj_eq_zero_of_notMem w₂ hw₂, LinearMap.zero_apply]
      simp [hy0]
  -- Evaluate LHS
  have hLHS : ((TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
        ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
          (thetaMap X (Y ⊗ Z) (piMap X (Y ⊗ Z) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)))))) =
      qZeta t ^ (soEvenInner4 w₁.1 w₂.1 + soEvenInner4 w₁.1 w₃.1) •
        ∑ ν₁ ∈ degBox r N, ∑ ν₂ ∈ degBox r N,
          ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
            (wordEval Y.opF (lusztigDualBasis r t ν₂ l) y) ⊗ₜ[ℂ]
              ((wordEval Z.opF (lusztigDualBasis r t ν₁ k) (Z.opKDeg ν₂ z)) ⊗ₜ[ℂ]
                (wordEval X.opE (lusztigBasis r t ν₁ k)
                  (wordEval X.opE (lusztigBasis r t ν₂ l) x))) := by
    let yz : (Y ⊗ Z).carrier := y ⊗ₜ[ℂ] z
    have hpi : piMap X (Y ⊗ Z) (x ⊗ₜ[ℂ] yz) =
        qZeta t ^ (soEvenInner4 w₁.1 w₂.1 + soEvenInner4 w₁.1 w₃.1) • (x ⊗ₜ[ℂ] yz) := by
      rw [piMap_apply_wt X (Y ⊗ Z) hx hyz_wt, AddSubgroup.coe_add, soEvenInner4_add_right]
    have hth : thetaMap X (Y ⊗ Z) (piMap X (Y ⊗ Z) (x ⊗ₜ[ℂ] yz)) =
        qZeta t ^ (soEvenInner4 w₁.1 w₂.1 + soEvenInner4 w₁.1 w₃.1) •
          thetaMap X (Y ⊗ Z) (x ⊗ₜ[ℂ] yz) := by
      rw [hpi, map_smul]
    change (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
        ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
          (thetaMap X (Y ⊗ Z) (piMap X (Y ⊗ Z) (x ⊗ₜ[ℂ] yz)))) = _
    rw [hth]
    let th : X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier) := thetaMap X (Y ⊗ Z) (x ⊗ₜ[ℂ] yz)
    change (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
        ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
          (qZeta t ^ (soEvenInner4 w₁.1 w₂.1 + soEvenInner4 w₁.1 w₃.1) • th)) = _
    rw [map_smul, map_smul]
    dsimp only [th]
    congr 1
    rw [thetaMap_eq_sum_of_ge X (Y ⊗ Z) hN1, LinearMap.sum_apply]
    let f : (Fin r → ℕ) → X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier) :=
      fun d ↦ thetaTerm X (Y ⊗ Z) d (x ⊗ₜ[ℂ] yz)
    change (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
        ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier)) (∑ d ∈ degBox r N, f d)) = _
    rw [map_sum, map_sum]
    dsimp only [f]
    have hterm : ∀ ν ∈ degBox r N,
        (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
          ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
            (thetaTerm X (Y ⊗ Z) ν (x ⊗ₜ[ℂ] yz))) =
        ∑ d ∈ ((degBox r (∑ i, ν i)) ×ˢ (degBox r (∑ i, ν i))).filter (fun d ↦ d.1 + d.2 = ν),
          ∑ k : Fin (lusztigRank r t d.1), ∑ l : Fin (lusztigRank r t d.2),
            (wordEval Y.opF (lusztigDualBasis r t d.2 l) y) ⊗ₜ[ℂ]
              ((wordEval Z.opF (lusztigDualBasis r t d.1 k) (Z.opKDeg d.2 z)) ⊗ₜ[ℂ]
                (wordEval X.opE (lusztigBasis r t d.1 k)
                  (wordEval X.opE (lusztigBasis r t d.2 l) x))) := by
      intro ν _
      rw [thetaTerm_def, LinearMap.sum_apply]
      let g : Fin (lusztigRank r t ν) → X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] Z.carrier) :=
        fun m ↦ TensorProduct.map (wordEval X.opE (lusztigBasis r t ν m))
          (wordEval (Y ⊗ Z).opF (lusztigDualBasis r t ν m)) (x ⊗ₜ[ℂ] yz)
      change (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
        ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier)) (∑ m, g m)) = _
      rw [map_sum, map_sum]
      dsimp only [g]
      have hm : ∀ m : Fin (lusztigRank r t ν),
          (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
            ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
              (TensorProduct.map (wordEval X.opE (lusztigBasis r t ν m))
                (wordEval (Y ⊗ Z).opF (lusztigDualBasis r t ν m)) (x ⊗ₜ[ℂ] yz))) =
          ∑ d ∈ ((degBox r (∑ i, ν i)) ×ˢ (degBox r (∑ i, ν i))).filter (fun d ↦ d.1 + d.2 = ν),
            ∑ w : Word r ν, ∑ u : Word r d.1, ∑ v : Word r d.2,
              (lusztigDualBasis r t ν m w * rCoprod r t w.1 (u.1, v.1)) •
                (wordOp Y.opF v.1 y ⊗ₜ[ℂ]
                  (wordOp Z.opF u.1 (Z.opKDeg d.2 z) ⊗ₜ[ℂ]
                    wordEval X.opE (lusztigBasis r t ν m) x)) := by
        intro m
        rw [TensorProduct.map_tmul]
        change (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
          ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
            (wordEval X.opE (lusztigBasis r t ν m) x ⊗ₜ[ℂ]
              wordEval (tensorOpF Y Z) (lusztigDualBasis r t ν m) (y ⊗ₜ[ℂ] z))) = _
        rw [wordEval_apply (tensorOpF Y Z), LinearMap.sum_apply, TensorProduct.tmul_sum,
          map_sum, map_sum]
        have hstep : ∀ w : Word r ν,
            (TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
              ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
                (wordEval X.opE (lusztigBasis r t ν m) x ⊗ₜ[ℂ]
                  ((lusztigDualBasis r t ν m w • wordOp (tensorOpF Y Z) w.1) (y ⊗ₜ[ℂ] z)))) =
            lusztigDualBasis r t ν m w •
              ((rCoprod r t w.1).sum fun p c ↦
                c • (wordOp Y.opF p.2 y ⊗ₜ[ℂ]
                  (wordOp Z.opF p.1 (Z.opKDeg (wordDeg p.2) z) ⊗ₜ[ℂ]
                    wordEval X.opE (lusztigBasis r t ν m) x))) := by
          intro w
          rw [LinearMap.smul_apply, wordOp_tensorOpF, Finsupp.sum, LinearMap.sum_apply,
            TensorProduct.tmul_smul, map_smul, map_smul, Finsupp.sum, TensorProduct.tmul_sum,
            map_sum, map_sum]
          congr 1
        simp_rw [hstep]
        exact sum_rCoprod_split_eq (lusztigDualBasis r t ν m)
          (fun _ ν₂ u v ↦ wordOp Y.opF v.1 y ⊗ₜ[ℂ]
            (wordOp Z.opF u.1 (Z.opKDeg ν₂ z) ⊗ₜ[ℂ] wordEval X.opE (lusztigBasis r t ν m) x))
      simp_rw [hm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hνd : d.1 + d.2 = ν := (Finset.mem_filter.mp hd).2
      let M3 : (Word r ν → ℂ) →ₗ[ℂ] (Word r d.1 → ℂ) →ₗ[ℂ] (Word r d.2 → ℂ) →ₗ[ℂ]
          (Y.carrier ⊗[ℂ] (Z.carrier ⊗[ℂ] X.carrier)) :=
        { toFun := fun f ↦
            LinearMap.mk₂ ℂ
              (fun g h ↦ wordEval Y.opF h y ⊗ₜ[ℂ]
                (wordEval Z.opF g (Z.opKDeg d.2 z) ⊗ₜ[ℂ] wordEval X.opE f x))
              (fun g₁ g₂ h ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
              (fun c g h ↦ by
                simp [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul])
              (fun g h₁ h₂ ↦ by simp [map_add, TensorProduct.add_tmul])
              (fun c g h ↦ by simp [map_smul, ← TensorProduct.smul_tmul'])
          map_add' := fun f₁ f₂ ↦ by
            apply LinearMap.ext; intro g; apply LinearMap.ext; intro h
            simp [map_add, TensorProduct.tmul_add]
          map_smul' := fun c f ↦ by
            apply LinearMap.ext; intro g; apply LinearMap.ext; intro h
            simp [map_smul, TensorProduct.tmul_smul] }
      have hM3 := sum_lusztigBasis_rCoprod_right t hνd M3
        (fun w hw u v ↦ by
          change wordEval Y.opF v y ⊗ₜ[ℂ]
            (wordEval Z.opF u (Z.opKDeg d.2 z) ⊗ₜ[ℂ] wordEval X.opE w x) = 0
          rw [X.radE_zero ν w hw, LinearMap.zero_apply, TensorProduct.tmul_zero,
            TensorProduct.tmul_zero])
        (fun w u hu v ↦ by
          change wordEval Y.opF v y ⊗ₜ[ℂ]
            (wordEval Z.opF u (Z.opKDeg d.2 z) ⊗ₜ[ℂ] wordEval X.opE w x) = 0
          rw [Z.radF_zero d.1 u hu, LinearMap.zero_apply, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero])
        (fun w u v hv ↦ by
          change wordEval Y.opF v y ⊗ₜ[ℂ]
            (wordEval Z.opF u (Z.opKDeg d.2 z) ⊗ₜ[ℂ] wordEval X.opE w x) = 0
          rw [Y.radF_zero d.2 v hv, LinearMap.zero_apply, TensorProduct.zero_tmul])
      have hsingle : ∀ (f : Word r ν → ℂ) (u : Word r d.1) (v : Word r d.2),
          M3 f (Pi.single u 1) (Pi.single v 1) =
            wordOp Y.opF v.1 y ⊗ₜ[ℂ]
              (wordOp Z.opF u.1 (Z.opKDeg d.2 z) ⊗ₜ[ℂ] wordEval X.opE f x) := by
        intro f u v
        change wordEval Y.opF (Pi.single v 1) y ⊗ₜ[ℂ]
          (wordEval Z.opF (Pi.single u 1) (Z.opKDeg d.2 z) ⊗ₜ[ℂ] wordEval X.opE f x) = _
        have heval : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ops : Fin r → (V →ₗ[ℂ] V))
            {μ : Fin r → ℕ} (a : Word r μ), wordEval ops (Pi.single a 1) = wordOp ops a.1 := by
          intro V _ _ ops μ a
          rw [wordEval_apply, Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact (h (Finset.mem_univ a)).elim
        rw [heval Y.opF v, heval Z.opF u]
      simp_rw [← hsingle]
      rw [hM3]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change wordEval Y.opF (lusztigDualBasis r t d.2 l) y ⊗ₜ[ℂ]
        (wordEval Z.opF (lusztigDualBasis r t d.1 k) (Z.opKDeg d.2 z) ⊗ₜ[ℂ]
          wordEval X.opE (wordMul hνd (lusztigBasis r t d.1 k) (lusztigBasis r t d.2 l)) x) = _
      rw [wordEval_wordMul X.opE hνd, LinearMap.comp_apply]
    rw [Finset.sum_congr rfl hterm]
    exact sum_degBox_split
      (fun ν₁ ν₂ ↦ ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
        (wordEval Y.opF (lusztigDualBasis r t ν₂ l) y) ⊗ₜ[ℂ]
          ((wordEval Z.opF (lusztigDualBasis r t ν₁ k) (Z.opKDeg ν₂ z)) ⊗ₜ[ℂ]
            (wordEval X.opE (lusztigBasis r t ν₁ k)
              (wordEval X.opE (lusztigBasis r t ν₂ l) x))))
      (fun ν₁ ν₂ hgt ↦ by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        have hcases : Z.wtHeightBound < ∑ i, ν₁ i ∨ Y.wtHeightBound < ∑ i, ν₂ i := by omega
        rcases hcases with hZ | hY
        · rw [wordEval_opF_eq_zero_of_gt Z hZ, LinearMap.zero_apply, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero]
        · rw [wordEval_opF_eq_zero_of_gt Y hY, LinearMap.zero_apply, TensorProduct.zero_tmul])
  -- Evaluate RHS
  have hRHS : (TensorProduct.map LinearMap.id
        ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
        ((TensorProduct.assoc ℂ Y.carrier X.carrier Z.carrier)
          (TensorProduct.map
            ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ thetaMap X Y ∘ₗ piMap X Y)
            LinearMap.id ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)))) =
      qZeta t ^ (soEvenInner4 w₁.1 w₂.1 + soEvenInner4 w₁.1 w₃.1) •
        ∑ ν₁ ∈ degBox r N, ∑ ν₂ ∈ degBox r N,
          ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
            (wordEval Y.opF (lusztigDualBasis r t ν₂ l) y) ⊗ₜ[ℂ]
              ((wordEval Z.opF (lusztigDualBasis r t ν₁ k) (Z.opKDeg ν₂ z)) ⊗ₜ[ℂ]
                (wordEval X.opE (lusztigBasis r t ν₁ k)
                  (wordEval X.opE (lusztigBasis r t ν₂ l) x))) := by
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      piMap_apply_wt X Y hx hy, map_smul, ← TensorProduct.smul_tmul']
    rw [thetaMap_eq_sum_of_ge X Y hN2, LinearMap.sum_apply, map_sum, TensorProduct.sum_tmul,
      map_sum, map_sum, Finset.smul_sum]
    have hinner : ∀ ν₂ ∈ degBox r N,
        qZeta t ^ soEvenInner4 w₁.1 w₂.1 •
          (TensorProduct.map LinearMap.id
            ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
            ((TensorProduct.assoc ℂ Y.carrier X.carrier Z.carrier)
              ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap
                (thetaTerm X Y ν₂ (x ⊗ₜ[ℂ] y)) ⊗ₜ[ℂ] z))) =
        ∑ ν₁ ∈ degBox r N,
          qZeta t ^ (soEvenInner4 w₁.1 w₂.1 + soEvenInner4 w₁.1 w₃.1) •
            ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
              (wordEval Y.opF (lusztigDualBasis r t ν₂ l) y) ⊗ₜ[ℂ]
                ((wordEval Z.opF (lusztigDualBasis r t ν₁ k) (Z.opKDeg ν₂ z)) ⊗ₜ[ℂ]
                  (wordEval X.opE (lusztigBasis r t ν₁ k)
                    (wordEval X.opE (lusztigBasis r t ν₂ l) x))) := by
      intro ν₂ _
      rw [thetaTerm_def, LinearMap.sum_apply, map_sum, TensorProduct.sum_tmul, map_sum, map_sum,
        Finset.smul_sum]
      have hl : ∀ l : Fin (lusztigRank r t ν₂),
          qZeta t ^ soEvenInner4 w₁.1 w₂.1 •
            (TensorProduct.map LinearMap.id
              ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
              ((TensorProduct.assoc ℂ Y.carrier X.carrier Z.carrier)
                ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap
                  (TensorProduct.map (wordEval X.opE (lusztigBasis r t ν₂ l))
                    (wordEval Y.opF (lusztigDualBasis r t ν₂ l)) (x ⊗ₜ[ℂ] y)) ⊗ₜ[ℂ] z))) =
          ∑ ν₁ ∈ degBox r N,
            qZeta t ^ (soEvenInner4 w₁.1 w₂.1 + soEvenInner4 w₁.1 w₃.1) •
              ∑ k : Fin (lusztigRank r t ν₁),
                (wordEval Y.opF (lusztigDualBasis r t ν₂ l) y) ⊗ₜ[ℂ]
                  ((wordEval Z.opF (lusztigDualBasis r t ν₁ k) (Z.opKDeg ν₂ z)) ⊗ₜ[ℂ]
                    (wordEval X.opE (lusztigBasis r t ν₁ k)
                      (wordEval X.opE (lusztigBasis r t ν₂ l) x))) := by
        intro l
        simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
          TensorProduct.assoc_tmul, LinearMap.id_apply, LinearMap.comp_apply]
        have hEx := wordEval_opE_apply_wt X (lusztigBasis r t ν₂ l) hx
        rw [piMap_apply_wt X Z hEx hz, map_smul, map_smul, TensorProduct.tmul_smul, smul_smul]
        rw [AddSubgroup.coe_add, soEvenInner4_add_left, zpow_add₀ (qZeta_ne_zero t),
          ← mul_assoc, ← zpow_add₀ (qZeta_ne_zero t), soEvenInner4_comm (degWt r ν₂).1 w₃.1]
        have hKz : Z.opKDeg ν₂ z = qZeta t ^ soEvenInner4 w₃.1 (degWt r ν₂).1 • z := by
          rw [opKDeg_def, wtDiag_apply_of_wtProj Z _ hz]
        rw [thetaMap_eq_sum_of_ge X Z hN3, LinearMap.sum_apply, map_sum, TensorProduct.tmul_sum,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
        rw [thetaTerm_def, LinearMap.sum_apply, map_sum, TensorProduct.tmul_sum, Finset.smul_sum,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul, hKz, map_smul,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
      simp_rw [hl]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
      rw [← Finset.smul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun ν₂ hν₂ ↦ hinner ν₂ hν₂]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
  change ((TensorProduct.assoc ℂ Y.carrier Z.carrier X.carrier)
        ((TensorProduct.comm ℂ X.carrier (Y.carrier ⊗[ℂ] Z.carrier))
          (thetaMap X (Y ⊗ Z) (piMap X (Y ⊗ Z) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)))))) =
      (TensorProduct.map LinearMap.id
        ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
        ((TensorProduct.assoc ℂ Y.carrier X.carrier Z.carrier)
          (TensorProduct.map
            ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ thetaMap X Y ∘ₗ piMap X Y)
            LinearMap.id ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))))
  exact hLHS.trans hRHS.symm

lemma hexagon_reverse_proof (X Y Z : SoEvenMod r hr t ht) :
    (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braidingIso Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((braidingIso X Z).hom ▷ Y) := by
  apply SoEvenModHom.ext
  simp only [comp_toLinearMap, associator_inv_toLinearMap, whiskerRight_toLinearMap,
    whiskerLeft_toLinearMap, braidingIso_hom_toLinearMap]
  refine tensor3_right_ext_wt fun w₁ _ w₂ _ w₃ _ x y z hx hy hz ↦ ?_
  let N := max ((X ⊗ Y).wtHeightBound + Z.wtHeightBound)
    (X.wtHeightBound + Y.wtHeightBound + Z.wtHeightBound)
  have hN1 : min (X ⊗ Y).wtHeightBound Z.wtHeightBound ≤ N := by omega
  have hN2 : min Y.wtHeightBound Z.wtHeightBound ≤ N := by omega
  have hN3 : min X.wtHeightBound Z.wtHeightBound ≤ N := by omega
  have hxy_wt : (X ⊗ Y).wtProj (w₁ + w₂) (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y := by
    change tensorWtProj X Y (w₁ + w₂) (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y
    by_cases hw₁ : w₁ ∈ X.wtSupp
    · by_cases hw₂ : w₂ ∈ Y.wtSupp
      · rw [tensorWtProj_eq_sum_of_subset (Finset.Subset.refl _) (Finset.Subset.refl _),
          LinearMap.sum_apply, Finset.sum_eq_single (w₁, w₂)]
        · simp [TensorProduct.map_tmul, hx, hy]
        · intro p _ hp
          have hne : p.1 ≠ w₁ ∨ p.2 ≠ w₂ := by
            by_contra h
            exact hp (Prod.ext (by by_contra hc; exact h (Or.inl hc))
              (by by_contra hc; exact h (Or.inr hc)))
          rcases hne with h1 | h2
          · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne X h1 hx]
          · simp [TensorProduct.map_tmul, wtProj_eq_zero_of_ne Y h2 hy]
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁, hw₂⟩, rfl⟩)).elim
      · have hy0 : y = 0 := by rw [← hy, Y.wtProj_eq_zero_of_notMem w₂ hw₂, LinearMap.zero_apply]
        simp [hy0]
    · have hx0 : x = 0 := by rw [← hx, X.wtProj_eq_zero_of_notMem w₁ hw₁, LinearMap.zero_apply]
      simp [hx0]
  -- Evaluate LHS
  have hLHS : ((TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
        ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier)
          (thetaMap (X ⊗ Y) Z (piMap (X ⊗ Y) Z ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))))) =
      qZeta t ^ (soEvenInner4 w₁.1 w₃.1 + soEvenInner4 w₂.1 w₃.1) •
        ∑ ν₁ ∈ degBox r N, ∑ ν₂ ∈ degBox r N,
          ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
            ((wordEval Z.opF (lusztigDualBasis r t ν₁ k)
                (wordEval Z.opF (lusztigDualBasis r t ν₂ l) z)) ⊗ₜ[ℂ]
              (wordEval X.opE (lusztigBasis r t ν₁ k) (X.opKDegInv ν₂ x))) ⊗ₜ[ℂ]
                (wordEval Y.opE (lusztigBasis r t ν₂ l) y) := by
    let xy : (X ⊗ Y).carrier := x ⊗ₜ[ℂ] y
    have hpi : piMap (X ⊗ Y) Z (xy ⊗ₜ[ℂ] z) =
        qZeta t ^ (soEvenInner4 w₁.1 w₃.1 + soEvenInner4 w₂.1 w₃.1) • (xy ⊗ₜ[ℂ] z) := by
      rw [piMap_apply_wt (X ⊗ Y) Z hxy_wt hz, AddSubgroup.coe_add, soEvenInner4_add_left]
    have hth : thetaMap (X ⊗ Y) Z (piMap (X ⊗ Y) Z (xy ⊗ₜ[ℂ] z)) =
        qZeta t ^ (soEvenInner4 w₁.1 w₃.1 + soEvenInner4 w₂.1 w₃.1) •
          thetaMap (X ⊗ Y) Z (xy ⊗ₜ[ℂ] z) := by
      rw [hpi, map_smul]
    change (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
        ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier)
          (thetaMap (X ⊗ Y) Z (piMap (X ⊗ Y) Z (xy ⊗ₜ[ℂ] z)))) = _
    rw [hth]
    let th : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier := thetaMap (X ⊗ Y) Z (xy ⊗ₜ[ℂ] z)
    change (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
        ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier)
          (qZeta t ^ (soEvenInner4 w₁.1 w₃.1 + soEvenInner4 w₂.1 w₃.1) • th)) = _
    rw [map_smul, map_smul]
    dsimp only [th]
    congr 1
    rw [thetaMap_eq_sum_of_ge (X ⊗ Y) Z hN1, LinearMap.sum_apply]
    let f : (Fin r → ℕ) → (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier :=
      fun d ↦ thetaTerm (X ⊗ Y) Z d (xy ⊗ₜ[ℂ] z)
    change (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
        ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier) (∑ d ∈ degBox r N, f d)) = _
    rw [map_sum, map_sum]
    dsimp only [f]
    have hterm : ∀ ν ∈ degBox r N,
        (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
          ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier)
            (thetaTerm (X ⊗ Y) Z ν (xy ⊗ₜ[ℂ] z))) =
        ∑ d ∈ ((degBox r (∑ i, ν i)) ×ˢ (degBox r (∑ i, ν i))).filter (fun d ↦ d.1 + d.2 = ν),
          ∑ k : Fin (lusztigRank r t d.1), ∑ l : Fin (lusztigRank r t d.2),
            ((wordEval Z.opF (lusztigDualBasis r t d.1 k)
                (wordEval Z.opF (lusztigDualBasis r t d.2 l) z)) ⊗ₜ[ℂ]
              (wordEval X.opE (lusztigBasis r t d.1 k) (X.opKDegInv d.2 x))) ⊗ₜ[ℂ]
                (wordEval Y.opE (lusztigBasis r t d.2 l) y) := by
      intro ν _
      rw [thetaTerm_def, LinearMap.sum_apply]
      let g : Fin (lusztigRank r t ν) → (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] Z.carrier :=
        fun m ↦ TensorProduct.map (wordEval (X ⊗ Y).opE (lusztigBasis r t ν m))
          (wordEval Z.opF (lusztigDualBasis r t ν m)) (xy ⊗ₜ[ℂ] z)
      change (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
        ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier) (∑ m, g m)) = _
      rw [map_sum, map_sum]
      dsimp only [g]
      have hm : ∀ m : Fin (lusztigRank r t ν),
          (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
            ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier)
              (TensorProduct.map (wordEval (X ⊗ Y).opE (lusztigBasis r t ν m))
                (wordEval Z.opF (lusztigDualBasis r t ν m)) (xy ⊗ₜ[ℂ] z))) =
          ∑ d ∈ ((degBox r (∑ i, ν i)) ×ˢ (degBox r (∑ i, ν i))).filter (fun d ↦ d.1 + d.2 = ν),
            ∑ w : Word r ν, ∑ u : Word r d.1, ∑ v : Word r d.2,
              (lusztigBasis r t ν m w * rCoprod r t w.1 (u.1, v.1)) •
                ((wordEval Z.opF (lusztigDualBasis r t ν m) z ⊗ₜ[ℂ]
                    wordOp X.opE u.1 (X.opKDegInv d.2 x)) ⊗ₜ[ℂ]
                  wordOp Y.opE v.1 y) := by
        intro m
        rw [TensorProduct.map_tmul]
        change (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
          ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier)
            (wordEval (tensorOpE X Y) (lusztigBasis r t ν m) (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ]
              wordEval Z.opF (lusztigDualBasis r t ν m) z)) = _
        rw [wordEval_apply, LinearMap.sum_apply, TensorProduct.sum_tmul, map_sum, map_sum]
        have hstep : ∀ w : Word r ν,
            (TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
              ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier)
                (((lusztigBasis r t ν m w • wordOp (tensorOpE X Y) w.1) (x ⊗ₜ[ℂ] y)) ⊗ₜ[ℂ]
                  wordEval Z.opF (lusztigDualBasis r t ν m) z)) =
            lusztigBasis r t ν m w •
              ((rCoprod r t w.1).sum fun p c ↦
                c • ((wordEval Z.opF (lusztigDualBasis r t ν m) z ⊗ₜ[ℂ]
                    wordOp X.opE p.1 (X.opKDegInv (wordDeg p.2) x)) ⊗ₜ[ℂ]
                  wordOp Y.opE p.2 y)) := by
          intro w
          rw [LinearMap.smul_apply, wordOp_tensorOpE, Finsupp.sum, LinearMap.sum_apply,
            ← TensorProduct.smul_tmul', map_smul, map_smul, Finsupp.sum, TensorProduct.sum_tmul,
            map_sum, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
            ← TensorProduct.smul_tmul', map_smul, TensorProduct.comm_tmul,
            TensorProduct.assoc_symm_tmul]
        simp_rw [hstep]
        exact sum_rCoprod_split_eq (lusztigBasis r t ν m)
          (fun _ ν₂ u v ↦ (wordEval Z.opF (lusztigDualBasis r t ν m) z ⊗ₜ[ℂ]
              wordOp X.opE u.1 (X.opKDegInv ν₂ x)) ⊗ₜ[ℂ] wordOp Y.opE v.1 y)
      simp_rw [hm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hνd : d.1 + d.2 = ν := (Finset.mem_filter.mp hd).2
      let M3 : (Word r d.1 → ℂ) →ₗ[ℂ] (Word r d.2 → ℂ) →ₗ[ℂ] (Word r ν → ℂ) →ₗ[ℂ]
          ((Z.carrier ⊗[ℂ] X.carrier) ⊗[ℂ] Y.carrier) :=
        { toFun := fun f ↦
            LinearMap.mk₂ ℂ
              (fun g h ↦ (wordEval Z.opF h z ⊗ₜ[ℂ] wordEval X.opE f (X.opKDegInv d.2 x)) ⊗ₜ[ℂ]
                wordEval Y.opE g y)
              (fun g₁ g₂ h ↦ by simp [map_add, TensorProduct.tmul_add])
              (fun c g h ↦ by simp [map_smul, TensorProduct.tmul_smul])
              (fun g h₁ h₂ ↦ by simp [map_add, TensorProduct.add_tmul])
              (fun c g h ↦ by simp [map_smul, ← TensorProduct.smul_tmul'])
          map_add' := fun f₁ f₂ ↦ by
            apply LinearMap.ext; intro g; apply LinearMap.ext; intro h
            simp [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
          map_smul' := fun c f ↦ by
            apply LinearMap.ext; intro g; apply LinearMap.ext; intro h
            simp [map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul'] }
      have hM3 := sum_lusztigBasis_rCoprod_left t hνd M3
        (fun u hu v w ↦ by
          change (wordEval Z.opF w z ⊗ₜ[ℂ] wordEval X.opE u (X.opKDegInv d.2 x)) ⊗ₜ[ℂ]
            wordEval Y.opE v y = 0
          rw [X.radE_zero d.1 u hu, LinearMap.zero_apply, TensorProduct.tmul_zero,
            TensorProduct.zero_tmul])
        (fun u v hv w ↦ by
          change (wordEval Z.opF w z ⊗ₜ[ℂ] wordEval X.opE u (X.opKDegInv d.2 x)) ⊗ₜ[ℂ]
            wordEval Y.opE v y = 0
          rw [Y.radE_zero d.2 v hv, LinearMap.zero_apply, TensorProduct.tmul_zero])
        (fun u v w hw ↦ by
          change (wordEval Z.opF w z ⊗ₜ[ℂ] wordEval X.opE u (X.opKDegInv d.2 x)) ⊗ₜ[ℂ]
            wordEval Y.opE v y = 0
          rw [Z.radF_zero ν w hw, LinearMap.zero_apply, TensorProduct.zero_tmul,
            TensorProduct.zero_tmul])
      have hsingle : ∀ (u : Word r d.1) (v : Word r d.2) (h : Word r ν → ℂ),
          M3 (Pi.single u 1) (Pi.single v 1) h =
            (wordEval Z.opF h z ⊗ₜ[ℂ] wordOp X.opE u.1 (X.opKDegInv d.2 x)) ⊗ₜ[ℂ]
              wordOp Y.opE v.1 y := by
        intro u v h
        change (wordEval Z.opF h z ⊗ₜ[ℂ] wordEval X.opE (Pi.single u 1) (X.opKDegInv d.2 x)) ⊗ₜ[ℂ]
          wordEval Y.opE (Pi.single v 1) y = _
        have heval : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ops : Fin r → (V →ₗ[ℂ] V))
            {μ : Fin r → ℕ} (a : Word r μ), wordEval ops (Pi.single a 1) = wordOp ops a.1 := by
          intro V _ _ ops μ a
          rw [wordEval_apply, Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h'; exact (h' (Finset.mem_univ a)).elim
        rw [heval X.opE u, heval Y.opE v]
      simp_rw [← hsingle]
      rw [hM3]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change (wordEval Z.opF
          (wordMul hνd (lusztigDualBasis r t d.1 k) (lusztigDualBasis r t d.2 l)) z ⊗ₜ[ℂ]
          wordEval X.opE (lusztigBasis r t d.1 k) (X.opKDegInv d.2 x)) ⊗ₜ[ℂ]
        wordEval Y.opE (lusztigBasis r t d.2 l) y = _
      rw [wordEval_wordMul Z.opF hνd, LinearMap.comp_apply]
    rw [Finset.sum_congr rfl hterm]
    exact sum_degBox_split
      (fun ν₁ ν₂ ↦ ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
        ((wordEval Z.opF (lusztigDualBasis r t ν₁ k)
            (wordEval Z.opF (lusztigDualBasis r t ν₂ l) z)) ⊗ₜ[ℂ]
          (wordEval X.opE (lusztigBasis r t ν₁ k) (X.opKDegInv ν₂ x))) ⊗ₜ[ℂ]
            (wordEval Y.opE (lusztigBasis r t ν₂ l) y))
      (fun ν₁ ν₂ hgt ↦ by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        have hcases : X.wtHeightBound < ∑ i, ν₁ i ∨ Y.wtHeightBound < ∑ i, ν₂ i := by omega
        rcases hcases with hX | hY
        · rw [wordEval_opE_eq_zero_of_gt X hX, LinearMap.zero_apply, TensorProduct.tmul_zero,
            TensorProduct.zero_tmul]
        · rw [wordEval_opE_eq_zero_of_gt Y hY, LinearMap.zero_apply, TensorProduct.tmul_zero])
  -- Evaluate RHS
  have hRHS : (TensorProduct.map
        ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
        LinearMap.id
        ((TensorProduct.assoc ℂ X.carrier Z.carrier Y.carrier).symm
          (TensorProduct.map LinearMap.id
            ((TensorProduct.comm ℂ Y.carrier Z.carrier).toLinearMap ∘ₗ thetaMap Y Z ∘ₗ piMap Y Z)
            (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))))) =
      qZeta t ^ (soEvenInner4 w₁.1 w₃.1 + soEvenInner4 w₂.1 w₃.1) •
        ∑ ν₁ ∈ degBox r N, ∑ ν₂ ∈ degBox r N,
          ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
            ((wordEval Z.opF (lusztigDualBasis r t ν₁ k)
                (wordEval Z.opF (lusztigDualBasis r t ν₂ l) z)) ⊗ₜ[ℂ]
              (wordEval X.opE (lusztigBasis r t ν₁ k) (X.opKDegInv ν₂ x))) ⊗ₜ[ℂ]
                (wordEval Y.opE (lusztigBasis r t ν₂ l) y) := by
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      piMap_apply_wt Y Z hy hz, map_smul, TensorProduct.tmul_smul]
    rw [thetaMap_eq_sum_of_ge Y Z hN2, LinearMap.sum_apply, map_sum, TensorProduct.tmul_sum,
      map_sum, map_sum, Finset.smul_sum]
    have hinner : ∀ ν₂ ∈ degBox r N,
        qZeta t ^ soEvenInner4 w₂.1 w₃.1 •
          (TensorProduct.map
            ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
            LinearMap.id
            ((TensorProduct.assoc ℂ X.carrier Z.carrier Y.carrier).symm
              (x ⊗ₜ[ℂ] (TensorProduct.comm ℂ Y.carrier Z.carrier).toLinearMap
                (thetaTerm Y Z ν₂ (y ⊗ₜ[ℂ] z))))) =
        ∑ ν₁ ∈ degBox r N,
          qZeta t ^ (soEvenInner4 w₁.1 w₃.1 + soEvenInner4 w₂.1 w₃.1) •
            ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
              ((wordEval Z.opF (lusztigDualBasis r t ν₁ k)
                  (wordEval Z.opF (lusztigDualBasis r t ν₂ l) z)) ⊗ₜ[ℂ]
                (wordEval X.opE (lusztigBasis r t ν₁ k) (X.opKDegInv ν₂ x))) ⊗ₜ[ℂ]
                  (wordEval Y.opE (lusztigBasis r t ν₂ l) y) := by
      intro ν₂ _
      rw [thetaTerm_def, LinearMap.sum_apply, map_sum, TensorProduct.tmul_sum, map_sum, map_sum,
        Finset.smul_sum]
      have hl : ∀ l : Fin (lusztigRank r t ν₂),
          qZeta t ^ soEvenInner4 w₂.1 w₃.1 •
            (TensorProduct.map
              ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
              LinearMap.id
              ((TensorProduct.assoc ℂ X.carrier Z.carrier Y.carrier).symm
                (x ⊗ₜ[ℂ] (TensorProduct.comm ℂ Y.carrier Z.carrier).toLinearMap
                  (TensorProduct.map (wordEval Y.opE (lusztigBasis r t ν₂ l))
                    (wordEval Z.opF (lusztigDualBasis r t ν₂ l)) (y ⊗ₜ[ℂ] z))))) =
          ∑ ν₁ ∈ degBox r N,
            qZeta t ^ (soEvenInner4 w₁.1 w₃.1 + soEvenInner4 w₂.1 w₃.1) •
              ∑ k : Fin (lusztigRank r t ν₁),
                ((wordEval Z.opF (lusztigDualBasis r t ν₁ k)
                    (wordEval Z.opF (lusztigDualBasis r t ν₂ l) z)) ⊗ₜ[ℂ]
                  (wordEval X.opE (lusztigBasis r t ν₁ k) (X.opKDegInv ν₂ x))) ⊗ₜ[ℂ]
                    (wordEval Y.opE (lusztigBasis r t ν₂ l) y) := by
        intro l
        simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
          TensorProduct.assoc_symm_tmul, LinearMap.id_apply, LinearMap.comp_apply]
        have hFz := wordEval_opF_apply_wt Z (lusztigDualBasis r t ν₂ l) hz
        rw [piMap_apply_wt X Z hx hFz, map_smul, map_smul, ← TensorProduct.smul_tmul', smul_smul]
        rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_right, soEvenInner4_neg_right,
          zpow_add₀ (qZeta_ne_zero t), mul_comm (qZeta t ^ soEvenInner4 w₂.1 w₃.1),
          mul_assoc, mul_comm (qZeta t ^ (-soEvenInner4 w₁.1 (degWt r ν₂).1)),
          ← mul_assoc, ← zpow_add₀ (qZeta_ne_zero t)]
        have hKx : X.opKDegInv ν₂ x = qZeta t ^ (-soEvenInner4 w₁.1 (degWt r ν₂).1) • x := by
          rw [opKDegInv_def, wtDiag_apply_of_wtProj X _ hx]
        rw [thetaMap_eq_sum_of_ge X Z hN3, LinearMap.sum_apply, map_sum, TensorProduct.sum_tmul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
        rw [thetaTerm_def, LinearMap.sum_apply, map_sum, TensorProduct.sum_tmul, Finset.smul_sum,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul, hKx, map_smul,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
      simp_rw [hl]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
      rw [← Finset.smul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun ν₂ hν₂ ↦ hinner ν₂ hν₂]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
  change ((TensorProduct.assoc ℂ Z.carrier X.carrier Y.carrier).symm
        ((TensorProduct.comm ℂ (X.carrier ⊗[ℂ] Y.carrier) Z.carrier)
          (thetaMap (X ⊗ Y) Z (piMap (X ⊗ Y) Z ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))))) =
      (TensorProduct.map
        ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
        LinearMap.id
        ((TensorProduct.assoc ℂ X.carrier Z.carrier Y.carrier).symm
          (TensorProduct.map LinearMap.id
            ((TensorProduct.comm ℂ Y.carrier Z.carrier).toLinearMap ∘ₗ thetaMap Y Z ∘ₗ piMap Y Z)
            (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)))))
  exact hLHS.trans hRHS.symm

/-- `BraidedCategory` structure on `SoEvenMod r hr t ht` from the quasi-$R$-matrix braiding. -/
noncomputable instance instBraidedCategory : BraidedCategory (SoEvenMod r hr t ht) where
  braiding := braidingIso
  braiding_naturality_right X Y Z f := by
    apply SoEvenModHom.ext
    change ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z) ∘ₗ
        TensorProduct.map LinearMap.id f.toLinearMap =
      TensorProduct.map f.toLinearMap LinearMap.id ∘ₗ
        ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ thetaMap X Y ∘ₗ piMap X Y)
    have hpi := piMap_naturality (𝟙 X) f
    have hth := thetaMap_naturality (𝟙 X) f
    simp only [id_toLinearMap] at hpi hth
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← hpi,
      ← LinearMap.comp_assoc (piMap X Y), ← hth, LinearMap.comp_assoc (piMap X Y),
      ← LinearMap.comp_assoc, comm_comp_tensorMap LinearMap.id f.toLinearMap,
      LinearMap.comp_assoc]
  braiding_naturality_left {X Y} f Z := by
    apply SoEvenModHom.ext
    change ((TensorProduct.comm ℂ Y.carrier Z.carrier).toLinearMap ∘ₗ thetaMap Y Z ∘ₗ piMap Y Z) ∘ₗ
        TensorProduct.map f.toLinearMap LinearMap.id =
      TensorProduct.map LinearMap.id f.toLinearMap ∘ₗ
        ((TensorProduct.comm ℂ X.carrier Z.carrier).toLinearMap ∘ₗ thetaMap X Z ∘ₗ piMap X Z)
    have hpi := piMap_naturality f (𝟙 Z)
    have hth := thetaMap_naturality f (𝟙 Z)
    simp only [id_toLinearMap] at hpi hth
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← hpi,
      ← LinearMap.comp_assoc (piMap X Z), ← hth, LinearMap.comp_assoc (piMap X Z),
      ← LinearMap.comp_assoc, comm_comp_tensorMap f.toLinearMap LinearMap.id,
      LinearMap.comp_assoc]
  hexagon_forward := hexagon_forward_proof
  hexagon_reverse := hexagon_reverse_proof

@[simp] lemma braiding_hom_toLinearMap (X Y : SoEvenMod r hr t ht) :
    (β_ X Y).hom.toLinearMap =
      (TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ thetaMap X Y ∘ₗ piMap X Y := rfl

end CategoryTheory.SoEvenMod
