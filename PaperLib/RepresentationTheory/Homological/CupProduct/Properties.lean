module

public import PaperLib.RepresentationTheory.Homological.CupProduct.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Rep.TensorInvariant

import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced
import TauCeti.RepresentationTheory.Induction.DimensionShift

/-!
# Algebraic, Functorial, Graded-Commutative, and Projection Properties of the Cup Product

This module proves associativity, unitality, compatible-pair naturality, subgroup restriction
compatibility, degree-zero invariant formulas, connecting homomorphism compatibility for split
short exact sequences, Koszul graded commutativity via upward dimension shifting, and finite-index
corestriction projection formulas for the Alexander--Whitney cup product.

## Main declarations

* `groupCohomology.cochainCup_assoc`, `groupCohomology.cochainCup_one_left`,
  `groupCohomology.cochainCup_one_right`, `groupCohomology.cochainsMap_cochainCup`: cochain-level
  associativity, unitality, and compatible-pair naturality.
* `groupCohomology.cup_assoc`, `groupCohomology.cup_one_left`, `groupCohomology.cup_one_right`,
  `groupCohomology.map_cup`, `groupCohomology.cup_map_left`, `groupCohomology.cup_map_right`,
  `groupCohomology.res_cup`: cohomology associativity, unitality, and functoriality.
* `groupCohomology.cup_zero_left`, `groupCohomology.cup_zero_right`: degree-zero invariant formulas.
* `groupCohomology.cup_δ_of_rightInverse`, `groupCohomology.cup_δ_of_leftInverse`,
  `groupCohomology.δ_cup_of_rightInverse`, `groupCohomology.δ_cup_of_leftInverse`: connecting
  homomorphism formulas.
* `groupCohomology.cup_gradedComm`: Koszul graded commutativity up to `(β_ M N).hom`.
* `groupCohomology.corestriction_cup_res`, `groupCohomology.corestriction_res_cup`: finite-index
  cohomological projection formulas.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory ShortComplex Rep

namespace groupCohomology

section AlgebraicAndFunctorialProperties

variable {k G : Type u} [CommRing k] [Group G]

/-- Cochain associativity of `cochainCup` across `(α_ L M N).hom`. -/
theorem cochainCup_assoc (L M N : Rep k G) {p q s pq qs r : ℕ}
    (hpq : p + q = pq) (hqs : q + s = qs) (hr₁ : pq + s = r) (hr₂ : p + qs = r)
    (f₁ : (Fin p → G) → L.V) (f₂ : (Fin q → G) → M.V) (f₃ : (Fin s → G) → N.V) :
    ((cochainsMap (A := (L ⊗ M) ⊗ N) (MonoidHom.id G) (α_ L M N).hom).f r).hom
        (cochainCup (L ⊗ M) N pq s r hr₁ (cochainCup L M p q pq hpq f₁ f₂) f₃) =
      cochainCup L (M ⊗ N) p qs r hr₂ f₁ (cochainCup M N q s qs hqs f₂ f₃) := by
  subst hpq; subst hqs; subst hr₁; funext g
  change (α_ L M N).hom.hom (cochainCup (L ⊗ M) N _ _ _ rfl (cochainCup L M _ _ _ rfl f₁ f₂) f₃ g) =
    cochainCup L (M ⊗ N) p (q + s) (p + q + s) hr₂ f₁ (cochainCup M N q s (q + s) rfl f₂ f₃) g
  rw [cochainCup_apply, cochainCup_apply, cochainCup_apply, cochainCup_apply,
    Rep.hom_hom_associator]
  change (Representation.TensorProduct.assoc L.ρ M.ρ N.ρ) _ =
    TensorProduct.tmul k _ ((M.ρ.tprod N.ρ) (prefixProd p g) _)
  rw [Representation.TensorProduct.assoc_apply, Representation.tprod_apply, TensorProduct.map_tmul]
  refine congrArg₂ (TensorProduct.tmul k) rfl (congrArg₂ (TensorProduct.tmul k) ?_ ?_)
  · exact congrArg₂ (fun x y ↦ M.ρ x (f₂ y))
      (prefixProd_congr (Nat.le_add_right p q) (by omega) fun _ _ _ _ ↦ rfl) rfl
  · rw [prefixProd_add (by omega : p + q ≤ p + q + s) g, map_mul, mul_apply_eq_comp]
    exact congrArg (N.ρ (prefixProd p g)) (congrArg₂ (fun x y ↦ N.ρ x (f₃ y))
      (prefixProd_congr (Nat.le_refl q) (by omega) fun _ _ _ _ ↦ rfl)
      (funext fun l ↦ congrArg g (Fin.ext (by dsimp; omega))))

/-- Cochain left unitality of the constant `0`-cochain `1 : k` up to `(λ_ M).hom`. -/
theorem cochainCup_one_left (M : Rep k G) (p : ℕ) (f : (Fin p → G) → M.V) :
    ((cochainsMap (A := Rep.trivial k G k ⊗ M) (MonoidHom.id G) (λ_ M).hom).f p).hom
        (cochainCup (Rep.trivial k G k) M 0 p p (Nat.zero_add p) (fun _ ↦ 1) f) = f := by
  funext g
  change (λ_ M).hom.hom (cochainCup (Rep.trivial k G k) M 0 p p (Nat.zero_add p) (fun _ ↦ 1) f g) =
    f g
  rw [cochainCup_apply, prefixProd_zero, map_one, one_apply_eq_self]
  have hunitor : (λ_ M).hom.hom (TensorProduct.tmul k (1 : (Rep.trivial k G k).V)
      (f fun j : Fin p ↦ g ⟨0 + j.val, by have := j.isLt; omega⟩)) =
      (1 : k) • f fun j : Fin p ↦ g ⟨0 + j.val, by have := j.isLt; omega⟩ := by
    simp [Rep.hom_hom_leftUnitor]
  rw [hunitor, one_smul]
  exact congrArg f (funext fun j ↦ congrArg g (Fin.ext (Nat.zero_add j.val)))

/-- Cochain right unitality of the constant `0`-cochain `1 : k` up to `(ρ_ M).hom`. -/
theorem cochainCup_one_right (M : Rep k G) (p : ℕ) (f : (Fin p → G) → M.V) :
    ((cochainsMap (A := M ⊗ Rep.trivial k G k) (MonoidHom.id G) (ρ_ M).hom).f p).hom
        (cochainCup M (Rep.trivial k G k) p 0 p (Nat.add_zero p) f (fun _ ↦ 1)) = f := by
  funext g
  change (ρ_ M).hom.hom (cochainCup M (Rep.trivial k G k) p 0 p (Nat.add_zero p) f (fun _ ↦ 1) g) =
    f g
  rw [cochainCup_apply, Rep.trivial_ρ_apply]
  have hunitor : (ρ_ M).hom.hom (TensorProduct.tmul k
      (f fun i : Fin p ↦ g ⟨i.val, by have := i.isLt; omega⟩) (1 : (Rep.trivial k G k).V)) =
      (1 : k) • f fun i : Fin p ↦ g ⟨i.val, by have := i.isLt; omega⟩ := by
    simp [Rep.hom_hom_rightUnitor]
  rw [hunitor, one_smul]

/-- Compatible-pair naturality of `cochainCup` along `(φ : G' →* G)` and `ψM`, `ψN`. -/
theorem cochainsMap_cochainCup {G' : Type u} [Group G'] (φ : G' →* G)
    {M N : Rep k G} {M' N' : Rep k G'} (ψM : Rep.res φ M ⟶ M') (ψN : Rep.res φ N ⟶ N')
    (p q r : ℕ) (hpq : p + q = r) (f : (Fin p → G) → M.V) (h : (Fin q → G) → N.V) :
    ((cochainsMap (A := M ⊗ N) φ
        (ψM ⊗ₘ ψN : Rep.res φ M ⊗ Rep.res φ N ⟶ M' ⊗ N')).f r).hom
      (cochainCup M N p q r hpq f h) =
    cochainCup M' N' p q r hpq
      (((cochainsMap φ ψM).f p).hom f) (((cochainsMap φ ψN).f q).hom h) := by
  subst hpq; funext g
  change (ψM ⊗ₘ ψN : Rep.res φ M ⊗ Rep.res φ N ⟶ M' ⊗ N').hom
    (cochainCup M N p q (p + q) rfl f h (φ ∘ g)) = _
  rw [cochainCup_apply, Rep.hom_tensorHom]
  change TensorProduct.map ψM.hom.toLinearMap ψN.hom.toLinearMap _ = _
  rw [TensorProduct.map_tmul, ← map_prefixProd φ p g, cochainCup_apply]
  exact congrArg₂ (TensorProduct.tmul k) rfl (Rep.hom_comm_apply ψN (prefixProd p g) _)

/-- Cohomology associativity of `cup` across `(α_ L M N).hom`. -/
theorem cup_assoc (L M N : Rep k G) {p q s pq qs r : ℕ}
    (hpq : p + q = pq) (hqs : q + s = qs) (hr₁ : pq + s = r) (hr₂ : p + qs = r)
    (α : groupCohomology L p) (β : groupCohomology M q) (γ : groupCohomology N s) :
    map (A := (L ⊗ M) ⊗ N) (MonoidHom.id G) (α_ L M N).hom r
        (cup (L ⊗ M) N pq s r hr₁ (cup L M p q pq hpq α β) γ) =
      cup L (M ⊗ N) p qs r hr₂ α (cup M N q s qs hqs β γ) := by
  induction α using groupCohomology_induction_on with | h a =>
  induction β using groupCohomology_induction_on with | h b =>
  induction γ using groupCohomology_induction_on with | h c =>
  rw [cup_π_π, cup_π_π, π_map_apply, cup_π_π, cup_π_π]; congr 1
  apply (inhomogeneousCochains (L ⊗ (M ⊗ N))).moduleCat_iCycles_injective r
  refine (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply
    (inhomogeneousCochains ((L ⊗ M) ⊗ N)) r
    (cochainsMap (A := (L ⊗ M) ⊗ N) (MonoidHom.id G) (α_ L M N).hom) _).trans ?_
  change ((cochainsMap (A := (L ⊗ M) ⊗ N) (MonoidHom.id G) (α_ L M N).hom).f r).hom
    (iCocycles ((L ⊗ M) ⊗ N) r _) = iCocycles (L ⊗ (M ⊗ N)) r _
  rw [iCocycles_cocyclesCup, iCocycles_cocyclesCup, iCocycles_cocyclesCup, iCocycles_cocyclesCup]
  exact cochainCup_assoc L M N hpq hqs hr₁ hr₂ _ _ _

private theorem H0Iso_inv_eq_π (A : Rep k G) (x : A.ρ.invariants) :
    (H0Iso A).inv x = π A 0 (cocyclesMk ((cochainsIso₀ A).inv x.1)
      (by ext g; simp [cochainsIso₀, x.2 (g 0), inhomogeneousCochains.d,
        Pi.zero_apply (M := fun _ ↦ A)])) := by
  rw [cocyclesMk₀_eq]
  apply (ModuleCat.mono_iff_injective (H0Iso A).hom).1 inferInstance
  rw [Iso.inv_hom_id_apply, ← ModuleCat.comp_apply, π_comp_H0Iso_hom, Iso.inv_hom_id_apply]

/-- Degree-zero evaluation on the left via `Rep.tensorInvariant N m ≫ (β_ N M).hom`. -/
theorem cup_zero_left (M N : Rep k G) (q : ℕ) (m : M.ρ.invariants) (β : groupCohomology N q) :
    cup M N 0 q q (Nat.zero_add q) ((H0Iso M).inv m) β =
      map (MonoidHom.id G) (Rep.tensorInvariant N m ≫ (β_ N M).hom) q β := by
  induction β using groupCohomology_induction_on with | h b =>
  rw [H0Iso_inv_eq_π M m, cup_π_π, π_map_apply]; congr 1
  apply (inhomogeneousCochains (M ⊗ N)).moduleCat_iCycles_injective q
  refine (?_ : iCocycles (M ⊗ N) q _ = _).trans
    (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply (inhomogeneousCochains N) q
      (cochainsMap (A := N) (MonoidHom.id G) (Rep.tensorInvariant N m ≫ (β_ N M).hom)) b).symm
  rw [iCocycles_cocyclesCup, iCocycles_mk]; funext g
  change cochainCup M N 0 q q (Nat.zero_add q) _ _ g =
    (Rep.tensorInvariant N m ≫ (β_ N M).hom).hom (iCocycles N q b g)
  rw [cochainCup_apply, prefixProd_zero, map_one, one_apply_eq_self,
    TauCeti.Rep.tensorInvariant_braiding_hom_apply]
  have hc : (cochainsIso₀ M).inv m.1 (fun i : Fin 0 ↦ g ⟨i.val, by omega⟩) = (m : M.V) := by
    simp [cochainsIso₀]
  rw [hc]
  exact congrArg (TensorProduct.tmul k (m : M.V))
    (congrArg (iCocycles N q b) (funext fun j ↦ congrArg g (Fin.ext (Nat.zero_add j.val))))

/-- Degree-zero evaluation on the right via `Rep.tensorInvariant M n`. -/
theorem cup_zero_right (M N : Rep k G) (p : ℕ) (α : groupCohomology M p) (n : N.ρ.invariants) :
    cup M N p 0 p (Nat.add_zero p) α ((H0Iso N).inv n) =
      map (MonoidHom.id G) (Rep.tensorInvariant M n) p α := by
  induction α using groupCohomology_induction_on with | h a =>
  rw [H0Iso_inv_eq_π N n, cup_π_π, π_map_apply]; congr 1
  apply (inhomogeneousCochains (M ⊗ N)).moduleCat_iCycles_injective p
  refine (?_ : iCocycles (M ⊗ N) p _ = _).trans
    (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply (inhomogeneousCochains M) p
      (cochainsMap (A := M) (MonoidHom.id G) (Rep.tensorInvariant M n)) a).symm
  rw [iCocycles_cocyclesCup, iCocycles_mk]; funext g
  change cochainCup M N p 0 p (Nat.add_zero p) _ _ g =
    (Rep.tensorInvariant M n).hom (iCocycles M p a g)
  rw [cochainCup_apply, Rep.tensorInvariant_hom_apply]
  have hc : (cochainsIso₀ N).inv n.1 (fun j : Fin 0 ↦ g ⟨p + j.val, by omega⟩) = (n : N.V) := by
    simp [cochainsIso₀]
  rw [hc, n.2 (prefixProd p g)]

/-- Left unitality of `cup` with `(H0IsoOfIsTrivial (Rep.trivial k G k)).inv 1` via `(λ_ M).hom`. -/
theorem cup_one_left (M : Rep k G) (p : ℕ) (α : groupCohomology M p) :
    map (A := Rep.trivial k G k ⊗ M) (MonoidHom.id G) (λ_ M).hom p
        (cup (Rep.trivial k G k) M 0 p p (Nat.zero_add p)
          ((H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k)) α) = α := by
  have hunit : Rep.tensorInvariant M
      (⟨(1 : k), by simp [Representation.isTrivial_apply]⟩ : (Rep.trivial k G k).ρ.invariants) ≫
      (β_ M (Rep.trivial k G k)).hom ≫ (λ_ M).hom = 𝟙 M := by
    ext x
    change (λ_ M).hom.hom ((Rep.tensorInvariant M _ ≫ (β_ M (Rep.trivial k G k)).hom).hom x) = x
    rw [TauCeti.Rep.tensorInvariant_braiding_hom_apply]; simp [Rep.hom_hom_leftUnitor]
  rw [H0IsoOfIsTrivial_inv_apply, cup_zero_left, ← ModuleCat.comp_apply, ← map_id_comp,
    Category.assoc, hunit, map_id, ModuleCat.id_apply]

/-- Right unitality of `cup` with `(H0IsoOfIsTrivial (Rep.trivial k G k)).inv 1` on `(ρ_ M).hom`. -/
theorem cup_one_right (M : Rep k G) (p : ℕ) (α : groupCohomology M p) :
    map (A := M ⊗ Rep.trivial k G k) (MonoidHom.id G) (ρ_ M).hom p
        (cup M (Rep.trivial k G k) p 0 p (Nat.add_zero p) α
          ((H0IsoOfIsTrivial (Rep.trivial k G k)).inv (1 : k))) = α := by
  have hunit : Rep.tensorInvariant M
      (⟨(1 : k), by simp [Representation.isTrivial_apply]⟩ : (Rep.trivial k G k).ρ.invariants) ≫
      (ρ_ M).hom = 𝟙 M := by
    ext x; change (ρ_ M).hom.hom ((Rep.tensorInvariant M _).hom x) = x
    rw [Rep.tensorInvariant_hom_apply]; simp [Rep.hom_hom_rightUnitor]
  rw [H0IsoOfIsTrivial_inv_apply, cup_zero_right, ← ModuleCat.comp_apply, ← map_id_comp,
    hunit, map_id, ModuleCat.id_apply]

/-- Compatible-pair naturality of `cup` along `φ : G' →* G` and `ψM`, `ψN`. -/
theorem map_cup {G' : Type u} [Group G'] (φ : G' →* G)
    {M N : Rep k G} {M' N' : Rep k G'} (ψM : Rep.res φ M ⟶ M') (ψN : Rep.res φ N ⟶ N')
    (p q r : ℕ) (hpq : p + q = r) (α : groupCohomology M p) (β : groupCohomology N q) :
    map (A := M ⊗ N) φ (ψM ⊗ₘ ψN : Rep.res φ M ⊗ Rep.res φ N ⟶ M' ⊗ N') r
        (cup M N p q r hpq α β) =
      cup M' N' p q r hpq (map φ ψM p α) (map φ ψN q β) := by
  induction α using groupCohomology_induction_on with | h a =>
  induction β using groupCohomology_induction_on with | h b =>
  rw [cup_π_π, π_map_apply φ ψM p a, π_map_apply φ ψN q b, cup_π_π]
  refine (π_map_apply (A := M ⊗ N) φ
    (ψM ⊗ₘ ψN : Rep.res φ M ⊗ Rep.res φ N ⟶ M' ⊗ N') r (cocyclesCup M N p q r hpq a b)).trans ?_
  congr 1; apply (inhomogeneousCochains (M' ⊗ N')).moduleCat_iCycles_injective r
  refine (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply (inhomogeneousCochains (M ⊗ N)) r
    (cochainsMap (A := M ⊗ N) φ (ψM ⊗ₘ ψN : Rep.res φ M ⊗ Rep.res φ N ⟶ M' ⊗ N')) _).trans ?_
  change ((cochainsMap (A := M ⊗ N) φ
      (ψM ⊗ₘ ψN : Rep.res φ M ⊗ Rep.res φ N ⟶ M' ⊗ N')).f r).hom (iCocycles (M ⊗ N) r _) =
    iCocycles (M' ⊗ N') r _
  rw [iCocycles_cocyclesCup, iCocycles_cocyclesCup]
  exact (cochainsMap_cochainCup φ ψM ψN p q r hpq _ _).trans
    (congrArg₂ (fun u v ↦ cochainCup M' N' p q r hpq u v)
      (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply (inhomogeneousCochains M) p
        (cochainsMap φ ψM) a).symm
      (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply (inhomogeneousCochains N) q
        (cochainsMap φ ψN) b).symm)

/-- Coefficient naturality in the first variable of `cup`. -/
theorem cup_map_left {M M' N : Rep k G} (f : M ⟶ M') (p q r : ℕ) (hpq : p + q = r)
    (α : groupCohomology M p) (β : groupCohomology N q) :
    cup M' N p q r hpq (map (MonoidHom.id G) f p α) β =
      map (A := M ⊗ N) (MonoidHom.id G) (f ▷ N) r (cup M N p q r hpq α β) := by
  have h := map_cup (MonoidHom.id G) (M := M) (N := N) f (𝟙 N) p q r hpq α β
  rw [map_id, ModuleCat.id_apply] at h
  have hw : (f ⊗ₘ 𝟙 N : M ⊗ N ⟶ M' ⊗ N) = f ▷ N := tensorHom_id f N
  exact h.symm.trans (by rw [hw])

/-- Coefficient naturality in the second variable of `cup`. -/
theorem cup_map_right {M N N' : Rep k G} (g : N ⟶ N') (p q r : ℕ) (hpq : p + q = r)
    (α : groupCohomology M p) (β : groupCohomology N q) :
    cup M N' p q r hpq α (map (MonoidHom.id G) g q β) =
      map (A := M ⊗ N) (MonoidHom.id G) (M ◁ g) r (cup M N p q r hpq α β) := by
  have h := map_cup (MonoidHom.id G) (M := M) (N := N) (𝟙 M) g p q r hpq α β
  rw [map_id, ModuleCat.id_apply] at h
  have hw : (𝟙 M ⊗ₘ g : M ⊗ N ⟶ M ⊗ N') = M ◁ g := id_tensorHom M g
  exact h.symm.trans (by rw [hw])

/-- Restriction along a subgroup `S ≤ G` commutes strictly with `cup`. -/
theorem res_cup (S : Subgroup G) (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (α : groupCohomology M p) (β : groupCohomology N q) :
    map (A := M ⊗ N) S.subtype (𝟙 (Rep.res S.subtype (M ⊗ N))) r (cup M N p q r hpq α β) =
      cup (Rep.res S.subtype M) (Rep.res S.subtype N) p q r hpq
        (map S.subtype (𝟙 (Rep.res S.subtype M)) p α)
        (map S.subtype (𝟙 (Rep.res S.subtype N)) q β) := by
  have hid : (𝟙 (Rep.res S.subtype M) ⊗ₘ 𝟙 (Rep.res S.subtype N) :
      Rep.res S.subtype M ⊗ Rep.res S.subtype N ⟶ Rep.res S.subtype M ⊗ Rep.res S.subtype N) =
      𝟙 (Rep.res S.subtype (M ⊗ N)) := by rw [tensorHom_id, id_whiskerRight]; rfl
  rw [← hid]
  exact map_cup S.subtype (𝟙 (Rep.res S.subtype M)) (𝟙 (Rep.res S.subtype N)) p q r hpq α β

end AlgebraicAndFunctorialProperties

section ConnectingGradedCommAndProjection

variable {k G : Type u} [CommRing k] [Group G]

private theorem d_iCocycles (A : Rep k G) (n : ℕ) (a : cocycles A n) :
    inhomogeneousCochains.d A n (iCocycles A n a) = 0 := by
  rw [← inhomogeneousCochains.d_def]
  exact (inhomogeneousCochains A).moduleCat_d_iCycles_apply n (n + 1) a

private theorem exists_δ_section_witness {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {s : S.X₃.V →ₗ[k] S.X₂.V} (hs : Function.RightInverse s S.g.hom) (n : ℕ)
    (c : cocycles S.X₃ n) :
    ∃ w : (Fin (n + 1) → G) → S.X₁.V,
      ∃ hw : S.f.hom ∘ w = (inhomogeneousCochains S.X₂).d n (n + 1) (s ∘ iCocycles S.X₃ n c),
        δ hS n (n + 1) rfl (π S.X₃ n c) = π S.X₁ (n + 1) (cocyclesMkOfCompEqD hS hw) := by
  have := hS.mono_f; have := hS.epi_g
  let h : (Fin n → G) → S.X₃.V := iCocycles S.X₃ n c
  have hh := (inhomogeneousCochains S.X₃).moduleCat_d_iCycles_apply n (n + 1) c
  have hlift : (cochainsMap (MonoidHom.id G) S.g).f n (s ∘ h) = h := funext fun g ↦ hs (h g)
  have hker : ∀ g : Fin (n + 1) → G,
      S.g.hom ((inhomogeneousCochains S.X₂).d n (n + 1) (s ∘ h) g) = 0 := fun g ↦ by
    have hg := (congr_fun (HomologicalComplex.Hom.comm_apply
      (cochainsMap (MonoidHom.id G) S.g) n (n + 1) (s ∘ h)) g).symm
    change S.g.hom ((inhomogeneousCochains S.X₂).d n (n + 1) (s ∘ h) g) =
      (inhomogeneousCochains S.X₃).d n (n + 1) ((cochainsMap (MonoidHom.id G) S.g).f n (s ∘ h)) g
      at hg
    rw [hg, hlift, hh]; rfl
  choose w hw using fun g ↦ ((Rep.exact_iff_function_exact S).1 hS.exact _).1 (hker g)
  have hc_eq : c = cocyclesMk h (by simpa [inhomogeneousCochains.d_def] using hh) :=
    (inhomogeneousCochains S.X₃).moduleCat_iCycles_injective n (iCocycles_mk _ _).symm
  refine ⟨w, funext hw, ?_⟩
  have hδ := δ_apply hS (i := n) (j := n + 1) rfl h hh (s ∘ h) hlift w (funext hw)
  rwa [← hc_eq] at hδ

/-- Second-variable connecting homomorphism compatibility (`S.g` split by `s`):
`α ⌣ δ(γ) = (-1)^p • δ(α ⌣ γ)`. -/
theorem cup_δ_of_rightInverse (M : Rep k G) {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {s : S.X₃.V →ₗ[k] S.X₂.V} (hs : Function.RightInverse s S.g.hom)
    (hMS : (S.map (tensorLeft M)).ShortExact) {p q pq r : ℕ}
    (hpq : p + q = pq) (hr : pq + 1 = r)
    (α : groupCohomology M p) (γ : groupCohomology S.X₃ q) :
    cup M S.X₁ p (q + 1) r (by omega) α (δ hS q (q + 1) rfl γ) =
      (-1 : k) ^ p • δ hMS pq r hr (cup M S.X₃ p q pq hpq α γ) := by
  subst hpq; subst hr
  induction α using groupCohomology_induction_on with | h a =>
  induction γ using groupCohomology_induction_on with | h c =>
  obtain ⟨w, hw_fun, hδ₁⟩ := exists_δ_section_witness hS hs q c
  let f : (Fin p → G) → M.V := iCocycles M p a
  let h : (Fin q → G) → S.X₃.V := iCocycles S.X₃ q c
  have hcup_lift : (cochainsMap (MonoidHom.id G) (S.map (tensorLeft M)).g).f (p + q)
      (cochainCup M S.X₂ p q (p + q) rfl f (s ∘ h)) = cochainCup M S.X₃ p q (p + q) rfl f h := by
    change ((cochainsMap (A := M ⊗ S.X₂) (MonoidHom.id G) (M ◁ S.g)).f (p + q)).hom _ = _
    have hnat := cochainsMap_cochainCup (MonoidHom.id G) (𝟙 M) S.g p q (p + q) rfl f (s ∘ h)
    have hid : (𝟙 M ⊗ₘ S.g : M ⊗ S.X₂ ⟶ M ⊗ S.X₃) = M ◁ S.g := id_tensorHom M S.g
    rw [hid, cochainsMap_id] at hnat
    exact hnat.trans (congrArg (cochainCup M S.X₃ p q (p + q) rfl f) (funext fun g ↦ hs (h g)))
  have hcup_d : (S.map (tensorLeft M)).f.hom ∘
        ((-1 : k) ^ p • cochainCup M S.X₁ p (q + 1) (p + q + 1) (by omega) f w) =
      (inhomogeneousCochains (M ⊗ S.X₂)).d (p + q) (p + q + 1)
        (cochainCup M S.X₂ p q (p + q) rfl f (s ∘ h)) := by
    rw [inhomogeneousCochains.d_def, d_cochainCup M S.X₂ p q (p + q) rfl f (s ∘ h),
      d_iCocycles M p a, LinearMap.map_zero₂, zero_add]; funext g
    change (M ◁ S.f).hom ((-1 : k) ^ p • cochainCup M S.X₁ p (q + 1) (p + q + 1) _ f w g) = _
    rw [map_smul, Pi.smul_apply]; congr 1
    have hnat := congr_fun (cochainsMap_cochainCup (MonoidHom.id G) (𝟙 M) S.f p (q + 1)
      (p + q + 1) (by omega) f w) g
    have hid : (𝟙 M ⊗ₘ S.f : M ⊗ S.X₁ ⟶ M ⊗ S.X₂) = M ◁ S.f := id_tensorHom M S.f
    rw [hid, cochainsMap_id] at hnat
    refine hnat.trans (congrArg (fun u ↦ cochainCup M S.X₂ p (q + 1) (p + q + 1) _ f u g) ?_)
    rw [← inhomogeneousCochains.d_def]; exact hw_fun
  have hfh_d : (inhomogeneousCochains (M ⊗ S.X₃)).d (p + q) (p + q + 1)
      (cochainCup M S.X₃ p q (p + q) rfl f h) = 0 := by
    rw [inhomogeneousCochains.d_def]
    exact d_cochainCup_eq_zero rfl (d_iCocycles M p a) (d_iCocycles S.X₃ q c)
  have hac_eq : cocyclesCup M S.X₃ p q (p + q) rfl a c =
      cocyclesMk (cochainCup M S.X₃ p q (p + q) rfl f h)
        (by simpa [inhomogeneousCochains.d_def] using hfh_d) :=
    (inhomogeneousCochains (M ⊗ S.X₃)).moduleCat_iCycles_injective (p + q)
      ((iCocycles_cocyclesCup _ _ _ _ _ _ _ _).trans (iCocycles_mk _ _).symm)
  have hδ₂ : δ hMS (p + q) (p + q + 1) rfl
      (π (M ⊗ S.X₃) (p + q) (cocyclesMk (cochainCup M S.X₃ p q (p + q) rfl f h)
        (by simpa [inhomogeneousCochains.d_def] using hfh_d))) =
      π (M ⊗ S.X₁) (p + q + 1) (cocyclesMkOfCompEqD hMS hcup_d) :=
    δ_apply hMS (i := p + q) (j := p + q + 1) rfl _ hfh_d _ hcup_lift _ hcup_d
  rw [hδ₁, cup_π_π, cup_π_π, hac_eq, hδ₂, ← map_smul]; congr 1
  apply (inhomogeneousCochains (M ⊗ S.X₁)).moduleCat_iCycles_injective (p + q + 1)
  rw [iCocycles_cocyclesCup, map_smul, iCocycles_mk, iCocycles_mk]; funext g
  simp only [Pi.smul_apply, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]; rfl

/-- Second-variable connecting homomorphism compatibility (`S.f` retracted by `r`). -/
theorem cup_δ_of_leftInverse (M : Rep k G) {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom)
    (hMS : (S.map (tensorLeft M)).ShortExact) {p q pq n : ℕ}
    (hpq : p + q = pq) (hn : pq + 1 = n)
    (α : groupCohomology M p) (γ : groupCohomology S.X₃ q) :
    cup M S.X₁ p (q + 1) n (by omega) α (δ hS q (q + 1) rfl γ) =
      (-1 : k) ^ p • δ hMS pq n hn (cup M S.X₃ p q pq hpq α γ) := by
  have := hS.epi_g; obtain ⟨s, hs⟩ := Rep.exists_rightInverse_of_leftInverse hS.exact hr
  exact cup_δ_of_rightInverse M hS hs hMS hpq hn α γ

/-- First-variable connecting homomorphism compatibility (`S.g` split by `s`):
`δ(α) ⌣ β = δ(α ⌣ β)`. -/
theorem δ_cup_of_rightInverse (N : Rep k G) {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {s : S.X₃.V →ₗ[k] S.X₂.V} (hs : Function.RightInverse s S.g.hom)
    (hSN : (S.map (tensorRight N)).ShortExact) {p q pq r : ℕ}
    (hpq : p + q = pq) (hr : pq + 1 = r)
    (α : groupCohomology S.X₃ p) (β : groupCohomology N q) :
    cup S.X₁ N (p + 1) q r (by omega) (δ hS p (p + 1) rfl α) β =
      δ hSN pq r hr (cup S.X₃ N p q pq hpq α β) := by
  subst hpq; subst hr
  induction α using groupCohomology_induction_on with | h a =>
  induction β using groupCohomology_induction_on with | h b =>
  obtain ⟨w, hw_fun, hδ₁⟩ := exists_δ_section_witness hS hs p a
  let f : (Fin p → G) → S.X₃.V := iCocycles S.X₃ p a
  let h : (Fin q → G) → N.V := iCocycles N q b
  have hcup_lift : (cochainsMap (MonoidHom.id G) (S.map (tensorRight N)).g).f (p + q)
      (cochainCup S.X₂ N p q (p + q) rfl (s ∘ f) h) = cochainCup S.X₃ N p q (p + q) rfl f h := by
    change ((cochainsMap (A := S.X₂ ⊗ N) (MonoidHom.id G) (S.g ▷ N)).f (p + q)).hom _ = _
    have hnat := cochainsMap_cochainCup (MonoidHom.id G) S.g (𝟙 N) p q (p + q) rfl (s ∘ f) h
    have hid : (S.g ⊗ₘ 𝟙 N : S.X₂ ⊗ N ⟶ S.X₃ ⊗ N) = S.g ▷ N := tensorHom_id S.g N
    rw [hid, cochainsMap_id] at hnat
    exact hnat.trans (congrArg (fun u ↦ cochainCup S.X₃ N p q (p + q) rfl u h)
      (funext fun g ↦ hs (f g)))
  have hcup_d : (S.map (tensorRight N)).f.hom ∘
        cochainCup S.X₁ N (p + 1) q (p + q + 1) (by omega) w h =
      (inhomogeneousCochains (S.X₂ ⊗ N)).d (p + q) (p + q + 1)
        (cochainCup S.X₂ N p q (p + q) rfl (s ∘ f) h) := by
    rw [inhomogeneousCochains.d_def, d_cochainCup S.X₂ N p q (p + q) rfl (s ∘ f) h,
      d_iCocycles N q b, map_zero, smul_zero, add_zero]; funext g
    change (S.f ▷ N).hom (cochainCup S.X₁ N (p + 1) q (p + q + 1) _ w h g) = _
    have hnat := congr_fun (cochainsMap_cochainCup (MonoidHom.id G) S.f (𝟙 N) (p + 1) q
      (p + q + 1) (by omega) w h) g
    have hid : (S.f ⊗ₘ 𝟙 N : S.X₁ ⊗ N ⟶ S.X₂ ⊗ N) = S.f ▷ N := tensorHom_id S.f N
    rw [hid, cochainsMap_id] at hnat
    refine hnat.trans (congrArg (fun u ↦ cochainCup S.X₂ N (p + 1) q (p + q + 1) _ u h g) ?_)
    rw [← inhomogeneousCochains.d_def]; exact hw_fun
  have hfh_d : (inhomogeneousCochains (S.X₃ ⊗ N)).d (p + q) (p + q + 1)
      (cochainCup S.X₃ N p q (p + q) rfl f h) = 0 := by
    rw [inhomogeneousCochains.d_def]
    exact d_cochainCup_eq_zero rfl (d_iCocycles S.X₃ p a) (d_iCocycles N q b)
  have hab_eq : cocyclesCup S.X₃ N p q (p + q) rfl a b =
      cocyclesMk (cochainCup S.X₃ N p q (p + q) rfl f h)
        (by simpa [inhomogeneousCochains.d_def] using hfh_d) :=
    (inhomogeneousCochains (S.X₃ ⊗ N)).moduleCat_iCycles_injective (p + q)
      ((iCocycles_cocyclesCup _ _ _ _ _ _ _ _).trans (iCocycles_mk _ _).symm)
  have hδ₂ : δ hSN (p + q) (p + q + 1) rfl
      (π (S.X₃ ⊗ N) (p + q) (cocyclesMk (cochainCup S.X₃ N p q (p + q) rfl f h)
        (by simpa [inhomogeneousCochains.d_def] using hfh_d))) =
      π (S.X₁ ⊗ N) (p + q + 1) (cocyclesMkOfCompEqD hSN hcup_d) :=
    δ_apply hSN (i := p + q) (j := p + q + 1) rfl _ hfh_d _ hcup_lift _ hcup_d
  rw [hδ₁, cup_π_π, cup_π_π, hab_eq, hδ₂]; congr 1
  apply (inhomogeneousCochains (S.X₁ ⊗ N)).moduleCat_iCycles_injective (p + q + 1)
  rw [iCocycles_cocyclesCup, iCocycles_mk, iCocycles_mk]

/-- First-variable connecting homomorphism compatibility (`S.f` retracted by `r`). -/
theorem δ_cup_of_leftInverse (N : Rep k G) {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {r : S.X₂.V →ₗ[k] S.X₁.V} (hr : Function.LeftInverse r S.f.hom)
    (hSN : (S.map (tensorRight N)).ShortExact) {p q pq n : ℕ}
    (hpq : p + q = pq) (hn : pq + 1 = n)
    (α : groupCohomology S.X₃ p) (β : groupCohomology N q) :
    cup S.X₁ N (p + 1) q n (by omega) (δ hS p (p + 1) rfl α) β =
      δ hSN pq n hn (cup S.X₃ N p q pq hpq α β) := by
  have := hS.epi_g; obtain ⟨s, hs⟩ := Rep.exists_rightInverse_of_leftInverse hS.exact hr
  exact δ_cup_of_rightInverse N hS hs hSN hpq hn α β

/-- Koszul graded commutativity `(β_{M, N})_* (α ⌣ β) = (-1)^(p * q) • (β ⌣ α)`, proved for
arbitrary groups `G` by induction on `q` via upward dimension shifting. -/
theorem cup_gradedComm (M N : Rep k G) {p q r : ℕ} (hpq : p + q = r)
    (α : groupCohomology M p) (β : groupCohomology N q) :
    map (A := M ⊗ N) (MonoidHom.id G) (β_ M N).hom r (cup M N p q r hpq α β) =
      (-1 : k) ^ (p * q) • cup N M q p r (by omega) β α := by
  induction q generalizing N r with
  | zero =>
    obtain rfl : p = r := by omega
    induction β using H0_induction_on with | h n =>
    rw [cup_zero_right, cup_zero_left, mul_zero, pow_zero, one_smul, ← ModuleCat.comp_apply,
      ← map_id_comp]
  | succ q ih =>
    obtain rfl : r = p + q + 1 := by omega
    let D := ShortComplex.mk (coindBotUnit N) (dimensionShiftUpπ N)
      (coindBotUnit_comp_dimensionShiftUpπ N)
    have hD : D.ShortExact := by
      simpa only [dimensionShiftUpSES_def] using dimensionShiftUpSES_shortExact N
    obtain ⟨γ, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (epi_δ_of_isZero hD q (isZero_coindBot_succ N.V q)) β
    have hr := leftInverse_coindBotUnit N
    have hMD : (D.map (tensorLeft M)).ShortExact := by
      simpa only [dimensionShiftUpSES_def] using dimensionShiftUpSES_tensorLeft_shortExact N M
    have hDM : (D.map (tensorRight M)).ShortExact := by
      have := hD.epi_g; exact Rep.shortExact_map_tensorRight_of_leftInverse hD.exact M hr
    have hδ_nat := (ConcreteCategory.congr_hom (δ_naturality hMD hDM
      (ShortComplex.mapNatTrans D (BraidedCategory.tensorLeftIsoTensorRight M).hom)
      (p + q) (p + q + 1) rfl) (cup M (dimensionShiftUp N) p q (p + q) rfl α γ)).symm
    simp only [ModuleCat.comp_apply, ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃,
      BraidedCategory.tensorLeftIsoTensorRight_hom_app] at hδ_nat
    have hcup₁ := cup_δ_of_leftInverse M hD hr hMD rfl rfl α γ
    have hcup₂ := δ_cup_of_leftInverse M hD hr hDM (Nat.add_comm q p) rfl γ α
    dsimp only [D] at hcup₁ hcup₂ hδ_nat
    rw [hcup₁, map_smul, ← hδ_nat, ih (dimensionShiftUp N) rfl γ, map_smul, ← hcup₂, smul_smul,
      ← pow_add]
    exact congrArg (· • _) (congrArg ((-1 : k) ^ ·) (by ring))

/-- Finite-index projection formula (first factor): `cor_S^G (ξ ⌣ res_S^G(β)) = cor_S^G(ξ) ⌣ β`. -/
theorem corestriction_cup_res (S : Subgroup G) [S.FiniteIndex] (M N : Rep k G)
    {p q r : ℕ} (hpq : p + q = r)
    (ξ : groupCohomology (Rep.res S.subtype M) p) (β : groupCohomology N q) :
    TauCeti.groupCohomology.corestriction S (M ⊗ N) r
        (cup (Rep.res S.subtype M) (Rep.res S.subtype N) p q r hpq
          ξ (map S.subtype (𝟙 (Rep.res S.subtype N)) q β)) =
      cup M N p q r hpq (TauCeti.groupCohomology.corestriction S M p ξ) β := by
  induction q generalizing N r with
  | zero =>
    obtain rfl : p = r := by omega
    induction β using H0_induction_on with | h n =>
    have hres0 : map S.subtype (𝟙 (Rep.res S.subtype N)) 0 ((H0Iso N).inv n) =
        (H0Iso (Rep.res S.subtype N)).inv
          ((Submodule.inclusion (N.ρ.invariants_le_invariants_comp S.subtype)) n) := by
      apply (ModuleCat.mono_iff_injective (H0Iso (Rep.res S.subtype N)).hom).1 inferInstance
      apply Subtype.ext
      have h := map_H0Iso_hom_f_apply S.subtype (𝟙 (Rep.res S.subtype N)) ((H0Iso N).inv n)
      rw [Iso.inv_hom_id_apply] at h ⊢; exact h
    rw [hres0, cup_zero_right, cup_zero_right]
    have hnat := TauCeti.groupCohomology.map_comp_corestriction_apply S
      (Rep.tensorInvariant M n) p ξ
    rwa [Rep.resMap_tensorInvariant M N S.subtype n] at hnat
  | succ q ih =>
    obtain rfl : r = p + q + 1 := by omega
    let D := ShortComplex.mk (coindBotUnit N) (dimensionShiftUpπ N)
      (coindBotUnit_comp_dimensionShiftUpπ N)
    have hD : D.ShortExact := by
      simpa only [dimensionShiftUpSES_def] using dimensionShiftUpSES_shortExact N
    obtain ⟨γ, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (epi_δ_of_isZero hD q (isZero_coindBot_succ N.V q)) β
    have hresD := (Rep.shortExact_res S.subtype).2 hD
    have hres_δ : map S.subtype (𝟙 (Rep.res S.subtype N)) (q + 1) (δ hD q (q + 1) rfl γ) =
        δ hresD q (q + 1) rfl (map S.subtype (𝟙 (Rep.res S.subtype (dimensionShiftUp N))) q γ) :=
      ConcreteCategory.congr_hom (TauCeti.groupCohomology.δ_naturality S.subtype hD hresD
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := 𝟙 _ } q (q + 1) rfl) γ
    have hr := leftInverse_coindBotUnit N
    have hMD : (D.map (tensorLeft M)).ShortExact := by
      simpa only [dimensionShiftUpSES_def] using dimensionShiftUpSES_tensorLeft_shortExact N M
    have hresMD := (Rep.shortExact_res S.subtype).2 hMD
    let γS := map S.subtype (𝟙 (Rep.res S.subtype (dimensionShiftUp N))) q γ
    rw [hres_δ]
    have hcup₁ : cup (Rep.res S.subtype M) (Rep.res S.subtype N) p (q + 1) (p + q + 1) (by omega) ξ
          (δ hresD q (q + 1) rfl γS) =
        (-1 : k) ^ p • δ hresMD (p + q) (p + q + 1) rfl
          (cup (Rep.res S.subtype M) (Rep.res S.subtype (dimensionShiftUp N)) p q (p + q) rfl ξ
            γS) := cup_δ_of_leftInverse (Rep.res S.subtype M) hresD hr hresMD rfl rfl ξ γS
    have hcor_smul := LinearMap.map_smul
      (TauCeti.groupCohomology.corestriction S (M ⊗ N) (p + q + 1)).hom ((-1 : k) ^ p)
      (δ hresMD (p + q) (p + q + 1) rfl
        (cup (Rep.res S.subtype M) (Rep.res S.subtype (dimensionShiftUp N)) p q (p + q) rfl ξ γS))
    have hcor_δ : TauCeti.groupCohomology.corestriction S (M ⊗ N) (p + q + 1)
          (δ hresMD (p + q) (p + q + 1) rfl
            (cup (Rep.res S.subtype M) (Rep.res S.subtype (dimensionShiftUp N)) p q (p + q) rfl ξ
              γS)) =
        δ hMD (p + q) (p + q + 1) rfl
          (TauCeti.groupCohomology.corestriction S (M ⊗ dimensionShiftUp N) (p + q)
            (cup (Rep.res S.subtype M) (Rep.res S.subtype (dimensionShiftUp N)) p q (p + q) rfl ξ
              γS)) :=
      ConcreteCategory.congr_hom
        (TauCeti.groupCohomology.δ_comp_corestriction S hMD (p + q) (p + q + 1) rfl) _
    refine (congrArg (TauCeti.groupCohomology.corestriction S (M ⊗ N) (p + q + 1)) hcup₁).trans
      (hcor_smul.trans ((congrArg ((-1 : k) ^ p • ·)
        (hcor_δ.trans (congrArg (δ hMD (p + q) (p + q + 1) rfl)
          (ih (dimensionShiftUp N) rfl γ)))).trans ?_))
    exact (cup_δ_of_leftInverse M hD hr hMD rfl rfl
      (TauCeti.groupCohomology.corestriction S M p ξ) γ).symm

/-- Finite-index projection formula (second factor): `cor_S^G (res_S^G(α) ⌣ η) = α ⌣ cor_S^G(η)`. -/
theorem corestriction_res_cup (S : Subgroup G) [S.FiniteIndex] (M N : Rep k G)
    {p q r : ℕ} (hpq : p + q = r)
    (α : groupCohomology M p) (η : groupCohomology (Rep.res S.subtype N) q) :
    TauCeti.groupCohomology.corestriction S (M ⊗ N) r
        (cup (Rep.res S.subtype M) (Rep.res S.subtype N) p q r hpq
          (map S.subtype (𝟙 (Rep.res S.subtype M)) p α) η) =
      cup M N p q r hpq α (TauCeti.groupCohomology.corestriction S N q η) := by
  have hiso : IsIso (map (A := M ⊗ N) (MonoidHom.id G) (β_ M N).hom r) :=
    (functor k G r).map_isIso (β_ M N).hom
  apply (ModuleCat.mono_iff_injective (map (A := M ⊗ N) (MonoidHom.id G) (β_ M N).hom r)).1
    inferInstance
  have hnat_cor := (TauCeti.groupCohomology.map_comp_corestriction_apply S (β_ M N).hom r
    (cup (Rep.res S.subtype M) (Rep.res S.subtype N) p q r hpq
      (map S.subtype (𝟙 (Rep.res S.subtype M)) p α) η)).symm
  have hres_β : Rep.resMap S.subtype (β_ M N).hom =
      (β_ (Rep.res S.subtype M) (Rep.res S.subtype N)).hom := rfl
  rw [hres_β] at hnat_cor
  have hcomm₁ := cup_gradedComm (Rep.res S.subtype M) (Rep.res S.subtype N) hpq
    (map S.subtype (𝟙 (Rep.res S.subtype M)) p α) η
  have hsmul := LinearMap.map_smul (TauCeti.groupCohomology.corestriction S (N ⊗ M) r).hom
    ((-1 : k) ^ (p * q)) (cup (Rep.res S.subtype N) (Rep.res S.subtype M) q p r (by omega) η
      (map S.subtype (𝟙 (Rep.res S.subtype M)) p α))
  refine hnat_cor.trans ((congrArg (TauCeti.groupCohomology.corestriction S (N ⊗ M) r) hcomm₁).trans
    (hsmul.trans ?_))
  rw [corestriction_cup_res S N M (by omega), cup_gradedComm M N hpq, mul_comm p q]

end ConnectingGradedCommAndProjection

end groupCohomology
