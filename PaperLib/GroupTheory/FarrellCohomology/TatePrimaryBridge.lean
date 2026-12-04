module

public import PaperLib.GroupTheory.FarrellCohomology.GruenSwan
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees

import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.Coinduced
import TauCeti.RepresentationTheory.Homological.TateCohomology.DirectedUnion
import TauCeti.RepresentationTheory.Homological.TateCohomology.Finite
import TauCeti.RepresentationTheory.Homological.TateCohomology.PrimaryComponent
import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Delta

/-!
# Bridge from Mod-$p$ Cohomology Isomorphisms to $p$-Primary Tate Cohomology

This module formalizes:
1. A reusable bridge from mod-$p$ cohomology isomorphism (for a subgroup $H \le G$ of a finite
   group $G$ with $p \nmid [G : H]$) to bijections on the $p$-primary components of Tate cohomology
   $\widehat{H}^q(-; M)_{(p)}$ for arbitrary trivial $G$-modules $M$ in every integer degree
   $q \in \mathbb{Z}$ (via devissage from $\mathbb{Z}/p$ to $\mathbb{Z}/p^k$, $\mathbb{Z}$,
   finitely generated abelian groups, and directed unions).
2. Swan's Theorem (Grün–Swan) in full $p$-primary Tate cohomology generality for a $p$-normal
   finite group $G$, a Sylow $p$-subgroup $P$, and $N = N_G(Z(P))$.

## Main declarations

* `TateCohomology.bijOn_primaryComponent_res_of_isIso_groupCohomology_zmod`,
  `TateCohomology.bijOn_primaryComponent_cor_of_isIso_groupCohomology_zmod`:
  general bridge from mod-$p$ cohomology isomorphism to $p$-primary Tate cohomology for all
  trivial $G$-modules $M$ and all $q \in \mathbb{Z}$.
* `Group.IsPNormal.bijOn_primaryComponent_tateCohomology_res`,
  `Group.IsPNormal.bijOn_primaryComponent_tateCohomology_cor`,
  `Group.IsPNormal.primaryComponentTateCohomologyEquivNormalizerCenter`:
  Swan's Theorem (`Gruen-Swan`) on $p$-primary Tate cohomology in full generality.
-/

public section

open CategoryTheory Limits Rep Representation

/-! ### 1. Bridge from mod-`p` cohomology isomorphism to `p`-primary Tate cohomology -/

namespace TateCohomology

section ModPToPrimaryBridge

attribute [local instance] Subgroup.fintypeOfFinite Subgroup.fintypeQuotientOfFiniteIndex

private noncomputable def shortComplexHomologyEquiv {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    {S₁ : ShortComplex (ModuleCat.{0} R₁)} {S₂ : ShortComplex (ModuleCat.{0} R₂)}
    (e₁ : S₁.X₁ ≃ S₂.X₁) (e₂ : S₁.X₂ ≃+ S₂.X₂) (e₃ : S₁.X₃ ≃+ S₂.X₃)
    (hf : ∀ x, e₂ (S₁.f.hom x) = S₂.f.hom (e₁ x))
    (hg : ∀ y, e₃ (S₁.g.hom y) = S₂.g.hom (e₂ y)) :
    S₁.homology ≃ S₂.homology := by
  let K₁ := LinearMap.ker S₁.g.hom
  let K₂ := LinearMap.ker S₂.g.hom
  let B₁ := LinearMap.range S₁.moduleCatToCycles
  let B₂ := LinearMap.range S₂.moduleCatToCycles
  let eK : K₁ ≃+ K₂ :=
    { toFun u := ⟨e₂ u.1, LinearMap.mem_ker.2 (by rw [← hg u.1, LinearMap.mem_ker.1 u.2, map_zero])⟩
      invFun v := ⟨e₂.symm v.1, LinearMap.mem_ker.2 <| e₃.injective <| by
        rw [hg, e₂.apply_symm_apply, LinearMap.mem_ker.1 v.2, map_zero]⟩
      left_inv u := Subtype.ext (e₂.symm_apply_apply u.1)
      right_inv v := Subtype.ext (e₂.apply_symm_apply v.1)
      map_add' u v := Subtype.ext (map_add e₂ u.1 v.1) }
  have hmem : ∀ u : K₁, u ∈ B₁ ↔ eK u ∈ B₂ := fun u ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨e₁ x, Subtype.ext <| (hf x).symm.trans (congrArg e₂ (congrArg Subtype.val hx))⟩,
     fun ⟨x', hx'⟩ ↦ ⟨e₁.symm x', Subtype.ext <| e₂.injective <|
       (hf (e₁.symm x')).trans ((congrArg S₂.f.hom (e₁.apply_symm_apply x')).trans
         (congrArg Subtype.val hx'))⟩⟩
  let eQ : (K₁ ⧸ B₁) ≃ (K₂ ⧸ B₂) :=
    Quotient.congr eK.toEquiv fun a b ↦ by
      change @Setoid.r _ (Submodule.quotientRel B₁) a b ↔
        @Setoid.r _ (Submodule.quotientRel B₂) (eK a) (eK b)
      rw [← Quotient.eq, ← Quotient.eq]
      exact (Submodule.Quotient.eq B₁).trans <|
        (show a - b ∈ B₁ ↔ eK (a - b) ∈ B₂ from hmem (a - b)).trans <| by
          rw [map_sub]; exact (Submodule.Quotient.eq B₂).symm
  exact S₁.moduleCatHomologyIso.toLinearEquiv.toEquiv.trans
    (eQ.trans S₂.moduleCatHomologyIso.toLinearEquiv.toEquiv.symm)

private theorem natCard_cohomology_zmod_eq_int (p : ℕ) (K : Type) [Group K] (m : ℕ) :
    Nat.card (groupCohomology (Rep.trivial (ZMod p) K (ZMod p)) (m + 1)) =
      Nat.card (groupCohomology (Rep.trivial ℤ K (ZMod p)) (m + 1)) := by
  let A₁ := Rep.trivial (ZMod p) K (ZMod p)
  let A₂ := Rep.trivial ℤ K (ZMod p)
  let D₁ := groupCohomology.inhomogeneousCochains A₁
  let D₂ := groupCohomology.inhomogeneousCochains A₂
  let eC (k : ℕ) : ((Fin k → K) → A₁.V) ≃+ ((Fin k → K) → A₂.V) :=
    AddEquiv.refl ((Fin k → K) → ZMod p)
  have hd : ∀ (k : ℕ) (f : (Fin k → K) → A₁.V),
      eC (k + 1) ((D₁.d k (k + 1)).hom f) = (D₂.d k (k + 1)).hom (eC k f) := fun k f ↦ by
    ext g
    change ((D₁.d k (k + 1)).hom f) g = ((D₂.d k (k + 1)).hom f) g
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def,
      inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply,
      isTrivial_apply, isTrivial_apply]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases Nat.even_or_odd ((r : ℕ) + 1) with hr | hr
    · rw [hr.neg_one_pow, hr.neg_one_pow, one_smul, one_smul]
    · rw [hr.neg_one_pow, hr.neg_one_pow, neg_one_smul, neg_one_smul]
  let eSc := shortComplexHomologyEquiv (S₁ := D₁.sc' m (m + 1) (m + 2))
    (S₂ := D₂.sc' m (m + 1) (m + 2)) (eC m).toEquiv (eC (m + 1)) (eC (m + 2)) (hd m) (hd (m + 1))
  exact (Nat.card_congr (D₁.homologyIsoSc' m (m + 1) (m + 2) (by simp)
    (by simp)).toLinearEquiv.toEquiv).trans <| (Nat.card_congr eSc).trans
    (Nat.card_congr (D₂.homologyIsoSc' m (m + 1) (m + 2) (by simp)
      (by simp)).toLinearEquiv.toEquiv).symm

private theorem natCard_homology_zmod_eq_int (p : ℕ) (K : Type) [Group K] (m : ℕ) :
    Nat.card (groupHomology (Rep.trivial (ZMod p) K (ZMod p)) (m + 1)) =
      Nat.card (groupHomology (Rep.trivial ℤ K (ZMod p)) (m + 1)) := by
  let A₁ := Rep.trivial (ZMod p) K (ZMod p)
  let A₂ := Rep.trivial ℤ K (ZMod p)
  let C₁ := groupHomology.inhomogeneousChains A₁
  let C₂ := groupHomology.inhomogeneousChains A₂
  let eZ : A₁.V ≃+ A₂.V := AddEquiv.refl (ZMod p)
  let eF (k : ℕ) : ((Fin k → K) →₀ A₁.V) ≃+ ((Fin k → K) →₀ A₂.V) := Finsupp.mapRange.addEquiv eZ
  have hd : ∀ (k : ℕ) (c : (Fin (k + 1) → K) →₀ A₁.V),
      eF k ((C₁.d (k + 1) k).hom c) = (C₂.d (k + 1) k).hom (eF (k + 1) c) := fun k c ↦ by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g a =>
      have hs : eF (k + 1) (Finsupp.single g a) = Finsupp.single g (eZ a) := by
        simp [eF]
      rw [hs, groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def,
        groupHomology.inhomogeneousChains.d_single, groupHomology.inhomogeneousChains.d_single,
        map_add, map_sum]
      congr 1
      · simp [eF, eZ, isTrivial_apply]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rcases Nat.even_or_odd ((r : ℕ) + 1) with hr | hr
        · rw [hr.neg_one_pow, hr.neg_one_pow, one_smul, one_smul]; simp [eF, eZ]
        · rw [hr.neg_one_pow, hr.neg_one_pow, neg_one_smul, neg_one_smul, map_neg]; simp [eF, eZ]
  let eSc := shortComplexHomologyEquiv (S₁ := C₁.sc' (m + 2) (m + 1) m)
    (S₂ := C₂.sc' (m + 2) (m + 1) m) (eF (m + 2)).toEquiv (eF (m + 1)) (eF m) (hd (m + 1)) (hd m)
  exact (Nat.card_congr (C₁.homologyIsoSc' (m + 2) (m + 1) m (by simp)
    (by simp)).toLinearEquiv.toEquiv).trans <| (Nat.card_congr eSc).trans
    (Nat.card_congr (C₂.homologyIsoSc' (m + 2) (m + 1) m (by simp)
      (by simp)).toLinearEquiv.toEquiv).symm

private theorem zmod_nsmul_self (n : ℕ) (a : ZMod n) : n • a = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem nsmul_tateCohomology_eq_zero_of_forall {G : Type} [Group G] [Fintype G]
    (A : Rep.{0} ℤ G) {m : ℕ} (hm : ∀ a : A.V, m • a = 0) (q : ℤ) (x : tateCohomology A q) :
    m • x = 0 := by
  have hf : m • 𝟙 A = (0 : A ⟶ A) := by ext a; exact hm a
  have h : ((tateCohomologyFunctor q).map (m • 𝟙 A)).hom x = 0 := by
    rw [hf, CategoryTheory.Functor.map_zero]; rfl
  rwa [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] at h

private theorem mapsTo_primaryComponent {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p : ℕ) (f : A →+ B) :
    Set.MapsTo f (AddCommGroup.primaryComponent A p) (AddCommGroup.primaryComponent B p) :=
  fun _ hx ↦ let ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hx
    AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

private theorem zsmul_gcdA_nsmul_eq {A : Type*} [AddCommGroup A] {a b : ℕ}
    (hcop : Nat.Coprime a b) {x : A} (hb : b • x = 0) :
    Nat.gcdA a b • (a • x) = x := by
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    simpa only [hcop.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab a b).symm
  calc Nat.gcdA a b • (a • x)
      = ((a : ℤ) * Nat.gcdA a b) • x := by rw [← natCast_zsmul, ← mul_smul, mul_comm]
    _ = (1 - (b : ℤ) * Nat.gcdB a b) • x := by
        rw [show (a : ℤ) * Nat.gcdA a b = 1 - (b : ℤ) * Nat.gcdB a b by linarith]
    _ = x - Nat.gcdB a b • (b • x) := by rw [sub_smul, one_smul, mul_comm, mul_smul, natCast_zsmul]
    _ = x := by rw [hb, zsmul_zero, sub_zero]

private theorem injOn_primaryComponent_res_int {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [Fintype G] {H : Subgroup G} (hidx : ¬ p ∣ H.index) (M : Rep.{0} ℤ G) (q : ℤ) :
    Set.InjOn (TauCeti.TateCohomology.res M H q)
      (AddCommGroup.primaryComponent (tateCohomology M q) p) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp (sub_mem hx hy)
  have hind : H.index • (x - y) = 0 := by
    have hc := congrArg (TauCeti.TateCohomology.cor M H q)
      (show TauCeti.TateCohomology.res M H q (x - y) = 0 by rw [map_sub, hxy, sub_self])
    rwa [map_zero, TauCeti.TateCohomology.res_comp_cor_apply] at hc
  have hcop : Nat.Coprime (p ^ k) H.index :=
    (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hidx).pow_left k)
  exact sub_eq_zero.mp ((nsmul_eq_zero_iff_of_coprime hcop).1 ⟨hk, hind⟩)

private theorem bijOn_primaryComponent_cor_of_surjOn_res_int {p : ℕ} [Fact p.Prime] {G : Type}
    [Group G] [Fintype G] {H : Subgroup G} (hidx : ¬ p ∣ H.index) (M : Rep.{0} ℤ G) (q : ℤ)
    (hsurj : Set.SurjOn (TauCeti.TateCohomology.res M H q)
      (AddCommGroup.primaryComponent (tateCohomology M q) p)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype M) q) p)) :
    Set.BijOn (TauCeti.TateCohomology.cor M H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype M) q) p)
      (AddCommGroup.primaryComponent (tateCohomology M q) p) := by
  refine ⟨mapsTo_primaryComponent p (TauCeti.TateCohomology.cor M H q).hom.toAddMonoidHom, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ hcy
    obtain ⟨x₁, hx₁, rfl⟩ := hsurj hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := hsurj hy₂
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp (sub_mem hx₁ hx₂)
    have hind : H.index • (x₁ - x₂) = 0 := by
      have hc : TauCeti.TateCohomology.cor M H q
          (TauCeti.TateCohomology.res M H q (x₁ - x₂)) = 0 := by
        rw [map_sub, map_sub, hcy, sub_self]
      rwa [TauCeti.TateCohomology.res_comp_cor_apply] at hc
    have hcop : Nat.Coprime (p ^ k) H.index :=
      (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hidx).pow_left k)
    rw [sub_eq_zero.mp ((nsmul_eq_zero_iff_of_coprime hcop).1 ⟨hk, hind⟩)]
  · intro x hx
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hx
    have hcop : Nat.Coprime H.index (p ^ k) :=
      (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hidx).symm.pow_right k)
    refine ⟨Nat.gcdA H.index (p ^ k) • TauCeti.TateCohomology.res M H q x,
      AddCommGroup.mem_primaryComponent.mpr ⟨k, by
        rw [smul_comm, ← map_nsmul, hk, map_zero, zsmul_zero]⟩, ?_⟩
    rw [map_zsmul, TauCeti.TateCohomology.res_comp_cor_apply]
    exact zsmul_gcdA_nsmul_eq hcop hk

private theorem bijective_res_zmod_int {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    {H : Subgroup G} (hidx : ¬ p ∣ H.index)
    (hres : ∀ n : ℕ, IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n)) (q : ℤ) :
    Function.Bijective (TauCeti.TateCohomology.res (Rep.trivial ℤ G (ZMod p)) H q) := by
  let A₀ := Rep.trivial ℤ G (ZMod p)
  have hinj : ∀ r : ℤ, Function.Injective (TauCeti.TateCohomology.res A₀ H r) := fun r x y hxy ↦
    injOn_primaryComponent_res_int hidx A₀ r
      (AddCommGroup.mem_primaryComponent.2 ⟨1, by
        rw [pow_one]; exact nsmul_tateCohomology_eq_zero_of_forall A₀ (zmod_nsmul_self p) r x⟩)
      (AddCommGroup.mem_primaryComponent.2 ⟨1, by
        rw [pow_one]; exact nsmul_tateCohomology_eq_zero_of_forall A₀ (zmod_nsmul_self p) r y⟩) hxy
  rcases q with (_ | m) | (_ | m)
  · change Function.Bijective (TauCeti.TateCohomology.res A₀ H 0)
    refine ⟨hinj 0, fun y ↦ ?_⟩
    induction y using TauCeti.TateCohomology.H0_induction_on with
    | h z =>
      refine ⟨TauCeti.TateCohomology.H0π A₀ ⟨z.1, fun _ ↦ rfl⟩, ?_⟩
      rw [TauCeti.TateCohomology.res_zero, TauCeti.TateCohomology.H0π_comp_H0Res_apply]
      congr 1
  · change Function.Bijective (TauCeti.TateCohomology.res A₀ H (m + 1 : ℕ))
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨hinj _, ?_⟩
    have eIG : tateCohomology A₀ (m + 1 : ℕ) ≃ groupCohomology A₀ (m + 1) :=
      ((isoGroupCohomology (G := G) (m + 1)).app A₀).toLinearEquiv.toEquiv
    have eIH : tateCohomology (Rep.res H.subtype A₀) (m + 1 : ℕ) ≃
        groupCohomology (Rep.res H.subtype A₀) (m + 1) :=
      ((isoGroupCohomology (G := H) (m + 1)).app (Rep.res H.subtype A₀)).toLinearEquiv.toEquiv
    have eRH : groupCohomology (Rep.res H.subtype A₀) (m + 1) ≅
        groupCohomology (Rep.trivial ℤ H (ZMod p)) (m + 1) :=
      groupCohomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl ℤ (ZMod p)) (fun _ ↦ rfl) (m + 1)
    have eRHp : groupCohomology (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p))) (m + 1) ≅
        groupCohomology (Rep.trivial (ZMod p) H (ZMod p)) (m + 1) :=
      groupCohomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl (ZMod p) (ZMod p))
        (fun _ ↦ rfl) (m + 1)
    rw [Nat.card_congr eIG, ← natCard_cohomology_zmod_eq_int p G m,
      Nat.card_congr (@asIso _ _ _ _ _ (hres (m + 1))).toLinearEquiv.toEquiv,
      Nat.card_congr eRHp.toLinearEquiv.toEquiv, natCard_cohomology_zmod_eq_int p H m,
      ← Nat.card_congr eRH.toLinearEquiv.toEquiv, ← Nat.card_congr eIH]
  · change Function.Bijective (TauCeti.TateCohomology.res A₀ H (-1))
    refine ⟨hinj (-1), fun y ↦ ?_⟩
    have hy : p • y = 0 :=
      nsmul_tateCohomology_eq_zero_of_forall (Rep.res H.subtype A₀) (zmod_nsmul_self p) (-1) y
    have hcop : Nat.Coprime H.index p :=
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hidx).symm
    induction y using TauCeti.TateCohomology.HNegOne_induction_on with
    | h z =>
      let zG : LinearMap.ker A₀.ρ.norm :=
        ⟨z.1, Representation.ker_norm_comp_subtype_le_ker_norm (ρ := A₀.ρ) (H := H) z.2⟩
      refine ⟨Nat.gcdA H.index p • TauCeti.TateCohomology.HNegOneπ A₀ zG, ?_⟩
      rw [TauCeti.TateCohomology.res_neg_one, map_zsmul,
        TauCeti.TateCohomology.HNegOneπ_comp_HNegOneRes_apply]
      have htr : Representation.relTransferKerNorm A₀.ρ H zG = H.index • z := by
        apply Subtype.ext
        change (Representation.relTransferKerNorm A₀.ρ H zG : ZMod p) = H.index • (z : ZMod p)
        rw [Representation.coe_relTransferKerNorm, Representation.relTransfer_apply]
        simp [zG, isTrivial_apply, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [htr, map_nsmul]
      exact zsmul_gcdA_nsmul_eq hcop hy
  · refine (Nat.bijective_iff_injective_and_card _).2 ⟨hinj _, ?_⟩
    have hHomMod := Group.isIso_groupHomology_map_zmod_of_isIso_res hidx (m + 1) (hres (m + 1))
    have eIG := (TauCeti.TateCohomology.negSuccIso A₀ (m + 1)).toLinearEquiv.toEquiv
    have eIH := (TauCeti.TateCohomology.negSuccIso
      (Rep.res H.subtype A₀) (m + 1)).toLinearEquiv.toEquiv
    have eRH : groupHomology (Rep.res H.subtype A₀) (m + 1) ≅
        groupHomology (Rep.trivial ℤ H (ZMod p)) (m + 1) :=
      groupHomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl ℤ (ZMod p)) (fun _ ↦ rfl) (m + 1)
    have eRHp : groupHomology (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p))) (m + 1) ≅
        groupHomology (Rep.trivial (ZMod p) H (ZMod p)) (m + 1) :=
      groupHomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl (ZMod p) (ZMod p))
        (fun _ ↦ rfl) (m + 1)
    rw [Nat.card_congr eIG, ← natCard_homology_zmod_eq_int p G m,
      ← Nat.card_congr (@asIso _ _ _ _ _ hHomMod).toLinearEquiv.toEquiv,
      Nat.card_congr eRHp.toLinearEquiv.toEquiv, natCard_homology_zmod_eq_int p H m,
      ← Nat.card_congr eRH.toLinearEquiv.toEquiv, ← Nat.card_congr eIH]

private theorem surjective_res_X₂_of_shortExact {G : Type} [Group G] [Fintype G] {H : Subgroup G}
    {S : ShortComplex (Rep.{0} ℤ G)} (hS : S.ShortExact) (q : ℤ)
    (h1 : Function.Surjective (TauCeti.TateCohomology.res S.X₁ H q))
    (h1' : Function.Injective (TauCeti.TateCohomology.res S.X₁ H (q + 1)))
    (h3 : Function.Surjective (TauCeti.TateCohomology.res S.X₃ H q)) :
    Function.Surjective (TauCeti.TateCohomology.res S.X₂ H q) := by
  have hSH : (S.map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 hS
  have hexG₃ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (exact₃ hS q)
  have hexH₂ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (exact₂ hSH q)
  have hexH₃ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (exact₃ hSH q)
  intro y₂
  obtain ⟨x₃, hx₃⟩ := h3 (((tateCohomologyFunctor q).map (Rep.resMap H.subtype S.g)) y₂)
  have hd0 : δ hS q x₃ = 0 := h1' <| by
    have hd := congr($(TauCeti.TateCohomology.δ_comp_res hS H q) x₃)
    change TauCeti.TateCohomology.res S.X₁ H (q + 1) (δ hS q x₃) =
      δ hSH q (TauCeti.TateCohomology.res S.X₃ H q x₃) at hd
    have hzero : δ hSH q (((tateCohomologyFunctor q).map (Rep.resMap H.subtype S.g)) y₂) = 0 :=
      (hexH₃ _).2 ⟨y₂, rfl⟩
    rw [hd, hx₃, hzero, map_zero]
  obtain ⟨x₂, hx₂⟩ := (hexG₃ _).1 hd0
  have hdiff : y₂ - TauCeti.TateCohomology.res S.X₂ H q x₂ ∈
      Set.range ((tateCohomologyFunctor q).map (Rep.resMap H.subtype S.f)) := (hexH₂ _).1 <| by
    change ((tateCohomologyFunctor q).map (Rep.resMap H.subtype S.g))
      (y₂ - TauCeti.TateCohomology.res S.X₂ H q x₂) = 0
    rw [map_sub]
    have hn := congr($(TauCeti.TateCohomology.res_natural S.g H q) x₂)
    change TauCeti.TateCohomology.res S.X₃ H q (((tateCohomologyFunctor q).map S.g) x₂) =
      ((tateCohomologyFunctor q).map (Rep.resMap H.subtype S.g))
        (TauCeti.TateCohomology.res S.X₂ H q x₂) at hn
    have hx₂' : ((tateCohomologyFunctor q).map S.g) x₂ = x₃ := hx₂
    rw [← hn, hx₂', hx₃, sub_self]
  obtain ⟨y₁, hy₁⟩ := hdiff
  obtain ⟨x₁, rfl⟩ := h1 y₁
  refine ⟨x₂ + ((tateCohomologyFunctor q).map S.f) x₁, ?_⟩
  have hn := congr($(TauCeti.TateCohomology.res_natural S.f H q) x₁)
  change TauCeti.TateCohomology.res S.X₂ H q (((tateCohomologyFunctor q).map S.f) x₁) =
    ((tateCohomologyFunctor q).map (Rep.resMap H.subtype S.f))
      (TauCeti.TateCohomology.res S.X₁ H q x₁) at hn
  rw [map_add, hn, hy₁, add_sub_cancel]

private noncomputable abbrev trivialShortComplex (G : Type) [Group G] {X₁ X₂ X₃ : Type}
    [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
    (f : X₁ →+ X₂) (g : X₂ →+ X₃) (hzero : ∀ x, g (f x) = 0) : ShortComplex (Rep.{0} ℤ G) :=
  let φ : Rep.trivial ℤ G X₁ ⟶ Rep.trivial ℤ G X₂ := Rep.ofHom ⟨f.toIntLinearMap, fun _ ↦ rfl⟩
  let ψ : Rep.trivial ℤ G X₂ ⟶ Rep.trivial ℤ G X₃ := Rep.ofHom ⟨g.toIntLinearMap, fun _ ↦ rfl⟩
  ShortComplex.mk φ ψ (by ext x; exact hzero x)

private theorem trivialShortComplex_shortExact {G : Type} [Group G] {X₁ X₂ X₃ : Type}
    [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
    {f : X₁ →+ X₂} {g : X₂ →+ X₃} {hzero : ∀ x, g (f x) = 0}
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ y, g y = 0 → ∃ x, f x = y) :
    (trivialShortComplex G f g hzero).ShortExact := by
  have hmono : Mono (trivialShortComplex G f g hzero).f := (Rep.mono_iff_injective _).2 hf
  have hepi : Epi (trivialShortComplex G f g hzero).g := (Rep.epi_iff_surjective _).2 hg
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  exact (forget₂ (Rep.{0} ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun (y : X₂) hy ↦ hex y hy

private theorem bijective_res_zmod_pow {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    {H : Subgroup G} (hidx : ¬ p ∣ H.index)
    (hres : ∀ n : ℕ, IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n))
    (k : ℕ) : ∀ q : ℤ,
      Function.Bijective (TauCeti.TateCohomology.res (Rep.trivial ℤ G (ZMod (p ^ k))) H q) := by
  have hp : p.Prime := Fact.out
  have hinj : ∀ (m : ℕ) (q : ℤ),
      Function.Injective (TauCeti.TateCohomology.res (Rep.trivial ℤ G (ZMod (p ^ m))) H q) :=
    fun m q x y hxy ↦ injOn_primaryComponent_res_int hidx _ q
      (AddCommGroup.mem_primaryComponent.2 ⟨m, nsmul_tateCohomology_eq_zero_of_forall
        (Rep.trivial ℤ G (ZMod (p ^ m))) (zmod_nsmul_self (p ^ m)) q x⟩)
      (AddCommGroup.mem_primaryComponent.2 ⟨m, nsmul_tateCohomology_eq_zero_of_forall
        (Rep.trivial ℤ G (ZMod (p ^ m))) (zmod_nsmul_self (p ^ m)) q y⟩) hxy
  induction k with
  | zero =>
    intro q
    refine ⟨hinj 0 q, fun y ↦ ⟨0, ?_⟩⟩
    have h0 := nsmul_tateCohomology_eq_zero_of_forall
      (Rep.res H.subtype (Rep.trivial ℤ G (ZMod (p ^ 0)))) (zmod_nsmul_self 1) q y
    rw [one_smul] at h0; rw [h0, map_zero]
  | succ k ih =>
    intro q
    have : NeZero p := ⟨hp.ne_zero⟩
    let f : ZMod p →+ ZMod (p ^ (k + 1)) :=
      { toFun a := ((a.val * p ^ k : ℕ) : ZMod (p ^ (k + 1)))
        map_zero' := by simp
        map_add' a b := by
          rw [ZMod.val_add]
          have hdiv := Nat.div_add_mod (a.val + b.val) p
          have hmul : (a.val + b.val) % p * p ^ k + (a.val + b.val) / p * p ^ (k + 1) =
              (a.val + b.val) * p ^ k := by
            calc (a.val + b.val) % p * p ^ k + (a.val + b.val) / p * p ^ (k + 1)
                = (p * ((a.val + b.val) / p) + (a.val + b.val) % p) * p ^ k := by
                  rw [pow_succ']; ring
              _ = (a.val + b.val) * p ^ k := by rw [hdiv]
          have hcast := congrArg (Nat.cast (R := ZMod (p ^ (k + 1)))) hmul
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hcast
          rw [Nat.cast_mul, hcast, add_mul, Nat.cast_mul, Nat.cast_mul] }
    let g : ZMod (p ^ (k + 1)) →+ ZMod (p ^ k) :=
      (ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k))).toAddMonoidHom
    have hzero : ∀ a : ZMod p, g (f a) = 0 := fun a ↦ by
      change ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k))
        ((a.val * p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have hval : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hd : p ^ (k + 1) ∣ (a - b).val * p ^ k := (ZMod.natCast_eq_zero_iff _ _).1 hval
      rw [pow_succ', mul_comm p, mul_comm _ (p ^ k)] at hd
      have hdvdp : p ∣ (a - b).val := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).1 hd
      exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt hdvdp (a - b).val_lt))
    have hg_surj : Function.Surjective g := ZMod.castHom_surjective (pow_dvd_pow p k.le_succ)
    have hex : ∀ y : ZMod (p ^ (k + 1)), g y = 0 → ∃ a : ZMod p, f a = y := fun y hy ↦ by
      have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
      have hval : ((y.val : ZMod (p ^ k))) = 0 := by
        have hy' : ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k))
            ((y.val : ℕ) : ZMod (p ^ (k + 1))) = 0 := by simpa [g] using hy
        rwa [map_natCast] at hy'
      obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff y.val (p ^ k)).1 hval
      have hclt : c < p := Nat.lt_of_mul_lt_mul_left (by simpa only [hc, pow_succ] using y.val_lt)
      refine ⟨(c : ZMod p), ?_⟩
      change (((c : ZMod p).val * p ^ k : ℕ) : ZMod (p ^ (k + 1))) = y
      rw [ZMod.val_cast_of_lt hclt, mul_comm, ← hc, ZMod.natCast_zmod_val]
    have hSE := trivialShortComplex_shortExact (G := G) (hzero := hzero) hf_inj hg_surj hex
    exact ⟨hinj (k + 1) q, surjective_res_X₂_of_shortExact hSE q
      (bijective_res_zmod_int hidx hres q).2 (bijective_res_zmod_int hidx hres (q + 1)).1 (ih q).2⟩

private theorem surjOn_res_trivial_int {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    {H : Subgroup G} (hidx : ¬ p ∣ H.index)
    (hres : ∀ n : ℕ, IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n)) (q : ℤ) :
    Set.SurjOn (TauCeti.TateCohomology.res (Rep.trivial ℤ G ℤ) H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G ℤ) q) p)
      (AddCommGroup.primaryComponent
        (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) q) p) := by
  obtain ⟨q', rfl⟩ : ∃ q' : ℤ, q' + 1 = q := ⟨q - 1, sub_add_cancel q 1⟩
  intro y hy
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hy
  let f : ℤ →+ ℤ := AddMonoidHom.mk' (fun z ↦ (p ^ k : ℕ) • z) fun a b ↦ smul_add _ a b
  let g : ℤ →+ ZMod (p ^ k) := (Int.castRingHom (ZMod (p ^ k))).toAddMonoidHom
  have hzero : ∀ z : ℤ, g (f z) = 0 := fun z ↦ by
    change (((p ^ k : ℕ) • z : ℤ) : ZMod (p ^ k)) = 0
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hp0 : (p ^ k : ℤ) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    exact mul_left_cancel₀ hp0 (by simpa [f, nsmul_eq_mul] using hab)
  have hex : ∀ z : ℤ, g z = 0 → ∃ w : ℤ, f w = z := fun z hz ↦ by
    obtain ⟨w, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ k)).1 hz
    exact ⟨w, by simp [f, Nat.cast_pow]⟩
  let S := trivialShortComplex G f g hzero
  have hSE := trivialShortComplex_shortExact (G := G) (hzero := hzero)
    hf_inj ZMod.intCast_surjective hex
  have hSH : (S.map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 hSE
  have hf_eq : Rep.resMap H.subtype S.f =
      (p ^ k) • 𝟙 (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun z ↦ by
      change (p ^ k) • z = (p ^ k) • z; rfl
  have hy_ker : ((tateCohomologyFunctor (q' + 1)).map (Rep.resMap H.subtype S.f)) y = 0 := by
    rw [hf_eq, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]; exact hk
  have hexH₁ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (exact₁ hSH q')
  obtain ⟨zH, hzH⟩ := (hexH₁ y).1 hy_ker
  obtain ⟨zG, rfl⟩ := (bijective_res_zmod_pow hidx hres k q').2 zH
  have hd := congr($(TauCeti.TateCohomology.δ_comp_res hSE H q') zG)
  change TauCeti.TateCohomology.res S.X₁ H (q' + 1) (δ hSE q' zG) =
    δ hSH q' (TauCeti.TateCohomology.res S.X₃ H q' zG) at hd
  refine ⟨δ hSE q' zG, AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩, hd.trans hzH⟩
  rw [← map_nsmul,
    nsmul_tateCohomology_eq_zero_of_forall S.X₃ (zmod_nsmul_self (p ^ k)) q' zG, map_zero]

private noncomputable def repIsoOfAddEquiv {G : Type} [Group G] {M N : Rep.{0} ℤ G}
    [M.IsTrivial] [N.IsTrivial] (e : M.V ≃+ N.V) : M ≅ N where
  hom := Rep.ofHom
    { toLinearMap := { toFun := e, map_add' := map_add e,
                       map_smul' := fun r x ↦ by
                         dsimp
                         rw [← Int.cast_id (n := r), Int.cast_smul_eq_zsmul ℤ r x,
                           Int.cast_smul_eq_zsmul ℤ r (e x), map_zsmul] }
      isIntertwining' g := LinearMap.ext fun x ↦ by
        change e (M.ρ g x) = N.ρ g (e x)
        rw [isTrivial_apply, isTrivial_apply] }
  inv := Rep.ofHom
    { toLinearMap := { toFun := e.symm, map_add' := map_add e.symm,
                       map_smul' := fun r y ↦ by
                         dsimp
                         rw [← Int.cast_id (n := r), Int.cast_smul_eq_zsmul ℤ r y,
                           Int.cast_smul_eq_zsmul ℤ r (e.symm y), map_zsmul] }
      isIntertwining' g := LinearMap.ext fun y ↦ by
        change e.symm (N.ρ g y) = M.ρ g (e.symm y)
        rw [isTrivial_apply, isTrivial_apply] }
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

private theorem surjOn_res_of_repIso {p : ℕ} {G : Type} [Group G] [Fintype G] {H : Subgroup G}
    {M N : Rep.{0} ℤ G} (e : M ≅ N) (q : ℤ)
    (hM : Set.SurjOn (TauCeti.TateCohomology.res M H q)
      (AddCommGroup.primaryComponent (tateCohomology M q) p)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype M) q) p)) :
    Set.SurjOn (TauCeti.TateCohomology.res N H q)
      (AddCommGroup.primaryComponent (tateCohomology N q) p)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype N) q) p) := by
  intro y hy
  let eH := (tateCohomologyFunctor q).mapIso ((Rep.resFunctor H.subtype).mapIso e)
  obtain ⟨x, hx, hxy⟩ := hM (mapsTo_primaryComponent p eH.inv.hom.toAddMonoidHom hy)
  refine ⟨((tateCohomologyFunctor q).map e.hom) x,
    mapsTo_primaryComponent p ((tateCohomologyFunctor q).map e.hom).hom.toAddMonoidHom hx, ?_⟩
  have hn := congr($(TauCeti.TateCohomology.res_natural e.hom H q) x)
  change TauCeti.TateCohomology.res N H q (((tateCohomologyFunctor q).map e.hom) x) =
    eH.hom (TauCeti.TateCohomology.res M H q x) at hn
  rw [hn, hxy]; exact eH.inv_hom_id_apply y

private theorem surjOn_res_prod {p : ℕ} {G : Type} [Group G] [Fintype G] {H : Subgroup G}
    {V₁ V₂ : Type} [AddCommGroup V₁] [AddCommGroup V₂] (q : ℤ)
    (h₁ : Set.SurjOn (TauCeti.TateCohomology.res (Rep.trivial ℤ G V₁) H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G V₁) q) p)
      (AddCommGroup.primaryComponent
        (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G V₁)) q) p))
    (h₂ : Set.SurjOn (TauCeti.TateCohomology.res (Rep.trivial ℤ G V₂) H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G V₂) q) p)
      (AddCommGroup.primaryComponent
        (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G V₂)) q) p)) :
    Set.SurjOn (TauCeti.TateCohomology.res (Rep.trivial ℤ G (V₁ × V₂)) H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G (V₁ × V₂)) q) p)
      (AddCommGroup.primaryComponent
        (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G (V₁ × V₂))) q) p) := by
  intro y hy
  let i₁ : Rep.trivial ℤ G V₁ ⟶ Rep.trivial ℤ G (V₁ × V₂) :=
    Rep.ofHom ⟨LinearMap.inl ℤ V₁ V₂, fun _ ↦ rfl⟩
  let i₂ : Rep.trivial ℤ G V₂ ⟶ Rep.trivial ℤ G (V₁ × V₂) :=
    Rep.ofHom ⟨LinearMap.inr ℤ V₁ V₂, fun _ ↦ rfl⟩
  let π₁ : Rep.trivial ℤ G (V₁ × V₂) ⟶ Rep.trivial ℤ G V₁ :=
    Rep.ofHom ⟨LinearMap.fst ℤ V₁ V₂, fun _ ↦ rfl⟩
  let π₂ : Rep.trivial ℤ G (V₁ × V₂) ⟶ Rep.trivial ℤ G V₂ :=
    Rep.ofHom ⟨LinearMap.snd ℤ V₁ V₂, fun _ ↦ rfl⟩
  have hsum : Rep.resMap H.subtype π₁ ≫ Rep.resMap H.subtype i₁ +
      Rep.resMap H.subtype π₂ ≫ Rep.resMap H.subtype i₂ = 𝟙 _ :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ⟨a, b⟩ ↦ by
      change (a, (0 : V₂)) + ((0 : V₁), b) = (a, b)
      simp
  obtain ⟨x₁, hx₁, hxy₁⟩ := h₁ (mapsTo_primaryComponent p
    ((tateCohomologyFunctor q).map (Rep.resMap H.subtype π₁)).hom.toAddMonoidHom hy)
  obtain ⟨x₂, hx₂, hxy₂⟩ := h₂ (mapsTo_primaryComponent p
    ((tateCohomologyFunctor q).map (Rep.resMap H.subtype π₂)).hom.toAddMonoidHom hy)
  refine ⟨((tateCohomologyFunctor q).map i₁) x₁ + ((tateCohomologyFunctor q).map i₂) x₂,
    add_mem (mapsTo_primaryComponent p ((tateCohomologyFunctor q).map i₁).hom.toAddMonoidHom hx₁)
      (mapsTo_primaryComponent p ((tateCohomologyFunctor q).map i₂).hom.toAddMonoidHom hx₂), ?_⟩
  have hn₁ := congr($(TauCeti.TateCohomology.res_natural i₁ H q) x₁)
  have hn₂ := congr($(TauCeti.TateCohomology.res_natural i₂ H q) x₂)
  change TauCeti.TateCohomology.res _ H q (((tateCohomologyFunctor q).map i₁) x₁) =
    ((tateCohomologyFunctor q).map (Rep.resMap H.subtype i₁))
      (TauCeti.TateCohomology.res _ H q x₁) at hn₁
  change TauCeti.TateCohomology.res _ H q (((tateCohomologyFunctor q).map i₂) x₂) =
    ((tateCohomologyFunctor q).map (Rep.resMap H.subtype i₂))
      (TauCeti.TateCohomology.res _ H q x₂) at hn₂
  rw [map_add, hn₁, hn₂, hxy₁, hxy₂]
  have hid := congr($((tateCohomologyFunctor q).map_id
    (Rep.res H.subtype (Rep.trivial ℤ G (V₁ × V₂)))) y)
  rw [← hsum, CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp] at hid
  exact hid

private theorem surjOn_res_fin_pi {p : ℕ} {G : Type} [Group G] [Fintype G] {H : Subgroup G}
    (n : ℕ) (V : Fin n → Type) [∀ i, AddCommGroup (V i)] (q : ℤ)
    (hV : ∀ i, Set.SurjOn (TauCeti.TateCohomology.res (Rep.trivial ℤ G (V i)) H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G (V i)) q) p)
      (AddCommGroup.primaryComponent
        (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G (V i))) q) p)) :
    Set.SurjOn (TauCeti.TateCohomology.res (Rep.trivial ℤ G (∀ i, V i)) H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G (∀ i, V i)) q) p)
      (AddCommGroup.primaryComponent
        (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G (∀ i, V i))) q) p) := by
  induction n with
  | zero =>
    intro y _
    have h0 := nsmul_tateCohomology_eq_zero_of_forall
      (Rep.res H.subtype (Rep.trivial ℤ G (∀ i : Fin 0, V i)))
      (fun _ ↦ funext fun i ↦ i.elim0) (m := 1) q y
    rw [one_smul] at h0
    exact ⟨0, zero_mem _, by rw [h0, map_zero]⟩
  | succ n ih =>
    let eFin : (V 0 × (∀ i : Fin n, V i.succ)) ≃+ (∀ i : Fin (n + 1), V i) :=
      { toFun := fun ⟨v₀, vf⟩ i ↦ Fin.cases v₀ vf i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    refine surjOn_res_of_repIso
      (repIsoOfAddEquiv (M := Rep.trivial ℤ G (V 0 × (∀ i : Fin n, V i.succ)))
        (N := Rep.trivial ℤ G (∀ i : Fin (n + 1), V i)) eFin) q ?_
    exact surjOn_res_prod q (hV 0) (ih (fun i ↦ V i.succ) fun i ↦ hV i.succ)

private theorem surjOn_res_pi {p : ℕ} {G : Type} [Group G] [Fintype G] {H : Subgroup G}
    {ι : Type} [Finite ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] (q : ℤ)
    (hV : ∀ i, Set.SurjOn (TauCeti.TateCohomology.res (Rep.trivial ℤ G (V i)) H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G (V i)) q) p)
      (AddCommGroup.primaryComponent
        (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G (V i))) q) p)) :
    Set.SurjOn (TauCeti.TateCohomology.res (Rep.trivial ℤ G (∀ i, V i)) H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.trivial ℤ G (∀ i, V i)) q) p)
      (AddCommGroup.primaryComponent
        (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G (∀ i, V i))) q) p) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let ePi : (∀ j : ι, V j) ≃+ (∀ i : Fin n, V (e.symm i)) :=
    { toEquiv := Equiv.piCongrLeft' V e
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl }
  refine surjOn_res_of_repIso
    (repIsoOfAddEquiv (M := Rep.trivial ℤ G (∀ i : Fin n, V (e.symm i)))
      (N := Rep.trivial ℤ G (∀ j : ι, V j)) ePi.symm) q ?_
  exact surjOn_res_fin_pi n (fun i ↦ V (e.symm i)) q fun i ↦ hV (e.symm i)

private theorem surjOn_res_of_fg {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    {H : Subgroup G} (hidx : ¬ p ∣ H.index)
    (hres : ∀ n : ℕ, IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n))
    (M : Rep.{0} ℤ G) [M.IsTrivial] [AddGroup.FG M.V] (q : ℤ) :
    Set.SurjOn (TauCeti.TateCohomology.res M H q)
      (AddCommGroup.primaryComponent (tateCohomology M q) p)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype M) q) p) := by
  classical
  obtain ⟨r, ι, fι, q_pr, hpr, exp, ⟨eM⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M.V
  let _ : Fintype ι := fι
  let eAll : ((Fin r → ℤ) × (∀ i : ι, ZMod (q_pr i ^ exp i))) ≃+ M.V :=
    ((Finsupp.addEquivFunOnFinite.prodCongr (DirectSum.addEquivProd _)).symm).trans eM.symm
  refine surjOn_res_of_repIso
    (repIsoOfAddEquiv (M := Rep.trivial ℤ G ((Fin r → ℤ) × (∀ i, ZMod (q_pr i ^ exp i))))
      (N := M) eAll) q ?_
  refine surjOn_res_prod q (surjOn_res_pi q fun _ ↦ surjOn_res_trivial_int hidx hres q)
    (surjOn_res_pi q fun i ↦ ?_)
  by_cases hqp : q_pr i = p
  · subst hqp
    intro y hy
    obtain ⟨x, rfl⟩ := (bijective_res_zmod_pow hidx hres (exp i) q).2 y
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hy
    refine ⟨x, AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩, rfl⟩
    exact (bijective_res_zmod_pow hidx hres (exp i) q).1 (by rw [map_nsmul, hk, map_zero])
  · intro y hy
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hy
    have hq := nsmul_tateCohomology_eq_zero_of_forall
      (Rep.res H.subtype (Rep.trivial ℤ G (ZMod (q_pr i ^ exp i))))
      (zmod_nsmul_self (q_pr i ^ exp i)) q y
    have hcop : Nat.Coprime (p ^ k) (q_pr i ^ exp i) :=
      (((Nat.coprime_primes Fact.out (hpr i)).2 (Ne.symm hqp)).pow_left k).pow_right (exp i)
    have hy0 : y = 0 := (nsmul_eq_zero_iff_of_coprime hcop).1 ⟨hk, hq⟩
    exact ⟨0, zero_mem _, by rw [hy0, map_zero]⟩

private theorem surjOn_res_of_isTrivial {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    {H : Subgroup G} (hidx : ¬ p ∣ H.index)
    (hres : ∀ n : ℕ, IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n))
    (M : Rep.{0} ℤ G) [M.IsTrivial] (q : ℤ) :
    Set.SurjOn (TauCeti.TateCohomology.res M H q)
      (AddCommGroup.primaryComponent (tateCohomology M q) p)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype M) q) p) := by
  intro y hy
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hy
  let A : Finset M.V → Rep.{0} ℤ G := fun s ↦
    Rep.trivial ℤ G (AddSubgroup.closure (s : Set M.V))
  let f : ∀ s : Finset M.V, A s ⟶ M := fun s ↦
    Rep.ofHom
      { toLinearMap := { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl,
                         map_smul' := fun r x ↦ by
                           dsimp
                           rw [← Int.cast_id (n := r), Int.cast_smul_eq_zsmul ℤ r (x : M.V),
                             Int.cast_id] }
        isIntertwining' g := LinearMap.ext fun x ↦ (isTrivial_apply M.ρ g (x : M.V)).symm }
  obtain ⟨s₀, y₀, hy₀⟩ := TauCeti.TateCohomology.exists_tateCohomologyFunctor_map_eq
    (fun s ↦ Rep.resMap H.subtype (f s)) (fun _ _ _ h ↦ Subtype.ext h)
    (fun s ↦ ⟨s, fun m hm ↦ ⟨⟨m, AddSubgroup.subset_closure hm⟩, rfl⟩⟩) q y
  let PH : Sylow p H := Classical.arbitrary (Sylow p H)
  have hcop : Nat.Coprime PH.index (p ^ k) :=
    (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 PH.not_dvd_index).symm.pow_right k)
  let y₁ := Nat.gcdA PH.index (p ^ k) • (PH.index • y₀)
  have hy₁_mem : y₁ ∈ AddCommGroup.primaryComponent
      (tateCohomology (Rep.res H.subtype (A s₀)) q) p := by
    refine AddCommGroup.mem_primaryComponent.mpr ⟨(Nat.card H).factorization p, ?_⟩
    rw [smul_comm, ← mul_smul, ← PH.card_eq_multiplicity, mul_comm,
      (PH : Subgroup H).index_mul_card, TauCeti.TateCohomology.natCard_nsmul_eq_zero, zsmul_zero]
  have hfg : AddGroup.FG (AddSubgroup.closure (s₀ : Set M.V)) := by
    let emb : {m // m ∈ s₀} ↪ AddSubgroup.closure (s₀ : Set M.V) :=
      ⟨fun m ↦ ⟨m.1, AddSubgroup.subset_closure m.2⟩,
       fun a b h ↦ Subtype.ext (congrArg (fun z : AddSubgroup.closure (s₀ : Set M.V) ↦ z.1) h)⟩
    refine AddGroup.fg_iff.2 ⟨(s₀.attach.map emb : Set _),
      eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_, Finset.finite_toSet _⟩
    induction hx using AddSubgroup.closure_induction with
    | mem m hm =>
      exact AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_map.2
        ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩))
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
    | neg _ _ ha => exact neg_mem (ha trivial)
  have : AddGroup.FG (A s₀).V := hfg
  obtain ⟨x₁, hx₁, hx₁y₁⟩ := surjOn_res_of_fg hidx hres (A s₀) q hy₁_mem
  refine ⟨((tateCohomologyFunctor q).map (f s₀)) x₁,
    mapsTo_primaryComponent p ((tateCohomologyFunctor q).map (f s₀)).hom.toAddMonoidHom hx₁, ?_⟩
  have hn := congr($(TauCeti.TateCohomology.res_natural (f s₀) H q) x₁)
  change TauCeti.TateCohomology.res M H q (((tateCohomologyFunctor q).map (f s₀)) x₁) =
    ((tateCohomologyFunctor q).map (Rep.resMap H.subtype (f s₀))).hom
      (TauCeti.TateCohomology.res (A s₀) H q x₁) at hn
  rw [hn, hx₁y₁, map_zsmul, map_nsmul, hy₀]
  exact zsmul_gcdA_nsmul_eq hcop hk

/-- **Bridge from mod-`p` cohomology isomorphism to `p`-primary Tate restriction**:
for a subgroup `H ≤ G` of a finite group `G` with `¬ p ∣ H.index` (`p` prime), if restriction
`Hⁿ(G, ℤ/p) ⟶ Hⁿ(H, ℤ/p)` is an isomorphism in every degree `n : ℕ`, then Tate restriction
`Ĥ^q(G; M) ⟶ Ĥ^q(H; M)` restricts to a bijection between `p`-primary components for every
trivial `G`-module `M : Rep ℤ G` and every integer degree `q : ℤ`. -/
theorem bijOn_primaryComponent_res_of_isIso_groupCohomology_zmod {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [Fintype G] {H : Subgroup G} (hidx : ¬ p ∣ H.index)
    (hres : ∀ n : ℕ, IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n))
    (M : Rep.{0} ℤ G) [M.IsTrivial] (q : ℤ) :
    Set.BijOn (TauCeti.TateCohomology.res M H q)
      (AddCommGroup.primaryComponent (tateCohomology M q) p)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype M) q) p) :=
  ⟨mapsTo_primaryComponent p (TauCeti.TateCohomology.res M H q).hom.toAddMonoidHom,
   injOn_primaryComponent_res_int hidx M q, surjOn_res_of_isTrivial hidx hres M q⟩

/-- **Bridge from mod-`p` cohomology isomorphism to `p`-primary Tate corestriction**:
under the same hypotheses as `bijOn_primaryComponent_res_of_isIso_groupCohomology_zmod`, Tate
corestriction `Ĥ^q(H; M) ⟶ Ĥ^q(G; M)` restricts to a bijection between `p`-primary components
for every trivial `G`-module `M : Rep ℤ G` and every integer degree `q : ℤ`. -/
theorem bijOn_primaryComponent_cor_of_isIso_groupCohomology_zmod {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [Fintype G] {H : Subgroup G} (hidx : ¬ p ∣ H.index)
    (hres : ∀ n : ℕ, IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n))
    (M : Rep.{0} ℤ G) [M.IsTrivial] (q : ℤ) :
    Set.BijOn (TauCeti.TateCohomology.cor M H q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype M) q) p)
      (AddCommGroup.primaryComponent (tateCohomology M q) p) :=
  bijOn_primaryComponent_cor_of_surjOn_res_int hidx M q (surjOn_res_of_isTrivial hidx hres M q)

end ModPToPrimaryBridge

end TateCohomology

namespace Group

section PrimarySwan

attribute [local instance] Subgroup.fintypeOfFinite

/-- **Swan's Theorem (`p`-primary Tate restriction)**: for a `p`-normal finite group `G`, a Sylow
`p`-subgroup `P`, `N = N_G(Z(P))`, and any trivial `G`-module `M : Rep ℤ G`, Tate restriction
induces a bijection between the `p`-primary components of `Ĥ^q(G; M)` and `Ĥ^q(N; M)` in every
integer degree `q : ℤ`. -/
theorem IsPNormal.bijOn_primaryComponent_tateCohomology_res {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [Fintype G] (hG : IsPNormal p G) (P : Sylow p G)
    (M : Rep.{0} ℤ G) [M.IsTrivial] (q : ℤ) :
    let N : Subgroup G := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    Set.BijOn (TauCeti.TateCohomology.res M N q)
      (AddCommGroup.primaryComponent (tateCohomology M q) p)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res N.subtype M) q) p) :=
  TateCohomology.bijOn_primaryComponent_res_of_isIso_groupCohomology_zmod
    (fun hdvd ↦ P.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le P.le_normalizer_center)))
    (hG.isIso_res_normalizer_center_zmod P) M q

/-- **Swan's Theorem (`p`-primary Tate corestriction)**: for a `p`-normal finite group `G`, a
Sylow `p`-subgroup `P`, `N = N_G(Z(P))`, and any trivial `G`-module `M : Rep ℤ G`, Tate
corestriction (transfer) induces a bijection between the `p`-primary components of `Ĥ^q(N; M)`
and `Ĥ^q(G; M)` in every integer degree `q : ℤ`. -/
theorem IsPNormal.bijOn_primaryComponent_tateCohomology_cor {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [Fintype G] (hG : IsPNormal p G) (P : Sylow p G)
    (M : Rep.{0} ℤ G) [M.IsTrivial] (q : ℤ) :
    let N : Subgroup G := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    Set.BijOn (TauCeti.TateCohomology.cor M N q)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res N.subtype M) q) p)
      (AddCommGroup.primaryComponent (tateCohomology M q) p) :=
  TateCohomology.bijOn_primaryComponent_cor_of_isIso_groupCohomology_zmod
    (fun hdvd ↦ P.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le P.le_normalizer_center)))
    (hG.isIso_res_normalizer_center_zmod P) M q

/-- **Swan's Theorem (additive equivalence of `p`-primary Tate cohomology)**: for a `p`-normal
finite group `G`, a Sylow `p`-subgroup `P`, `N = N_G(Z(P))`, and any trivial `G`-module
`M : Rep ℤ G`, restriction induces an additive equivalence between the `p`-primary components of
`Ĥ^q(G; M)` and `Ĥ^q(N; M)` in every integer degree `q : ℤ`. -/
noncomputable def IsPNormal.primaryComponentTateCohomologyEquivNormalizerCenter
    {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] (hG : IsPNormal p G) (P : Sylow p G)
    (M : Rep.{0} ℤ G) [M.IsTrivial] (q : ℤ) :
    let N : Subgroup G := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    AddCommGroup.primaryComponent (tateCohomology M q) p ≃+
      AddCommGroup.primaryComponent (tateCohomology (Rep.res N.subtype M) q) p :=
  let hbij := hG.bijOn_primaryComponent_tateCohomology_res P M q
  { toFun := fun ⟨x, hx⟩ ↦ ⟨TauCeti.TateCohomology.res M _ q x, hbij.mapsTo hx⟩
    invFun := fun ⟨_, hy⟩ ↦ ⟨(hbij.surjOn hy).choose, (hbij.surjOn hy).choose_spec.1⟩
    left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext <|
      hbij.injOn (hbij.surjOn (hbij.mapsTo hx)).choose_spec.1 hx
        (hbij.surjOn (hbij.mapsTo hx)).choose_spec.2
    right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (hbij.surjOn hy).choose_spec.2
    map_add' := fun ⟨x₁, _⟩ ⟨x₂, _⟩ ↦ Subtype.ext (map_add _ x₁ x₂) }

theorem IsPNormal.coe_primaryComponentTateCohomologyEquivNormalizerCenter_apply
    {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] (hG : IsPNormal p G) (P : Sylow p G)
    (M : Rep.{0} ℤ G) [M.IsTrivial] (q : ℤ)
    (x : AddCommGroup.primaryComponent (tateCohomology M q) p) :
    let N : Subgroup G := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup G)).map (P : Subgroup G).subtype : Subgroup G) : Set G)
    (hG.primaryComponentTateCohomologyEquivNormalizerCenter P M q x :
      tateCohomology (Rep.res N.subtype M) q) = TauCeti.TateCohomology.res M N q x := by rfl

end PrimarySwan

end Group

end
