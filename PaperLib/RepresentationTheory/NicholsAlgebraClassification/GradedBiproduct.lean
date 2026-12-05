module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.CoradicalFiltration
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.YetterDrinfeld
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.GradedBialgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Radford Coinvariants, Yetter–Drinfeld Module, and Nichols Algebra Finiteness

standard Lean axioms Radford–Majid biproduct construction on the associated graded bialgebra
`GrH K H D` of a
finite-dimensional Hopf algebra `H` over a field `K`:

- The degree-`0` bialgebra section `ι₀ : K[G(H)] →ₐc[K] GrH K H D` and retraction
  `proj₀ : GrH K H D →ₐc[K] K[G(H)]`.
- The right `K[G(H)]`-coaction `ρR`, coinvariant subalgebra `R = (gr H)^{co K[G(H)]}`, and Radford
  coinvariant projection `P : GrH K H D →ₗ[K] GrH K H D`.
- The degree-`1` coinvariant Yetter–Drinfeld module `V = R ∩ range (π 1)` and left braided
  differential `D_R : R →ₗ[K] V ⊗[K] R`, yielding finiteness of `YDNicholsAlgebra`.

## Main declarations

- `NicholsAlgebra.exists_nontrivial_ydModule_finite_nichols`: if `C₀ < C₀ ∧ C₀` for
  `C₀ = K[G(H)]` inside a finite-dimensional Hopf algebra `H`, then there exists a nontrivial
  `YetterDrinfeldModule K (GroupLike K H) V` with finite-dimensional Nichols algebra.

## Source correspondence

- Radford (*J. Algebra* 92 (1985), 322–347) and Andruskiewitsch–Schneider
  (*Adv. Math.* 139 (1998), 108–150; *MSRI Publ.* 43 (2002), 1–68), supplying the Radford-biproduct
  step for `NicholsAlgebra.andruskiewitsch_schneider_pointed_coradical_eq_top`.
-/

open scoped TensorProduct

namespace NicholsAlgebra

universe u v

private noncomputable def liftG (K : Type u) (H : Type v) [Field K] [Ring H] [HopfAlgebra K H] :
    MonoidAlgebra K (GroupLike K H) →ₐc[K] H :=
  MonoidAlgebra.liftGroupLikeBialgHom

section RadfordBiproduct

variable {K : Type u} {H : Type v} [Field K] [Ring H] [HopfAlgebra K H]
variable {D : FiltrationSplit K H}

private lemma rGr_ιN_local (x : GrH K H D) : GrH.rGr D (GrH.ιN D x) = x := by
  apply GrH.ext; exact congrArg Subtype.val (D.hrN_left x.val)

private lemma map_ιN_injective_local :
    Function.Injective (TensorProduct.map (GrH.ιN D) (GrH.ιN D)) :=
  Function.LeftInverse.injective (g := TensorProduct.map (GrH.rGr D) (GrH.rGr D)) fun t ↦ by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have h : GrH.rGr D ∘ₗ GrH.ιN D = LinearMap.id := LinearMap.ext rGr_ιN_local
    rw [h, TensorProduct.map_id, LinearMap.id_apply]

/-! ### 1. Degree-0 Bialgebra Section `ι₀` and Retraction `proj₀` -/

private lemma liftG_mem_corrFilt_zero (a : MonoidAlgebra K (GroupLike K H)) :
    liftG K H a ∈ corrFilt K H 0 := by
  rw [corrFilt_zero]
  have hrg := TauCeti.GroupLike.range_liftGroupLikeBialgHom_eq_groupLikeSetSpan_toSubmodule K H
  exact hrg ▸ ⟨a, rfl⟩

private noncomputable def ι₀Lin (D : FiltrationSplit K H) :
    MonoidAlgebra K (GroupLike K H) →ₗ[K] GrH K H D where
  toFun a := GrH.ofMem (GrH.corrFilt_le_N D 0 (liftG_mem_corrFilt_zero a))
  map_add' a b := by apply GrH.ext; exact map_add (liftG K H) a b
  map_smul' r a := by apply GrH.ext; exact map_smul (liftG K H) r a

private lemma toH_ι₀Lin (a : MonoidAlgebra K (GroupLike K H)) :
    (ι₀Lin D a).toH = liftG K H a := rfl

private lemma π_zero_ι₀Lin (a : MonoidAlgebra K (GroupLike K H)) :
    GrH.π D 0 (ι₀Lin D a) = ι₀Lin D a :=
  GrH.π_zero_of_mem (liftG_mem_corrFilt_zero a)

private lemma π_pos_ι₀Lin {n : ℕ} (hn : 0 < n) (a : MonoidAlgebra K (GroupLike K H)) :
    GrH.π D n (ι₀Lin D a) = 0 :=
  GrH.π_eq_zero_of_mem_lt (liftG_mem_corrFilt_zero a) hn

private lemma ι₀Lin_single_comul (g : GroupLike K H) :
    GrH.comulGr D (ι₀Lin D (MonoidAlgebra.single g (1 : K))) =
      ι₀Lin D (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K]
        ι₀Lin D (MonoidAlgebra.single g (1 : K)) := by
  have hraw : GrH.rawComul D (ι₀Lin D (MonoidAlgebra.single g (1 : K))) =
      ι₀Lin D (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K]
        ι₀Lin D (MonoidAlgebra.single g (1 : K)) := by
    apply map_ιN_injective_local
    rw [GrH.map_ιN_rawComul, TensorProduct.map_tmul]
    change Coalgebra.comul (R := K) (liftG K H (MonoidAlgebra.single g (1 : K))) =
      liftG K H (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K]
        liftG K H (MonoidAlgebra.single g (1 : K))
    rw [liftG, MonoidAlgebra.liftGroupLikeBialgHom_single, one_smul]
    exact g.isGroupLikeElem_val.comul_eq_tmul_self
  apply GrH.ext_π₂; intro i hi j hj
  rw [GrH.map_π_comulGr hi hj]
  by_cases hij : i + j = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hij
    rw [Nat.zero_add, π_zero_ι₀Lin, hraw]
  · rw [π_pos_ι₀Lin (Nat.pos_of_ne_zero hij), map_zero, map_zero, TensorProduct.map_tmul]
    by_cases hi0 : 0 < i
    · rw [π_pos_ι₀Lin hi0, TensorProduct.zero_tmul]
    · rw [π_pos_ι₀Lin (by omega : 0 < j), TensorProduct.tmul_zero]

private noncomputable def ι₀ (D : FiltrationSplit K H) :
    MonoidAlgebra K (GroupLike K H) →ₐc[K] GrH K H D where
  toLinearMap := ι₀Lin D
  map_one' := by apply GrH.ext; exact map_one (liftG K H)
  map_mul' a b := by
    change ι₀Lin D (a * b) = ι₀Lin D a * ι₀Lin D b
    rw [GrH.π_mul_eq_rawMul_of_zero (liftG_mem_corrFilt_zero a) (liftG_mem_corrFilt_zero b)]
    apply GrH.ext; exact map_mul (liftG K H) a b
  counit_comp := by
    apply LinearMap.ext; intro a
    simp only [LinearMap.comp_apply, GrH.counit_eq, GrH.counitGr_apply, π_zero_ι₀Lin, toH_ι₀Lin]
    exact LinearMap.congr_fun (CoalgHomClass.counit_comp (liftG K H)) a
  map_comp_comul := by
    refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, GrH.comul_eq,
      MonoidAlgebra.comul_single]
    have h1 : Coalgebra.comul (R := K) (1 : K) = (1 : K) ⊗ₜ[K] (1 : K) := rfl
    rw [h1, TensorProduct.map_tmul, TensorProduct.map_tmul]
    change ι₀Lin D (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K]
        ι₀Lin D (MonoidAlgebra.single g (1 : K)) =
      GrH.comulGr D (ι₀Lin D (MonoidAlgebra.single g (1 : K)))
    exact (ι₀Lin_single_comul g).symm

private lemma toLinearMap_ι₀_apply (a : MonoidAlgebra K (GroupLike K H)) :
    (ι₀ D).toLinearMap a = ι₀ D a := rfl

private lemma counit_ι₀ (a : MonoidAlgebra K (GroupLike K H)) :
    Coalgebra.counit (R := K) (ι₀ D a) = Coalgebra.counit (R := K) a :=
  LinearMap.congr_fun (CoalgHomClass.counit_comp (ι₀ D)) a

private lemma comul_ι₀ (a : MonoidAlgebra K (GroupLike K H)) :
    TensorProduct.map (ι₀ D).toLinearMap (ι₀ D).toLinearMap (Coalgebra.comul (R := K) a) =
      Coalgebra.comul (R := K) (ι₀ D a) :=
  LinearMap.congr_fun (CoalgHomClass.map_comp_comul (ι₀ D)) a

private lemma toH_ι₀ (a : MonoidAlgebra K (GroupLike K H)) : (ι₀ D a).toH = liftG K H a := rfl

private lemma π_zero_ι₀ (a : MonoidAlgebra K (GroupLike K H)) :
    GrH.π D 0 (ι₀ D a) = ι₀ D a := π_zero_ι₀Lin a

private lemma π_pos_ι₀ {n : ℕ} (hn : 0 < n) (a : MonoidAlgebra K (GroupLike K H)) :
    GrH.π D n (ι₀ D a) = 0 := π_pos_ι₀Lin hn a

private lemma ι₀_injective : Function.Injective (ι₀ D) := fun _ _ h ↦
  TauCeti.GroupLike.liftGroupLikeBialgHom_injective K H (congrArg GrH.toH h)

private lemma mem_range_ι₀_of_mem_zero {x : GrH K H D} (hx : x.toH ∈ corrFilt K H 0) :
    ∃ a : MonoidAlgebra K (GroupLike K H), ι₀ D a = x := by
  have hrg := TauCeti.GroupLike.range_liftGroupLikeBialgHom_eq_groupLikeSetSpan_toSubmodule K H
  have hx' : x.toH ∈ LinearMap.range
      (MonoidAlgebra.liftGroupLikeBialgHom (R := K) (A := H) :
        MonoidAlgebra K (GroupLike K H) →ₗ[K] H) :=
    hrg.symm ▸ (corrFilt_zero (K := K) (H := H) ▸ hx)
  rcases hx' with ⟨a, ha⟩
  exact ⟨a, GrH.ext ha⟩

private noncomputable def e₀ (D : FiltrationSplit K H) :
    MonoidAlgebra K (GroupLike K H) ≃ₗ[K] LinearMap.range (GrH.π D 0) :=
  LinearEquiv.ofBijective
    ((ι₀ D).toLinearMap.codRestrict (LinearMap.range (GrH.π D 0)) fun a ↦ ⟨ι₀ D a, π_zero_ι₀ a⟩)
    ⟨fun a b h ↦ ι₀_injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ by
      obtain ⟨a, ha⟩ := mem_range_ι₀_of_mem_zero (hx ▸ GrH.π_mem 0 x)
      exact ⟨a, Subtype.ext ha⟩⟩

private noncomputable def proj₀Lin (D : FiltrationSplit K H) :
    GrH K H D →ₗ[K] MonoidAlgebra K (GroupLike K H) :=
  (e₀ D).symm.toLinearMap ∘ₗ
    (GrH.π D 0).codRestrict (LinearMap.range (GrH.π D 0)) fun x ↦ ⟨x, rfl⟩

private lemma ι₀_proj₀Lin (x : GrH K H D) : ι₀ D (proj₀Lin D x) = GrH.π D 0 x := by
  have h := congrArg Subtype.val ((e₀ D).apply_symm_apply ⟨GrH.π D 0 x, x, rfl⟩)
  exact h

private lemma proj₀Lin_ι₀ (a : MonoidAlgebra K (GroupLike K H)) : proj₀Lin D (ι₀ D a) = a :=
  ι₀_injective (by rw [ι₀_proj₀Lin, π_zero_ι₀])

private lemma proj₀Lin_π_zero (x : GrH K H D) : proj₀Lin D (GrH.π D 0 x) = proj₀Lin D x :=
  ι₀_injective (by rw [ι₀_proj₀Lin, ι₀_proj₀Lin, GrH.π_π_self])

private lemma proj₀Lin_π_pos {n : ℕ} (hn : 0 < n) (x : GrH K H D) :
    proj₀Lin D (GrH.π D n x) = 0 :=
  ι₀_injective (by rw [ι₀_proj₀Lin, map_zero, GrH.π_π_ne hn.ne])

private lemma map_ι₀_injective :
    Function.Injective (TensorProduct.map (ι₀ D).toLinearMap (ι₀ D).toLinearMap) :=
  Function.LeftInverse.injective (g := TensorProduct.map (proj₀Lin D) (proj₀Lin D)) fun t ↦ by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have h : proj₀Lin D ∘ₗ (ι₀ D).toLinearMap = LinearMap.id := LinearMap.ext proj₀Lin_ι₀
    rw [h, TensorProduct.map_id, LinearMap.id_apply]

private lemma lTensor_ι₀_injective :
    Function.Injective ((ι₀ D).toLinearMap.lTensor (GrH K H D)) :=
  Function.LeftInverse.injective (g := (proj₀Lin D).lTensor (GrH K H D)) fun t ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have h : proj₀Lin D ∘ₗ (ι₀ D).toLinearMap = LinearMap.id := LinearMap.ext proj₀Lin_ι₀
    rw [h, LinearMap.lTensor_id, LinearMap.id_apply]

private lemma map_π_zero_comulGr (x : GrH K H D) :
    TensorProduct.map (GrH.π D 0) (GrH.π D 0) (GrH.comulGr D x) =
      GrH.comulGr D (GrH.π D 0 x) := by
  apply GrH.ext_π₂; intro i hi j hj
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, GrH.map_π_comulGr hi hj]
  by_cases hij : i + j = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hij
    rw [GrH.π_comp_π_self, GrH.map_π_comulGr hi hj, Nat.zero_add, GrH.π_π_self]
  · rw [GrH.π_π_ne hij, map_zero, map_zero]
    by_cases hi0 : i ≠ 0
    · rw [GrH.π_comp_π_ne hi0, TensorProduct.map_zero_left, LinearMap.zero_apply]
    · rw [GrH.π_comp_π_ne (by omega : j ≠ 0), TensorProduct.map_zero_right, LinearMap.zero_apply]

private noncomputable def proj₀ (D : FiltrationSplit K H) :
    GrH K H D →ₐc[K] MonoidAlgebra K (GroupLike K H) where
  toLinearMap := proj₀Lin D
  map_one' := ι₀_injective (D := D) (by
    change ι₀ D (proj₀Lin D 1) = ι₀ D 1
    rw [ι₀_proj₀Lin, GrH.π_zero_one, map_one])
  map_mul' x y := ι₀_injective (D := D) (by
    change ι₀ D (proj₀Lin D (x * y)) = ι₀ D (proj₀Lin D x * proj₀Lin D y)
    rw [ι₀_proj₀Lin, map_mul (ι₀ D), ι₀_proj₀Lin, ι₀_proj₀Lin, GrH.π_zero_mul_eq])
  counit_comp := by
    ext x
    simp only [LinearMap.comp_apply]
    have h1 := counit_ι₀ (D := D) (proj₀Lin D x)
    rw [ι₀_proj₀Lin] at h1
    rw [← h1]
    simp only [GrH.counit_eq, GrH.counitGr_π_zero]
  map_comp_comul := by
    ext x
    apply map_ι₀_injective (D := D)
    simp only [LinearMap.comp_apply]
    have hL : TensorProduct.map (ι₀ D).toLinearMap (ι₀ D).toLinearMap
        (TensorProduct.map (proj₀Lin D) (proj₀Lin D) (Coalgebra.comul (R := K) x)) =
      TensorProduct.map (GrH.π D 0) (GrH.π D 0) (GrH.comulGr D x) := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      have h : (ι₀ D).toLinearMap ∘ₗ proj₀Lin D = GrH.π D 0 := LinearMap.ext ι₀_proj₀Lin
      rw [h]; rfl
    have hR : TensorProduct.map (ι₀ D).toLinearMap (ι₀ D).toLinearMap
        (Coalgebra.comul (R := K) (proj₀Lin D x)) =
      GrH.comulGr D (GrH.π D 0 x) := by
      have hc := comul_ι₀ (D := D) (proj₀Lin D x)
      rw [ι₀_proj₀Lin] at hc
      exact hc
    rw [hL, hR, map_π_zero_comulGr]

private lemma toLinearMap_proj₀_apply (x : GrH K H D) :
    (proj₀ D).toLinearMap x = proj₀ D x := rfl

private lemma counit_proj₀ (x : GrH K H D) :
    Coalgebra.counit (R := K) (proj₀ D x) = Coalgebra.counit (R := K) x :=
  LinearMap.congr_fun (CoalgHomClass.counit_comp (proj₀ D)) x

private lemma counit_comp_proj₀ :
    Coalgebra.counit (R := K) ∘ₗ (proj₀ D).toLinearMap = Coalgebra.counit (R := K) :=
  LinearMap.ext counit_proj₀

private lemma comul_proj₀ (x : GrH K H D) :
    TensorProduct.map (proj₀ D).toLinearMap (proj₀ D).toLinearMap (Coalgebra.comul (R := K) x) =
      Coalgebra.comul (R := K) (proj₀ D x) :=
  LinearMap.congr_fun (CoalgHomClass.map_comp_comul (proj₀ D)) x

private lemma ι₀_proj₀ (x : GrH K H D) : ι₀ D (proj₀ D x) = GrH.π D 0 x := ι₀_proj₀Lin x

private lemma proj₀_ι₀ (a : MonoidAlgebra K (GroupLike K H)) : proj₀ D (ι₀ D a) = a := proj₀Lin_ι₀ a

private lemma proj₀_π_zero (x : GrH K H D) : proj₀ D (GrH.π D 0 x) = proj₀ D x := proj₀Lin_π_zero x

private lemma proj₀_π_pos {n : ℕ} (hn : 0 < n) (x : GrH K H D) :
    proj₀ D (GrH.π D n x) = 0 := proj₀Lin_π_pos hn x

private noncomputable def uG (D : FiltrationSplit K H) (g : GroupLike K H) : GrH K H D :=
  ι₀ D (MonoidAlgebra.single g (1 : K))

private lemma uG_one : uG D 1 = 1 := by
  rw [uG, ← MonoidAlgebra.one_def, map_one]

private lemma uG_mul (g h : GroupLike K H) : uG D g * uG D h = uG D (g * h) := by
  rw [uG, uG, uG, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]

private lemma uG_mul_inv (g : GroupLike K H) : uG D g * uG D g⁻¹ = 1 := by
  rw [uG_mul, mul_inv_cancel, uG_one]

private lemma uG_inv_mul (g : GroupLike K H) : uG D g⁻¹ * uG D g = 1 := by
  rw [uG_mul, inv_mul_cancel, uG_one]

private lemma π_zero_uG (g : GroupLike K H) : GrH.π D 0 (uG D g) = uG D g := π_zero_ι₀ _

private lemma comul_uG (g : GroupLike K H) :
    Coalgebra.comul (R := K) (uG D g) = uG D g ⊗ₜ[K] uG D g :=
  ι₀Lin_single_comul g

/-! ### 2. Right Coaction `ρR`, Coinvariant Subalgebra `R`, and Radford Projection `P` -/

private noncomputable def ρR (D : FiltrationSplit K H) :
    GrH K H D →ₐ[K] GrH K H D ⊗[K] MonoidAlgebra K (GroupLike K H) :=
  (Algebra.TensorProduct.map (AlgHom.id K (GrH K H D)) (proj₀ D).toAlgHom).comp
    (Bialgebra.comulAlgHom K (GrH K H D))

private lemma ρR_toLinearMap (D : FiltrationSplit K H) :
    (ρR D).toLinearMap =
      (proj₀ D).toLinearMap.lTensor (GrH K H D) ∘ₗ Coalgebra.comul (R := K) := by
  ext x; rfl

private lemma ρR_uG (g : GroupLike K H) :
    ρR D (uG D g) = uG D g ⊗ₜ[K] MonoidAlgebra.single g (1 : K) := by
  change (proj₀ D).toLinearMap.lTensor (GrH K H D) (Coalgebra.comul (R := K) (uG D g)) = _
  rw [comul_uG, LinearMap.lTensor_tmul, toLinearMap_proj₀_apply, uG, proj₀_ι₀]

@[instance_reducible]
private noncomputable def comoduleRight (D : FiltrationSplit K H) :
    TauCeti.Comodule K (MonoidAlgebra K (GroupLike K H)) (GrH K H D) where
  coact := (ρR D).toLinearMap
  coassoc := by
    rw [ρR_toLinearMap]
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hL : ∀ t : GrH K H D ⊗[K] GrH K H D,
        TensorProduct.assoc K (GrH K H D) (MonoidAlgebra K (GroupLike K H))
            (MonoidAlgebra K (GroupLike K H))
            (((proj₀ D).toLinearMap.lTensor (GrH K H D) ∘ₗ Coalgebra.comul).rTensor
              (MonoidAlgebra K (GroupLike K H))
              ((proj₀ D).toLinearMap.lTensor (GrH K H D) t)) =
          TensorProduct.map LinearMap.id
              (TensorProduct.map (proj₀ D).toLinearMap (proj₀ D).toLinearMap)
              (TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
                ((Coalgebra.comul (R := K)).rTensor (GrH K H D) t)) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        generalize Coalgebra.comul (R := K) u = s
        induction s using TensorProduct.inductionOn with
        | tmul p q => simp
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hR : ∀ t : GrH K H D ⊗[K] GrH K H D,
        (Coalgebra.comul (R := K)).lTensor (GrH K H D)
            ((proj₀ D).toLinearMap.lTensor (GrH K H D) t) =
          TensorProduct.map LinearMap.id
              (TensorProduct.map (proj₀ D).toLinearMap (proj₀ D).toLinearMap)
              ((Coalgebra.comul (R := K)).lTensor (GrH K H D) t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          toLinearMap_proj₀_apply]
        congr 1
        exact (comul_proj₀ v).symm
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hL, hR, Coalgebra.coassoc_apply]
  lTensor_counit_comp_coact := by
    rw [ρR_toLinearMap, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, counit_comp_proj₀]
    exact Coalgebra.lTensor_counit_comp_comul

private lemma map_id_π_zero_comul_π (n : ℕ) (x : GrH K H D) :
    TensorProduct.map LinearMap.id (GrH.π D 0) (GrH.comulGr D (GrH.π D n x)) =
      TensorProduct.map (GrH.π D n) (GrH.π D 0) (GrH.comulGr D x) := by
  apply GrH.ext_π₂; intro i hi j hj
  conv_lhs => rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  conv_rhs => rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  by_cases hj0 : j = 0
  · subst hj0
    rw [GrH.π_comp_π_self, GrH.map_π_comulGr hi hj, Nat.add_zero]
    by_cases hin : i = n
    · subst hin
      rw [GrH.π_comp_π_self, GrH.map_π_comulGr hi hj, Nat.add_zero, GrH.π_π_self]
    · rw [GrH.π_π_ne hin, map_zero, map_zero, GrH.π_comp_π_ne hin, TensorProduct.map_zero_left,
        LinearMap.zero_apply]
  · rw [GrH.π_comp_π_ne hj0, TensorProduct.map_zero_right, LinearMap.zero_apply,
      TensorProduct.map_zero_right, LinearMap.zero_apply]

private lemma rTensor_π_ρR (n : ℕ) (x : GrH K H D) :
    (GrH.π D n).rTensor (MonoidAlgebra K (GroupLike K H)) (ρR D x) = ρR D (GrH.π D n x) := by
  apply lTensor_ι₀_injective
  have h1 : ∀ t : GrH K H D ⊗[K] MonoidAlgebra K (GroupLike K H),
      (ι₀ D).toLinearMap.lTensor (GrH K H D)
          ((GrH.π D n).rTensor (MonoidAlgebra K (GroupLike K H)) t) =
        TensorProduct.map (GrH.π D n) (ι₀ D).toLinearMap t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h2 : ∀ y : GrH K H D,
      (ι₀ D).toLinearMap.lTensor (GrH K H D) (ρR D y) =
        TensorProduct.map LinearMap.id (GrH.π D 0) (GrH.comulGr D y) := fun y ↦ by
    change ((ι₀ D).toLinearMap.lTensor (GrH K H D) ∘ₗ
        (proj₀ D).toLinearMap.lTensor (GrH K H D)) (GrH.comulGr D y) = _
    rw [← LinearMap.lTensor_comp]
    have h : (ι₀ D).toLinearMap ∘ₗ (proj₀ D).toLinearMap = GrH.π D 0 := LinearMap.ext ι₀_proj₀
    rw [h]; rfl
  have h3 : TensorProduct.map (GrH.π D n) (ι₀ D).toLinearMap (ρR D x) =
      TensorProduct.map (GrH.π D n) (GrH.π D 0) (GrH.comulGr D x) := by
    change (TensorProduct.map (GrH.π D n) (ι₀ D).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (proj₀ D).toLinearMap) (GrH.comulGr D x) = _
    rw [← TensorProduct.map_comp, LinearMap.comp_id]
    have h : (ι₀ D).toLinearMap ∘ₗ (proj₀ D).toLinearMap = GrH.π D 0 := LinearMap.ext ι₀_proj₀
    rw [h]
  rw [h1, h3, h2, map_id_π_zero_comul_π]

private noncomputable def R (D : FiltrationSplit K H) : Subalgebra K (GrH K H D) where
  carrier := {a : GrH K H D | ρR D a = a ⊗ₜ[K] 1}
  mul_mem' {a b} ha hb := by
    change ρR D (a * b) = (a * b) ⊗ₜ[K] 1
    rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := map_one (ρR D)
  add_mem' {a b} ha hb := by
    change ρR D (a + b) = (a + b) ⊗ₜ[K] 1
    rw [map_add, ha, hb, TensorProduct.add_tmul]
  zero_mem' := by change ρR D 0 = 0 ⊗ₜ[K] 1; simp
  algebraMap_mem' r := by
    change ρR D (algebraMap K (GrH K H D) r) = algebraMap K (GrH K H D) r ⊗ₜ[K] 1
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']

private lemma mem_R_iff (a : GrH K H D) : a ∈ R D ↔ ρR D a = a ⊗ₜ[K] 1 := Iff.rfl

private noncomputable def P (D : FiltrationSplit K H) : GrH K H D →ₗ[K] GrH K H D :=
  LinearMap.mul' K (GrH K H D) ∘ₗ
    ((ι₀ D).toLinearMap ∘ₗ HopfAlgebra.antipode K).lTensor (GrH K H D) ∘ₗ (ρR D).toLinearMap

private lemma P_of_weight {g : GroupLike K H} {y : GrH K H D}
    (hy : ρR D y = y ⊗ₜ[K] MonoidAlgebra.single g (1 : K)) :
    P D y = y * uG D g⁻¹ := by
  simp only [P, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hy, LinearMap.lTensor_tmul,
    MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, toLinearMap_ι₀_apply,
    LinearMap.mul'_apply, uG]

private lemma P_of_mem_R {a : GrH K H D} (ha : a ∈ R D) : P D a = a := by
  have ha' : ρR D a = a ⊗ₜ[K] MonoidAlgebra.single (1 : GroupLike K H) (1 : K) := by
    rw [← MonoidAlgebra.one_def]; exact ha
  rw [P_of_weight ha', inv_one, uG_one, mul_one]

private lemma P_mem_R (x : GrH K H D) : P D x ∈ R D := by
  let _ := comoduleRight D
  rw [← TauCeti.Comodule.weightDecomposition_sum (R := K) (G := GroupLike K H) x, Finsupp.sum,
    map_sum]
  refine Subalgebra.sum_mem (R D) fun g _ ↦ ?_
  rw [TauCeti.Comodule.weightDecomposition_apply]
  have hg : ρR D (TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) g x) =
      TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) g x ⊗ₜ[K]
        MonoidAlgebra.single g (1 : K) :=
    (TauCeti.Comodule.mem_weightSpace (R := K) (G := GroupLike K H)).mp
      (TauCeti.Comodule.weightProj_mem_weightSpace g x)
  rw [P_of_weight hg, mem_R_iff, map_mul, hg, ρR_uG, Algebra.TensorProduct.tmul_mul_tmul,
    MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def]

private lemma π_mul_zero_elem (n : ℕ) (x : GrH K H D) {y : GrH K H D}
    (hy : GrH.π D 0 y = y) : GrH.π D n (x * y) = GrH.π D n x * y := by
  conv_lhs => rw [← GrH.sum_π_apply x, ← hy]
  rw [Finset.sum_mul, map_sum]
  by_cases hn : n ≤ D.N
  · rw [Finset.sum_eq_single n]
    · rw [GrH.π_mul_π, Nat.add_zero, GrH.π_π_self]
      conv_rhs => rw [← hy, GrH.π_mul_π, Nat.add_zero]
    · intro m _ hmn
      rw [GrH.π_mul_π, Nat.add_zero, GrH.π_π_ne hmn.symm]
    · intro hn'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hn'
  · rw [GrH.π_eq_zero_of_gt (by omega)]
    simp

private lemma P_π (n : ℕ) (x : GrH K H D) : P D (GrH.π D n x) = GrH.π D n (P D x) := by
  let _ := comoduleRight D
  conv_lhs => rw [← TauCeti.Comodule.weightDecomposition_sum (R := K) (G := GroupLike K H) x]
  conv_rhs => rw [← TauCeti.Comodule.weightDecomposition_sum (R := K) (G := GroupLike K H) x]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [TauCeti.Comodule.weightDecomposition_apply]
  set y := TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) g x
  have hy : ρR D y = y ⊗ₜ[K] MonoidAlgebra.single g (1 : K) :=
    (TauCeti.Comodule.mem_weightSpace (R := K) (G := GroupLike K H)).mp
      (TauCeti.Comodule.weightProj_mem_weightSpace g x)
  have hπy : ρR D (GrH.π D n y) = GrH.π D n y ⊗ₜ[K] MonoidAlgebra.single g (1 : K) := by
    rw [← rTensor_π_ρR, hy, LinearMap.rTensor_tmul]
  rw [P_of_weight hπy, P_of_weight hy, π_mul_zero_elem n y (π_zero_uG g⁻¹)]

private lemma P_mul_π_zero {a : GrH K H D} (ha : a ∈ R D) (y : GrH K H D) :
    P D (a * GrH.π D 0 y) = GrH.counitGr D y • a := by
  have hι : ∀ c : MonoidAlgebra K (GroupLike K H),
      P D (a * ι₀ D c) = Coalgebra.counit (R := K) c • a := by
    have heq : P D ∘ₗ LinearMap.mulLeft K a ∘ₗ (ι₀ D).toLinearMap =
        (Coalgebra.counit (R := K)).smulRight a := by
      refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, toLinearMap_ι₀_apply,
        LinearMap.mulLeft_apply, LinearMap.smulRight_apply, MonoidAlgebra.counit_single,
        Bialgebra.counit_one, one_smul]
      change P D (a * uG D g) = a
      have hwg : ρR D (a * uG D g) = (a * uG D g) ⊗ₜ[K] MonoidAlgebra.single g (1 : K) := by
        rw [map_mul, ha, ρR_uG, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [P_of_weight hwg, mul_assoc, uG_mul_inv, mul_one]
    intro c; exact LinearMap.congr_fun heq c
  rw [← ι₀_proj₀ y, hι (proj₀ D y), counit_proj₀, GrH.counit_eq]

private lemma P_uG_mul (g : GroupLike K H) (x : GrH K H D) :
    P D (uG D g * x) = uG D g * P D x * uG D g⁻¹ := by
  let _ := comoduleRight D
  conv_lhs => rw [← TauCeti.Comodule.weightDecomposition_sum (R := K) (G := GroupLike K H) x]
  conv_rhs => rw [← TauCeti.Comodule.weightDecomposition_sum (R := K) (G := GroupLike K H) x]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [TauCeti.Comodule.weightDecomposition_apply]
  set y := TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) h x
  have hy : ρR D y = y ⊗ₜ[K] MonoidAlgebra.single h (1 : K) :=
    (TauCeti.Comodule.mem_weightSpace (R := K) (G := GroupLike K H)).mp
      (TauCeti.Comodule.weightProj_mem_weightSpace h x)
  have hgy : ρR D (uG D g * y) = (uG D g * y) ⊗ₜ[K] MonoidAlgebra.single (g * h) (1 : K) := by
    rw [map_mul, ρR_uG, hy, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
      one_mul]
  rw [P_of_weight hgy, P_of_weight hy, mul_inv_rev, ← uG_mul]
  simp only [mul_assoc]

private lemma lTensor_P_comul_of_mem_R {a : GrH K H D} (ha : a ∈ R D) :
    (P D).lTensor (GrH K H D) (Coalgebra.comul (R := K) a) = Coalgebra.comul (R := K) a := by
  let f : GrH K H D ⊗[K] (GrH K H D ⊗[K] MonoidAlgebra K (GroupLike K H)) →ₗ[K]
      GrH K H D ⊗[K] GrH K H D :=
    (LinearMap.mul' K (GrH K H D) ∘ₗ
      ((ι₀ D).toLinearMap ∘ₗ HopfAlgebra.antipode K).lTensor (GrH K H D)).lTensor (GrH K H D)
  have hL : f ((ρR D).toLinearMap.lTensor (GrH K H D) (Coalgebra.comul (R := K) a)) =
      (P D).lTensor (GrH K H D) (Coalgebra.comul (R := K) a) := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl
  have hco : (ρR D).toLinearMap.lTensor (GrH K H D) (Coalgebra.comul (R := K) a) =
      TensorProduct.assoc K (GrH K H D) (GrH K H D) (MonoidAlgebra K (GroupLike K H))
        ((Coalgebra.comul (R := K)).rTensor (MonoidAlgebra K (GroupLike K H)) (ρR D a)) := by
    have h1 : ∀ t : GrH K H D ⊗[K] GrH K H D,
        (ρR D).toLinearMap.lTensor (GrH K H D) t =
          TensorProduct.map LinearMap.id ((proj₀ D).toLinearMap.lTensor (GrH K H D))
            ((Coalgebra.comul (R := K)).lTensor (GrH K H D) t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    have h2 : ∀ t : GrH K H D ⊗[K] GrH K H D,
        TensorProduct.map LinearMap.id ((proj₀ D).toLinearMap.lTensor (GrH K H D))
            (TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
              ((Coalgebra.comul (R := K)).rTensor (GrH K H D) t)) =
          TensorProduct.assoc K (GrH K H D) (GrH K H D) (MonoidAlgebra K (GroupLike K H))
            ((Coalgebra.comul (R := K)).rTensor (MonoidAlgebra K (GroupLike K H))
              ((proj₀ D).toLinearMap.lTensor (GrH K H D) t)) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
        generalize Coalgebra.comul (R := K) u = s
        induction s using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [h1, ← Coalgebra.coassoc_apply, h2]; rfl
  rw [← hL, hco, ha, LinearMap.rTensor_tmul]
  generalize Coalgebra.comul (R := K) a = s
  induction s using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [f, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      HopfAlgebra.antipode_one, toLinearMap_ι₀_apply, map_one, LinearMap.mul'_apply, mul_one]
  | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]

/-! ### 3. Degree-1 Coinvariant Yetter–Drinfeld Module `V` and Braided Differential `D_R` -/

private noncomputable def V (D : FiltrationSplit K H) : Submodule K (GrH K H D) :=
  (R D).toSubmodule ⊓ LinearMap.range (GrH.π D 1)

private lemma mem_V_iff (x : GrH K H D) : x ∈ V D ↔ x ∈ R D ∧ GrH.π D 1 x = x := by
  constructor
  · rintro ⟨hR, ⟨y, rfl⟩⟩
    exact ⟨hR, GrH.π_π_self 1 y⟩
  · rintro ⟨hR, h1⟩
    exact ⟨hR, ⟨x, h1⟩⟩

private lemma nontrivial_V_of_lt
    (hstep : (baseCoalg K H).toSubmodule <
      coalgebraWedge (baseCoalg K H).toSubmodule (baseCoalg K H).toSubmodule) :
    Nontrivial (V D) := by
  have hlt : corrFilt K H 0 < corrFilt K H 1 := by
    rw [corrFilt_zero, corrFilt_one]
    exact hstep
  obtain ⟨y, hy1, hy0⟩ := IsConcreteLE.exists_of_lt hlt
  let x : GrH K H D := GrH.ofMem (GrH.corrFilt_le_N D 1 hy1)
  have hx1_ne : GrH.π D 1 x ≠ 0 := by
    intro h0
    have hsum : x = GrH.π D 0 x + GrH.π D 1 x := by
      conv_lhs => rw [← GrH.sum_π_apply x]
      rw [Finset.sum_eq_add 0 1 (by decide)
        (fun n _ hn ↦ GrH.π_eq_zero_of_mem_lt (D := D) (m := 1) (x := x) hy1 (by omega))
        (fun h0' ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0')
        (fun h1' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le D.hN_ge_one)) h1')]
    rw [h0, add_zero] at hsum
    have hy0' : y ∈ corrFilt K H 0 := by
      change x.toH ∈ corrFilt K H 0
      rw [hsum]
      exact GrH.π_mem 0 x
    exact hy0 hy0'
  let _ := comoduleRight D
  have hex : ∃ g : GroupLike K H,
      TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) g (GrH.π D 1 x) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : GrH.π D 1 x = 0 := by
      rw [← TauCeti.Comodule.weightDecomposition_sum (R := K) (G := GroupLike K H) (GrH.π D 1 x),
        Finsupp.sum]
      exact Finset.sum_eq_zero fun g _ ↦ by
        rw [TauCeti.Comodule.weightDecomposition_apply]; exact hall g
    exact hx1_ne hz
  obtain ⟨g, hg⟩ := hex
  set z := TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) g (GrH.π D 1 x)
  have hz_wt : ρR D z = z ⊗ₜ[K] MonoidAlgebra.single g (1 : K) :=
    (TauCeti.Comodule.mem_weightSpace (R := K) (G := GroupLike K H)).mp
      (TauCeti.Comodule.weightProj_mem_weightSpace g (GrH.π D 1 x))
  have hz_deg : GrH.π D 1 z = z := by
    have hcomm : ∀ u : GrH K H D,
        GrH.π D 1 (TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) g u) =
          TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) g (GrH.π D 1 u) := fun u ↦ by
      rw [TauCeti.Comodule.weightProj_apply, TauCeti.Comodule.weightProj_apply]
      change GrH.π D 1 (LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff K _ g) (ρR D u)) =
        LinearMap.tensorComponent (TauCeti.Comodule.monoidCoeff K _ g) (ρR D (GrH.π D 1 u))
      rw [← rTensor_π_ρR]
      generalize ρR D u = t
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp [LinearMap.tensorComponent_tmul]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    change GrH.π D 1 (TauCeti.Comodule.weightProj K (GroupLike K H) (GrH K H D) g (GrH.π D 1 x)) = _
    rw [hcomm, GrH.π_π_self]
  have hv_mem : P D z ∈ V D := (mem_V_iff _).mpr ⟨P_mem_R z, by rw [← P_π, hz_deg]⟩
  have hv_ne : P D z ≠ 0 := by
    intro h0
    have h1 : P D z * uG D g = z := by rw [P_of_weight hz_wt, mul_assoc, uG_inv_mul, mul_one]
    rw [h0, zero_mul] at h1
    exact hg h1.symm
  exact ⟨⟨⟨P D z, hv_mem⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩

private noncomputable def qV (D : FiltrationSplit K H) : GrH K H D →ₗ[K] V D :=
  (P D ∘ₗ GrH.π D 1).codRestrict (V D) fun x ↦
    (mem_V_iff _).mpr ⟨P_mem_R _, by
      simp only [LinearMap.comp_apply, ← P_π, GrH.π_π_self]⟩

private lemma subtype_qV (x : GrH K H D) : ((qV D x : V D) : GrH K H D) = P D (GrH.π D 1 x) := rfl

private lemma qV_subtype (v : V D) : qV D (v : GrH K H D) = v := by
  apply Subtype.ext
  rw [subtype_qV, ((mem_V_iff v.1).mp v.2).2, P_of_mem_R ((mem_V_iff v.1).mp v.2).1]

private lemma rTensor_subtype_V_injective {M : Type*} [AddCommGroup M] [Module K M] :
    Function.Injective ((V D).subtype.rTensor M) :=
  Function.LeftInverse.injective (g := (qV D).rTensor M) fun t ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have h : qV D ∘ₗ (V D).subtype = LinearMap.id := LinearMap.ext qV_subtype
    rw [h, LinearMap.rTensor_id, LinearMap.id_apply]

/-! #### Left `K[G(H)]`-module structure on `V D` -/

private lemma conj_mem_V (g : GroupLike K H) {x : GrH K H D} (hx : x ∈ V D) :
    uG D g * x * uG D g⁻¹ ∈ V D := by
  rcases (mem_V_iff x).mp hx with ⟨hR, h1⟩
  refine (mem_V_iff _).mpr ⟨?_, ?_⟩
  · rw [mem_R_iff, map_mul, map_mul, ρR_uG, hR, ρR_uG, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, MonoidAlgebra.single_mul_single, mul_inv_cancel,
      one_mul, ← MonoidAlgebra.one_def]
  · rw [GrH.π_mul_eq_self_of_zero_right (GrH.π_mul_eq_self_of_zero_left (π_zero_uG g) h1)
      (π_zero_uG g⁻¹)]

private noncomputable def actMonoidHom (D : FiltrationSplit K H) :
    GroupLike K H →* Module.End K (V D) where
  toFun g :=
    { toFun := fun v ↦ ⟨uG D g * v.1 * uG D g⁻¹, conj_mem_V g v.2⟩
      map_add' := fun v w ↦ Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun r v ↦ Subtype.ext (by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]) }
  map_one' := by
    ext v; change uG D 1 * v.1 * uG D 1⁻¹ = v.1
    rw [inv_one, uG_one, one_mul, mul_one]
  map_mul' g h := by
    ext v
    change uG D (g * h) * v.1 * uG D (g * h)⁻¹ =
      uG D g * (uG D h * v.1 * uG D h⁻¹) * uG D g⁻¹
    rw [mul_inv_rev, ← uG_mul, ← uG_mul]; simp only [mul_assoc]

private noncomputable def actAlgHom (D : FiltrationSplit K H) :
    MonoidAlgebra K (GroupLike K H) →ₐ[K] Module.End K (V D) :=
  MonoidAlgebra.lift K (Module.End K (V D)) (GroupLike K H) (actMonoidHom D)

@[instance_reducible]
private noncomputable def moduleV (D : FiltrationSplit K H) :
    Module (MonoidAlgebra K (GroupLike K H)) (V D) :=
  Module.compHom (V D) (actAlgHom D).toRingHom

private lemma isScalarTowerV (D : FiltrationSplit K H) :
    let _ := moduleV D
    IsScalarTower K (MonoidAlgebra K (GroupLike K H)) (V D) := by
  let _ := moduleV D
  refine ⟨fun r a v ↦ ?_⟩
  change actAlgHom D (r • a) v = r • actAlgHom D a v
  rw [map_smul, LinearMap.smul_apply]

private lemma single_smul_V (g : GroupLike K H) (v : V D) :
    let _ := moduleV D
    ((MonoidAlgebra.single g (1 : K) • v : V D) : GrH K H D) = uG D g * v.1 * uG D g⁻¹ := by
  let _ := moduleV D
  change (actAlgHom D (MonoidAlgebra.single g (1 : K)) v : GrH K H D) = _
  rw [actAlgHom, MonoidAlgebra.lift_single, one_smul]
  rfl

/-! #### Right `K[G(H)]`-comodule structure and Yetter–Drinfeld compatibility on `V D` -/

private noncomputable def ρL (D : FiltrationSplit K H) :
    GrH K H D →ₗ[K] GrH K H D ⊗[K] MonoidAlgebra K (GroupLike K H) :=
  (TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
    (proj₀ D).toLinearMap.rTensor (GrH K H D) ∘ₗ Coalgebra.comul (R := K)

private lemma ρL_uG (g : GroupLike K H) :
    ρL D (uG D g) = uG D g ⊗ₜ[K] MonoidAlgebra.single g (1 : K) := by
  simp only [ρL, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [comul_uG, LinearMap.rTensor_tmul, toLinearMap_proj₀_apply, uG, proj₀_ι₀,
    TensorProduct.comm_tmul]

private lemma ρL_mul (x y : GrH K H D) : ρL D (x * y) = ρL D x * ρL D y := by
  have hcomm : ∀ s t : GrH K H D ⊗[K] GrH K H D,
      ((TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
          (proj₀ D).toLinearMap.rTensor (GrH K H D)) (s * t) =
        ((TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
            (proj₀ D).toLinearMap.rTensor (GrH K H D)) s *
          ((TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
              (proj₀ D).toLinearMap.rTensor (GrH K H D)) t := fun s t ↦ by
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      induction t using TensorProduct.inductionOn with
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, toLinearMap_proj₀_apply, map_mul, LinearEquiv.coe_coe,
          TensorProduct.comm_tmul]
      | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  simp only [ρL, LinearMap.comp_apply, Bialgebra.comul_mul]
  exact hcomm (Coalgebra.comul (R := K) x) (Coalgebra.comul (R := K) y)

private lemma rTensor_P_π1_ρL {v : GrH K H D} (hv : v ∈ V D) :
    (P D ∘ₗ GrH.π D 1).rTensor (MonoidAlgebra K (GroupLike K H)) (ρL D v) = ρL D v := by
  rcases (mem_V_iff v).mp hv with ⟨hR, h1⟩
  have hπ : (GrH.π D 1).rTensor (MonoidAlgebra K (GroupLike K H)) (ρL D v) = ρL D v := by
    have hstep : ∀ s : GrH K H D ⊗[K] GrH K H D,
        ((TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
            (proj₀ D).toLinearMap.rTensor (GrH K H D))
          (TensorProduct.map (GrH.π D 1) (GrH.π D 0) s) = 0 := fun s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          toLinearMap_proj₀_apply, proj₀_π_pos Nat.zero_lt_one, TensorProduct.zero_tmul, map_zero]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    have hstep2 : ∀ s : GrH K H D ⊗[K] GrH K H D,
        (GrH.π D 1).rTensor (MonoidAlgebra K (GroupLike K H))
            (((TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
                (proj₀ D).toLinearMap.rTensor (GrH K H D)) s) =
          ((TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
              (proj₀ D).toLinearMap.rTensor (GrH K H D))
            (TensorProduct.map (GrH.π D 0) (GrH.π D 1) s) := fun s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, toLinearMap_proj₀_apply,
          LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul, proj₀_π_zero]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    conv_rhs =>
      rw [ρL, LinearMap.comp_apply, LinearMap.comp_apply, GrH.comul_eq, GrH.comulGr_π_one h1,
        ← LinearMap.comp_apply, map_add, hstep, zero_add]
    exact hstep2 (GrH.comulGr D v)
  have hP : (P D).rTensor (MonoidAlgebra K (GroupLike K H)) (ρL D v) = ρL D v := by
    have hcomm : ∀ s : GrH K H D ⊗[K] GrH K H D,
        (P D).rTensor (MonoidAlgebra K (GroupLike K H))
            (((TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
                (proj₀ D).toLinearMap.rTensor (GrH K H D)) s) =
          ((TensorProduct.comm K (MonoidAlgebra K (GroupLike K H)) (GrH K H D)).toLinearMap ∘ₗ
              (proj₀ D).toLinearMap.rTensor (GrH K H D))
            ((P D).lTensor (GrH K H D) s) := fun s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    change (P D).rTensor _ (((TensorProduct.comm K _ _).toLinearMap ∘ₗ
        (proj₀ D).toLinearMap.rTensor _) (Coalgebra.comul (R := K) v)) = _
    rw [hcomm, lTensor_P_comul_of_mem_R hR]; rfl
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hπ, hP]

private lemma ρL_coassoc (x : GrH K H D) :
    TensorProduct.assoc K (GrH K H D) (MonoidAlgebra K (GroupLike K H))
        (MonoidAlgebra K (GroupLike K H))
        ((ρL D).rTensor (MonoidAlgebra K (GroupLike K H)) (ρL D x)) =
      (Coalgebra.comul (R := K)).lTensor (GrH K H D) (ρL D x) := by
  let Φ : (GrH K H D ⊗[K] GrH K H D) ⊗[K] GrH K H D →ₗ[K]
      GrH K H D ⊗[K] (MonoidAlgebra K (GroupLike K H) ⊗[K] MonoidAlgebra K (GroupLike K H)) :=
    (TensorProduct.comm K (MonoidAlgebra K (GroupLike K H) ⊗[K] MonoidAlgebra K (GroupLike K H))
        (GrH K H D)).toLinearMap ∘ₗ
      ((TensorProduct.comm K _ _).toLinearMap ∘ₗ
        TensorProduct.map (proj₀ D).toLinearMap (proj₀ D).toLinearMap).rTensor (GrH K H D)
  let Ψ : GrH K H D ⊗[K] (GrH K H D ⊗[K] GrH K H D) →ₗ[K]
      GrH K H D ⊗[K] (MonoidAlgebra K (GroupLike K H) ⊗[K] MonoidAlgebra K (GroupLike K H)) :=
    Φ ∘ₗ (TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)).symm.toLinearMap
  have hΦ : ∀ t : GrH K H D ⊗[K] GrH K H D,
      Φ ((Coalgebra.comul (R := K)).rTensor (GrH K H D) t) =
        (Coalgebra.comul (R := K)).lTensor (GrH K H D)
          (((TensorProduct.comm K _ _).toLinearMap ∘ₗ (proj₀ D).toLinearMap.rTensor _) t) :=
    fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Φ, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.comm_tmul, LinearMap.lTensor_tmul, toLinearMap_proj₀_apply]
        rw [comul_proj₀ a]
        have hcoc := LinearMap.congr_fun
          (Coalgebra.comm_comp_comul K (MonoidAlgebra K (GroupLike K H))) (proj₀ D a)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcoc
        rw [hcoc]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hΨ : ∀ t : GrH K H D ⊗[K] GrH K H D,
      Ψ ((Coalgebra.comul (R := K)).lTensor (GrH K H D) t) =
        TensorProduct.assoc K (GrH K H D) (MonoidAlgebra K (GroupLike K H))
          (MonoidAlgebra K (GroupLike K H))
          ((ρL D).rTensor (MonoidAlgebra K (GroupLike K H))
            (((TensorProduct.comm K _ _).toLinearMap ∘ₗ (proj₀ D).toLinearMap.rTensor _) t)) :=
    fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Ψ, Φ, ρL, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe, TensorProduct.comm_tmul]
        generalize Coalgebra.comul (R := K) b = s
        induction s using TensorProduct.inductionOn with
        | tmul p q => simp
        | add _ _ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hco := Coalgebra.coassoc_apply (R := K) x
  have hstep : Ψ ((Coalgebra.comul (R := K)).lTensor (GrH K H D) (Coalgebra.comul (R := K) x)) =
      Φ ((Coalgebra.comul (R := K)).rTensor (GrH K H D) (Coalgebra.comul (R := K) x)) := by
    rw [← hco]; simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  rw [hΨ, hΦ] at hstep
  exact hstep

private noncomputable def coactV (D : FiltrationSplit K H) :
    V D →ₗ[K] V D ⊗[K] MonoidAlgebra K (GroupLike K H) :=
  (qV D).rTensor (MonoidAlgebra K (GroupLike K H)) ∘ₗ ρL D ∘ₗ (V D).subtype

private lemma sub_rTensor_coactV (v : V D) :
    (V D).subtype.rTensor (MonoidAlgebra K (GroupLike K H)) (coactV D v) = ρL D v.1 := by
  simp only [coactV, LinearMap.comp_apply, Submodule.coe_subtype,
    ← LinearMap.comp_apply (f := (V D).subtype.rTensor _), ← LinearMap.rTensor_comp]
  exact rTensor_P_π1_ρL v.2

@[instance_reducible]
private noncomputable def comoduleV (D : FiltrationSplit K H) :
    TauCeti.Comodule K (MonoidAlgebra K (GroupLike K H)) (V D) where
  coact := coactV D
  coassoc := by
    ext v
    apply rTensor_subtype_V_injective (D := D)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hL : ∀ t : V D ⊗[K] MonoidAlgebra K (GroupLike K H),
        (V D).subtype.rTensor _ (TensorProduct.assoc K (V D) _ _ ((coactV D).rTensor _ t)) =
          TensorProduct.assoc K (GrH K H D) _ _
            ((ρL D).rTensor _ ((V D).subtype.rTensor _ t)) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul w c =>
        simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, ← sub_rTensor_coactV]
        generalize coactV D w = s
        induction s using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hR : ∀ t : V D ⊗[K] MonoidAlgebra K (GroupLike K H),
        (V D).subtype.rTensor _ ((Coalgebra.comul (R := K)).lTensor (V D) t) =
          (Coalgebra.comul (R := K)).lTensor (GrH K H D) ((V D).subtype.rTensor _ t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hL, hR, sub_rTensor_coactV, ρL_coassoc]
  lTensor_counit_comp_coact := by
    ext v
    apply rTensor_subtype_V_injective (D := D)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul, Submodule.coe_subtype]
    have hcomm : ∀ t : V D ⊗[K] MonoidAlgebra K (GroupLike K H),
        (V D).subtype.rTensor K ((Coalgebra.counit (R := K)).lTensor (V D) t) =
          (Coalgebra.counit (R := K)).lTensor (GrH K H D) ((V D).subtype.rTensor _ t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hcomm, sub_rTensor_coactV]
    have hc : ∀ s : GrH K H D ⊗[K] GrH K H D,
        (Coalgebra.counit (R := K)).lTensor (GrH K H D)
            (((TensorProduct.comm K _ _).toLinearMap ∘ₗ (proj₀ D).toLinearMap.rTensor _) s) =
          (TensorProduct.comm K K (GrH K H D))
            ((Coalgebra.counit (R := K)).rTensor (GrH K H D) s) := fun s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, toLinearMap_proj₀_apply,
          LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.lTensor_tmul, counit_proj₀]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    change (Coalgebra.counit (R := K)).lTensor (GrH K H D)
      (((TensorProduct.comm K _ _).toLinearMap ∘ₗ (proj₀ D).toLinearMap.rTensor _)
        (Coalgebra.comul (R := K) v.1)) = _
    rw [hc, Coalgebra.rTensor_counit_comul, TensorProduct.comm_tmul]

private lemma ydV (D : FiltrationSplit K H) :
    let _ := moduleV D
    let _ := isScalarTowerV D
    let _ := comoduleV D
    YetterDrinfeldModule K (GroupLike K H) (V D) := by
  let _ := moduleV D
  let _ := isScalarTowerV D
  let _ := comoduleV D
  refine ⟨fun g h v hv ↦ ?_⟩
  rw [TauCeti.Comodule.mem_weightSpace] at hv ⊢
  have hv' : ρL D v.1 = v.1 ⊗ₜ[K] MonoidAlgebra.single h (1 : K) := by
    have h1 := congrArg ((V D).subtype.rTensor (MonoidAlgebra K (GroupLike K H))) hv
    change (V D).subtype.rTensor _ (coactV D v) = _ at h1
    simpa only [sub_rTensor_coactV, LinearMap.rTensor_tmul, Submodule.coe_subtype] using h1
  apply rTensor_subtype_V_injective (D := D)
  change (V D).subtype.rTensor _ (coactV D (MonoidAlgebra.single g (1 : K) • v)) =
    (V D).subtype.rTensor _ ((MonoidAlgebra.single g (1 : K) • v) ⊗ₜ[K]
      MonoidAlgebra.single (conjAct g h) (1 : K))
  rw [sub_rTensor_coactV, LinearMap.rTensor_tmul, Submodule.coe_subtype, single_smul_V,
    ρL_mul, ρL_mul, ρL_uG, hv', ρL_uG, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, one_mul, conjAct_apply]

/-! #### Left braided differential `D_R` and finiteness of `YDNicholsAlgebra` -/

private lemma comul_of_mem_weightSpace_V {g : GroupLike K H} {v : V D}
    (hv : let _ := comoduleV D
      v ∈ TauCeti.Comodule.weightSpace K (GroupLike K H) (V D) g) :
    Coalgebra.comul (R := K) v.1 = v.1 ⊗ₜ[K] 1 + uG D g ⊗ₜ[K] v.1 := by
  let _ := comoduleV D
  rcases (mem_V_iff v.1).mp v.2 with ⟨hR, h1⟩
  rw [GrH.comul_eq, GrH.comulGr_π_one h1]
  congr 1
  · have hA : (ι₀ D).toLinearMap.lTensor (GrH K H D) (ρR D v.1) =
        TensorProduct.map (GrH.π D 1) (GrH.π D 0) (GrH.comulGr D v.1) := by
      have h2 : (ι₀ D).toLinearMap.lTensor (GrH K H D) (ρR D v.1) =
          TensorProduct.map LinearMap.id (GrH.π D 0) (GrH.comulGr D v.1) := by
        change ((ι₀ D).toLinearMap.lTensor (GrH K H D) ∘ₗ
            (proj₀ D).toLinearMap.lTensor (GrH K H D)) (GrH.comulGr D v.1) = _
        rw [← LinearMap.lTensor_comp]
        have h : (ι₀ D).toLinearMap ∘ₗ (proj₀ D).toLinearMap = GrH.π D 0 := LinearMap.ext ι₀_proj₀
        rw [h]; rfl
      rw [h2, ← h1, map_id_π_zero_comul_π, h1]
    rw [← hA, hR, LinearMap.lTensor_tmul, toLinearMap_ι₀_apply, map_one]
  · have hv' : ρL D v.1 = v.1 ⊗ₜ[K] MonoidAlgebra.single g (1 : K) := by
      have hco : coactV D v = v ⊗ₜ[K] MonoidAlgebra.single g (1 : K) :=
        (TauCeti.Comodule.mem_weightSpace (R := K) (G := GroupLike K H)).mp hv
      have hEq := congrArg ((V D).subtype.rTensor (MonoidAlgebra K (GroupLike K H))) hco
      simpa only [sub_rTensor_coactV, LinearMap.rTensor_tmul, Submodule.coe_subtype] using hEq
    have hB : ((TensorProduct.comm K (GrH K H D) (GrH K H D)).toLinearMap ∘ₗ
        (ι₀ D).toLinearMap.lTensor (GrH K H D)) (ρL D v.1) =
        TensorProduct.map (GrH.π D 0) (GrH.π D 1) (GrH.comulGr D v.1) := by
      have hswap : ∀ s : GrH K H D ⊗[K] GrH K H D,
          ((TensorProduct.comm K (GrH K H D) (GrH K H D)).toLinearMap ∘ₗ
              (ι₀ D).toLinearMap.lTensor (GrH K H D))
            (((TensorProduct.comm K _ _).toLinearMap ∘ₗ (proj₀ D).toLinearMap.rTensor _) s) =
          TensorProduct.map (GrH.π D 0) LinearMap.id s := fun s ↦ by
        induction s using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, toLinearMap_proj₀_apply,
            LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
            toLinearMap_ι₀_apply, ι₀_proj₀, TensorProduct.map_tmul, LinearMap.id_apply]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      change ((TensorProduct.comm K _ _).toLinearMap ∘ₗ (ι₀ D).toLinearMap.lTensor _)
        (((TensorProduct.comm K _ _).toLinearMap ∘ₗ (proj₀ D).toLinearMap.rTensor _)
          (GrH.comulGr D v.1)) = _
      rw [hswap]
      conv_lhs => rw [GrH.comulGr_π_one h1, map_add]
      have hkill : TensorProduct.map (GrH.π D 0) LinearMap.id
          (TensorProduct.map (GrH.π D 1) (GrH.π D 0) (GrH.comulGr D v.1)) = 0 := by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, GrH.π_comp_π_ne (by decide : 0 ≠ 1),
          TensorProduct.map_zero_left, LinearMap.zero_apply]
      have hkeep : TensorProduct.map (GrH.π D 0) LinearMap.id
          (TensorProduct.map (GrH.π D 0) (GrH.π D 1) (GrH.comulGr D v.1)) =
          TensorProduct.map (GrH.π D 0) (GrH.π D 1) (GrH.comulGr D v.1) := by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, GrH.π_comp_π_self, LinearMap.id_comp]
      rw [hkill, hkeep, zero_add]
    rw [← hB, hv']
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, toLinearMap_ι₀_apply,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, uG]

private noncomputable def rP (D : FiltrationSplit K H) : GrH K H D →ₗ[K] R D :=
  (P D).codRestrict (R D).toSubmodule P_mem_R

private lemma rP_subtype (a : R D) : rP D (a : GrH K H D) = a :=
  Subtype.ext (P_of_mem_R a.2)

private noncomputable def jVR (D : FiltrationSplit K H) : V D →ₗ[K] R D where
  toFun v := ⟨v.1, v.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def εR (D : FiltrationSplit K H) : R D →ₐ[K] K :=
  (Bialgebra.counitAlgHom K (GrH K H D)).comp (R D).val

private noncomputable def D_R (D : FiltrationSplit K H) : R D →ₗ[K] V D ⊗[K] R D :=
  TensorProduct.map (qV D) (rP D) ∘ₗ Coalgebra.comul (R := K) ∘ₗ (R D).toSubmodule.subtype

private lemma map_sub_VR_injective :
    Function.Injective (TensorProduct.map (V D).subtype (R D).toSubmodule.subtype) :=
  Function.LeftInverse.injective (g := TensorProduct.map (qV D) (rP D)) fun t ↦ by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hV : qV D ∘ₗ (V D).subtype = LinearMap.id := LinearMap.ext qV_subtype
    have hR : rP D ∘ₗ (R D).toSubmodule.subtype = LinearMap.id := LinearMap.ext rP_subtype
    rw [hV, hR, TensorProduct.map_id, LinearMap.id_apply]

private lemma map_sub_D_R (a : R D) :
    TensorProduct.map (V D).subtype (R D).toSubmodule.subtype (D_R D a) =
      (P D ∘ₗ GrH.π D 1).rTensor (GrH K H D) (Coalgebra.comul (R := K) a.1) := by
  simp only [D_R, LinearMap.comp_apply,
    ← LinearMap.comp_apply (f := TensorProduct.map (V D).subtype (R D).toSubmodule.subtype),
    ← TensorProduct.map_comp]
  have h1 : TensorProduct.map ((V D).subtype ∘ₗ qV D) ((R D).toSubmodule.subtype ∘ₗ rP D) =
      (P D ∘ₗ GrH.π D 1).rTensor (GrH K H D) ∘ₗ (P D).lTensor (GrH K H D) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [h1, LinearMap.comp_apply]
  change (P D ∘ₗ GrH.π D 1).rTensor (GrH K H D)
    ((P D).lTensor (GrH K H D) (Coalgebra.comul (R := K) a.1)) = _
  rw [lTensor_P_comul_of_mem_R a.2]

private lemma finite_ydNichols_V [Module.Finite K H] :
    let _ := moduleV D
    let _ := isScalarTowerV D
    let _ := comoduleV D
    let _ := ydV D
    Module.Finite K (YDNicholsAlgebra K (GroupLike K H) (V D)) := by
  let _ := moduleV D
  let _ := isScalarTowerV D
  let _ := comoduleV D
  let _ := ydV D
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K (GroupLike K H) (V D)
  have _ : Module.Finite K (R D) :=
    FiniteDimensional.finiteDimensional_submodule (R D).toSubmodule
  refine finite_braidedNicholsAlgebra_of_leftDiff_algebra (εR D) (jVR D) (D_R D) ?_ ?_ ?_
  · intro v
    change GrH.counitGr D v.1 = 0
    rw [← ((mem_V_iff v.1).mp v.2).2, GrH.counitGr_π_of_pos Nat.zero_lt_one]
  · apply map_sub_VR_injective (D := D)
    rw [map_sub_D_R, map_zero]
    change (P D ∘ₗ GrH.π D 1).rTensor (GrH K H D) (Coalgebra.comul (R := K) (1 : GrH K H D)) = 0
    rw [Bialgebra.comul_one]
    change (P D ∘ₗ GrH.π D 1).rTensor (GrH K H D) ((1 : GrH K H D) ⊗ₜ[K] (1 : GrH K H D)) = 0
    rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, GrH.π_eq_zero_one Nat.zero_lt_one, map_zero,
      TensorProduct.zero_tmul]
  · intro v a
    rw [← TauCeti.Comodule.weightDecomposition_sum (R := K) (G := GroupLike K H) v, Finsupp.sum,
      map_sum, Finset.sum_mul, map_sum, TensorProduct.sum_tmul, map_sum, LinearMap.sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TauCeti.Comodule.weightDecomposition_apply]
    set w := TauCeti.Comodule.weightProj K (GroupLike K H) (V D) g v
    have hw : w ∈ TauCeti.Comodule.weightSpace K (GroupLike K H) (V D) g :=
      TauCeti.Comodule.weightProj_mem_weightSpace g v
    have hwR : w.1 ∈ R D := ((mem_V_iff w.1).mp w.2).1
    have hw1 : GrH.π D 1 w.1 = w.1 := ((mem_V_iff w.1).mp w.2).2
    apply map_sub_VR_injective (D := D)
    rw [map_sub_D_R, map_add, TensorProduct.map_tmul]
    change (P D ∘ₗ GrH.π D 1).rTensor (GrH K H D) (Coalgebra.comul (R := K) (w.1 * a.1)) =
      w.1 ⊗ₜ[K] a.1 + TensorProduct.map (V D).subtype (R D).toSubmodule.subtype
        (braidStepAlg (jVR D) w (D_R D a))
    rw [Bialgebra.comul_mul, comul_of_mem_weightSpace_V hw, add_mul, map_add]
    congr 1
    · have h1 : ∀ s : GrH K H D ⊗[K] GrH K H D,
          (P D ∘ₗ GrH.π D 1).rTensor (GrH K H D) ((w.1 ⊗ₜ[K] (1 : GrH K H D)) * s) =
            (TensorProduct.mk K (GrH K H D) (GrH K H D) w.1 ∘ₗ
              (TensorProduct.lid K (GrH K H D)).toLinearMap)
              ((Coalgebra.counit (R := K)).rTensor (GrH K H D) s) := fun s ↦ by
        induction s using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul,
            LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
            TensorProduct.mk_apply, GrH.counit_eq]
          rw [← hw1, GrH.π_mul_zero_right 1 w.1 x, hw1, P_mul_π_zero hwR x,
            TensorProduct.smul_tmul]
        | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
      rw [h1, Coalgebra.rTensor_counit_comul]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        TensorProduct.mk_apply, one_smul]
    · let conjL : GrH K H D →ₗ[K] GrH K H D :=
        LinearMap.mulRight K (uG D g⁻¹) ∘ₗ LinearMap.mulLeft K (uG D g)
      have h2 : ∀ s : GrH K H D ⊗[K] GrH K H D,
          (P D ∘ₗ GrH.π D 1).rTensor (GrH K H D) ((uG D g ⊗ₜ[K] w.1) * s) =
            TensorProduct.map conjL (LinearMap.mulLeft K w.1)
              ((P D ∘ₗ GrH.π D 1).rTensor (GrH K H D) s) := fun s ↦ by
        induction s using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
            LinearMap.comp_apply, TensorProduct.map_tmul, conjL, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply]
          rw [← π_zero_uG g, GrH.π_mul_zero_left 1 (uG D g) x, π_zero_uG g, P_uG_mul]
        | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
      have h3 : ∀ ξ : V D ⊗[K] R D,
          TensorProduct.map (V D).subtype (R D).toSubmodule.subtype
              (braidStepAlg (jVR D) w ξ) =
            TensorProduct.map conjL (LinearMap.mulLeft K w.1)
              (TensorProduct.map (V D).subtype (R D).toSubmodule.subtype ξ) := fun ξ ↦ by
        induction ξ using TensorProduct.inductionOn with
        | tmul u b =>
          simp only [braidStepAlg_tmul, TensorProduct.map_tmul, Submodule.coe_subtype,
            conjL, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
          change TensorProduct.map (V D).subtype (R D).toSubmodule.subtype
            (((mulLeftAlg (jVR D)).lTensor (V D))
              ((TensorProduct.assoc K (V D) (V D) (R D))
                (ydBraid K (GroupLike K H) (V D) (w ⊗ₜ[K] u) ⊗ₜ[K] b))) = _
          rw [ydBraid_tmul_of_mem_weightSpace hw u, TensorProduct.assoc_tmul,
            LinearMap.lTensor_tmul]
          change ((MonoidAlgebra.single g (1 : K) • u : V D) : GrH K H D) ⊗ₜ[K]
            ((jVR D w * b : R D) : GrH K H D) = _
          rw [single_smul_V]
          rfl
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      rw [h2, h3, map_sub_D_R]

end RadfordBiproduct

/-- If `C₀ < C₀ ∧ C₀` for the group-like subcoalgebra `C₀ = K[G(H)]` inside a finite-dimensional
Hopf algebra `H` over a field `K`, then there exists a nontrivial Yetter–Drinfeld module over
`K[G(H)]` whose Nichols algebra is finite-dimensional. -/
public theorem exists_nontrivial_ydModule_finite_nichols
    {K : Type u} {H : Type v} [Field K] [Ring H] [HopfAlgebra K H] [Module.Finite K H]
    (hstep : (TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := H) Set.univ).toSubmodule <
      coalgebraWedge
        (TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := H) Set.univ).toSubmodule
        (TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := H) Set.univ).toSubmodule) :
    ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module K V)
      (_ : Module (MonoidAlgebra K (GroupLike K H)) V)
      (_ : IsScalarTower K (MonoidAlgebra K (GroupLike K H)) V)
      (_ : TauCeti.Comodule K (MonoidAlgebra K (GroupLike K H)) V)
      (_ : YetterDrinfeldModule K (GroupLike K H) V),
      Nontrivial V ∧ Module.Finite K (YDNicholsAlgebra K (GroupLike K H) V) := by
  obtain ⟨D⟩ := exists_filtrationSplit (K := K) (H := H)
  exact ⟨V D, inferInstance, inferInstance, moduleV D, isScalarTowerV D, comoduleV D, ydV D,
    nontrivial_V_of_lt hstep, finite_ydNichols_V⟩

end NicholsAlgebra
