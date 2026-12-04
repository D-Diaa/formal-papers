module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Order.Filter.Cofinite
public import PaperLib.Analysis.CStarAlgebra.Cuntz
public import PaperLib.Analysis.CStarAlgebra.Ultraproduct

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.CStarAlgebra.Representation.GNS
import TauCeti.Analysis.CStarAlgebra.Representation.HilbertSum
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Local Universality of C*-Algebras and the Kirchberg Embedding Conjecture

This module develops local universality of unital C*-algebras with respect to metric ultrapowers
along nonprincipal ultrafilters on `ℕ` under standard Lean axioms, proves the separable
Gelfand--Naimark embedding into `B(ℓ²(ℕ))` and the unconditional local universality of `B(ℓ²(ℕ))`,
and states the Kirchberg Embedding Conjecture (often called the Kirchberg Embedding Problem, KEP)
as a canonical `Prop` predicate.

## Main definitions

* `PaperLib.CStarAlgebra.IsNonprincipalUltrafilter`: predicate that an ultrafilter `𝒰` on `ℕ`
  refines `Filter.cofinite`.
* `PaperLib.CStarAlgebra.Ultrapower.mapEquiv`: functorial `⋆`-isomorphism
  `Ultrapower 𝒰 A ≃⋆ₐ[ℂ] Ultrapower 𝒰 B` induced by a `⋆`-isomorphism `e : A ≃⋆ₐ[ℂ] B`.
* `PaperLib.CStarAlgebra.IsLocallyUniversal`: predicate that a nontrivial unital C*-algebra `C`
  admits an injective unital `⋆`-homomorphism from every nontrivial separable unital C*-algebra
  into an ultrapower `C^𝒰` along some nonprincipal ultrafilter `𝒰` on `ℕ`.
* `PaperLib.CStarAlgebra.KirchbergEmbeddingConjecture`: the open Kirchberg Embedding Conjecture
  (KEP), asking whether the Cuntz algebra `𝒪_2` (`CuntzAlgebra 2`) is locally universal.

## Main results

* `PaperLib.CStarAlgebra.exists_nonprincipalUltrafilter`: existence of a nonprincipal ultrafilter
  on `ℕ`.
* `PaperLib.CStarAlgebra.isLocallyUniversal_of_starAlgEquiv`: invariance of local universality
  under unital `⋆`-isomorphism across universes.
* `PaperLib.CStarAlgebra.exists_injective_starAlgHom_boundedLinearMap_l2`: every nontrivial
  separable unital C*-algebra embeds via an injective unital `⋆`-homomorphism into `B(ℓ²(ℕ))`.
* `PaperLib.CStarAlgebra.isLocallyUniversal_boundedLinearMap_l2`: `B(ℓ²(ℕ))` is locally universal.

## References

* E. Kirchberg, *On non-semisplit extensions, tensor products and exactness of group C*-algebras*,
  Invent. Math. **112** (1993), 449--489, `doi:10.1007/BF01232444`.
* I. Goldbring and T. Sinclair, *On Kirchberg's embedding problem*, J. Funct. Anal. **269**
  (2015), 155--198, `doi:10.1016/j.jfa.2015.02.009`.
* I. Farah, B. Hart, M. Lupini, L. Robert, A. Tikuisis, A. Vignati, and W. Winter, *Model Theory
  of C*-Algebras*, Mem. Amer. Math. Soc. **271** (2021), no. 1324, `doi:10.1090/memo/1324`.
* I. Goldbring, *Enforceable operator algebras*, J. Inst. Math. Jussieu **20** (2021), 31--63,
  `doi:10.1017/S1474748019000094`.
-/

public section

namespace PaperLib.CStarAlgebra

open Filter Topology
open scoped ComplexOrder ENNReal

universe u v

section NonprincipalUltrafilters

/-- A nonprincipal ultrafilter on `ℕ`: an ultrafilter `𝒰` refining the cofinite filter
`Filter.cofinite`. -/
def IsNonprincipalUltrafilter (𝒰 : Ultrafilter ℕ) : Prop :=
  (𝒰 : Filter ℕ) ≤ Filter.cofinite

/-- Characterization of `IsNonprincipalUltrafilter`. -/
theorem isNonprincipalUltrafilter_iff (𝒰 : Ultrafilter ℕ) :
    IsNonprincipalUltrafilter 𝒰 ↔ (𝒰 : Filter ℕ) ≤ Filter.cofinite :=
  Iff.rfl

/-- Nonprincipal ultrafilters on `ℕ` exist under standard Lean axioms. -/
theorem exists_nonprincipalUltrafilter :
    ∃ 𝒰 : Ultrafilter ℕ, IsNonprincipalUltrafilter 𝒰 :=
  Ultrafilter.exists_le Filter.cofinite

/-- Along a nonprincipal ultrafilter `𝒰` on `ℕ`, every tail `{m : ℕ | N ≤ m}` belongs to `𝒰`. -/
theorem eventually_ge_of_isNonprincipalUltrafilter {𝒰 : Ultrafilter ℕ}
    (h𝒰 : IsNonprincipalUltrafilter 𝒰) (N : ℕ) : ∀ᶠ m in (𝒰 : Filter ℕ), N ≤ m := by
  have hcof : {m : ℕ | N ≤ m} ∈ Filter.cofinite := by
    convert (Set.finite_lt_nat N).compl_mem_cofinite using 1
    ext m
    simp
  exact h𝒰 hcof

end NonprincipalUltrafilters

section UltrapowerEquiv

/-- Functorial `⋆`-isomorphism between metric C*-algebra ultrapowers induced by a `⋆`-isomorphism
`e : A ≃⋆ₐ[ℂ] B` across arbitrary universes. -/
noncomputable def Ultrapower.mapEquiv {ι : Type*} (𝒰 : Ultrafilter ι) {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    Ultrapower 𝒰 A ≃⋆ₐ[ℂ] Ultrapower 𝒰 B := by
  let mapFam (x : BoundedFamily (fun _ : ι ↦ A)) : BoundedFamily (fun _ : ι ↦ B) :=
    BoundedFamily.ofBounded (fun m ↦ e (x m)) ‖x‖ fun m ↦ by
      rw [StarAlgEquiv.norm_map]
      exact BoundedFamily.norm_apply_le x m
  let mapFamSymm (y : BoundedFamily (fun _ : ι ↦ B)) : BoundedFamily (fun _ : ι ↦ A) :=
    BoundedFamily.ofBounded (fun m ↦ e.symm (y m)) ‖y‖ fun m ↦ by
      rw [StarAlgEquiv.norm_map]
      exact BoundedFamily.norm_apply_le y m
  let famHom : BoundedFamily (fun _ : ι ↦ A) →⋆ₐ[ℂ] Ultrapower 𝒰 B :=
    (Ultraproduct.mk 𝒰).comp
      { toFun := mapFam
        map_one' := DFunLike.ext _ _ fun m ↦ by simp [mapFam]
        map_mul' := fun x y ↦ DFunLike.ext _ _ fun m ↦ by simp [mapFam]
        map_zero' := DFunLike.ext _ _ fun m ↦ by simp [mapFam]
        map_add' := fun x y ↦ DFunLike.ext _ _ fun m ↦ by simp [mapFam]
        commutes' := fun c ↦ DFunLike.ext _ _ fun m ↦ by
          simp [mapFam, Algebra.algebraMap_eq_smul_one]
        map_star' := fun x ↦ DFunLike.ext _ _ fun m ↦ by simp [mapFam, map_star] }
  let famHomSymm : BoundedFamily (fun _ : ι ↦ B) →⋆ₐ[ℂ] Ultrapower 𝒰 A :=
    (Ultraproduct.mk 𝒰).comp
      { toFun := mapFamSymm
        map_one' := DFunLike.ext _ _ fun m ↦ by simp [mapFamSymm]
        map_mul' := fun x y ↦ DFunLike.ext _ _ fun m ↦ by simp [mapFamSymm]
        map_zero' := DFunLike.ext _ _ fun m ↦ by simp [mapFamSymm]
        map_add' := fun x y ↦ DFunLike.ext _ _ fun m ↦ by simp [mapFamSymm]
        commutes' := fun c ↦ DFunLike.ext _ _ fun m ↦ by
          simp [mapFamSymm, Algebra.algebraMap_eq_smul_one]
        map_star' := fun x ↦ DFunLike.ext _ _ fun m ↦ by simp [mapFamSymm, map_star] }
  have hfam_congr : ∀ x₁ x₂ : BoundedFamily (fun _ : ι ↦ A),
      Ultraproduct.mk 𝒰 x₁ = Ultraproduct.mk 𝒰 x₂ → famHom x₁ = famHom x₂ := by
    intro x₁ x₂ hmk
    have h0 : Ultraproduct.mk 𝒰 (x₁ - x₂) = 0 := by rw [map_sub, hmk, sub_self]
    rw [Ultraproduct.mk_eq_zero_iff] at h0
    have h0' : famHom (x₁ - x₂) = 0 := by
      change Ultraproduct.mk 𝒰 (mapFam (x₁ - x₂)) = 0
      rw [Ultraproduct.mk_eq_zero_iff]
      simpa only [mapFam, BoundedFamily.ofBounded_apply, StarAlgEquiv.norm_map] using h0
    rw [map_sub] at h0'
    exact sub_eq_zero.mp h0'
  have hfamSymm_congr : ∀ y₁ y₂ : BoundedFamily (fun _ : ι ↦ B),
      Ultraproduct.mk 𝒰 y₁ = Ultraproduct.mk 𝒰 y₂ → famHomSymm y₁ = famHomSymm y₂ := by
    intro y₁ y₂ hmk
    have h0 : Ultraproduct.mk 𝒰 (y₁ - y₂) = 0 := by rw [map_sub, hmk, sub_self]
    rw [Ultraproduct.mk_eq_zero_iff] at h0
    have h0' : famHomSymm (y₁ - y₂) = 0 := by
      change Ultraproduct.mk 𝒰 (mapFamSymm (y₁ - y₂)) = 0
      rw [Ultraproduct.mk_eq_zero_iff]
      simpa only [mapFamSymm, BoundedFamily.ofBounded_apply, StarAlgEquiv.norm_map] using h0
    rw [map_sub] at h0'
    exact sub_eq_zero.mp h0'
  let toFunQuot (u : Ultrapower 𝒰 A) : Ultrapower 𝒰 B :=
    famHom (Ultraproduct.mk_surjective 𝒰 u).choose
  let invFunQuot (v : Ultrapower 𝒰 B) : Ultrapower 𝒰 A :=
    famHomSymm (Ultraproduct.mk_surjective 𝒰 v).choose
  have hto_mk : ∀ x : BoundedFamily (fun _ : ι ↦ A),
      toFunQuot (Ultraproduct.mk 𝒰 x) = Ultraproduct.mk 𝒰 (mapFam x) :=
    fun x ↦ hfam_congr _ x (Ultraproduct.mk_surjective 𝒰 (Ultraproduct.mk 𝒰 x)).choose_spec
  have hinv_mk : ∀ y : BoundedFamily (fun _ : ι ↦ B),
      invFunQuot (Ultraproduct.mk 𝒰 y) = Ultraproduct.mk 𝒰 (mapFamSymm y) :=
    fun y ↦ hfamSymm_congr _ y (Ultraproduct.mk_surjective 𝒰 (Ultraproduct.mk 𝒰 y)).choose_spec
  refine
    { toFun := toFunQuot
      invFun := invFunQuot
      left_inv := fun u ↦ by
        obtain ⟨x, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u
        rw [hto_mk, hinv_mk]
        exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp [mapFam, mapFamSymm])
      right_inv := fun v ↦ by
        obtain ⟨y, rfl⟩ := Ultraproduct.mk_surjective 𝒰 v
        rw [hinv_mk, hto_mk]
        exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp [mapFam, mapFamSymm])
      map_mul' := fun u₁ u₂ ↦ by
        obtain ⟨x₁, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u₁
        obtain ⟨x₂, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u₂
        rw [← map_mul, hto_mk, hto_mk, hto_mk, ← map_mul]
        exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp [mapFam])
      map_add' := fun u₁ u₂ ↦ by
        obtain ⟨x₁, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u₁
        obtain ⟨x₂, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u₂
        rw [← map_add, hto_mk, hto_mk, hto_mk, ← map_add]
        exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp [mapFam])
      map_smul' := fun c u ↦ by
        obtain ⟨x, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u
        rw [← map_smul, hto_mk, hto_mk, ← map_smul]
        exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp [mapFam])
      map_star' := fun u ↦ by
        obtain ⟨x, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u
        rw [← map_star, hto_mk, hto_mk, ← map_star]
        exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp [mapFam, map_star]) }

/-- Action of `Ultrapower.mapEquiv` on a quotient class `Ultraproduct.mk 𝒰 x`. -/
theorem Ultrapower.mapEquiv_mk {ι : Type*} (𝒰 : Ultrafilter ι) {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B)
    (x : BoundedFamily (fun _ : ι ↦ A)) :
    Ultrapower.mapEquiv 𝒰 e (Ultraproduct.mk 𝒰 x) =
      Ultraproduct.mk 𝒰
        (BoundedFamily.ofBounded (fun m ↦ e (x m)) ‖x‖ fun m ↦ by
          rw [StarAlgEquiv.norm_map]
          exact BoundedFamily.norm_apply_le x m) := by
  unfold Ultrapower.mapEquiv
  dsimp only [StarAlgEquiv.coe_mk, Equiv.coe_fn_mk]
  have hmk := (Ultraproduct.mk_surjective 𝒰 (Ultraproduct.mk 𝒰 x)).choose_spec
  set y := (Ultraproduct.mk_surjective 𝒰 (Ultraproduct.mk 𝒰 x)).choose
  have h0 : Ultraproduct.mk 𝒰 (y - x) = 0 := by rw [map_sub, hmk, sub_self]
  rw [Ultraproduct.mk_eq_zero_iff] at h0
  have hdiff : Ultraproduct.mk 𝒰
      (BoundedFamily.ofBounded (fun m ↦ e (y m)) ‖y‖ (fun m ↦ by
        rw [StarAlgEquiv.norm_map]; exact BoundedFamily.norm_apply_le y m) -
        BoundedFamily.ofBounded (fun m ↦ e (x m)) ‖x‖ (fun m ↦ by
        rw [StarAlgEquiv.norm_map]; exact BoundedFamily.norm_apply_le x m)) = 0 := by
    rw [Ultraproduct.mk_eq_zero_iff]
    refine h0.congr fun m ↦ ?_
    simp only [BoundedFamily.sub_apply, BoundedFamily.ofBounded_apply, ← map_sub,
      StarAlgEquiv.norm_map]
  rw [map_sub] at hdiff
  exact sub_eq_zero.mp hdiff

/-- `Ultrapower.mapEquiv` preserves the identity `⋆`-isomorphism. -/
@[simp]
theorem Ultrapower.mapEquiv_refl {ι : Type*} (𝒰 : Ultrafilter ι) (A : Type u) [CStarAlgebra A] :
    Ultrapower.mapEquiv 𝒰 (StarAlgEquiv.refl ℂ A) = StarAlgEquiv.refl ℂ (Ultrapower 𝒰 A) := by
  refine DFunLike.ext _ _ fun u ↦ ?_
  obtain ⟨x, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u
  rw [Ultrapower.mapEquiv_mk]
  exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp)

/-- `Ultrapower.mapEquiv` commutes with taking inverses. -/
@[simp]
theorem Ultrapower.mapEquiv_symm {ι : Type*} (𝒰 : Ultrafilter ι) {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    (Ultrapower.mapEquiv 𝒰 e).symm = Ultrapower.mapEquiv 𝒰 e.symm := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  obtain ⟨y, rfl⟩ := Ultraproduct.mk_surjective 𝒰 v
  apply EquivLike.injective (Ultrapower.mapEquiv 𝒰 e)
  rw [StarAlgEquiv.apply_symm_apply, Ultrapower.mapEquiv_mk, Ultrapower.mapEquiv_mk]
  exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp)

/-- `Ultrapower.mapEquiv` respects composition of `⋆`-isomorphisms. -/
@[simp]
theorem Ultrapower.mapEquiv_trans {ι : Type*} (𝒰 : Ultrafilter ι) {A : Type u} {B : Type v}
    {C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (e₁ : A ≃⋆ₐ[ℂ] B) (e₂ : B ≃⋆ₐ[ℂ] C) :
    Ultrapower.mapEquiv 𝒰 (e₁.trans e₂) =
      (Ultrapower.mapEquiv 𝒰 e₁).trans (Ultrapower.mapEquiv 𝒰 e₂) := by
  refine DFunLike.ext _ _ fun u ↦ ?_
  obtain ⟨x, rfl⟩ := Ultraproduct.mk_surjective 𝒰 u
  change Ultrapower.mapEquiv 𝒰 (e₁.trans e₂) (Ultraproduct.mk 𝒰 x) =
    Ultrapower.mapEquiv 𝒰 e₂ (Ultrapower.mapEquiv 𝒰 e₁ (Ultraproduct.mk 𝒰 x))
  rw [Ultrapower.mapEquiv_mk, Ultrapower.mapEquiv_mk, Ultrapower.mapEquiv_mk]
  exact congrArg (Ultraproduct.mk 𝒰) (DFunLike.ext _ _ fun m ↦ by simp)

end UltrapowerEquiv

section LocalUniversality

/-- A unital C*-algebra `C` is **locally universal** if `C` is nontrivial and every nontrivial
separable unital C*-algebra `D` embeds via an injective unital `⋆`-homomorphism into an
ultrapower `C^𝒰` along some nonprincipal ultrafilter `𝒰` on `ℕ`. -/
def IsLocallyUniversal (C : Type u) [CStarAlgebra C] : Prop :=
  Nontrivial C ∧
    ∀ (D : Type) [CStarAlgebra D] [Nontrivial D] [TopologicalSpace.SeparableSpace D],
      ∃ 𝒰 : Ultrafilter ℕ, IsNonprincipalUltrafilter 𝒰 ∧
        ∃ φ : D →⋆ₐ[ℂ] Ultrapower 𝒰 C, Function.Injective φ

/-- Characterization of `IsLocallyUniversal`. -/
theorem isLocallyUniversal_iff (C : Type u) [CStarAlgebra C] :
    IsLocallyUniversal C ↔
      Nontrivial C ∧
        ∀ (D : Type) [CStarAlgebra D] [Nontrivial D] [TopologicalSpace.SeparableSpace D],
          ∃ 𝒰 : Ultrafilter ℕ, IsNonprincipalUltrafilter 𝒰 ∧
            ∃ φ : D →⋆ₐ[ℂ] Ultrapower 𝒰 C, Function.Injective φ :=
  Iff.rfl

/-- Every locally universal unital C*-algebra is nontrivial. -/
theorem IsLocallyUniversal.nontrivial {C : Type u} [CStarAlgebra C]
    (hC : IsLocallyUniversal C) : Nontrivial C :=
  hC.1

/-- Every nontrivial separable unital C*-algebra `D` embeds into an ultrapower of any locally
universal unital C*-algebra `C` along some nonprincipal ultrafilter on `ℕ`. -/
theorem IsLocallyUniversal.exists_embedding {C : Type u} [CStarAlgebra C]
    (hC : IsLocallyUniversal C) (D : Type) [CStarAlgebra D] [Nontrivial D]
    [TopologicalSpace.SeparableSpace D] :
    ∃ 𝒰 : Ultrafilter ℕ, IsNonprincipalUltrafilter 𝒰 ∧
      ∃ φ : D →⋆ₐ[ℂ] Ultrapower 𝒰 C, Function.Injective φ :=
  hC.2 D

/-- Local universality is invariant under unital `⋆`-isomorphism across arbitrary universes. -/
theorem isLocallyUniversal_of_starAlgEquiv {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) (hA : IsLocallyUniversal A) :
    IsLocallyUniversal B := by
  let _ : Nontrivial A := hA.1
  refine ⟨e.injective.nontrivial, fun D _ _ _ ↦ ?_⟩
  obtain ⟨𝒰, h𝒰, φ, hφ⟩ := hA.2 D
  refine ⟨𝒰, h𝒰, (Ultrapower.mapEquiv 𝒰 e).toStarAlgHom.comp φ, ?_⟩
  exact (Ultrapower.mapEquiv 𝒰 e).injective.comp hφ

/-- **Separable Gelfand--Naimark embedding into `B(ℓ²(ℕ))`**: every nontrivial separable unital
C*-algebra `D` admits an injective unital `⋆`-homomorphism into the bounded operators on
`ℓ²(ℕ, ℂ)`. -/
theorem exists_injective_starAlgHom_boundedLinearMap_l2
    (D : Type) [CStarAlgebra D] [Nontrivial D] [TopologicalSpace.SeparableSpace D] :
    ∃ φ : D →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      Function.Injective φ := by
  classical
  let _ := CStarAlgebra.spectralOrder D
  have _ := CStarAlgebra.spectralOrderedRing D
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq D
  have hex : ∀ n : ℕ, ∃ f : D →ₚ[ℂ] ℂ, ‖f.gnsNonUnitalStarAlgHom (d n)‖ = ‖d n‖ :=
    fun n ↦ TauCeti.CStarAlgebra.exists_norm_gnsNonUnitalStarAlgHom_apply_eq (d n)
  let f (n : ℕ) : D →ₚ[ℂ] ℂ := (hex n).choose
  have hf_norm : ∀ n : ℕ, ‖(f n).gnsNonUnitalStarAlgHom (d n)‖ = ‖d n‖ :=
    fun n ↦ (hex n).choose_spec
  let H : Type := lp (fun p : ℕ × ℕ ↦ (f p.1).GNS) 2
  have _ : TopologicalSpace.SeparableSpace H := lp.separableSpace (by norm_num)
  have hH_not_fin : ¬ FiniteDimensional ℂ H := by
    intro hfin
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, d n₀ ≠ 0 := by
      have h1 : (1 : D) ≠ 0 := one_ne_zero
      obtain ⟨_, ⟨n₀, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hd (1 : D)) (‖(1 : D)‖) (norm_pos_iff.mpr h1)
      refine ⟨n₀, fun h0 ↦ ?_⟩
      rw [h0, dist_zero_right] at hdist
      exact lt_irrefl _ hdist
    have hop_ne : (f n₀).gnsNonUnitalStarAlgHom (d n₀) ≠ 0 := by
      intro h0
      have hnorm0 : ‖d n₀‖ = 0 := by rw [← hf_norm n₀, h0, norm_zero]
      exact hn₀ (norm_eq_zero.mp hnorm0)
    obtain ⟨ξ, hξ⟩ : ∃ ξ : (f n₀).GNS, ξ ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hop_ne
      ext x
      simp [hno x]
    let v : ℕ → H := fun k ↦ lp.single 2 (n₀, k) ξ
    have hv_lin : LinearIndependent ℂ v := by
      rw [linearIndependent_iff']
      intro s g hsum k hk
      have hcoord := congrArg (fun x : H ↦ x (n₀, k)) hsum
      have heval : (∑ i ∈ s, g i • v i) (n₀, k) = g k • ξ := by
        rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
        · change g k • (v k (n₀, k)) = g k • ξ
          dsimp only [v]
          rw [lp.single_apply_self]
        · intro j _ hjk
          have hne : (n₀, k) ≠ (n₀, j) := fun heq ↦ hjk (Prod.mk.inj heq).2.symm
          change g j • (v j (n₀, k)) = 0
          dsimp only [v]
          rw [lp.single_apply, Pi.single_eq_of_ne hne, smul_zero]
        · intro hnot
          exact (hnot hk).elim
      rw [heval, lp.coeFn_zero, Pi.zero_apply, smul_eq_zero] at hcoord
      exact hcoord.resolve_right hξ
    have hcard : Cardinal.aleph0 ≤ Module.rank ℂ H := by
      simpa using hv_lin.cardinal_le_rank
    exact not_lt_of_ge hcard (Module.rank_lt_aleph0 (R := ℂ) (M := H))
  obtain ⟨U⟩ := TauCeti.nonempty_linearIsometryEquiv_lp_nat ℂ H hH_not_fin
  let π₀ : D →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
    NonUnitalStarAlgHom.hilbertSum (fun p : ℕ × ℕ ↦ (f p.1).gnsNonUnitalStarAlgHom)
  have hπ₀_nondeg : π₀.IsNondegenerate :=
    (NonUnitalStarAlgHom.isNondegenerate_hilbertSum_iff _).2 fun p ↦
      (f p.1).isNondegenerate_gnsNonUnitalStarAlgHom
  have hπ₀_one : π₀ 1 = 1 := hπ₀_nondeg.map_one
  let π : D →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { π₀ with
      map_one' := hπ₀_one
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, hπ₀_one] }
  have hπ_inj : Function.Injective π := by
    change Function.Injective π₀
    rw [NonUnitalStarAlgHom.injective_hilbertSum_iff]
    intro a ha
    by_contra ha0
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    obtain ⟨_, ⟨n, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hd a) (‖a‖ / 2) (half_pos hpos)
    rw [dist_eq_norm] at hdist
    have hdn_le : ‖d n‖ ≤ ‖a - d n‖ := by
      have ha_zero : (f n).gnsNonUnitalStarAlgHom a = 0 := ha (n, 0)
      calc
        ‖d n‖ = ‖(f n).gnsNonUnitalStarAlgHom (d n)‖ := (hf_norm n).symm
        _ = ‖-(f n).gnsNonUnitalStarAlgHom (a - d n)‖ := by
          rw [map_sub, ha_zero, zero_sub, neg_neg]
        _ = ‖(f n).gnsNonUnitalStarAlgHom (a - d n)‖ := norm_neg _
        _ ≤ ‖a - d n‖ := NonUnitalStarAlgHom.norm_apply_le _ _
    have htri : ‖a‖ ≤ ‖a - d n‖ + ‖d n‖ := by
      simpa [sub_add_cancel] using norm_add_le (a - d n) (d n)
    linarith
  exact ⟨U.conjStarAlgEquiv.toStarAlgHom.comp π, U.conjStarAlgEquiv.injective.comp hπ_inj⟩

/-- `B(ℓ²(ℕ))` is unconditionally locally universal under standard Lean axioms. -/
theorem isLocallyUniversal_boundedLinearMap_l2 :
    IsLocallyUniversal (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  classical
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
    refine ⟨1, 0, fun h ↦ ?_⟩
    have hv := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      T (lp.single 2 0 (1 : ℂ)) 0) h
    simp at hv
  refine ⟨hnt, fun D _ _ _ ↦ ?_⟩
  obtain ⟨𝒰, h𝒰⟩ := exists_nonprincipalUltrafilter
  obtain ⟨φ, hφ⟩ := exists_injective_starAlgHom_boundedLinearMap_l2 D
  exact ⟨𝒰, h𝒰, (Ultrapower.diag 𝒰 _).comp φ, (Ultrapower.diag_injective 𝒰).comp hφ⟩

/-- The **Kirchberg Embedding Conjecture** (also known as the **Kirchberg Embedding Problem**,
KEP): the open conjecture asking whether the Cuntz algebra `𝒪_2` (`CuntzAlgebra 2`) is locally
universal, i.e., whether every nontrivial separable unital C*-algebra embeds via an injective
unital `⋆`-homomorphism into an ultrapower of `𝒪_2` along a nonprincipal ultrafilter on `ℕ`. -/
def KirchbergEmbeddingConjecture : Prop :=
  IsLocallyUniversal (CuntzAlgebra 2)

/-- Characterization of `KirchbergEmbeddingConjecture`. -/
theorem kirchbergEmbeddingConjecture_iff :
    KirchbergEmbeddingConjecture ↔ IsLocallyUniversal (CuntzAlgebra 2) :=
  Iff.rfl

end LocalUniversality

section Examples

-- Non-degenerate witness verification on `B(ℓ²(ℕ))`.
private example :
    IsLocallyUniversal (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  isLocallyUniversal_boundedLinearMap_l2

end Examples

end PaperLib.CStarAlgebra
