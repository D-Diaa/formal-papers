module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbAffineChart
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Dimension

/-!
# Product Decomposition, Étale Image Smoothness, and Local Surjectivity for Hilbert Charts

This module complements `HilbEtaleLocal` with three étale-local tools:

1. **Chart equivalences and product decomposition**: transport along algebra and index
   equivalences, length-`0` and length-`1` chart identifications, binary product decomposition as a
   tensor product of chart rings, and finite-product smoothness.
2. **Open étale image smoothness**: transferring `SmoothOfRelativeDimension d` from the source of an
   étale morphism `g : Y ⟶ X` over a perfect field `K` to its open image.
3. **Nilpotent-Nakayama surjectivity**: over an algebraically closed field `K`, a formally
   unramified map `φ : P →ₐ[K] B` surjects onto any finite-dimensional local quotient `B ⧸ I`.

## Main declarations

- `hilbChartRingEqEquiv`, `hilbChartRingEqEquiv_apply_mk`: transport of `HilbChartRing` along an
  equality of basis tuples.
- `hilbChartRingCongrEquiv`, `hilbChartRingCongrEquiv_apply_mk`: transport of `HilbChartRing` along
  `e : B₁ ≃ₐ[R] B₂` and `σ : Fin m₁ ≃ Fin m₂`.
- `hilbChartRingZeroEquiv`, `hilbChartRingOneEquiv`, `hilbChartRingProdEquiv`: length-`0`,
  length-`1`, and binary product decompositions of `HilbChartRing`.
- `smoothOfRelativeDimension_spec_tensorProduct`, `smoothOfRelativeDimension_spec_of_algEquiv`,
  `smoothOfRelativeDimension_hilbChartRing_pi`: smoothness of tensor products and finite-product
  Hilbert charts.
- `smoothOfRelativeDimension_image_of_etale`: descent of `SmoothOfRelativeDimension d` to the open
  image of an étale morphism over a perfect field.
- `surjective_comp_quotientMk_of_formallyUnramified`: surjectivity of a formally unramified algebra
  map onto any finite-dimensional local quotient over an algebraically closed field.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Chart equivalences and product decomposition -/

section ChartDecomp

variable (R : Type u) [CommRing R]

private noncomputable def lTensorAlgHom' {P B : Type u} [CommRing P] [CommRing B]
    [Algebra R P] [Algebra R B] (A : Type u) [CommRing A] [Algebra R A]
    (φ : P →ₐ[R] B) : A ⊗[R] P →ₗ[A] A ⊗[R] B where
  toFun := Algebra.TensorProduct.map (AlgHom.id R A) φ
  map_add' := map_add _
  map_smul' a z := by
    induction z using TensorProduct.inductionOn with
    | tmul x p =>
      change Algebra.TensorProduct.map (AlgHom.id R A) φ ((a * x) ⊗ₜ[R] p) =
        a • Algebra.TensorProduct.map (AlgHom.id R A) φ (x ⊗ₜ[R] p)
      simp [TensorProduct.smul_tmul']
    | add z₁ z₂ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]

private lemma castAdd_ne_natAdd {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    Fin.castAdd m₂ i ≠ Fin.natAdd m₁ j := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private noncomputable def hilbChartCongrChart {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (e : B₁ ≃ₐ[R] B₂) (σ : Fin m₁ ≃ Fin m₂) (c : Fin m₁ → B₁)
    (g : HilbChartRing R B₂ m₂ (fun j ↦ e (c (σ.symm j))) →ₐ[R] A) :
    chart A (fun i ↦ (1 : A) ⊗ₜ[R] c i) :=
  let c' : Fin m₂ → B₂ := fun j ↦ e (c (σ.symm j))
  let N₂ := hilbChartHomEquiv R B₂ m₂ c' A g
  let e₂u := (chartEquiv A (fun j ↦ (1 : A) ⊗ₜ[R] c' j) ⟨N₂.1, N₂.2.1⟩).1
  let e₁f : A ⊗[R] B₁ →ₗ[A] Fin m₁ → A :=
    { toFun := fun z i ↦ e₂u (lTensorAlgHom' R A e.toAlgHom z) (σ i)
      map_add' := fun z₁ z₂ ↦ funext fun i ↦ by simp [map_add]
      map_smul' := fun a z ↦ funext fun i ↦ by simp [map_smul] }
  (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c i)).symm
    ⟨e₁f, fun i ↦ funext fun i' ↦ by
      dsimp only [e₁f, LinearMap.coe_mk, AddHom.coe_mk]
      have hmap : lTensorAlgHom' R A e.toAlgHom ((1 : A) ⊗ₜ[R] c i) =
          (1 : A) ⊗ₜ[R] c' (σ i) := by
        simp [lTensorAlgHom', c']
      rw [hmap, chartEquiv_apply_apply_self, Pi.single_apply, Pi.single_apply]
      simp [σ.injective.eq_iff]⟩

private noncomputable def hilbChartCongrPoint {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (e : B₁ ≃ₐ[R] B₂) (σ : Fin m₁ ≃ Fin m₂) (c : Fin m₁ → B₁)
    (g : HilbChartRing R B₂ m₂ (fun j ↦ e (c (σ.symm j))) →ₐ[R] A) :
    {N : G(m₁, A ⊗[R] B₁; A) //
      N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] c i) ∧ N.hilbIdealLocus = ⊥} :=
  let c' : Fin m₂ → B₂ := fun j ↦ e (c (σ.symm j))
  let N₂ := hilbChartHomEquiv R B₂ m₂ c' A g
  let N₁ := hilbChartCongrChart R e σ c g
  ⟨N₁.1, N₁.2, (hilbIdealLocus_eq_bot_iff N₁.1).2
    ⟨(N₂.1.hilbIdeal N₂.2.2).comap
        (Algebra.TensorProduct.map (AlgHom.id R A) e.toAlgHom).toRingHom, by
      ext z
      rw [Submodule.restrictScalars_mem, Ideal.mem_comap, mem_hilbIdeal,
        ← ker_chartEquiv_apply _ ⟨N₂.1, N₂.2.1⟩, LinearMap.mem_ker, funext_iff]
      change (∀ j, _) ↔ z ∈ N₁.1.toSubmodule
      rw [show N₁.1.toSubmodule = LinearMap.ker
        (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c i) N₁).1 from
          (ker_chartEquiv_apply _ N₁).symm, LinearMap.mem_ker, funext_iff]
      simp only [N₁, hilbChartCongrChart, Equiv.apply_symm_apply, LinearMap.coe_mk,
        AddHom.coe_mk, lTensorAlgHom', Pi.zero_apply]
      exact ⟨fun h i ↦ h (σ i), fun h j ↦ by
        have hj := h (σ.symm j)
        rwa [Equiv.apply_symm_apply] at hj⟩⟩⟩

private noncomputable def hilbChartCongrHom {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (e : B₁ ≃ₐ[R] B₂) (σ : Fin m₁ ≃ Fin m₂) (c : Fin m₁ → B₁)
    (g : HilbChartRing R B₂ m₂ (fun j ↦ e (c (σ.symm j))) →ₐ[R] A) :
    HilbChartRing R B₁ m₁ c →ₐ[R] A :=
  (hilbChartHomEquiv R B₁ m₁ c A).symm (hilbChartCongrPoint R e σ c g)

private lemma hilbChartCongrHom_apply {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (e : B₁ ≃ₐ[R] B₂) (σ : Fin m₁ ≃ Fin m₂) (c : Fin m₁ → B₁)
    (g : HilbChartRing R B₂ m₂ (fun j ↦ e (c (σ.symm j))) →ₐ[R] A)
    (b₁ : B₁) (i : Fin m₁) :
    hilbChartCongrHom R e σ c g
      (hilbChartMk R B₁ m₁ c (ChartAlgebra.universalLinearMap R c b₁ i)) =
      g (hilbChartMk R B₂ m₂ (fun j ↦ e (c (σ.symm j)))
        (ChartAlgebra.universalLinearMap R (fun j ↦ e (c (σ.symm j))) (e b₁) (σ i))) := by
  let c' : Fin m₂ → B₂ := fun j ↦ e (c (σ.symm j))
  have h1 := chartEquiv_chartHomEquiv_apply_tmul c
    ((hilbChartCongrHom R e σ c g).comp (hilbChartMk R B₁ m₁ c)) b₁ i
  have hpt := (hilbChartHomEquiv R B₁ m₁ c A).apply_symm_apply (hilbChartCongrPoint R e σ c g)
  have h2 : chartHomEquiv R c A ((hilbChartCongrHom R e σ c g).comp (hilbChartMk R B₁ m₁ c)) =
      hilbChartCongrChart R e σ c g := by
    rw [← chart_hilbChartHomEquiv_eq]
    have hval : (hilbChartHomEquiv R B₁ m₁ c A (hilbChartCongrHom R e σ c g)).1 =
        (hilbChartCongrChart R e σ c g).1 := congrArg Subtype.val hpt
    exact Subtype.ext hval
  rw [← AlgHom.comp_apply, ← h1, h2]
  dsimp only [hilbChartCongrChart]
  rw [Equiv.apply_symm_apply]
  change (chartEquiv A (fun j ↦ (1 : A) ⊗ₜ[R] c' j)
    ⟨(hilbChartHomEquiv R B₂ m₂ c' A g).1, (hilbChartHomEquiv R B₂ m₂ c' A g).2.1⟩).1
    ((1 : A) ⊗ₜ[R] e b₁) (σ i) = _
  rw [chart_hilbChartHomEquiv_eq]
  exact chartEquiv_chartHomEquiv_apply_tmul c' (g.comp (hilbChartMk R B₂ m₂ c')) (e b₁) (σ i)

/-- Transporting `HilbChartRing` along an equality `c₁ = c₂` of basis tuples. -/
noncomputable def hilbChartRingEqEquiv {S : Type u} [CommRing S] [Algebra R S]
    {m : ℕ} {c₁ c₂ : Fin m → S} (h : c₁ = c₂) :
    HilbChartRing R S m c₁ ≃ₐ[R] HilbChartRing R S m c₂ :=
  h ▸ AlgEquiv.refl

/-- Action of `hilbChartRingEqEquiv R h` on the universal coordinate generators of
`HilbChartRing R S m c₁`. -/
@[simp]
theorem hilbChartRingEqEquiv_apply_mk {S : Type u} [CommRing S] [Algebra R S]
    {m : ℕ} {c₁ c₂ : Fin m → S} (h : c₁ = c₂) (s : S) (i : Fin m) :
    hilbChartRingEqEquiv R h
      (hilbChartMk R S m c₁ (ChartAlgebra.universalLinearMap R c₁ s i)) =
      hilbChartMk R S m c₂ (ChartAlgebra.universalLinearMap R c₂ s i) := by
  subst h
  rfl

/-- Transporting `HilbChartRing` along an `R`-algebra equivalence `e : B₁ ≃ₐ[R] B₂` and an index
equivalence `σ : Fin m₁ ≃ Fin m₂`. -/
noncomputable def hilbChartRingCongrEquiv {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂] {m₁ m₂ : ℕ} (e : B₁ ≃ₐ[R] B₂) (σ : Fin m₁ ≃ Fin m₂)
    (c : Fin m₁ → B₁) :
    HilbChartRing R B₁ m₁ c ≃ₐ[R] HilbChartRing R B₂ m₂ (fun j ↦ e (c (σ.symm j))) := by
  let c' : Fin m₂ → B₂ := fun j ↦ e (c (σ.symm j))
  have hc_back : (fun i ↦ e.symm (c' (σ.symm.symm i))) = c := by
    funext i; simp [c']
  let toMap : HilbChartRing R B₁ m₁ c →ₐ[R] HilbChartRing R B₂ m₂ c' :=
    hilbChartCongrHom R e σ c (AlgHom.id R _)
  let invMap : HilbChartRing R B₂ m₂ c' →ₐ[R] HilbChartRing R B₁ m₁ c :=
    (hilbChartRingEqEquiv R hc_back).toAlgHom.comp
      (hilbChartCongrHom R e.symm σ.symm c' (AlgHom.id R _))
  have hinv (b₂ : B₂) (j : Fin m₂) :
      invMap (hilbChartMk R B₂ m₂ c' (ChartAlgebra.universalLinearMap R c' b₂ j)) =
        hilbChartMk R B₁ m₁ c (ChartAlgebra.universalLinearMap R c (e.symm b₂) (σ.symm j)) := by
    change (hilbChartRingEqEquiv R hc_back)
      (hilbChartCongrHom R e.symm σ.symm c' (AlgHom.id R _)
        (hilbChartMk R B₂ m₂ c' (ChartAlgebra.universalLinearMap R c' b₂ j))) = _
    rw [hilbChartCongrHom_apply, AlgHom.id_apply, hilbChartRingEqEquiv_apply_mk]
  exact AlgEquiv.ofAlgHom toMap invMap
    (Ideal.Quotient.algHom_ext R <| ChartAlgebra.hom_ext R c' fun b₂ j ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← hilbChartMk_eq]
      rw [hinv, hilbChartCongrHom_apply]
      simp [c'])
    (Ideal.Quotient.algHom_ext R <| ChartAlgebra.hom_ext R c fun b₁ i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← hilbChartMk_eq]
      rw [hilbChartCongrHom_apply, AlgHom.id_apply, hinv]
      simp)

/-- Action of `hilbChartRingCongrEquiv R e σ c` on the universal coordinate generators of
`HilbChartRing R B₁ m₁ c`. -/
@[simp]
theorem hilbChartRingCongrEquiv_apply_mk {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂] {m₁ m₂ : ℕ} (e : B₁ ≃ₐ[R] B₂) (σ : Fin m₁ ≃ Fin m₂)
    (c : Fin m₁ → B₁) (b₁ : B₁) (i : Fin m₁) :
    hilbChartRingCongrEquiv R e σ c
      (hilbChartMk R B₁ m₁ c (ChartAlgebra.universalLinearMap R c b₁ i)) =
      hilbChartMk R B₂ m₂ (fun j ↦ e (c (σ.symm j)))
        (ChartAlgebra.universalLinearMap R (fun j ↦ e (c (σ.symm j))) (e b₁) (σ i)) := by
  change hilbChartCongrHom R e σ c (AlgHom.id R _)
    (hilbChartMk R B₁ m₁ c (ChartAlgebra.universalLinearMap R c b₁ i)) = _
  rw [hilbChartCongrHom_apply, AlgHom.id_apply]

/-- Length-`0` Hilbert chart ring is canonically isomorphic to `R`. -/
noncomputable def hilbChartRingZeroEquiv {S : Type u} [CommRing S] [Algebra R S]
    (c : Fin 0 → S) : HilbChartRing R S 0 c ≃ₐ[R] R := by
  let toMap : HilbChartRing R S 0 c →ₐ[R] R :=
    (hilbChartHomEquiv R S 0 c R).symm
      ⟨((chartEquiv R (fun i : Fin 0 ↦ (1 : R) ⊗ₜ[R] c i)).symm
        ⟨0, fun i ↦ Fin.elim0 i⟩).1,
       ((chartEquiv R (fun i : Fin 0 ↦ (1 : R) ⊗ₜ[R] c i)).symm
        ⟨0, fun i ↦ Fin.elim0 i⟩).2,
       (hilbIdealLocus_eq_bot_iff _).2 ⟨⊤, by
         rw [toSubmodule_chartEquiv_symm_apply, LinearMap.ker_zero]; rfl⟩⟩
  exact AlgEquiv.ofAlgHom toMap (Algebra.ofId R (HilbChartRing R S 0 c))
    (AlgHom.ext fun r ↦ by simp)
    (Ideal.Quotient.algHom_ext R <| ChartAlgebra.hom_ext R c fun _ i ↦ Fin.elim0 i)

/-- Length-`1` Hilbert chart ring at `c = fun _ ↦ 1` is canonically isomorphic to `S`. -/
noncomputable def hilbChartRingOneEquiv {S : Type u} [CommRing S] [Algebra R S] :
    HilbChartRing R S 1 (fun _ ↦ (1 : S)) ≃ₐ[R] S := by
  let c : Fin 1 → S := fun _ ↦ 1
  let eS : S ⊗[R] S →ₗ[S] Fin 1 → S :=
    { toFun := fun z _ ↦ Algebra.TensorProduct.lmul' R (S := S) z
      map_add' := fun z₁ z₂ ↦ funext fun _ ↦ map_add _ z₁ z₂
      map_smul' := fun s z ↦ funext fun _ ↦ by
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h₁ h₂ ⊢
          rw [smul_add, map_add, h₁, h₂, map_add, mul_add]
        | tmul a b =>
          change Algebra.TensorProduct.lmul' R (S := S) ((s * a) ⊗ₜ[R] b) =
            s * Algebra.TensorProduct.lmul' R (S := S) (a ⊗ₜ[R] b)
          simp [mul_assoc] }
  let NS : chart S (fun i ↦ (1 : S) ⊗ₜ[R] c i) :=
    (chartEquiv S (fun i ↦ (1 : S) ⊗ₜ[R] c i)).symm
      ⟨eS, fun i ↦ funext fun j ↦ by
        fin_cases i; fin_cases j
        change Algebra.TensorProduct.lmul' R (S := S) ((1 : S) ⊗ₜ[R] (1 : S)) = 1
        simp⟩
  let ptS : {N : G(1, S ⊗[R] S; S) //
      N ∈ chart S (fun i ↦ (1 : S) ⊗ₜ[R] c i) ∧ N.hilbIdealLocus = ⊥} :=
    ⟨NS.1, NS.2, (hilbIdealLocus_eq_bot_iff NS.1).2
      ⟨RingHom.ker (Algebra.TensorProduct.lmul' R (S := S)).toRingHom, by
        ext z
        rw [toSubmodule_chartEquiv_symm_apply, LinearMap.mem_ker, Submodule.restrictScalars_mem,
          RingHom.mem_ker]
        change Algebra.TensorProduct.lmul' R (S := S) z = 0 ↔
          (fun _ : Fin 1 ↦ Algebra.TensorProduct.lmul' R (S := S) z) = 0
        exact ⟨fun h ↦ funext fun _ ↦ h, fun h ↦ congrFun h 0⟩⟩⟩
  let toMap : HilbChartRing R S 1 c →ₐ[R] S :=
    (hilbChartHomEquiv R S 1 c S).symm ptS
  let invMap : S →ₐ[R] HilbChartRing R S 1 c :=
    { toFun := fun s ↦ hilbChartMk R S 1 c (ChartAlgebra.universalLinearMap R c s 0)
      map_one' := by
        have h := congrFun (ChartAlgebra.universalLinearMap_apply_self R c 0) 0
        change hilbChartMk R S 1 c (ChartAlgebra.universalLinearMap R c (c 0) 0) = 1
        rw [h, Pi.single_eq_same, map_one]
      map_mul' := fun s t ↦ by
        rw [hilbChartMk_universalLinearMap_mul]
        simp only [Fin.sum_univ_one, c, mul_one, mul_comm]
      map_zero' := by simp
      map_add' := fun s t ↦ by simp
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, map_smul]
        have h := congrFun (ChartAlgebra.universalLinearMap_apply_self R c 0) 0
        change r • hilbChartMk R S 1 c (ChartAlgebra.universalLinearMap R c (c 0) 0) = _
        rw [h, Pi.single_eq_same, map_one, Algebra.algebraMap_eq_smul_one] }
  have hto (s : S) : toMap (hilbChartMk R S 1 c (ChartAlgebra.universalLinearMap R c s 0)) = s := by
    have h1 := chartEquiv_chartHomEquiv_apply_tmul c (toMap.comp (hilbChartMk R S 1 c)) s 0
    have hpt := (hilbChartHomEquiv R S 1 c S).apply_symm_apply ptS
    have h2 : chartHomEquiv R c S (toMap.comp (hilbChartMk R S 1 c)) = NS := by
      rw [← chart_hilbChartHomEquiv_eq]
      have hval : (hilbChartHomEquiv R S 1 c S toMap).1 = NS.1 := congrArg Subtype.val hpt
      exact Subtype.ext hval
    rw [← AlgHom.comp_apply, ← h1, h2]
    dsimp only [NS]
    rw [Equiv.apply_symm_apply]
    change Algebra.TensorProduct.lmul' R (S := S) ((1 : S) ⊗ₜ[R] s) = s
    simp
  exact AlgEquiv.ofAlgHom toMap invMap
    (AlgHom.ext hto)
    (Ideal.Quotient.algHom_ext R <| ChartAlgebra.hom_ext R c fun s j ↦ by
      fin_cases j
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ← hilbChartMk_eq]
      change invMap (toMap (hilbChartMk R S 1 c (ChartAlgebra.universalLinearMap R c s 0))) =
        hilbChartMk R S 1 c (ChartAlgebra.universalLinearMap R c s 0)
      rw [hto]
      rfl)

private def prodChartBasis {B₁ B₂ : Type u} [Zero B₁] [Zero B₂] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂) : Fin (m₁ + m₂) → B₁ × B₂ :=
  Fin.addCases (fun i ↦ (c₁ i, 0)) (fun j ↦ (0, c₂ j))

private noncomputable def hilbChartProdToChart {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g₁ : HilbChartRing R B₁ m₁ c₁ →ₐ[R] A) (g₂ : HilbChartRing R B₂ m₂ c₂ →ₐ[R] A) :
    chart A (fun k ↦ (1 : A) ⊗ₜ[R] prodChartBasis c₁ c₂ k) :=
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  let N₁A := hilbChartHomEquiv R B₁ m₁ c₁ A g₁
  let N₂A := hilbChartHomEquiv R B₂ m₂ c₂ A g₂
  let e₁A := (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] c₁ i) ⟨N₁A.1, N₁A.2.1⟩).1
  let e₂A := (chartEquiv A (fun j ↦ (1 : A) ⊗ₜ[R] c₂ j) ⟨N₂A.1, N₂A.2.1⟩).1
  let eProdA : A ⊗[R] (B₁ × B₂) →ₗ[A] Fin (m₁ + m₂) → A :=
    { toFun := fun z k ↦
        Fin.addCases
          (fun i ↦ e₁A (lTensorAlgHom' R A (AlgHom.fst R B₁ B₂) z) i)
          (fun j ↦ e₂A (lTensorAlgHom' R A (AlgHom.snd R B₁ B₂) z) j) k
      map_add' := fun z₁ z₂ ↦ funext fun k ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [map_add]
      map_smul' := fun a z ↦ funext fun k ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [map_smul] }
  (chartEquiv A (fun k ↦ (1 : A) ⊗ₜ[R] cProd k)).symm
    ⟨eProdA, fun k ↦ funext fun k' ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k'
        · simp only [eProdA, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, cProd,
            prodChartBasis, lTensorAlgHom', Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            AlgHom.fst_apply]
          rw [chartEquiv_apply_apply_self, Pi.single_apply, Pi.single_apply]
          simp
        · simp only [eProdA, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left,
            Fin.addCases_right, cProd, prodChartBasis, lTensorAlgHom',
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.snd_apply]
          rw [TensorProduct.tmul_zero, map_zero, Pi.zero_apply,
            Pi.single_eq_of_ne (castAdd_ne_natAdd i j').symm]
      · refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k'
        · simp only [eProdA, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left,
            Fin.addCases_right, cProd, prodChartBasis, lTensorAlgHom',
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.fst_apply]
          rw [TensorProduct.tmul_zero, map_zero, Pi.zero_apply,
            Pi.single_eq_of_ne (castAdd_ne_natAdd i' j)]
        · simp only [eProdA, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, cProd,
            prodChartBasis, lTensorAlgHom', Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            AlgHom.snd_apply]
          rw [chartEquiv_apply_apply_self, Pi.single_apply, Pi.single_apply]
          simp⟩

private noncomputable def hilbChartProdToPoint {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g₁ : HilbChartRing R B₁ m₁ c₁ →ₐ[R] A) (g₂ : HilbChartRing R B₂ m₂ c₂ →ₐ[R] A) :
    {N : G(m₁ + m₂, A ⊗[R] (B₁ × B₂); A) //
      N ∈ chart A (fun k ↦ (1 : A) ⊗ₜ[R] prodChartBasis c₁ c₂ k) ∧
        N.hilbIdealLocus = ⊥} :=
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  let N₁A := hilbChartHomEquiv R B₁ m₁ c₁ A g₁
  let N₂A := hilbChartHomEquiv R B₂ m₂ c₂ A g₂
  let NProdA := hilbChartProdToChart R c₁ c₂ g₁ g₂
  ⟨NProdA.1, NProdA.2, (hilbIdealLocus_eq_bot_iff NProdA.1).2
    ⟨(N₁A.1.hilbIdeal N₁A.2.2).comap
        (Algebra.TensorProduct.map (AlgHom.id R A) (AlgHom.fst R B₁ B₂)).toRingHom ⊓
      (N₂A.1.hilbIdeal N₂A.2.2).comap
        (Algebra.TensorProduct.map (AlgHom.id R A) (AlgHom.snd R B₁ B₂)).toRingHom, by
      ext z
      rw [Submodule.restrictScalars_mem, Ideal.mem_inf, Ideal.mem_comap, Ideal.mem_comap,
        mem_hilbIdeal, mem_hilbIdeal,
        ← ker_chartEquiv_apply _ ⟨N₁A.1, N₁A.2.1⟩,
        ← ker_chartEquiv_apply _ ⟨N₂A.1, N₂A.2.1⟩, LinearMap.mem_ker, LinearMap.mem_ker,
        funext_iff, funext_iff]
      change ((∀ i, _) ∧ (∀ j, _)) ↔ z ∈ NProdA.1.toSubmodule
      rw [show NProdA.1.toSubmodule = LinearMap.ker
        (chartEquiv A (fun k ↦ (1 : A) ⊗ₜ[R] cProd k) NProdA).1 from
          (ker_chartEquiv_apply _ NProdA).symm, LinearMap.mem_ker, funext_iff]
      simp only [NProdA, hilbChartProdToChart, cProd, Equiv.apply_symm_apply, LinearMap.coe_mk,
        AddHom.coe_mk, lTensorAlgHom', Pi.zero_apply]
      constructor
      · intro ⟨h₁, h₂⟩ k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · rw [Fin.addCases_left]; exact h₁ i
        · rw [Fin.addCases_right]; exact h₂ j
      · intro h
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · have hi := h (Fin.castAdd m₂ i); rwa [Fin.addCases_left] at hi
        · have hj := h (Fin.natAdd m₁ j); rwa [Fin.addCases_right] at hj⟩⟩

private noncomputable def hilbChartProdToMap {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g₁ : HilbChartRing R B₁ m₁ c₁ →ₐ[R] A) (g₂ : HilbChartRing R B₂ m₂ c₂ →ₐ[R] A) :
    HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] A :=
  (hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) A).symm
    (hilbChartProdToPoint R c₁ c₂ g₁ g₂)

private lemma hilbChartProdToMap_castAdd {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g₁ : HilbChartRing R B₁ m₁ c₁ →ₐ[R] A) (g₂ : HilbChartRing R B₂ m₂ c₂ →ₐ[R] A)
    (b : B₁ × B₂) (i : Fin m₁) :
    hilbChartProdToMap R c₁ c₂ g₁ g₂
      (hilbChartMk R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂)
        (ChartAlgebra.universalLinearMap R (prodChartBasis c₁ c₂)
          b (Fin.castAdd m₂ i))) =
      g₁ (hilbChartMk R B₁ m₁ c₁ (ChartAlgebra.universalLinearMap R c₁ b.1 i)) := by
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  have h1 := chartEquiv_chartHomEquiv_apply_tmul cProd
    ((hilbChartProdToMap R c₁ c₂ g₁ g₂).comp (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd))
    b (Fin.castAdd m₂ i)
  have hpt := (hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd A).apply_symm_apply
    (hilbChartProdToPoint R c₁ c₂ g₁ g₂)
  have h2 : chartHomEquiv R cProd A
      ((hilbChartProdToMap R c₁ c₂ g₁ g₂).comp (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd)) =
      hilbChartProdToChart R c₁ c₂ g₁ g₂ := by
    rw [← chart_hilbChartHomEquiv_eq]
    have hval : (hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd A
        (hilbChartProdToMap R c₁ c₂ g₁ g₂)).1 =
        (hilbChartProdToChart R c₁ c₂ g₁ g₂).1 := congrArg Subtype.val hpt
    exact Subtype.ext hval
  rw [← AlgHom.comp_apply, ← h1, h2]
  dsimp only [hilbChartProdToChart, cProd]
  rw [Equiv.apply_symm_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, lTensorAlgHom',
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.fst_apply]
  rw [chart_hilbChartHomEquiv_eq]
  exact chartEquiv_chartHomEquiv_apply_tmul c₁ (g₁.comp (hilbChartMk R B₁ m₁ c₁)) b.1 i

private lemma hilbChartProdToMap_natAdd {B₁ B₂ A : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing A] [Algebra R B₁] [Algebra R B₂] [Algebra R A] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g₁ : HilbChartRing R B₁ m₁ c₁ →ₐ[R] A) (g₂ : HilbChartRing R B₂ m₂ c₂ →ₐ[R] A)
    (b : B₁ × B₂) (j : Fin m₂) :
    hilbChartProdToMap R c₁ c₂ g₁ g₂
      (hilbChartMk R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂)
        (ChartAlgebra.universalLinearMap R (prodChartBasis c₁ c₂)
          b (Fin.natAdd m₁ j))) =
      g₂ (hilbChartMk R B₂ m₂ c₂ (ChartAlgebra.universalLinearMap R c₂ b.2 j)) := by
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  have h1 := chartEquiv_chartHomEquiv_apply_tmul cProd
    ((hilbChartProdToMap R c₁ c₂ g₁ g₂).comp (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd))
    b (Fin.natAdd m₁ j)
  have hpt := (hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd A).apply_symm_apply
    (hilbChartProdToPoint R c₁ c₂ g₁ g₂)
  have h2 : chartHomEquiv R cProd A
      ((hilbChartProdToMap R c₁ c₂ g₁ g₂).comp (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd)) =
      hilbChartProdToChart R c₁ c₂ g₁ g₂ := by
    rw [← chart_hilbChartHomEquiv_eq]
    have hval : (hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd A
        (hilbChartProdToMap R c₁ c₂ g₁ g₂)).1 =
        (hilbChartProdToChart R c₁ c₂ g₁ g₂).1 := congrArg Subtype.val hpt
    exact Subtype.ext hval
  rw [← AlgHom.comp_apply, ← h1, h2]
  dsimp only [hilbChartProdToChart, cProd]
  rw [Equiv.apply_symm_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, lTensorAlgHom',
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.snd_apply]
  rw [chart_hilbChartHomEquiv_eq]
  exact chartEquiv_chartHomEquiv_apply_tmul c₂ (g₂.comp (hilbChartMk R B₂ m₂ c₂)) b.2 j

private lemma hilbChartProdVanish₁ {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂] {m₁ m₂ : ℕ} (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (b₁ : B₁) (j : Fin m₂) :
    hilbChartMk R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂)
      (ChartAlgebra.universalLinearMap R (prodChartBasis c₁ c₂)
        (b₁, (0 : B₂)) (Fin.natAdd m₁ j)) = 0 := by
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  have hmul : ((1 : B₁), (0 : B₂)) * (b₁, (0 : B₂)) = (b₁, (0 : B₂)) := by ext <;> simp
  change hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd
    (ChartAlgebra.universalLinearMap R cProd (b₁, (0 : B₂)) (Fin.natAdd m₁ j)) = 0
  rw [← hmul, hilbChartMk_universalLinearMap_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) k
  · have hc : ((1 : B₁), (0 : B₂)) * cProd (Fin.castAdd m₂ i) = cProd (Fin.castAdd m₂ i) := by
      simp only [cProd, prodChartBasis, Fin.addCases_left, Prod.mk_mul_mk, one_mul, mul_zero]
    rw [hc, congrFun (ChartAlgebra.universalLinearMap_apply_self R cProd (Fin.castAdd m₂ i)) _,
      Pi.single_eq_of_ne (castAdd_ne_natAdd i j).symm, map_zero, mul_zero]
  · have hc : ((1 : B₁), (0 : B₂)) * cProd (Fin.natAdd m₁ j') = 0 := by
      simp only [cProd, prodChartBasis, Fin.addCases_right, Prod.mk_mul_mk, mul_zero, zero_mul]; rfl
    rw [hc, map_zero, Pi.zero_apply, map_zero, mul_zero]

private lemma hilbChartProdVanish₂ {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂] {m₁ m₂ : ℕ} (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (b₂ : B₂) (i : Fin m₁) :
    hilbChartMk R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂)
      (ChartAlgebra.universalLinearMap R (prodChartBasis c₁ c₂)
        ((0 : B₁), b₂) (Fin.castAdd m₂ i)) = 0 := by
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  have hmul : ((0 : B₁), (1 : B₂)) * ((0 : B₁), b₂) = ((0 : B₁), b₂) := by ext <;> simp
  change hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd
    (ChartAlgebra.universalLinearMap R cProd ((0 : B₁), b₂) (Fin.castAdd m₂ i)) = 0
  rw [← hmul, hilbChartMk_universalLinearMap_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  refine Fin.addCases (fun i' ↦ ?_) (fun j ↦ ?_) k
  · have hc : ((0 : B₁), (1 : B₂)) * cProd (Fin.castAdd m₂ i') = 0 := by
      simp only [cProd, prodChartBasis, Fin.addCases_left, Prod.mk_mul_mk, zero_mul, mul_zero]; rfl
    rw [hc, map_zero, Pi.zero_apply, map_zero, mul_zero]
  · have hc : ((0 : B₁), (1 : B₂)) * cProd (Fin.natAdd m₁ j) = cProd (Fin.natAdd m₁ j) := by
      simp only [cProd, prodChartBasis, Fin.addCases_right, Prod.mk_mul_mk, zero_mul, one_mul]
    rw [hc, congrFun (ChartAlgebra.universalLinearMap_apply_self R cProd (Fin.natAdd m₁ j)) _,
      Pi.single_eq_of_ne (castAdd_ne_natAdd i j), map_zero, mul_zero]

private noncomputable def hilbChartProdFstChart {B₁ B₂ C : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing C] [Algebra R B₁] [Algebra R B₂] [Algebra R C] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g : HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] C) :
    chart C (fun i ↦ (1 : C) ⊗ₜ[R] c₁ i) :=
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  let NC := hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd C g
  let eC := (chartEquiv C (fun k ↦ (1 : C) ⊗ₜ[R] cProd k) ⟨NC.1, NC.2.1⟩).1
  let inl₁ : B₁ →ₗ[R] B₁ × B₂ := LinearMap.inl R B₁ B₂
  let eC₁ : C ⊗[R] B₁ →ₗ[C] Fin m₁ → C :=
    { toFun := fun z i ↦ eC (inl₁.baseChange C z) (Fin.castAdd m₂ i)
      map_add' := fun z₁ z₂ ↦ funext fun i ↦ by simp [map_add]
      map_smul' := fun c z ↦ funext fun i ↦ by simp [map_smul] }
  (chartEquiv C (fun i ↦ (1 : C) ⊗ₜ[R] c₁ i)).symm
    ⟨eC₁, fun i ↦ funext fun i' ↦ by
      dsimp only [eC₁, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearMap.baseChange_tmul]
      have harg : (1 : C) ⊗ₜ[R] inl₁ (c₁ i) = (1 : C) ⊗ₜ[R] cProd (Fin.castAdd m₂ i) := by
        simp [cProd, prodChartBasis, inl₁]
      rw [harg, chartEquiv_apply_apply_self, Pi.single_apply, Pi.single_apply]
      simp⟩

private noncomputable def hilbChartProdFstPoint {B₁ B₂ C : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing C] [Algebra R B₁] [Algebra R B₂] [Algebra R C] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g : HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] C) :
    {N : G(m₁, C ⊗[R] B₁; C) //
      N ∈ chart C (fun i ↦ (1 : C) ⊗ₜ[R] c₁ i) ∧ N.hilbIdealLocus = ⊥} :=
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  let NC := hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd C g
  let eC := (chartEquiv C (fun k ↦ (1 : C) ⊗ₜ[R] cProd k) ⟨NC.1, NC.2.1⟩).1
  let inl₁ : B₁ →ₗ[R] B₁ × B₂ := LinearMap.inl R B₁ B₂
  let NC₁ := hilbChartProdFstChart R c₁ c₂ g
  have heC_inl_nat (z : C ⊗[R] B₁) (j : Fin m₂) :
      eC (inl₁.baseChange C z) (Fin.natAdd m₁ j) = 0 := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | tmul a b₁ =>
      have hs : inl₁.baseChange C (a ⊗ₜ[R] b₁) = a • ((1 : C) ⊗ₜ[R] (b₁, (0 : B₂))) := by
        rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
      rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]
      have h : eC ((1 : C) ⊗ₜ[R] (b₁, (0 : B₂))) (Fin.natAdd m₁ j) =
          g (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd
            (ChartAlgebra.universalLinearMap R cProd (b₁, (0 : B₂)) (Fin.natAdd m₁ j))) := by
        dsimp only [eC, NC]
        rw [chart_hilbChartHomEquiv_eq]
        exact chartEquiv_chartHomEquiv_apply_tmul cProd
          (g.comp (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd)) (b₁, (0 : B₂)) (Fin.natAdd m₁ j)
      rw [h, hilbChartProdVanish₁ R c₁ c₂ b₁ j, map_zero, mul_zero]
  ⟨NC₁.1, NC₁.2,
    (hilbIdealLocus_eq_bot_iff_forall_mul_mem NC₁.1).2 fun s z hz ↦ by
      rw [show NC₁.1.toSubmodule = LinearMap.ker
        (chartEquiv C (fun i ↦ (1 : C) ⊗ₜ[R] c₁ i) NC₁).1 from
          (ker_chartEquiv_apply _ NC₁).symm, LinearMap.mem_ker] at hz ⊢
      simp only [NC₁, hilbChartProdFstChart, Equiv.apply_symm_apply] at hz ⊢
      have hzC : inl₁.baseChange C z ∈ NC.1.toSubmodule := by
        rw [← ker_chartEquiv_apply _ ⟨NC.1, NC.2.1⟩, LinearMap.mem_ker]
        funext k
        refine Fin.addCases (fun i ↦ congrFun hz i) (fun j ↦ heC_inl_nat z j) k
      have hmulC := (hilbIdealLocus_eq_bot_iff_forall_mul_mem _).1 NC.2.2 (s, (0 : B₂)) hzC
      rw [← ker_chartEquiv_apply _ ⟨NC.1, NC.2.1⟩, LinearMap.mem_ker] at hmulC
      have hrel (w : C ⊗[R] B₁) : inl₁.baseChange C (((1 : C) ⊗ₜ[R] s) * w) =
          ((1 : C) ⊗ₜ[R] (s, (0 : B₂))) * inl₁.baseChange C w := by
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, inl₁]
      funext i
      change eC (inl₁.baseChange C (((1 : C) ⊗ₜ[R] s) * z)) (Fin.castAdd m₂ i) = 0
      rw [hrel z, congrFun hmulC (Fin.castAdd m₂ i), Pi.zero_apply]⟩

private noncomputable def hilbChartProdFst {B₁ B₂ C : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing C] [Algebra R B₁] [Algebra R B₂] [Algebra R C] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g : HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] C) :
    HilbChartRing R B₁ m₁ c₁ →ₐ[R] C :=
  (hilbChartHomEquiv R B₁ m₁ c₁ C).symm (hilbChartProdFstPoint R c₁ c₂ g)

private noncomputable def hilbChartProdSndChart {B₁ B₂ C : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing C] [Algebra R B₁] [Algebra R B₂] [Algebra R C] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g : HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] C) :
    chart C (fun j ↦ (1 : C) ⊗ₜ[R] c₂ j) :=
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  let NC := hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd C g
  let eC := (chartEquiv C (fun k ↦ (1 : C) ⊗ₜ[R] cProd k) ⟨NC.1, NC.2.1⟩).1
  let inr₂ : B₂ →ₗ[R] B₁ × B₂ := LinearMap.inr R B₁ B₂
  let eC₂ : C ⊗[R] B₂ →ₗ[C] Fin m₂ → C :=
    { toFun := fun z j ↦ eC (inr₂.baseChange C z) (Fin.natAdd m₁ j)
      map_add' := fun z₁ z₂ ↦ funext fun j ↦ by simp [map_add]
      map_smul' := fun c z ↦ funext fun j ↦ by simp [map_smul] }
  (chartEquiv C (fun j ↦ (1 : C) ⊗ₜ[R] c₂ j)).symm
    ⟨eC₂, fun j ↦ funext fun j' ↦ by
      dsimp only [eC₂, LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearMap.baseChange_tmul]
      have harg : (1 : C) ⊗ₜ[R] inr₂ (c₂ j) = (1 : C) ⊗ₜ[R] cProd (Fin.natAdd m₁ j) := by
        simp [cProd, prodChartBasis, inr₂]
      rw [harg, chartEquiv_apply_apply_self, Pi.single_apply, Pi.single_apply]
      simp⟩

private noncomputable def hilbChartProdSndPoint {B₁ B₂ C : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing C] [Algebra R B₁] [Algebra R B₂] [Algebra R C] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g : HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] C) :
    {N : G(m₂, C ⊗[R] B₂; C) //
      N ∈ chart C (fun j ↦ (1 : C) ⊗ₜ[R] c₂ j) ∧ N.hilbIdealLocus = ⊥} :=
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  let NC := hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd C g
  let eC := (chartEquiv C (fun k ↦ (1 : C) ⊗ₜ[R] cProd k) ⟨NC.1, NC.2.1⟩).1
  let inr₂ : B₂ →ₗ[R] B₁ × B₂ := LinearMap.inr R B₁ B₂
  let NC₂ := hilbChartProdSndChart R c₁ c₂ g
  have heC_inr_cast (z : C ⊗[R] B₂) (i : Fin m₁) :
      eC (inr₂.baseChange C z) (Fin.castAdd m₂ i) = 0 := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | tmul a b₂ =>
      have hs : inr₂.baseChange C (a ⊗ₜ[R] b₂) = a • ((1 : C) ⊗ₜ[R] ((0 : B₁), b₂)) := by
        rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
      rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]
      have h : eC ((1 : C) ⊗ₜ[R] ((0 : B₁), b₂)) (Fin.castAdd m₂ i) =
          g (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd
            (ChartAlgebra.universalLinearMap R cProd ((0 : B₁), b₂) (Fin.castAdd m₂ i))) := by
        dsimp only [eC, NC]
        rw [chart_hilbChartHomEquiv_eq]
        exact chartEquiv_chartHomEquiv_apply_tmul cProd
          (g.comp (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd)) ((0 : B₁), b₂) (Fin.castAdd m₂ i)
      rw [h, hilbChartProdVanish₂ R c₁ c₂ b₂ i, map_zero, mul_zero]
  ⟨NC₂.1, NC₂.2,
    (hilbIdealLocus_eq_bot_iff_forall_mul_mem NC₂.1).2 fun s z hz ↦ by
      rw [show NC₂.1.toSubmodule = LinearMap.ker
        (chartEquiv C (fun j ↦ (1 : C) ⊗ₜ[R] c₂ j) NC₂).1 from
          (ker_chartEquiv_apply _ NC₂).symm, LinearMap.mem_ker] at hz ⊢
      simp only [NC₂, hilbChartProdSndChart, Equiv.apply_symm_apply] at hz ⊢
      have hzC : inr₂.baseChange C z ∈ NC.1.toSubmodule := by
        rw [← ker_chartEquiv_apply _ ⟨NC.1, NC.2.1⟩, LinearMap.mem_ker]
        funext k
        refine Fin.addCases (fun i ↦ heC_inr_cast z i) (fun j ↦ congrFun hz j) k
      have hmulC := (hilbIdealLocus_eq_bot_iff_forall_mul_mem _).1 NC.2.2 ((0 : B₁), s) hzC
      rw [← ker_chartEquiv_apply _ ⟨NC.1, NC.2.1⟩, LinearMap.mem_ker] at hmulC
      have hrel (w : C ⊗[R] B₂) : inr₂.baseChange C (((1 : C) ⊗ₜ[R] s) * w) =
          ((1 : C) ⊗ₜ[R] ((0 : B₁), s)) * inr₂.baseChange C w := by
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
        | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, inr₂]
      funext j
      change eC (inr₂.baseChange C (((1 : C) ⊗ₜ[R] s) * z)) (Fin.natAdd m₁ j) = 0
      rw [hrel z, congrFun hmulC (Fin.natAdd m₁ j), Pi.zero_apply]⟩

private noncomputable def hilbChartProdSnd {B₁ B₂ C : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing C] [Algebra R B₁] [Algebra R B₂] [Algebra R C] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g : HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] C) :
    HilbChartRing R B₂ m₂ c₂ →ₐ[R] C :=
  (hilbChartHomEquiv R B₂ m₂ c₂ C).symm (hilbChartProdSndPoint R c₁ c₂ g)

private lemma hilbChartProdFst_apply {B₁ B₂ C : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing C] [Algebra R B₁] [Algebra R B₂] [Algebra R C] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g : HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] C)
    (b₁ : B₁) (i : Fin m₁) :
    hilbChartProdFst R c₁ c₂ g
      (hilbChartMk R B₁ m₁ c₁ (ChartAlgebra.universalLinearMap R c₁ b₁ i)) =
      g (hilbChartMk R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂)
        (ChartAlgebra.universalLinearMap R (prodChartBasis c₁ c₂)
          (b₁, (0 : B₂)) (Fin.castAdd m₂ i))) := by
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  have h1 := chartEquiv_chartHomEquiv_apply_tmul c₁
    ((hilbChartProdFst R c₁ c₂ g).comp (hilbChartMk R B₁ m₁ c₁)) b₁ i
  have hpt := (hilbChartHomEquiv R B₁ m₁ c₁ C).apply_symm_apply
    (hilbChartProdFstPoint R c₁ c₂ g)
  have h2 : chartHomEquiv R c₁ C
      ((hilbChartProdFst R c₁ c₂ g).comp (hilbChartMk R B₁ m₁ c₁)) =
      hilbChartProdFstChart R c₁ c₂ g := by
    rw [← chart_hilbChartHomEquiv_eq]
    have hval : (hilbChartHomEquiv R B₁ m₁ c₁ C (hilbChartProdFst R c₁ c₂ g)).1 =
        (hilbChartProdFstChart R c₁ c₂ g).1 := congrArg Subtype.val hpt
    exact Subtype.ext hval
  rw [← AlgHom.comp_apply, ← h1, h2]
  dsimp only [hilbChartProdFstChart]
  rw [Equiv.apply_symm_apply]
  change (chartEquiv C (fun k ↦ (1 : C) ⊗ₜ[R] cProd k)
    ⟨(hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd C g).1,
     (hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd C g).2.1⟩).1
    ((LinearMap.inl R B₁ B₂).baseChange C ((1 : C) ⊗ₜ[R] b₁)) (Fin.castAdd m₂ i) = _
  rw [LinearMap.baseChange_tmul, chart_hilbChartHomEquiv_eq]
  exact chartEquiv_chartHomEquiv_apply_tmul cProd
    (g.comp (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd)) (b₁, (0 : B₂)) (Fin.castAdd m₂ i)

private lemma hilbChartProdSnd_apply {B₁ B₂ C : Type u} [CommRing B₁] [CommRing B₂]
    [CommRing C] [Algebra R B₁] [Algebra R B₂] [Algebra R C] {m₁ m₂ : ℕ}
    (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂)
    (g : HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) →ₐ[R] C)
    (b₂ : B₂) (j : Fin m₂) :
    hilbChartProdSnd R c₁ c₂ g
      (hilbChartMk R B₂ m₂ c₂ (ChartAlgebra.universalLinearMap R c₂ b₂ j)) =
      g (hilbChartMk R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂)
        (ChartAlgebra.universalLinearMap R (prodChartBasis c₁ c₂)
          ((0 : B₁), b₂) (Fin.natAdd m₁ j))) := by
  let cProd : Fin (m₁ + m₂) → B₁ × B₂ := prodChartBasis c₁ c₂
  have h1 := chartEquiv_chartHomEquiv_apply_tmul c₂
    ((hilbChartProdSnd R c₁ c₂ g).comp (hilbChartMk R B₂ m₂ c₂)) b₂ j
  have hpt := (hilbChartHomEquiv R B₂ m₂ c₂ C).apply_symm_apply
    (hilbChartProdSndPoint R c₁ c₂ g)
  have h2 : chartHomEquiv R c₂ C
      ((hilbChartProdSnd R c₁ c₂ g).comp (hilbChartMk R B₂ m₂ c₂)) =
      hilbChartProdSndChart R c₁ c₂ g := by
    rw [← chart_hilbChartHomEquiv_eq]
    have hval : (hilbChartHomEquiv R B₂ m₂ c₂ C (hilbChartProdSnd R c₁ c₂ g)).1 =
        (hilbChartProdSndChart R c₁ c₂ g).1 := congrArg Subtype.val hpt
    exact Subtype.ext hval
  rw [← AlgHom.comp_apply, ← h1, h2]
  dsimp only [hilbChartProdSndChart]
  rw [Equiv.apply_symm_apply]
  change (chartEquiv C (fun k ↦ (1 : C) ⊗ₜ[R] cProd k)
    ⟨(hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd C g).1,
     (hilbChartHomEquiv R (B₁ × B₂) (m₁ + m₂) cProd C g).2.1⟩).1
    ((LinearMap.inr R B₁ B₂).baseChange C ((1 : C) ⊗ₜ[R] b₂)) (Fin.natAdd m₁ j) = _
  rw [LinearMap.baseChange_tmul, chart_hilbChartHomEquiv_eq]
  exact chartEquiv_chartHomEquiv_apply_tmul cProd
    (g.comp (hilbChartMk R (B₁ × B₂) (m₁ + m₂) cProd)) ((0 : B₁), b₂) (Fin.natAdd m₁ j)

/-- Binary product decomposition of affine Hilbert charts:
`HilbChartRing R (B₁ × B₂) (m₁ + m₂) cProd ≃ₐ[R] HilbChartRing R B₁ m₁ c₁ ⊗[R]
HilbChartRing R B₂ m₂ c₂`. -/
noncomputable def hilbChartRingProdEquiv {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    [Algebra R B₁] [Algebra R B₂] {m₁ m₂ : ℕ} (c₁ : Fin m₁ → B₁) (c₂ : Fin m₂ → B₂) :
    HilbChartRing R (B₁ × B₂) (m₁ + m₂)
      (Fin.addCases (fun i ↦ (c₁ i, (0 : B₂))) (fun j ↦ ((0 : B₁), c₂ j))) ≃ₐ[R]
      HilbChartRing R B₁ m₁ c₁ ⊗[R] HilbChartRing R B₂ m₂ c₂ := by
  change HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂) ≃ₐ[R] _
  let toMap := hilbChartProdToMap R c₁ c₂
    (Algebra.TensorProduct.includeLeft (R := R) (S := R)
      (A := HilbChartRing R B₁ m₁ c₁) (B := HilbChartRing R B₂ m₂ c₂))
    (Algebra.TensorProduct.includeRight (R := R)
      (A := HilbChartRing R B₁ m₁ c₁) (B := HilbChartRing R B₂ m₂ c₂))
  let f₁ := hilbChartProdFst R c₁ c₂
    (AlgHom.id R (HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂)))
  let f₂ := hilbChartProdSnd R c₁ c₂
    (AlgHom.id R (HilbChartRing R (B₁ × B₂) (m₁ + m₂) (prodChartBasis c₁ c₂)))
  let invMap := Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _
  refine AlgEquiv.ofAlgHom toMap invMap
    (Algebra.TensorProduct.ext
      (Ideal.Quotient.algHom_ext R <| ChartAlgebra.hom_ext R c₁ fun b₁ i ↦ ?_)
      (Ideal.Quotient.algHom_ext R <| ChartAlgebra.hom_ext R c₂ fun b₂ j ↦ ?_))
    (Ideal.Quotient.algHom_ext R <| ChartAlgebra.hom_ext R (prodChartBasis c₁ c₂) fun b k ↦ ?_)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
      ← hilbChartMk_eq, invMap, Algebra.TensorProduct.lift_tmul, map_one, mul_one, f₁,
      hilbChartProdFst_apply, toMap, hilbChartProdToMap_castAdd]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_restrictScalars',
      Algebra.TensorProduct.includeRight_apply, ← hilbChartMk_eq, invMap,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, f₂, hilbChartProdSnd_apply, toMap,
      hilbChartProdToMap_natAdd]
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← hilbChartMk_eq, toMap]
      rw [hilbChartProdToMap_castAdd]
      simp only [invMap, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
        map_one, mul_one, f₁, hilbChartProdFst_apply, AlgHom.id_apply]
      have hb : b = (b.1, (0 : B₂)) + ((0 : B₁), b.2) := by ext <;> simp
      conv_rhs => rw [hb]
      rw [map_add, Pi.add_apply, map_add, hilbChartProdVanish₂ R c₁ c₂ b.2 i, add_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← hilbChartMk_eq, toMap]
      rw [hilbChartProdToMap_natAdd]
      simp only [invMap, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
        map_one, one_mul, f₂, hilbChartProdSnd_apply, AlgHom.id_apply]
      have hb : b = (b.1, (0 : B₂)) + ((0 : B₁), b.2) := by ext <;> simp
      conv_rhs => rw [hb]
      rw [map_add, Pi.add_apply, map_add, hilbChartProdVanish₁ R c₁ c₂ b.1 j, zero_add]

/-- The tensor product of two `K`-algebras whose spectra are smooth of relative dimensions `d₁` and
`d₂` over `Spec K` has spectrum smooth of relative dimension `d₁ + d₂`. -/
theorem smoothOfRelativeDimension_spec_tensorProduct {K R₁ R₂ : Type u} [Field K]
    [CommRing R₁] [CommRing R₂] [Algebra K R₁] [Algebra K R₂] {d₁ d₂ : ℕ}
    [SmoothOfRelativeDimension d₁ (Spec.map (CommRingCat.ofHom (algebraMap K R₁)))]
    [SmoothOfRelativeDimension d₂ (Spec.map (CommRingCat.ofHom (algebraMap K R₂)))] :
    SmoothOfRelativeDimension (d₁ + d₂)
      (Spec.map (CommRingCat.ofHom (algebraMap K (R₁ ⊗[K] R₂)))) := by
  have h1 : SmoothOfRelativeDimension (d₂ + d₁)
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K R₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap K R₂))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K R₁))) := inferInstance
  have h2 : SmoothOfRelativeDimension (d₁ + d₂)
      ((pullbackSpecIso K R₁ R₂).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (R₁ ⊗[K] R₂)))) := by
    rw [pullbackSpecIso_hom_base, Nat.add_comm]
    exact h1
  have h3 : SmoothOfRelativeDimension (0 + (d₁ + d₂))
      ((pullbackSpecIso K R₁ R₂).inv ≫ (pullbackSpecIso K R₁ R₂).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (R₁ ⊗[K] R₂)))) := inferInstance
  simpa only [Iso.inv_hom_id_assoc, zero_add] using h3

/-- Smoothness of relative dimension for a `Spec`-morphism transported along a `K`-algebra
equivalence. -/
theorem smoothOfRelativeDimension_spec_of_algEquiv {K R₁ R₂ : Type u} [Field K]
    [CommRing R₁] [CommRing R₂] [Algebra K R₁] [Algebra K R₂] {d : ℕ} (e : R₁ ≃ₐ[K] R₂)
    [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K R₂)))] :
    SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap K R₁))) := by
  let iso : Spec (.of R₂) ≅ Spec (.of R₁) := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  have hcomp : iso.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap K R₂)) =
      Spec.map (CommRingCat.ofHom (algebraMap K R₁)) := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R₂)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact e.symm.commutes c
  rw [← hcomp]
  have : SmoothOfRelativeDimension (0 + d)
      (iso.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap K R₂))) := inferInstance
  simpa only [zero_add] using this

/-- Finite-product Hilbert chart smoothness: if each `Spec (HilbChartRing K (B i) (m i) (c i))` is
smooth of relative dimension `d i` over `Spec K`, then the combined product chart for
`∀ i : Fin r, B i` is smooth of relative dimension `∑ i, d i`. -/
theorem smoothOfRelativeDimension_hilbChartRing_pi {K : Type u} [Field K] :
    ∀ (r : ℕ) (B : Fin r → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
      (m : Fin r → ℕ) (c : ∀ i, Fin (m i) → B i) (d : Fin r → ℕ)
      (eIdx : (Σ i : Fin r, Fin (m i)) ≃ Fin (∑ i, m i)),
      (∀ i, SmoothOfRelativeDimension (d i)
        (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K (B i) (m i) (c i)))))) →
      SmoothOfRelativeDimension (∑ i, d i)
        (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K (∀ i, B i) (∑ i, m i)
          (fun k ↦ Pi.single (eIdx.symm k).1 (c (eIdx.symm k).1 (eIdx.symm k).2)))))) := by
  intro r
  induction r with
  | zero =>
    intro B _ _ m c d eIdx _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have : SmoothOfRelativeDimension 0 (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
      have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
        rw [← Spec.map_id]; rfl
      rw [hid]; infer_instance
    exact smoothOfRelativeDimension_spec_of_algEquiv (hilbChartRingZeroEquiv K _)
  | succ r ih =>
    intro B _ _ m c d eIdx hsm
    let B' : Fin r → Type u := fun i ↦ B i.castSucc
    let m' : Fin r → ℕ := fun i ↦ m i.castSucc
    let c' : ∀ i, Fin (m' i) → B' i := fun i ↦ c i.castSucc
    let d' : Fin r → ℕ := fun i ↦ d i.castSucc
    let ePi : (∀ i : Fin (r + 1), B i) ≃ₐ[K] (∀ i : Fin r, B' i) × B (Fin.last r) :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last r))
        invFun := fun p ↦ Fin.lastCases p.2 p.1
        left_inv := fun f ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        right_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp) (by simp)
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hsum : ∑ i : Fin (r + 1), m i = (∑ i : Fin r, m' i) + m (Fin.last r) :=
      Fin.sum_univ_castSucc m
    have hdsum : ∑ i : Fin (r + 1), d i = (∑ i : Fin r, d' i) + d (Fin.last r) :=
      Fin.sum_univ_castSucc d
    let eIdx' : (Σ i : Fin r, Fin (m' i)) ≃ Fin (∑ i : Fin r, m' i) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let eSig : (Σ i : Fin (r + 1), Fin (m i)) ≃
        Fin (∑ i : Fin r, m' i) ⊕ Fin (m (Fin.last r)) :=
      { toFun := fun ⟨i, j⟩ ↦
          Fin.lastCases (motive := fun i ↦ Fin (m i) → _)
            (fun j ↦ Sum.inr j) (fun i' j ↦ Sum.inl (eIdx' ⟨i', j⟩)) i j
        invFun := Sum.elim
          (fun k ↦ ⟨(eIdx'.symm k).1.castSucc, (eIdx'.symm k).2⟩)
          (fun j ↦ ⟨Fin.last r, j⟩)
        left_inv := fun ⟨i, j⟩ ↦ by
          revert j
          refine Fin.lastCases ?_ ?_ i
          · intro j; simp
          · intro i' j
            simp only [Fin.lastCases_castSucc, Sum.elim_inl]
            have h := eIdx'.symm_apply_apply ⟨i', j⟩
            cases h' : eIdx'.symm (eIdx' ⟨i', j⟩)
            rw [h'] at h
            cases h
            rfl
        right_inv := fun s ↦ by
          cases s with
          | inl k => simp
          | inr j => simp }
    let σ : Fin (∑ i : Fin (r + 1), m i) ≃ Fin ((∑ i : Fin r, m' i) + m (Fin.last r)) :=
      (eIdx.symm.trans eSig).trans finSumFinEquiv
    let cAll : Fin (∑ i : Fin (r + 1), m i) → (∀ i : Fin (r + 1), B i) :=
      fun k ↦ Pi.single (eIdx.symm k).1 (c (eIdx.symm k).1 (eIdx.symm k).2)
    let cInit : Fin (∑ i : Fin r, m' i) → (∀ i : Fin r, B' i) :=
      fun k ↦ Pi.single (eIdx'.symm k).1 (c' (eIdx'.symm k).1 (eIdx'.symm k).2)
    let cProd : Fin ((∑ i : Fin r, m' i) + m (Fin.last r)) →
        (∀ i : Fin r, B' i) × B (Fin.last r) :=
      Fin.addCases (fun i ↦ (cInit i, 0)) (fun j ↦ (0, c (Fin.last r) j))
    have hc_eq : (fun k ↦ ePi (cAll (σ.symm k))) = cProd := by
      funext k
      have hsymm : eIdx.symm (σ.symm k) = eSig.symm (finSumFinEquiv.symm k) := by
        simp [σ]
      dsimp only [cAll]
      rw [hsymm]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · rw [finSumFinEquiv_symm_apply_castAdd]
        simp only [cProd, Fin.addCases_left, eSig, Equiv.coe_fn_symm_mk, Sum.elim_inl]
        refine Prod.ext (funext fun t ↦ ?_) ?_
        · by_cases h : t = (eIdx'.symm i).1
          · rw [h]
            change (Pi.single (eIdx'.symm i).1.castSucc
              (c (eIdx'.symm i).1.castSucc (eIdx'.symm i).2) : ∀ j, B j)
              (eIdx'.symm i).1.castSucc =
              Pi.single (eIdx'.symm i).1 (c' (eIdx'.symm i).1 (eIdx'.symm i).2) (eIdx'.symm i).1
            rw [Pi.single_eq_same, Pi.single_eq_same]
          · have hne : t.castSucc ≠ (eIdx'.symm i).1.castSucc := fun hc ↦ h (Fin.castSucc_inj.1 hc)
            change (Pi.single (eIdx'.symm i).1.castSucc
              (c (eIdx'.symm i).1.castSucc (eIdx'.symm i).2) : ∀ j, B j) t.castSucc =
              Pi.single (eIdx'.symm i).1 (c' (eIdx'.symm i).1 (eIdx'.symm i).2) t
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
        · exact Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm _
      · rw [finSumFinEquiv_symm_apply_natAdd]
        simp only [cProd, Fin.addCases_right, eSig, Equiv.coe_fn_symm_mk, Sum.elim_inr]
        refine Prod.ext (funext fun t ↦ ?_) ?_
        · exact Pi.single_eq_of_ne (Fin.castSucc_ne_last _) _
        · exact Pi.single_eq_same _ _
    have hIH : SmoothOfRelativeDimension (∑ i : Fin r, d' i)
        (Spec.map (CommRingCat.ofHom (algebraMap K
          (HilbChartRing K (∀ i : Fin r, B' i) (∑ i : Fin r, m' i) cInit)))) :=
      ih B' m' c' d' eIdx' fun i ↦ hsm i.castSucc
    have hLast : SmoothOfRelativeDimension (d (Fin.last r))
        (Spec.map (CommRingCat.ofHom (algebraMap K
          (HilbChartRing K (B (Fin.last r)) (m (Fin.last r)) (c (Fin.last r)))))) :=
      hsm (Fin.last r)
    have hTens : SmoothOfRelativeDimension ((∑ i : Fin r, d' i) + d (Fin.last r))
        (Spec.map (CommRingCat.ofHom (algebraMap K
          (HilbChartRing K (∀ i : Fin r, B' i) (∑ i : Fin r, m' i) cInit ⊗[K]
            HilbChartRing K (B (Fin.last r)) (m (Fin.last r)) (c (Fin.last r)))))) :=
      smoothOfRelativeDimension_spec_tensorProduct
    let eEq := hilbChartRingEqEquiv K hc_eq
    let eChart := (hilbChartRingCongrEquiv K ePi σ cAll).trans
      (eEq.trans (hilbChartRingProdEquiv K cInit (c (Fin.last r))))
    rw [hdsum]
    exact smoothOfRelativeDimension_spec_of_algEquiv eChart

end ChartDecomp

/-! ### 2. Open étale image preserves `SmoothOfRelativeDimension` -/

section EtaleImageSmooth

/-- If `g : Y ⟶ X` is étale over a perfect field `K` and `g ≫ f : Y ⟶ Spec K` is smooth of
relative dimension `d`, then `f` restricted to the open image `Set.range g.base` is smooth of
relative dimension `d`. -/
theorem smoothOfRelativeDimension_image_of_etale {K : Type u} [Field K] [PerfectField K]
    {X Y : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ Spec (.of K)) [Etale g] [LocallyOfFiniteType f]
    {d : ℕ} [SmoothOfRelativeDimension d (g ≫ f)] :
    SmoothOfRelativeDimension d
      (Scheme.Opens.ι (⟨Set.range g, g.isOpenMap.isOpen_range⟩ : X.Opens) ≫ f) := by
  let W : X.Opens := ⟨Set.range g, g.isOpenMap.isOpen_range⟩
  rcases isEmpty_or_nonempty Y with hYempty | hYne
  · refine ⟨fun w ↦ ?_⟩
    obtain ⟨y, -⟩ := w.2
    exact hYempty.elim y
  · have : Smooth (g ≫ f) := SmoothOfRelativeDimension.smooth d (g ≫ f)
    have hregY : IsRegularOfDim Y d :=
      { nonempty := hYne
        isRegularLocalRing_stalk := fun y ↦ isRegularLocalRing_stalk_of_smooth (g ≫ f) y
        topologicalKrullDim_eq := fun U hU ↦ by
          have : Nonempty U := hU.to_subtype
          have h0d : SmoothOfRelativeDimension (0 + d) (Scheme.Opens.ι U ≫ g ≫ f) := inferInstance
          have : SmoothOfRelativeDimension d (Scheme.Opens.ι U ≫ g ≫ f) := by
            simpa only [zero_add] using h0d
          exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (Scheme.Opens.ι U ≫ g ≫ f) }
    let gW : Y ⟶ W := IsOpenImmersion.lift (Scheme.Opens.ι W) g
      (by rw [Scheme.Opens.range_ι]; exact subset_rfl)
    have hgW : gW ≫ Scheme.Opens.ι W = g := IsOpenImmersion.lift_fac (Scheme.Opens.ι W) g _
    have : Etale (gW ≫ Scheme.Opens.ι W) := hgW.symm ▸ ‹_›
    have : Etale gW := Etale.of_comp gW (Scheme.Opens.ι W)
    have : Surjective gW := ⟨fun w ↦ by
      obtain ⟨y, hy⟩ := w.2
      refine ⟨y, (Scheme.Opens.ι W).isOpenEmbedding.injective ?_⟩
      change (gW ≫ Scheme.Opens.ι W) y = w.1
      rw [hgW, hy]⟩
    have hregW : IsRegularOfDim W d := hregY.of_etale_of_surjective gW
    have : ∀ w : (W : Scheme), IsRegularLocalRing ((W : Scheme).presheaf.stalk w) :=
      hregW.isRegularLocalRing_stalk
    have : Smooth (Scheme.Opens.ι W ≫ f) :=
      Scheme.Hom.smooth_of_isRegularLocalRing_stalk (Scheme.Opens.ι W ≫ f)
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨U, hU, V, hV, hw, e, h⟩ := Smooth.exists_isStandardSmooth (Scheme.Opens.ι W ≫ f) w
    obtain ⟨m, hm⟩ :
        ∃ m, ((Scheme.Opens.ι W ≫ f).appLE U V e).hom.IsStandardSmoothOfRelativeDimension m := by
      let := ((Scheme.Opens.ι W ≫ f).appLE U V e).hom.toAlgebra
      obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h
      exact ⟨P.dimension, _, _, _, ‹_›, P, rfl⟩
    have hSpec : SmoothOfRelativeDimension m (Spec.map ((Scheme.Opens.ι W ≫ f).appLE U V e)) := by
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension m)]
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hm
    have hVcomp : SmoothOfRelativeDimension m (Scheme.Opens.ι V ≫ Scheme.Opens.ι W ≫ f) := by
      have hfac : hV.isoSpec.hom ≫ Spec.map ((Scheme.Opens.ι W ≫ f).appLE U V e) ≫ hU.fromSpec =
          Scheme.Opens.ι V ≫ Scheme.Opens.ι W ≫ f := by
        rw [IsAffineOpen.SpecMap_appLE_fromSpec (Scheme.Opens.ι W ≫ f) hU hV e,
          IsAffineOpen.fromSpec, ← Category.assoc, Iso.hom_inv_id_assoc]
      have h1 : SmoothOfRelativeDimension (m + 0)
          (Spec.map ((Scheme.Opens.ι W ≫ f).appLE U V e) ≫ hU.fromSpec) := inferInstance
      have h2 : SmoothOfRelativeDimension m
          (Spec.map ((Scheme.Opens.ι W ≫ f).appLE U V e) ≫ hU.fromSpec) := by
        simpa only [add_zero] using h1
      have h3 : SmoothOfRelativeDimension (0 + m)
          (hV.isoSpec.hom ≫ Spec.map ((Scheme.Opens.ι W ≫ f).appLE U V e) ≫ hU.fromSpec) :=
        inferInstance
      rw [← hfac]
      simpa only [zero_add] using h3
    have : Nonempty V := ⟨⟨w, hw⟩⟩
    have hdim1 : topologicalKrullDim V = m :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (Scheme.Opens.ι V ≫ Scheme.Opens.ι W ≫ f)
    have hdim2 : topologicalKrullDim V = d := hregW.topologicalKrullDim_eq V ⟨w, hw⟩
    have hmd : m = d := by exact_mod_cast hdim1.symm.trans hdim2
    exact ⟨U, hU, V, hV, hw, e, hmd ▸ hm⟩

end EtaleImageSmooth

/-! ### 3. Nilpotent-Nakayama surjectivity for formally unramified maps -/

section EtaleQuotientSurj

/-- Over an algebraically closed field `K`, a formally unramified `K`-algebra map `φ : P →ₐ[K] B`
surjects onto any finite-dimensional local quotient `B ⧸ I`. -/
theorem surjective_comp_quotientMk_of_formallyUnramified {K P B : Type u} [Field K]
    [IsAlgClosed K] [CommRing P] [CommRing B] [Algebra K P] [Algebra K B]
    (φ : P →ₐ[K] B) (hφ : φ.toRingHom.FormallyUnramified)
    (I : Ideal B) [Module.Finite K (B ⧸ I)] [IsLocalRing (B ⧸ I)] :
    Function.Surjective ((Ideal.Quotient.mkₐ K I).comp φ) := by
  let Q := B ⧸ I
  let ψ : P →ₐ[K] Q := (Ideal.Quotient.mkₐ K I).comp φ
  let 𝔮 : Ideal Q := IsLocalRing.maximalIdeal Q
  have hResSurj : Function.Surjective (algebraMap K (Q ⧸ 𝔮)) := by
    have : Module.Finite K (Q ⧸ 𝔮) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ K 𝔮).toLinearMap Ideal.Quotient.mk_surjective
    have : Algebra.IsIntegral K (Q ⧸ 𝔮) := Algebra.IsIntegral.of_finite K _
    exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Q ⧸ 𝔮)).2
  let eRes : K ≃ₐ[K] Q ⧸ 𝔮 := AlgEquiv.ofBijective (Algebra.ofId K (Q ⧸ 𝔮))
    ⟨(algebraMap K (Q ⧸ 𝔮)).injective, hResSurj⟩
  let ev : Q →ₐ[K] K := eRes.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K 𝔮)
  have hker_ev : RingHom.ker (ev : Q →+* K) = 𝔮 := by
    ext q
    rw [RingHom.mem_ker]
    change eRes.symm (Ideal.Quotient.mk 𝔮 q) = 0 ↔ q ∈ 𝔮
    rw [map_eq_zero_iff eRes.symm eRes.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  have : IsArtinianRing Q := IsArtinianRing.of_finite K Q
  have hnil : IsNilpotent 𝔮 := by
    dsimp only [𝔮]
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsArtinianRing.isNilpotent_jacobson Q
  obtain ⟨d, hd⟩ := hnil
  have hstep : ∀ r : ℕ, 1 ≤ r → ∀ q : Q, ∃ p : P, q - ψ p ∈ 𝔮 ^ r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        intro q
        refine ⟨algebraMap K P (ev q), ?_⟩
        rw [pow_one, ← hker_ev, RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, ψ.commutes,
          ev.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr0
        have ih' := ih hr1
        let Ssub : Submodule K Q :=
          ψ.range.toSubmodule ⊔ (𝔮 ^ (r + 1)).restrictScalars K
        have hStop : Ssub = ⊤ := by
          by_contra hne
          obtain ⟨ℓ, hℓ_ne, hSsub_le_ker⟩ :=
            Ssub.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
          have hℓ_zero : ∀ z ∈ Ssub, ℓ z = 0 := fun z hz ↦ LinearMap.mem_ker.1 (hSsub_le_ker hz)
          have hℓ_der : ∀ a b : Q, ℓ (a * b) = ev a * ℓ b + ev b * ℓ a := fun a b ↦ by
            obtain ⟨p₁, hp₁⟩ := ih' a
            obtain ⟨p₂, hp₂⟩ := ih' b
            let j₁ := a - ψ p₁
            let j₂ := b - ψ p₂
            have ha : a = ψ p₁ + j₁ := (add_sub_cancel _ _).symm
            have hb : b = ψ p₂ + j₂ := (add_sub_cancel _ _).symm
            have hℓa : ℓ a = ℓ j₁ := by
              rw [ha, map_add, hℓ_zero (ψ p₁) (Submodule.mem_sup_left ⟨p₁, rfl⟩), zero_add]
            have hℓb : ℓ b = ℓ j₂ := by
              rw [hb, map_add, hℓ_zero (ψ p₂) (Submodule.mem_sup_left ⟨p₂, rfl⟩), zero_add]
            have hpow1 : 𝔮 ^ r ≤ 𝔮 := Ideal.pow_le_self (by omega)
            have hev1 : ev j₁ = 0 := RingHom.mem_ker.1 (hker_ev.symm ▸ hpow1 hp₁)
            have hev2 : ev j₂ = 0 := RingHom.mem_ker.1 (hker_ev.symm ▸ hpow1 hp₂)
            have hevp1 : ev (ψ p₁) = ev a := by rw [ha, map_add, hev1, add_zero]
            have hevp2 : ev (ψ p₂) = ev b := by rw [hb, map_add, hev2, add_zero]
            have hp1_sub : ψ p₁ - algebraMap K Q (ev a) ∈ 𝔮 := by
              rw [← hker_ev, RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, hevp1, ev.commutes,
                Algebra.algebraMap_self, RingHom.id_apply, sub_self]
            have hp2_sub : ψ p₂ - algebraMap K Q (ev b) ∈ 𝔮 := by
              rw [← hker_ev, RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, hevp2, ev.commutes,
                Algebra.algebraMap_self, RingHom.id_apply, sub_self]
            have hprod_eq : a * b = ψ (p₁ * p₂) +
                (ψ p₁ - algebraMap K Q (ev a)) * j₂ +
                (ψ p₂ - algebraMap K Q (ev b)) * j₁ +
                ev a • j₂ + ev b • j₁ + j₁ * j₂ := by
              rw [ha, hb, map_mul, Algebra.smul_def, Algebra.smul_def]
              ring
            have h1 : ψ (p₁ * p₂) ∈ Ssub := Submodule.mem_sup_left ⟨p₁ * p₂, rfl⟩
            have h2 : (ψ p₁ - algebraMap K Q (ev a)) * j₂ ∈ Ssub :=
              Submodule.mem_sup_right <| by
                rw [pow_succ']
                exact Ideal.mul_mem_mul hp1_sub hp₂
            have h3 : (ψ p₂ - algebraMap K Q (ev b)) * j₁ ∈ Ssub :=
              Submodule.mem_sup_right <| by
                rw [pow_succ']
                exact Ideal.mul_mem_mul hp2_sub hp₁
            have h4 : j₁ * j₂ ∈ Ssub :=
              Submodule.mem_sup_right <| by
                have hle : 𝔮 ^ (r + r) ≤ 𝔮 ^ (r + 1) := Ideal.pow_le_pow_right (by omega)
                rw [pow_add] at hle
                exact hle (Ideal.mul_mem_mul hp₁ hp₂)
            rw [hprod_eq, map_add, map_add, map_add, map_add, map_add, hℓ_zero _ h1,
              hℓ_zero _ h2, hℓ_zero _ h3, hℓ_zero _ h4, zero_add, zero_add, zero_add, add_zero,
              map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hℓa, ← hℓb]
          let δ : PointDer ev := ⟨ℓ, (mem_pointDer_iff ev).2 hℓ_der⟩
          let f₁ : B →ₐ[K] DualNumber K :=
            ((TrivSqZeroExt.inlAlgHom K K K).comp ev).comp (Ideal.Quotient.mkₐ K I)
          let f₂ : B →ₐ[K] DualNumber K :=
            (pointDerEquivDualNumberLift ev δ).1.comp (Ideal.Quotient.mkₐ K I)
          let : Algebra P B := φ.toRingHom.toAlgebra
          have : Algebra.FormallyUnramified P B := hφ
          let : Algebra P (DualNumber K) := (f₁.comp φ).toRingHom.toAlgebra
          let f₁P : B →ₐ[P] DualNumber K :=
            { __ := f₁.toRingHom
              commutes' := fun _ ↦ rfl }
          let f₂P : B →ₐ[P] DualNumber K :=
            { __ := f₂.toRingHom
              commutes' := fun p ↦ by
                change f₂ (φ p) = f₁ (φ p)
                refine TrivSqZeroExt.ext ?_ ?_
                · simp [f₁, f₂]
                · simp only [f₁, f₂, AlgHom.comp_apply, pointDerEquivDualNumberLift_apply_snd,
                    TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl]
                  exact hℓ_zero (ψ p) (Submodule.mem_sup_left ⟨p, rfl⟩) }
          let Jd : Ideal (DualNumber K) := RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom
          have hJd_sq : Jd ^ 2 = ⊥ := by
            rw [eq_bot_iff, sq]
            refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
            rw [Ideal.mem_bot]
            have hx0 : x.fst = 0 := RingHom.mem_ker.1 hx
            have hy0 : y.fst = 0 := RingHom.mem_ker.1 hy
            exact TrivSqZeroExt.ext (by simp [hx0, hy0]) (by simp [hx0, hy0])
          have heq_mod : (Ideal.Quotient.mkₐ P Jd).comp f₁P =
              (Ideal.Quotient.mkₐ P Jd).comp f₂P := by
            refine AlgHom.ext fun b ↦ Ideal.Quotient.eq.2 ?_
            rw [RingHom.mem_ker, map_sub]
            have hfst1 : (f₁ b).fst = ev (Ideal.Quotient.mk I b) := by
              simp [f₁]; rfl
            have hfst2 : (f₂ b).fst = ev (Ideal.Quotient.mk I b) := by
              simp [f₂]; rfl
            exact sub_eq_zero.2 (hfst1.trans hfst2.symm)
          have heq : f₁P = f₂P := Algebra.FormallyUnramified.comp_injective Jd hJd_sq heq_mod
          exact hℓ_ne <| LinearMap.ext fun q₁ ↦ by
            obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
            have hb := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun heq b₁)
            have hs1 : (f₁P b₁).snd = 0 := by simp [f₁P, f₁]
            have hs2 : (f₂P b₁).snd = ℓ (Ideal.Quotient.mk I b₁) := by
              simp [f₂P, f₂, δ]; rfl
            rw [hs1, hs2] at hb
            exact hb.symm
        intro q
        have hq : q ∈ Ssub := hStop ▸ trivial
        rcases Submodule.mem_sup.1 hq with ⟨y₁, ⟨p, rfl⟩, y₂, hy₂, hsum⟩
        refine ⟨p, ?_⟩
        have hsub : q - ψ p = y₂ := by
          change ψ p + y₂ = q at hsum
          rw [← hsum, add_sub_cancel_left]
        rw [hsub]
        exact hy₂
  intro q
  obtain ⟨p, hp⟩ := hstep (max d 1) (le_max_right d 1) q
  have hpow : 𝔮 ^ max d 1 = ⊥ :=
    eq_bot_iff.2 ((Ideal.pow_le_pow_right (le_max_left d 1)).trans hd.le)
  rw [hpow, Ideal.mem_bot, sub_eq_zero] at hp
  exact ⟨p, hp.symm⟩

end EtaleQuotientSurj

end TauCeti.AlgebraicGeometry
