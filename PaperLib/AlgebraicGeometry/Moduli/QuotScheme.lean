module

public import PaperLib.AlgebraicGeometry.HilbertScheme.AffineScheme
public import PaperLib.AlgebraicGeometry.Grassmannian.Tangent
public import TauCeti.RingTheory.TensorProduct.CoefficientBaseChange

import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.ExtremeRank
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Grothendieck's Relative Quot Scheme of Modules, Unification, and Zariski Tangent Space

For a commutative `R`-algebra `S`, an `S`-module `E`, and `k : ℕ`, `TauCeti.CentralBaseChange`
equips `A ⊗[R] E` with its canonical `(A ⊗[R] S)`-module structure `(a' ⊗ₜ s) • (a ⊗ₜ e) =
(a' * a) ⊗ₜ (s • e)`. We define `quotSubmoduleLocus S` cutting out `(A ⊗[R] S)`-submodules with
finite projective rank-`k` `A`-quotient, glue it to Grothendieck's relative Quot scheme
`quotScheme R S E k` over `Spec R` (proving separatedness, properness, rank-`0` collapse, and
unification with `scheme R E k` at `S = R` and `hilbScheme R S k` at `E = S`), classify square-zero
and dual-number deformations (`quotSquareZeroFiberEquiv`, `quotDualNumberFiberEquiv`), and construct
rank-`2` witnesses `intPolyProdQuotPoint` and `intPolyProdNonQuotPoint` on `ℤ[X] × ℤ[X]`.

## Main declarations

* `Module.Grassmannian.quotSubmoduleLocus`, `Module.Grassmannian.quotSubmoduleLocus_le_ker_tfae`,
  `Module.Grassmannian.quotSubmodule`, `Module.Grassmannian.quotSubmoduleLocusEquiv`,
  `Module.Grassmannian.quotSubmoduleMapLinearEquiv`
* `Module.Grassmannian.schemeQuotSubmoduleLocus`, `Module.Grassmannian.quotScheme`,
  `Module.Grassmannian.quotToGrassmannian`, `Module.Grassmannian.quotToSpec`,
  `Module.Grassmannian.quotSchemeSubmoduleEquiv`, `Module.Grassmannian.quotZeroIsoSpec`,
  `Module.Grassmannian.quotSelfIsoGrassmannian`, `Module.Grassmannian.quotAlgebraIsoHilb`
* `Module.Grassmannian.quotSubmoduleLocus_squareZeroLift_eq_bot_iff`,
  `Module.Grassmannian.quotSquareZeroFiberEquiv`, `Module.Grassmannian.quotDualNumberFiberEquiv`,
  `Module.Grassmannian.intPolyProdQuotPoint`, `Module.Grassmannian.intPolyProdNonQuotPoint`
-/

public section
universe u v w w'
open CategoryTheory Limits AlgebraicGeometry TensorProduct Scheme.IdealSheafData
open PaperLib.Module.Grassmannian

namespace Module.Grassmannian
attribute [scoped instance low] TauCeti.CentralBaseChange.module
attribute [scoped instance low] TauCeti.CoefficientBaseChange.module

/-! ### 1. `(A ⊗[R] S)`-submodule content locus, base change, and finite generation -/

section LocusDef
variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
  {E : Type w'} [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
  {k : ℕ} {A : Type w} [CommRing A] [Algebra R A]
/-- The **Quot submodule content locus** of `N : G(k, A ⊗[R] E; A)` relative to `S`: the supremum
over `s : S` of the `1 × 1` minors ideals of `(π_N ∘ (id_A ⊗ (s • ·)))(N)`. -/
noncomputable def quotSubmoduleLocus (N : G(k, A ⊗[R] E; A)) : Ideal A :=
  ⨆ s : S, (N.toSubmodule.map (N.toSubmodule.mkQ ∘ₗ
    AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E s))).minorsIdeal 1

/-- Definitional expansion of `Module.Grassmannian.quotSubmoduleLocus`. -/
theorem quotSubmoduleLocus_def (N : G(k, A ⊗[R] E; A)) :
    N.quotSubmoduleLocus S = ⨆ s : S, (N.toSubmodule.map (N.toSubmodule.mkQ ∘ₗ
      AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E s))).minorsIdeal 1 := (rfl)
end LocusDef

section SubmoduleLocus
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {E : Type w'} [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
  {k : ℕ} {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

private lemma lTensor_toLinearMap_eq_one_tmul_smul (s : S) (z : A ⊗[R] E) :
    LinearMap.lTensor A (DistribSMul.toLinearMap R E s) z = ((1 : A) ⊗ₜ[R] s) • z :=
  z.inductionOn (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by rw [map_add, smul_add, hx, hy])

/-- Upper-bound characterization of `N.quotSubmoduleLocus S` by dual functionals on
`(A ⊗[R] E) ⧸ N`. -/
theorem quotSubmoduleLocus_le_iff (N : G(k, A ⊗[R] E; A)) (J : Ideal A) :
    N.quotSubmoduleLocus S ≤ J ↔ ∀ (s : S) (φ : Module.Dual A ((A ⊗[R] E) ⧸ N.toSubmodule))
      {z : A ⊗[R] E}, z ∈ N.toSubmodule →
        φ (N.toSubmodule.mkQ (LinearMap.lTensor A (DistribSMul.toLinearMap R E s) z)) ∈ J := by
  rw [quotSubmoduleLocus_def, iSup_le_iff]; refine forall_congr' fun s ↦ ?_
  rw [Submodule.minorsIdeal_one_le_iff]
  exact ⟨fun h φ z hz ↦ h φ _ ⟨z, hz, rfl⟩, by rintro h φ _ ⟨z, hz, rfl⟩; exact h φ hz⟩

private theorem minorsIdeal_lTensor_le_ker_iff (f : A →ₐ[R] B) (N : G(k, A ⊗[R] E; A)) (s : S) :
    (N.toSubmodule.map (N.toSubmodule.mkQ ∘ₗ
      AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E s))).minorsIdeal 1 ≤
      RingHom.ker f ↔ ∀ {z : B ⊗[R] E}, z ∈ (map f N).toSubmodule →
        LinearMap.lTensor B (DistribSMul.toLinearMap R E s) z ∈ (map f N).toSubmodule := by
  algebraize [f.toRingHom]; have hf_eq : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  have hcomm (x : A ⊗[R] E) : LinearMap.lTensor B (DistribSMul.toLinearMap R E s)
      ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor E x) =
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor E
        (LinearMap.lTensor A (DistribSMul.toLinearMap R E s) x) :=
    x.inductionOn (fun _ _ ↦ by simp) (fun _ _ hu hv ↦ by simp only [map_add, hu, hv])
  rw [← hf_eq, map_toAlgHom_toSubmodule]
  exact (ker_baseChangeMkQ_le_ker_iff_minorsIdeal_le N.toSubmodule
    (baseChangeMkQ B N.toSubmodule ∘ₗ
      AlgebraTensorModule.lTensor B B (DistribSMul.toLinearMap R E s))
    (N.toSubmodule.mkQ ∘ₗ AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E s))
    (TensorProduct.isBaseChange A ((A ⊗[R] E) ⧸ N.toSubmodule) B) fun x ↦ by
      rw [LinearMap.comp_apply, AlgebraTensorModule.coe_lTensor, hcomm, baseChangeMkQ_rTensor,
        LinearMap.comp_apply, TensorProduct.mk_apply, AlgebraTensorModule.coe_lTensor]).symm

private theorem exists_submodule_restrictScalars_eq_iff_forall_lTensor_mem
    (M : Submodule B (B ⊗[R] E)) :
    (∃ K : Submodule (B ⊗[R] S) (B ⊗[R] E), K.restrictScalars B = M) ↔ ∀ (s : S) {z : B ⊗[R] E},
      z ∈ M → LinearMap.lTensor B (DistribSMul.toLinearMap R E s) z ∈ M :=
  ⟨by rintro ⟨K, rfl⟩ s z hz; rw [lTensor_toLinearMap_eq_one_tmul_smul]
      exact K.smul_mem ((1 : B) ⊗ₜ[R] s) hz, fun hsmul ↦ ⟨{ M.toAddSubmonoid with
    smul_mem' := fun c _ hz ↦ c.inductionOn (fun b s ↦ by
      rw [tmul_eq_smul_one_tmul b s, smul_assoc, ← lTensor_toLinearMap_eq_one_tmul_smul]
      exact M.smul_mem b (hsmul s hz)) (fun _ _ hx hy ↦ by rw [add_smul]; exact M.add_mem hx hy) },
    rfl⟩⟩

private theorem quotSubmoduleLocus_le_ker_iff_forall_lTensor_mem (f : A →ₐ[R] B)
    (N : G(k, A ⊗[R] E; A)) : N.quotSubmoduleLocus S ≤ RingHom.ker f ↔ ∀ (s : S) {z : B ⊗[R] E},
      z ∈ (map f N).toSubmodule →
        LinearMap.lTensor B (DistribSMul.toLinearMap R E s) z ∈ (map f N).toSubmodule := by
  rw [quotSubmoduleLocus_def, iSup_le_iff]; exact forall_congr' (minorsIdeal_lTensor_le_ker_iff f N)

/-- **Universal closed-condition property of `quotSubmoduleLocus`.** `f : A →ₐ[R] B` kills
`N.quotSubmoduleLocus S` iff `(map f N).toSubmodule` underlies a `(B ⊗[R] S)`-submodule. -/
theorem quotSubmoduleLocus_le_ker_iff (f : A →ₐ[R] B) (N : G(k, A ⊗[R] E; A)) :
    N.quotSubmoduleLocus S ≤ RingHom.ker f ↔
      ∃ K : Submodule (B ⊗[R] S) (B ⊗[R] E), K.restrictScalars B = (map f N).toSubmodule :=
  (quotSubmoduleLocus_le_ker_iff_forall_lTensor_mem (S := S) f N).trans
    (exists_submodule_restrictScalars_eq_iff_forall_lTensor_mem (S := S) (map f N).toSubmodule).symm

/-- **Three-way universal equivalence for `quotSubmoduleLocus` along `f : A →ₐ[R] B`.** -/
theorem quotSubmoduleLocus_le_ker_tfae (f : A →ₐ[R] B) (N : G(k, A ⊗[R] E; A)) :
    List.TFAE [N.quotSubmoduleLocus S ≤ RingHom.ker f,
      ∀ (s : S) (z : B ⊗[R] E), z ∈ (map f N).toSubmodule →
        LinearMap.lTensor B (DistribSMul.toLinearMap R E s) z ∈ (map f N).toSubmodule,
      ∃ K : Submodule (B ⊗[R] S) (B ⊗[R] E), K.restrictScalars B = (map f N).toSubmodule] := by
  tfae_have 1 ↔ 2 := quotSubmoduleLocus_le_ker_iff_forall_lTensor_mem (S := S) f N
  tfae_have 1 ↔ 3 := quotSubmoduleLocus_le_ker_iff (S := S) f N; tfae_finish

/-- `N : G(k, A ⊗[R] E; A)` underlies an `(A ⊗[R] S)`-submodule iff `N.quotSubmoduleLocus S = ⊥`. -/
@[grind =] theorem quotSubmoduleLocus_eq_bot_iff (N : G(k, A ⊗[R] E; A)) :
    N.quotSubmoduleLocus S = ⊥ ↔
      ∃ K : Submodule (A ⊗[R] S) (A ⊗[R] E), K.restrictScalars A = N.toSubmodule := by
  rw [← le_bot_iff, ← (RingHom.injective_iff_ker_eq_bot (AlgHom.id R A)).1 Function.injective_id,
    quotSubmoduleLocus_le_ker_iff, map_id k (.of R A) N]

private theorem quotSubmoduleLocus_eq_bot_iff_forall_lTensor_mem (N : G(k, A ⊗[R] E; A)) :
    N.quotSubmoduleLocus S = ⊥ ↔ ∀ (s : S) {z : A ⊗[R] E}, z ∈ N.toSubmodule →
      LinearMap.lTensor A (DistribSMul.toLinearMap R E s) z ∈ N.toSubmodule :=
  (quotSubmoduleLocus_eq_bot_iff (S := S) N).trans
    (exists_submodule_restrictScalars_eq_iff_forall_lTensor_mem (S := S) N.toSubmodule)

/-- Scalar-stability form of `quotSubmoduleLocus_eq_bot_iff` on `A ⊗[R] E`. -/
theorem quotSubmoduleLocus_eq_bot_iff_forall_smul_mem (N : G(k, A ⊗[R] E; A)) :
    N.quotSubmoduleLocus S = ⊥ ↔
      ∀ (c : A ⊗[R] S) {y : A ⊗[R] E}, y ∈ N.toSubmodule → c • y ∈ N.toSubmodule := by
  rw [quotSubmoduleLocus_eq_bot_iff (S := S)]
  refine ⟨by rintro ⟨K, hK⟩ c _ hy; rw [← hK] at hy ⊢; exact K.smul_mem c hy,
    fun h ↦ ⟨{ N.toSubmodule.toAddSubmonoid with smul_mem' := fun c _ hy ↦ h c hy }, rfl⟩⟩

/-- **Formation of `quotSubmoduleLocus` commutes with base change** along any `f : A →ₐ[R] B`. -/
@[simp] theorem quotSubmoduleLocus_map (f : A →ₐ[R] B) (N : G(k, A ⊗[R] E; A)) :
    (map f N).quotSubmoduleLocus S = Ideal.map f (N.quotSubmoduleLocus S) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 ?_)
  · let g := Ideal.Quotient.mkₐ R (Ideal.map f (N.quotSubmoduleLocus S))
    have h := (quotSubmoduleLocus_le_ker_iff (S := S) (g.comp f) N).1 fun x hx ↦ by
      rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem f hx
    rw [map_comp] at h; exact ((quotSubmoduleLocus_le_ker_iff (S := S) g (map f N)).2 h).trans
      (Ideal.Quotient.mkₐ_ker R _).le
  · let g := Ideal.Quotient.mkₐ R ((map f N).quotSubmoduleLocus S)
    have h := (quotSubmoduleLocus_le_ker_iff (S := S) g (map f N)).1 (Ideal.Quotient.mkₐ_ker R _).ge
    rw [← map_comp] at h; intro x hx
    have hx' := (quotSubmoduleLocus_le_ker_iff (S := S) (g.comp f) N).2 h hx
    rwa [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem] at hx'

/-- **Stability of the Quot submodule locus under base change.** -/
theorem quotSubmoduleLocus_map_eq_bot {N : G(k, A ⊗[R] E; A)} (hN : N.quotSubmoduleLocus S = ⊥)
    (f : A →ₐ[R] B) : (map f N).quotSubmoduleLocus S = ⊥ := by
  rw [quotSubmoduleLocus_map, hN, Ideal.map_bot]

/-- **Reduction of `quotSubmoduleLocus` to `R`-algebra generators** (`Algebra.adjoin R G = ⊤`). -/
theorem quotSubmoduleLocus_eq_iSup_of_adjoin_eq_top {G : Set S} (hG : Algebra.adjoin R G = ⊤)
    (N : G(k, A ⊗[R] E; A)) : N.quotSubmoduleLocus S = ⨆ g : G, (N.toSubmodule.map
      (N.toSubmodule.mkQ ∘ₗ
        AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E g.1))).minorsIdeal 1 := by
  set JG : Ideal A := ⨆ g : G, (N.toSubmodule.map (N.toSubmodule.mkQ ∘ₗ
    AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E g.1))).minorsIdeal 1
  refine le_antisymm ?_ (iSup_le fun g ↦ le_iSup_of_le g.1 le_rfl)
  let q : A →ₐ[R] A ⧸ JG := Ideal.Quotient.mkₐ R JG
  have hqker : RingHom.ker q = JG := Ideal.Quotient.mkₐ_ker R JG
  suffices hmul : ∀ (s : S) {z : (A ⧸ JG) ⊗[R] E}, z ∈ (map q N).toSubmodule →
      LinearMap.lTensor (A ⧸ JG) (DistribSMul.toLinearMap R E s) z ∈ (map q N).toSubmodule from
    hqker ▸ (quotSubmoduleLocus_le_ker_iff_forall_lTensor_mem (S := S) q N).2 hmul
  intro s; induction (hG ▸ Algebra.mem_top : s ∈ Algebra.adjoin R G) using
    Algebra.adjoin_induction with
  | mem g hg => exact (minorsIdeal_lTensor_le_ker_iff q N g).1 (hqker.symm ▸
      le_iSup (fun x : G ↦ (N.toSubmodule.map (N.toSubmodule.mkQ ∘ₗ
        AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E x.1))).minorsIdeal 1) ⟨g, hg⟩)
  | algebraMap r =>
    intro z hz
    refine (show LinearMap.lTensor (A ⧸ JG) (DistribSMul.toLinearMap R E (algebraMap R S r)) z =
        algebraMap R (A ⧸ JG) r • z from z.inductionOn
          (fun _ _ ↦ by simp [← tmul_smul, Algebra.algebraMap_eq_smul_one])
          (fun _ _ hx hy ↦ by rw [map_add, smul_add, hx, hy])) ▸
      (map q N).toSubmodule.smul_mem _ hz
  | add s₁ s₂ _ _ hs₁ hs₂ =>
    intro z hz; rw [lTensor_toLinearMap_eq_one_tmul_smul, tmul_add, add_smul,
      ← lTensor_toLinearMap_eq_one_tmul_smul, ← lTensor_toLinearMap_eq_one_tmul_smul]
    exact (map q N).toSubmodule.add_mem (hs₁ hz) (hs₂ hz)
  | mul s₁ s₂ _ _ hs₁ hs₂ =>
    intro z hz; rw [lTensor_toLinearMap_eq_one_tmul_smul, ← one_mul (1 : A ⧸ JG),
      ← Algebra.TensorProduct.tmul_mul_tmul, mul_smul, ← lTensor_toLinearMap_eq_one_tmul_smul,
      ← lTensor_toLinearMap_eq_one_tmul_smul]; exact hs₁ (hs₂ hz)

/-- **Finite generation of `quotSubmoduleLocus` for finite-type `S` and finitely generated `N`.** -/
theorem quotSubmoduleLocus_fg_of_fg [Algebra.FiniteType R S] {N : G(k, A ⊗[R] E; A)}
    (hN : N.toSubmodule.FG) : (N.quotSubmoduleLocus S).FG := by
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := R) (A := S)
  rw [quotSubmoduleLocus_eq_iSup_of_adjoin_eq_top hG N]
  exact Submodule.fg_iSup _ fun _ ↦ (hN.map _).minorsIdeal_one

/-- **Finite generation of `quotSubmoduleLocus` for finite-type `S` and module-finite `E`.** -/
theorem quotSubmoduleLocus_fg [Algebra.FiniteType R S] [Module.Finite R E]
    (N : G(k, A ⊗[R] E; A)) : (N.quotSubmoduleLocus S).FG :=
  quotSubmoduleLocus_fg_of_fg N.fg_toSubmodule

section PointSubmodule
variable (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥)
/-- The `(A ⊗[R] S)`-submodule of `A ⊗[R] E` underlying a Quot-locus point `(N, hN)`. -/
@[expose] noncomputable def quotSubmodule : Submodule (A ⊗[R] S) (A ⊗[R] E) where
  __ := N.toSubmodule.toAddSubmonoid
  smul_mem' c _ hy := (quotSubmoduleLocus_eq_bot_iff_forall_smul_mem (S := S) N).1 hN c hy

/-- Definitional constructor identity for `Module.Grassmannian.quotSubmodule`. -/
theorem quotSubmodule_def : N.quotSubmodule hN = { N.toSubmodule.toAddSubmonoid with
    smul_mem' := fun c _ hy ↦
      (quotSubmoduleLocus_eq_bot_iff_forall_smul_mem (S := S) N).1 hN c hy } := (rfl)

/-- Restricting scalars of `N.quotSubmodule hN` to `A` recovers `N.toSubmodule`. -/
@[simp, grind =] theorem restrictScalars_quotSubmodule :
    (N.quotSubmodule hN).restrictScalars A = N.toSubmodule := (rfl)

/-- Membership in `N.quotSubmodule hN` agrees with membership in `N.toSubmodule`. -/
@[simp, grind =] theorem mem_quotSubmodule {x : A ⊗[R] E} :
    x ∈ N.quotSubmodule hN ↔ x ∈ N.toSubmodule := Iff.rfl

/-- Canonical `A`-linear equivalence `((A ⊗[R] E) ⧸ N.quotSubmodule hN) ≃ₗ[A] (A ⊗[R] E) ⧸ N`. -/
@[expose] noncomputable def quotSubmoduleLinearEquiv :
    ((A ⊗[R] E) ⧸ N.quotSubmodule hN) ≃ₗ[A] ((A ⊗[R] E) ⧸ N.toSubmodule) :=
  (Submodule.Quotient.restrictScalarsEquiv A (N.quotSubmodule hN)).symm

/-- Definitional expansion of `Module.Grassmannian.quotSubmoduleLinearEquiv`. -/
theorem quotSubmoduleLinearEquiv_def : quotSubmoduleLinearEquiv N hN =
    (Submodule.Quotient.restrictScalarsEquiv A (N.quotSubmodule hN)).symm := (rfl)

/-- `quotSubmoduleLinearEquiv` sends quotient classes to themselves. -/
@[simp, grind =] theorem quotSubmoduleLinearEquiv_mk (x : A ⊗[R] E) :
    quotSubmoduleLinearEquiv N hN (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := (rfl)

/-- The inverse of `quotSubmoduleLinearEquiv` sends quotient classes to themselves. -/
@[simp, grind =] theorem quotSubmoduleLinearEquiv_symm_mk (x : A ⊗[R] E) :
    (quotSubmoduleLinearEquiv N hN).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x := (rfl)

/-- `(A ⊗[R] E) ⧸ N.quotSubmodule hN` is module-finite over `A`. -/
instance instFiniteQuotientQuotSubmodule : Module.Finite A ((A ⊗[R] E) ⧸ N.quotSubmodule hN) :=
  Module.Finite.equiv (quotSubmoduleLinearEquiv N hN).symm

/-- `(A ⊗[R] E) ⧸ N.quotSubmodule hN` is projective over `A`. -/
instance instProjectiveQuotientQuotSubmodule :
    Module.Projective A ((A ⊗[R] E) ⧸ N.quotSubmodule hN) :=
  Module.Projective.of_equiv (quotSubmoduleLinearEquiv N hN).symm

/-- The quotient `(A ⊗[R] E) ⧸ N.quotSubmodule hN` has stalk rank `k` at every prime of `A`. -/
@[simp] theorem rankAtStalk_quotient_quotSubmodule (p : PrimeSpectrum A) :
    Module.rankAtStalk ((A ⊗[R] E) ⧸ N.quotSubmodule hN) p = k := by
  rw [Module.rankAtStalk_eq_of_equiv (quotSubmoduleLinearEquiv N hN)]; exact N.rankAtStalk_eq p
end PointSubmodule

variable (S) in
/-- **Canonical bijection between Quot-locus Grassmannian points and `(A ⊗[R] S)`-submodules with
finite projective constant-rank-`k` `A`-quotient.** -/
noncomputable def quotSubmoduleLocusEquiv :
    {N : G(k, A ⊗[R] E; A) // N.quotSubmoduleLocus S = ⊥} ≃
      {K : Submodule (A ⊗[R] S) (A ⊗[R] E) //
        Module.Finite A ((A ⊗[R] E) ⧸ K) ∧ Module.Projective A ((A ⊗[R] E) ⧸ K) ∧
          ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] E) ⧸ K) p = k} where
  toFun N := ⟨N.1.quotSubmodule N.2,
    ⟨inferInstance, inferInstance, rankAtStalk_quotient_quotSubmodule N.1 N.2⟩⟩
  invFun K :=
    have := K.2.1; have := K.2.2.1
    ⟨{ toSubmodule := K.1.restrictScalars A, finite_quotient := Module.Finite.equiv
         (Submodule.Quotient.restrictScalarsEquiv A K.1).symm, projective_quotient :=
         Module.Projective.of_equiv (Submodule.Quotient.restrictScalarsEquiv A K.1).symm,
       rankAtStalk_eq p := by
         rw [Module.rankAtStalk_eq_of_equiv (Submodule.Quotient.restrictScalarsEquiv A K.1)]
         exact K.2.2.2 p }, (quotSubmoduleLocus_eq_bot_iff (S := S) _).2 ⟨K.1, rfl⟩⟩
  left_inv N := Subtype.ext <| Grassmannian.ext <| restrictScalars_quotSubmodule N.1 N.2
  right_inv _ := Subtype.ext <| Submodule.ext fun _ ↦ Iff.rfl

/-- Explicit component description of `Module.Grassmannian.quotSubmoduleLocusEquiv`. -/
theorem quotSubmoduleLocusEquiv_def (N : {N : G(k, A ⊗[R] E; A) // N.quotSubmoduleLocus S = ⊥}) :
    quotSubmoduleLocusEquiv S N = ⟨N.1.quotSubmodule N.2,
      ⟨inferInstance, inferInstance, rankAtStalk_quotient_quotSubmodule N.1 N.2⟩⟩ := (rfl)

/-- The underlying `(A ⊗[R] S)`-submodule of `quotSubmoduleLocusEquiv S N` is
`N.1.quotSubmodule N.2`. -/
@[simp] theorem quotSubmoduleLocusEquiv_apply_coe
    (N : {N : G(k, A ⊗[R] E; A) // N.quotSubmoduleLocus S = ⊥}) :
    (quotSubmoduleLocusEquiv S N).1 = N.1.quotSubmodule N.2 := (rfl)

/-- The underlying `A`-submodule of `(quotSubmoduleLocusEquiv S).symm K` is
`K.1.restrictScalars A`. -/
@[simp] theorem toSubmodule_quotSubmoduleLocusEquiv_symm_apply
    (K : {K : Submodule (A ⊗[R] S) (A ⊗[R] E) //
      Module.Finite A ((A ⊗[R] E) ⧸ K) ∧ Module.Projective A ((A ⊗[R] E) ⧸ K) ∧
        ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] E) ⧸ K) p = k}) :
    ((quotSubmoduleLocusEquiv S).symm K).1.toSubmodule = K.1.restrictScalars A := (rfl)

section BaseChangeQuotient
variable [Algebra A B] [IsScalarTower R A B]
  {N : G(k, A ⊗[R] E; A)} (hN : N.quotSubmoduleLocus S = ⊥)
private noncomputable def quotBaseChangeLinearMap :
    B ⊗[R] E →ₗ[B ⊗[R] S] B ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN) where
  toFun := ((quotSubmoduleLinearEquiv N hN).symm.baseChange A B _ _).toLinearMap ∘ₗ
    baseChangeMkQ B N.toSubmodule
  map_add' := map_add _
  map_smul' c z := by
    let φ : B ⊗[R] E →ₗ[B] B ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN) :=
      ((quotSubmoduleLinearEquiv N hN).symm.baseChange A B _ _).toLinearMap ∘ₗ
        baseChangeMkQ B N.toSubmodule
    change φ (c • z) = c • φ z
    refine c.inductionOn (fun b s ↦ z.inductionOn (fun b' e ↦ ?_)
      (fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, smul_add, hx, hy]))
      (fun _ _ hc₁ hc₂ ↦ by rw [add_smul, map_add, add_smul, hc₁, hc₂])
    simp only [φ, TauCeti.CentralBaseChange.tmul_smul_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, baseChangeMkQ_tmul, LinearEquiv.baseChange_tmul,
      quotSubmoduleLinearEquiv_symm_mk, TauCeti.CoefficientBaseChange.tmul_smul_tmul]
    rw [← Submodule.Quotient.mk_smul, TauCeti.CentralBaseChange.tmul_smul_tmul, one_mul]

/-- **Base-change `(B ⊗[R] S)`-linear isomorphism for Quot quotient modules.** -/
noncomputable def quotSubmoduleMapLinearEquiv :
    ((B ⊗[R] E) ⧸ (map (IsScalarTower.toAlgHom R A B) N).quotSubmodule
      (quotSubmoduleLocus_map_eq_bot hN _)) ≃ₗ[B ⊗[R] S]
      B ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext z; change _ ↔ (quotSubmoduleLinearEquiv N hN).symm.baseChange A B _ _
      (baseChangeMkQ B N.toSubmodule z) = 0
    rw [LinearEquiv.map_eq_zero_iff, mem_quotSubmodule, map_toAlgHom_toSubmodule,
      LinearMap.mem_ker])).trans
    ((quotBaseChangeLinearMap (B := B) hN).quotKerEquivOfSurjective fun w ↦ by
      obtain ⟨z, hz⟩ := baseChangeMkQ_surjective (B := B) N.toSubmodule
        (((quotSubmoduleLinearEquiv N hN).symm.baseChange A B _ _).symm w)
      exact ⟨z, by
        change (quotSubmoduleLinearEquiv N hN).symm.baseChange A B _ _
          (baseChangeMkQ B N.toSubmodule z) = w
        rw [hz, LinearEquiv.apply_symm_apply]⟩)

/-- Explicit definition of `Module.Grassmannian.quotSubmoduleMapLinearEquiv` on quotient classes. -/
theorem quotSubmoduleMapLinearEquiv_def (z : B ⊗[R] E) :
    quotSubmoduleMapLinearEquiv (B := B) hN (Submodule.Quotient.mk z) =
      (quotSubmoduleLinearEquiv N hN).symm.baseChange A B _ _
        (baseChangeMkQ B N.toSubmodule z) := (rfl)

/-- Evaluation of `quotSubmoduleMapLinearEquiv` on the class of a pure tensor `b ⊗ₜ[R] e`. -/
@[simp] theorem quotSubmoduleMapLinearEquiv_mk_tmul (b : B) (e : E) :
    quotSubmoduleMapLinearEquiv (B := B) hN (Submodule.Quotient.mk (b ⊗ₜ[R] e)) =
      b ⊗ₜ[A] Submodule.Quotient.mk ((1 : A) ⊗ₜ[R] e) := by simp [quotSubmoduleMapLinearEquiv_def]
end BaseChangeQuotient

/-- Every rank-`0` point `N : G(0, A ⊗[R] E; A)` lies on the Quot locus. -/
@[simp] theorem quotSubmoduleLocus_of_zero (N : G(0, A ⊗[R] E; A)) :
    N.quotSubmoduleLocus S = ⊥ := by
  have : Module.Flat A ((A ⊗[R] E) ⧸ N.toSubmodule) := Module.Flat.of_projective
  have htop : N.toSubmodule = ⊤ := Submodule.Quotient.subsingleton_iff.1
    ((Module.rankAtStalk_eq_zero_iff_subsingleton (R := A)).1 (funext N.rankAtStalk_eq))
  exact (quotSubmoduleLocus_eq_bot_iff_forall_lTensor_mem (S := S) N).2 fun _ _ _ ↦
    htop ▸ Submodule.mem_top

/-- When `S = R`, `N.quotSubmoduleLocus R = ⊥` identically for every `N : G(k, A ⊗[R] E; A)`. -/
@[simp] theorem quotSubmoduleLocus_self_eq_bot (N : G(k, A ⊗[R] E; A)) :
    N.quotSubmoduleLocus R = ⊥ := by
  refine (quotSubmoduleLocus_eq_bot_iff_forall_lTensor_mem (S := R) N).2 fun r z hz ↦ ?_
  refine (show LinearMap.lTensor A (DistribSMul.toLinearMap R E r) z = algebraMap R A r • z from
      z.inductionOn (fun _ _ ↦ by simp [← tmul_smul, Algebra.algebraMap_eq_smul_one])
        (fun _ _ hx hy ↦ by rw [map_add, smul_add, hx, hy])) ▸
    N.toSubmodule.smul_mem _ hz

/-- **Algebra-module unification of content loci (`E = S`).** -/
@[simp] theorem quotSubmoduleLocus_algebra_eq_hilbIdealLocus (N : G(k, A ⊗[R] S; A)) :
    N.quotSubmoduleLocus S = N.hilbIdealLocus := by
  rw [quotSubmoduleLocus_def, hilbIdealLocus_def]; refine iSup_congr fun s ↦ ?_
  rw [show AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R S s) =
      LinearMap.mulLeft A ((1 : A) ⊗ₜ[R] s) from
    AlgebraTensorModule.ext fun a t ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul]]
end SubmoduleLocus

/-! ### 2. Grothendieck's relative Quot scheme, properness, and Grassmannian--Hilbert unification -/

section QuotScheme
section Defs
variable (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
  (E : Type u) [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] (k : ℕ)
/-- The **Quot submodule-locus ideal sheaf** on `scheme R E k`. -/
@[expose] noncomputable def schemeQuotSubmoduleLocus : (scheme R E k).IdealSheafData :=
  schemeIdealLocus (R := R) (M := E) (k := k)
    (fun N ↦ N.quotSubmoduleLocus S) (fun f N ↦ quotSubmoduleLocus_map (S := S) f N)

/-- Definitional expansion of `Module.Grassmannian.schemeQuotSubmoduleLocus`. -/
theorem schemeQuotSubmoduleLocus_def : schemeQuotSubmoduleLocus R S E k =
    schemeIdealLocus (R := R) (M := E) (k := k)
      (fun N ↦ N.quotSubmoduleLocus S) (fun f N ↦ quotSubmoduleLocus_map (S := S) f N) := (rfl)

/-- **Grothendieck's affine relative Quot scheme** `Quot^k_{E/S/R}` over `Spec R`. -/
@[expose] noncomputable def quotScheme : Scheme.{u} :=
  (schemeQuotSubmoduleLocus R S E k).subscheme

/-- Definitional identification of `Module.Grassmannian.quotScheme`. -/
theorem quotScheme_def : quotScheme R S E k = (schemeQuotSubmoduleLocus R S E k).subscheme := (rfl)

/-- The canonical closed immersion `Quot^k_{E/S/R} ↪ Gr_R(k, E)`. -/
@[expose] noncomputable def quotToGrassmannian : quotScheme R S E k ⟶ scheme R E k :=
  (schemeQuotSubmoduleLocus R S E k).subschemeι

/-- Definitional identification of `Module.Grassmannian.quotToGrassmannian` with `subschemeι`. -/
theorem quotToGrassmannian_def :
    quotToGrassmannian R S E k = (schemeQuotSubmoduleLocus R S E k).subschemeι := (rfl)

/-- The structure morphism `Quot^k_{E/S/R} ⟶ Spec R`. -/
@[expose] noncomputable def quotToSpec : quotScheme R S E k ⟶ Spec (.of R) :=
  quotToGrassmannian R S E k ≫ toSpec R E k

/-- Definitional expansion of `Module.Grassmannian.quotToSpec`. -/
theorem quotToSpec_def : quotToSpec R S E k = quotToGrassmannian R S E k ≫ toSpec R E k := (rfl)
end Defs

section Properties
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {E : Type u} [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E] {k : ℕ}
/-- `quotToGrassmannian R S E k` is a closed immersion. -/
instance isClosedImmersion_quotToGrassmannian : IsClosedImmersion (quotToGrassmannian R S E k) :=
  inferInstanceAs (IsClosedImmersion (schemeQuotSubmoduleLocus R S E k).subschemeι)

/-- The kernel ideal sheaf of `quotToGrassmannian` is `schemeQuotSubmoduleLocus R S E k`. -/
@[simp] theorem ker_quotToGrassmannian :
    (quotToGrassmannian R S E k).ker = schemeQuotSubmoduleLocus R S E k := ker_subschemeι _

/-- Composing `quotToGrassmannian R S E k` with `toSpec R E k` yields `quotToSpec R S E k`. -/
@[reassoc (attr := simp)] theorem quotToGrassmannian_toSpec :
    quotToGrassmannian R S E k ≫ toSpec R E k = quotToSpec R S E k := (rfl)

/-- **Unconditional separatedness of the relative Quot scheme** over `Spec R`. -/
instance isSeparated_quotToSpec : IsSeparated (quotToSpec R S E k) :=
  inferInstanceAs (IsSeparated (quotToGrassmannian R S E k ≫ toSpec R E k))

/-- **Properness of the relative Quot scheme** when `E` is finitely generated as an `R`-module. -/
instance isProper_quotToSpec [Module.Finite R E] : IsProper (quotToSpec R S E k) :=
  inferInstanceAs (IsProper (quotToGrassmannian R S E k ≫ toSpec R E k))

/-- **Properness of the relative Quot scheme for module-finite `S` and finitely generated `E`.** -/
theorem isProper_quotToSpec_of_finite [Module.Finite R S] [Module.Finite S E] :
    IsProper (quotToSpec R S E k) :=
  have : Module.Finite R E := Module.Finite.trans S E; inferInstance

variable (R S E k) in
/-- **Representability of the Quot locus by `quotScheme R S E k`.** -/
noncomputable def schemeQuotSubmoduleLocusHomEquiv (A : Type u) [CommRing A] [Algebra R A] :
    {N : G(k, A ⊗[R] E; A) // N.quotSubmoduleLocus S = ⊥} ≃
      {h : Spec (.of A) ⟶ quotScheme R S E k //
        h ≫ quotToSpec R S E k = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  schemeIdealLocusHomEquiv (R := R) (M := E) (k := k)
    (fun N ↦ N.quotSubmoduleLocus S) (fun f N ↦ quotSubmoduleLocus_map (S := S) f N) A

/-- Definitional expansion of `Module.Grassmannian.schemeQuotSubmoduleLocusHomEquiv`. -/
theorem schemeQuotSubmoduleLocusHomEquiv_def {A : Type u} [CommRing A] [Algebra R A] :
    schemeQuotSubmoduleLocusHomEquiv R S E k A =
      schemeIdealLocusHomEquiv (R := R) (M := E) (k := k)
        (fun N ↦ N.quotSubmoduleLocus S) (fun f N ↦ quotSubmoduleLocus_map (S := S) f N) A := (rfl)

/-- Postcomposing `schemeQuotSubmoduleLocusHomEquiv` with `quotToGrassmannian` recovers
`toSchemeHom`. -/
@[reassoc (attr := simp)]
theorem schemeQuotSubmoduleLocusHomEquiv_apply_comp_quotToGrassmannian {A : Type u} [CommRing A]
    [Algebra R A] (N : {N : G(k, A ⊗[R] E; A) // N.quotSubmoduleLocus S = ⊥}) :
    (schemeQuotSubmoduleLocusHomEquiv R S E k A N).1 ≫ quotToGrassmannian R S E k =
      toSchemeHom N.1 :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := R) (M := E) (k := k)
    (fun N ↦ N.quotSubmoduleLocus S) (fun f N ↦ quotSubmoduleLocus_map (S := S) f N) N

/-- `toSchemeHom` of `(schemeQuotSubmoduleLocusHomEquiv R S E k A).symm h` is
`h.1 ≫ quotToGrassmannian R S E k`. -/
@[simp] theorem toSchemeHom_schemeQuotSubmoduleLocusHomEquiv_symm_apply {A : Type u} [CommRing A]
    [Algebra R A] (h : {h : Spec (.of A) ⟶ quotScheme R S E k //
      h ≫ quotToSpec R S E k = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((schemeQuotSubmoduleLocusHomEquiv R S E k A).symm h).1 =
      h.1 ≫ quotToGrassmannian R S E k :=
  toSchemeHom_schemeIdealLocusHomEquiv_symm_apply (R := R) (M := E) (k := k)
    (fun N ↦ N.quotSubmoduleLocus S) (fun f N ↦ quotSubmoduleLocus_map (S := S) f N) h

/-- **Naturality of `schemeQuotSubmoduleLocusHomEquiv` in `A`.** -/
theorem schemeQuotSubmoduleLocusHomEquiv_map {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (N : {N : G(k, A ⊗[R] E; A) // N.quotSubmoduleLocus S = ⊥}) :
    (schemeQuotSubmoduleLocusHomEquiv R S E k B
      ⟨map f N.1, quotSubmoduleLocus_map_eq_bot N.2 f⟩).1 =
      Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
        (schemeQuotSubmoduleLocusHomEquiv R S E k A N).1 := by
  apply (cancel_mono (quotToGrassmannian R S E k)).1
  rw [schemeQuotSubmoduleLocusHomEquiv_apply_comp_quotToGrassmannian, Category.assoc,
    schemeQuotSubmoduleLocusHomEquiv_apply_comp_quotToGrassmannian, toSchemeHom_map]

variable (R S E k) in
/-- **Universal representability of Grothendieck's affine relative Quot functor.** -/
noncomputable def quotSchemeSubmoduleEquiv (A : Type u) [CommRing A] [Algebra R A] :
    {K : Submodule (A ⊗[R] S) (A ⊗[R] E) //
      Module.Finite A ((A ⊗[R] E) ⧸ K) ∧ Module.Projective A ((A ⊗[R] E) ⧸ K) ∧
        ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] E) ⧸ K) p = k} ≃
      {h : Spec (.of A) ⟶ quotScheme R S E k //
        h ≫ quotToSpec R S E k = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  (quotSubmoduleLocusEquiv S).symm.trans (schemeQuotSubmoduleLocusHomEquiv R S E k A)

/-- Definitional expansion of `Module.Grassmannian.quotSchemeSubmoduleEquiv`. -/
theorem quotSchemeSubmoduleEquiv_def {A : Type u} [CommRing A] [Algebra R A] :
    quotSchemeSubmoduleEquiv R S E k A =
      (quotSubmoduleLocusEquiv S).symm.trans (schemeQuotSubmoduleLocusHomEquiv R S E k A) := (rfl)

/-- Forward evaluation of `quotSchemeSubmoduleEquiv` via `schemeQuotSubmoduleLocusHomEquiv`. -/
@[simp] theorem quotSchemeSubmoduleEquiv_apply {A : Type u} [CommRing A] [Algebra R A]
    (K : {K : Submodule (A ⊗[R] S) (A ⊗[R] E) //
      Module.Finite A ((A ⊗[R] E) ⧸ K) ∧ Module.Projective A ((A ⊗[R] E) ⧸ K) ∧
        ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] E) ⧸ K) p = k}) :
    quotSchemeSubmoduleEquiv R S E k A K =
      schemeQuotSubmoduleLocusHomEquiv R S E k A ((quotSubmoduleLocusEquiv S).symm K) := (rfl)

/-- The underlying `(A ⊗[R] S)`-submodule of `(quotSchemeSubmoduleEquiv R S E k A).symm h`. -/
@[simp] theorem quotSchemeSubmoduleEquiv_symm_apply_coe {A : Type u} [CommRing A] [Algebra R A]
    (h : {h : Spec (.of A) ⟶ quotScheme R S E k //
      h ≫ quotToSpec R S E k = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    ((quotSchemeSubmoduleEquiv R S E k A).symm h).1 =
      ((schemeQuotSubmoduleLocusHomEquiv R S E k A).symm h).1.quotSubmodule
        ((schemeQuotSubmoduleLocusHomEquiv R S E k A).symm h).2 := by
  rw [quotSchemeSubmoduleEquiv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
    quotSubmoduleLocusEquiv_apply_coe]
end Properties

section RankZero
variable (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
  (E : Type u) [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
/-- At rank `k = 0`, `schemeQuotSubmoduleLocus R S E 0` vanishes identically. -/
@[simp] theorem schemeQuotSubmoduleLocus_zero : schemeQuotSubmoduleLocus R S E 0 = ⊥ := by
  have hker : schemeQuotSubmoduleLocus R S E 0 ≤ (toSchemeHom (topPoint R (R ⊗[R] E))).ker :=
    (schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := E) (k := 0)
      (fun N ↦ N.quotSubmoduleLocus S) (fun f N ↦ quotSubmoduleLocus_map (S := S) f N) _).2
      (quotSubmoduleLocus_of_zero _)
  have hid : toSpec R E 0 ≫ toSchemeHom (topPoint R (R ⊗[R] E)) = 𝟙 (scheme R E 0) := by
    rw [← rankZeroIsoSpec_hom, ← rankZeroIsoSpec_inv, Iso.hom_inv_id]
  refine le_bot_iff.1 ((hker.trans (Scheme.Hom.le_ker_comp (toSpec R E 0) _)).trans ?_)
  rw [hid, Scheme.Hom.ker_eq_bot_of_isIso]

/-- At rank `k = 0`, `quotToGrassmannian R S E 0` is an isomorphism. -/
instance isIso_quotToGrassmannian_zero : IsIso (quotToGrassmannian R S E 0) :=
  IsClosedImmersion.isIso_iff_ker_eq_bot.2
    (by rw [ker_quotToGrassmannian, schemeQuotSubmoduleLocus_zero])

/-- Canonical scheme isomorphism `quotScheme R S E 0 ≅ scheme R E 0`. -/
noncomputable def quotZeroIsoGrassmannian : quotScheme R S E 0 ≅ scheme R E 0 :=
  asIso (quotToGrassmannian R S E 0)

/-- Definitional expansion of `Module.Grassmannian.quotZeroIsoGrassmannian`. -/
theorem quotZeroIsoGrassmannian_def :
    quotZeroIsoGrassmannian R S E = asIso (quotToGrassmannian R S E 0) := (rfl)

/-- The forward morphism of `quotZeroIsoGrassmannian R S E` is `quotToGrassmannian R S E 0`. -/
@[simp] theorem quotZeroIsoGrassmannian_hom :
    (quotZeroIsoGrassmannian R S E).hom = quotToGrassmannian R S E 0 := (rfl)

/-- At rank `k = 0`, `quotToSpec R S E 0 : quotScheme R S E 0 ⟶ Spec (.of R)` is an isomorphism. -/
instance isIso_quotToSpec_zero : IsIso (quotToSpec R S E 0) := by
  rw [quotToSpec_def]; infer_instance

/-- Canonical scheme isomorphism `quotScheme R S E 0 ≅ Spec (.of R)`. -/
noncomputable def quotZeroIsoSpec : quotScheme R S E 0 ≅ Spec (.of R) :=
  asIso (quotToSpec R S E 0)

/-- Definitional expansion of `Module.Grassmannian.quotZeroIsoSpec`. -/
theorem quotZeroIsoSpec_def :
    quotZeroIsoSpec R S E = asIso (quotToSpec R S E 0) := (rfl)

/-- The forward morphism of `quotZeroIsoSpec R S E` is `quotToSpec R S E 0`. -/
@[simp] theorem quotZeroIsoSpec_hom : (quotZeroIsoSpec R S E).hom = quotToSpec R S E 0 :=
  asIso_hom (quotToSpec R S E 0)
end RankZero

section SelfUnification
variable (R E : Type u) [CommRing R] [AddCommGroup E] [Module R E] (k : ℕ)
/-- **Grassmannian unification (`S = R`)**: `schemeQuotSubmoduleLocus R R E k = ⊥`. -/
@[simp] theorem schemeQuotSubmoduleLocus_self : schemeQuotSubmoduleLocus R R E k = ⊥ := by
  refine ext_of_comap_openCover
    (Scheme.Cover.mkOfCovers (Fin k → E) _ (chartι R) chartι_jointly_surjective) fun x ↦ ?_
  let x₀ : Fin k → E := x
  have hchart : chartι R x₀ =
      toSchemeHom (chartHomEquiv R x₀ (ChartAlgebra R x₀) (AlgHom.id R (ChartAlgebra R x₀))).1 := by
    have hid : CommRingCat.ofHom
        ((AlgHom.id R (ChartAlgebra R x₀) : ChartAlgebra R x₀ →ₐ[R] ChartAlgebra R x₀) :
          ChartAlgebra R x₀ →+* ChartAlgebra R x₀) = 𝟙 (CommRingCat.of (ChartAlgebra R x₀)) := rfl
    rw [toSchemeHom_chartHomEquiv, hid, Spec.map_id, Category.id_comp]
  change (schemeQuotSubmoduleLocus R R E k).comap (chartι R x₀) =
    (⊥ : (scheme R E k).IdealSheafData).comap (chartι R x₀)
  rw [comap_bot, hchart, schemeQuotSubmoduleLocus_def, comap_toSchemeHom_schemeIdealLocus,
    quotSubmoduleLocus_self_eq_bot, Ideal.map_bot, (ofIdealTop_eq_bot_iff _).2 rfl]

/-- When `S = R`, the closed immersion `quotToGrassmannian R R E k` is an isomorphism. -/
instance isIso_quotToGrassmannian_self : IsIso (quotToGrassmannian R R E k) :=
  IsClosedImmersion.isIso_iff_ker_eq_bot.2
    (by rw [ker_quotToGrassmannian, schemeQuotSubmoduleLocus_self])

/-- **Grassmannian unification (`S = R`)**: canonical isomorphism `Quot^k_{E/R/R} ≅ Gr_R(k, E)`. -/
noncomputable def quotSelfIsoGrassmannian : quotScheme R R E k ≅ scheme R E k :=
  asIso (quotToGrassmannian R R E k)

/-- Definitional expansion of `Module.Grassmannian.quotSelfIsoGrassmannian`. -/
theorem quotSelfIsoGrassmannian_def :
    quotSelfIsoGrassmannian R E k = asIso (quotToGrassmannian R R E k) := (rfl)

/-- The forward morphism of `quotSelfIsoGrassmannian R E k` is `quotToGrassmannian R R E k`. -/
@[simp] theorem quotSelfIsoGrassmannian_hom :
    (quotSelfIsoGrassmannian R E k).hom = quotToGrassmannian R R E k := (rfl)

/-- Compatibility of `quotSelfIsoGrassmannian R E k` with structure morphisms to `Spec R`. -/
@[reassoc] theorem quotSelfIsoGrassmannian_hom_toSpec :
    (quotSelfIsoGrassmannian R E k).hom ≫ toSpec R E k = quotToSpec R R E k := (rfl)
end SelfUnification

section AlgebraHilbUnification
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (k : ℕ)
/-- **Hilbert unification of ideal sheaves (`E = S`).** -/
@[simp] theorem schemeQuotSubmoduleLocus_eq_schemeHilbIdealLocus :
    schemeQuotSubmoduleLocus R S S k = schemeHilbIdealLocus R S k := by
  rw [schemeQuotSubmoduleLocus_def, schemeHilbIdealLocus_def]
  congr 1; funext A _ _ N; exact quotSubmoduleLocus_algebra_eq_hilbIdealLocus N

/-- **Hilbert unification (`E = S`)**: canonical isomorphism `Quot^k_{S/S/R} ≅ Hilb^k_{S/R}`. -/
noncomputable def quotAlgebraIsoHilb : quotScheme R S S k ≅ hilbScheme R S k where
  hom := inclusion (schemeQuotSubmoduleLocus_eq_schemeHilbIdealLocus R S k).ge
  inv := inclusion (schemeQuotSubmoduleLocus_eq_schemeHilbIdealLocus R S k).le
  hom_inv_id := (inclusion_comp _ _).trans (inclusion_id _)
  inv_hom_id := (inclusion_comp _ _).trans (inclusion_id _)

/-- Explicit morphism description of `Module.Grassmannian.quotAlgebraIsoHilb`. -/
theorem quotAlgebraIsoHilb_def : (quotAlgebraIsoHilb R S k).hom =
    inclusion (schemeQuotSubmoduleLocus_eq_schemeHilbIdealLocus R S k).ge := (rfl)

/-- Compatibility of `(quotAlgebraIsoHilb R S k).hom` with the closed immersions into
`scheme R S k`. -/
@[reassoc (attr := simp)] theorem quotAlgebraIsoHilb_hom_hilbToGrassmannian :
    (quotAlgebraIsoHilb R S k).hom ≫ hilbToGrassmannian R S k = quotToGrassmannian R S S k :=
  inclusion_subschemeι _

/-- Compatibility of `(quotAlgebraIsoHilb R S k).inv` with the closed immersions into
`scheme R S k`. -/
@[reassoc (attr := simp)] theorem quotAlgebraIsoHilb_inv_quotToGrassmannian :
    (quotAlgebraIsoHilb R S k).inv ≫ quotToGrassmannian R S S k = hilbToGrassmannian R S k :=
  inclusion_subschemeι _

/-- Compatibility of `(quotAlgebraIsoHilb R S k).hom` with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)] theorem quotAlgebraIsoHilb_hom_hilbToSpec :
    (quotAlgebraIsoHilb R S k).hom ≫ hilbToSpec R S k = quotToSpec R S S k := by
  rw [hilbToSpec_def, quotAlgebraIsoHilb_hom_hilbToGrassmannian_assoc, quotToSpec_def]

/-- Compatibility of `(quotAlgebraIsoHilb R S k).inv` with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)] theorem quotAlgebraIsoHilb_inv_quotToSpec :
    (quotAlgebraIsoHilb R S k).inv ≫ quotToSpec R S S k = hilbToSpec R S k := by
  rw [quotToSpec_def, quotAlgebraIsoHilb_inv_quotToGrassmannian_assoc, hilbToSpec_def]
end AlgebraHilbUnification
end QuotScheme

/-! ### 3. Square-zero deformations, Zariski tangent space, and `ℤ[X] × ℤ[X]` witnesses -/

section QuotientAction
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {E : Type w'} [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
  {A M : Type w} [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M] {k : ℕ}
/-- Canonical right-factor `(A ⊗[R] S)`-module structure on
`M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)`, acting by `x • (m ⊗ₜ q) = m ⊗ₜ (x • q)`. -/
noncomputable instance instModuleTensorQuotientQuotSubmodule
    (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥) :
    Module (A ⊗[R] S) (M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) :=
  Module.compHom _ (((Module.End.lTensorAlgHom A ((A ⊗[R] E) ⧸ N.quotSubmodule hN) M).comp
    (Algebra.lsmul A A ((A ⊗[R] E) ⧸ N.quotSubmodule hN)))).toRingHom

/-- Scalar multiplication by `x : A ⊗[R] S` on `M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)` acts
on the right tensor factor. -/
@[simp, grind =] theorem smul_tmul_quotientQuotSubmodule (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥) (x : A ⊗[R] S) (m : M) (q : (A ⊗[R] E) ⧸ N.quotSubmodule hN) :
    x • (m ⊗ₜ[A] q) = m ⊗ₜ[A] (x • q) := (rfl)

/-- Scalar tower compatibility between `A` and `A ⊗[R] S` on
`M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)`. -/
instance instIsScalarTowerTensorQuotientQuotSubmodule
    (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥) :
    IsScalarTower A (A ⊗[R] S) (M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) where
  smul_assoc a x z := z.inductionOn (fun _ _ ↦ by
    rw [smul_tmul_quotientQuotSubmodule, smul_assoc, tmul_smul, smul_tmul_quotientQuotSubmodule])
    (fun _ _ hz₁ hz₂ ↦ by simp only [smul_add, hz₁, hz₂])

/-- Canonical `A`-linear equivalence `N.quotSubmodule hN ≃ₗ[A] N.toSubmodule`. -/
def quotSubmoduleEquiv (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥) :
    N.quotSubmodule hN ≃ₗ[A] N.toSubmodule :=
  { toFun := fun y ↦ ⟨y.1, (mem_quotSubmodule N hN).1 y.2⟩, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, invFun := fun y ↦ ⟨y.1, (mem_quotSubmodule N hN).2 y.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Canonical `A`-linear equivalence identifying homomorphisms from `N.quotSubmodule hN` with
ambient Grassmannian square-zero deformation homomorphisms. -/
noncomputable def quotDeformationLinearEquiv (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥) :
    (N.quotSubmodule hN →ₗ[A] M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) ≃ₗ[A]
      (N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] E) ⧸ N.toSubmodule)) :=
  (quotSubmoduleEquiv N hN).arrowCongr
    (AlgebraTensorModule.congr (.refl A M) (quotSubmoduleLinearEquiv N hN))

/-- Definitional description of `Module.Grassmannian.quotDeformationLinearEquiv`. -/
theorem quotDeformationLinearEquiv_def (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥) :
    quotDeformationLinearEquiv (M := M) N hN = (quotSubmoduleEquiv N hN).arrowCongr
      (AlgebraTensorModule.congr (.refl A M) (quotSubmoduleLinearEquiv N hN)) := (rfl)

/-- Pointwise evaluation of `quotDeformationLinearEquiv` on `N.toSubmodule`. -/
@[simp, grind =] theorem quotDeformationLinearEquiv_apply (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (φ : N.quotSubmodule hN →ₗ[A] M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) (y : N.toSubmodule) :
    quotDeformationLinearEquiv N hN φ y =
      (quotSubmoduleLinearEquiv N hN).toLinearMap.lTensor M
        (φ ⟨y.1, (mem_quotSubmodule N hN).2 y.2⟩) := (rfl)

/-- Pointwise evaluation of `(quotDeformationLinearEquiv N hN).symm` on `N.quotSubmodule hN`. -/
@[simp, grind =] theorem quotDeformationLinearEquiv_symm_apply (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (θ : N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] E) ⧸ N.toSubmodule)) (y : N.quotSubmodule hN) :
    (quotDeformationLinearEquiv N hN).symm θ y =
      (quotSubmoduleLinearEquiv N hN).symm.toLinearMap.lTensor M
        (θ ⟨y.1, (mem_quotSubmodule N hN).1 y.2⟩) := (rfl)

/-- Canonical `A`-linear equivalence identifying homomorphisms from `N.quotSubmodule hN` into
`(A ⊗[R] E) ⧸ N.quotSubmodule hN` with ambient Grassmannian tangent homomorphisms. -/
noncomputable def quotDualDeformationLinearEquiv (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥) :
    (N.quotSubmodule hN →ₗ[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) ≃ₗ[A]
      (N.toSubmodule →ₗ[A] ((A ⊗[R] E) ⧸ N.toSubmodule)) :=
  (quotSubmoduleEquiv N hN).arrowCongr (quotSubmoduleLinearEquiv N hN)

/-- Definitional description of `Module.Grassmannian.quotDualDeformationLinearEquiv`. -/
theorem quotDualDeformationLinearEquiv_def (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥) : quotDualDeformationLinearEquiv N hN =
      (quotSubmoduleEquiv N hN).arrowCongr (quotSubmoduleLinearEquiv N hN) := (rfl)

/-- Pointwise evaluation of `quotDualDeformationLinearEquiv` on `N.toSubmodule`. -/
@[simp, grind =] theorem quotDualDeformationLinearEquiv_apply (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (φ : N.quotSubmodule hN →ₗ[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) (y : N.toSubmodule) :
    quotDualDeformationLinearEquiv N hN φ y =
      quotSubmoduleLinearEquiv N hN (φ ⟨y.1, (mem_quotSubmodule N hN).2 y.2⟩) := (rfl)

/-- Pointwise evaluation of `(quotDualDeformationLinearEquiv N hN).symm` on
`N.quotSubmodule hN`. -/
@[simp, grind =] theorem quotDualDeformationLinearEquiv_symm_apply (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (θ : N.toSubmodule →ₗ[A] ((A ⊗[R] E) ⧸ N.toSubmodule)) (y : N.quotSubmodule hN) :
    (quotDualDeformationLinearEquiv N hN).symm θ y =
      (quotSubmoduleLinearEquiv N hN).symm (θ ⟨y.1, (mem_quotSubmodule N hN).1 y.2⟩) := (rfl)

private lemma lTensor_mkQ_lTensor_eq_smul
    (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥) (s : S) (w : M ⊗[A] (A ⊗[R] E)) :
    (quotSubmoduleLinearEquiv N hN).symm.toLinearMap.lTensor M
        (N.toSubmodule.mkQ.lTensor M
          ((AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E s)).lTensor M w)) =
      ((1 : A) ⊗ₜ[R] s) • (quotSubmoduleLinearEquiv N hN).symm.toLinearMap.lTensor M
        (N.toSubmodule.mkQ.lTensor M w) :=
  w.inductionOn (fun _ _ ↦ by
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, Submodule.mkQ_apply,
      quotSubmoduleLinearEquiv_symm_mk, AlgebraTensorModule.coe_lTensor,
      lTensor_toLinearMap_eq_one_tmul_smul, smul_tmul_quotientQuotSubmodule,
      Submodule.Quotient.mk_smul]) (fun _ _ hw₁ hw₂ ↦ by simp only [map_add, smul_add, hw₁, hw₂])
end QuotientAction

section SquareZero
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {E : Type w'} [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
  {A M : Type w} [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M] {k : ℕ}
private lemma trivSqZeroExtTensorEquiv_lTensor_toLinearMap
    (s : S) (z : TrivSqZeroExt A M ⊗[R] E) :
    trivSqZeroExtTensorEquiv R E A M
        (LinearMap.lTensor (TrivSqZeroExt A M) (DistribSMul.toLinearMap R E s) z) =
      (LinearMap.lTensor A (DistribSMul.toLinearMap R E s) (trivSqZeroExtTensorEquiv R E A M z).1,
        (AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E s)).lTensor M
          (trivSqZeroExtTensorEquiv R E A M z).2) :=
  z.inductionOn (fun x e ↦ by
    rw [← x.inl_fst_add_inr_snd_eq, add_tmul, map_add, map_add, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, trivSqZeroExtTensorEquiv_inl_tmul, trivSqZeroExtTensorEquiv_inr_tmul,
      map_add, trivSqZeroExtTensorEquiv_inl_tmul, trivSqZeroExtTensorEquiv_inr_tmul]
    ext <;> simp) (fun _ _ hz₁ hz₂ ↦ by rw [map_add, map_add, hz₁, hz₂, map_add]; ext <;> simp)
variable [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower R Aᵐᵒᵖ M]
/-- **Full `(A ⊗[R] S)`-linearity criterion for Quot square-zero deformations.** -/
theorem quotSubmoduleLocus_squareZeroLift_eq_bot_iff (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (θ : N.toSubmodule →ₗ[A] M ⊗[A] ((A ⊗[R] E) ⧸ N.toSubmodule)) :
    (squareZeroLift N θ).quotSubmoduleLocus S = ⊥ ↔ ∀ (x : A ⊗[R] S) (y : N.quotSubmodule hN),
      (quotDeformationLinearEquiv N hN).symm θ (x • y) =
        x • (quotDeformationLinearEquiv N hN).symm θ y := by
  suffices hgen : (squareZeroLift N θ).quotSubmoduleLocus S = ⊥ ↔
      ∀ (s : S) (y : N.quotSubmodule hN),
        (quotDeformationLinearEquiv N hN).symm θ (((1 : A) ⊗ₜ[R] s) • y) =
          ((1 : A) ⊗ₜ[R] s) • (quotDeformationLinearEquiv N hN).symm θ y by
    rw [hgen]; exact ⟨fun h x y ↦ x.inductionOn
      (fun a s ↦ by rw [tmul_eq_smul_one_tmul a s, smul_assoc, map_smul, h s y, smul_assoc])
      (fun _ _ hx₁ hx₂ ↦ by rw [add_smul, map_add, hx₁, hx₂, add_smul]),
      fun h s y ↦ h ((1 : A) ⊗ₜ[R] s) y⟩
  rw [quotSubmoduleLocus_eq_bot_iff_forall_lTensor_mem]; constructor
  · intro hsmul s y
    obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective M N.toSubmodule.mkQ_surjective
      (θ ⟨y.1, (mem_quotSubmodule N hN).1 y.2⟩)
    let z : TrivSqZeroExt A M ⊗[R] E := (trivSqZeroExtTensorEquiv R E A M).symm (y.1, w)
    have hsz := hsmul s (by
      rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff]
      simpa [z, (mem_quotSubmodule N hN).1 y.2] using hw : z ∈ _)
    rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff,
      trivSqZeroExtTensorEquiv_lTensor_toLinearMap] at hsz
    rcases hsz with ⟨hsz1, hsz2⟩; simp only [z, LinearEquiv.apply_symm_apply] at hsz1 hsz2
    have hkey := congrArg ((quotSubmoduleLinearEquiv N hN).symm.toLinearMap.lTensor M) hsz2
    rw [lTensor_mkQ_lTensor_eq_smul N hN s w, hw,
      show (⟨LinearMap.lTensor A (DistribSMul.toLinearMap R E s) y.1, hsz1⟩ : N.toSubmodule) =
        ⟨(((1 : A) ⊗ₜ[R] s) • y).1, (mem_quotSubmodule N hN).1 (((1 : A) ⊗ₜ[R] s) • y).2⟩ from
        Subtype.ext (lTensor_toLinearMap_eq_one_tmul_smul s y.1)] at hkey
    simpa [quotDeformationLinearEquiv_symm_apply] using hkey.symm
  · intro hθ s z hz
    rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff] at hz ⊢
    rcases hz with ⟨hz1, hz2⟩; rw [trivSqZeroExtTensorEquiv_lTensor_toLinearMap]
    set y0 := (trivSqZeroExtTensorEquiv R E A M z).1
    set w0 := (trivSqZeroExtTensorEquiv R E A M z).2
    have hy : y0 ∈ N.quotSubmodule hN := (mem_quotSubmodule N hN).2 hz1
    have hsy : LinearMap.lTensor A (DistribSMul.toLinearMap R E s) y0 ∈ N.toSubmodule := by
      rw [lTensor_toLinearMap_eq_one_tmul_smul]
      exact (mem_quotSubmodule N hN).1 ((N.quotSubmodule hN).smul_mem ((1 : A) ⊗ₜ[R] s) hy)
    refine ⟨hsy, (AlgebraTensorModule.congr (.refl A M)
      (quotSubmoduleLinearEquiv N hN).symm).injective ?_⟩
    change (quotSubmoduleLinearEquiv N hN).symm.toLinearMap.lTensor M
        (N.toSubmodule.mkQ.lTensor M
          ((AlgebraTensorModule.lTensor A A (DistribSMul.toLinearMap R E s)).lTensor M w0)) =
      (quotSubmoduleLinearEquiv N hN).symm.toLinearMap.lTensor M
        (θ ⟨LinearMap.lTensor A (DistribSMul.toLinearMap R E s) y0, hsy⟩)
    rw [lTensor_mkQ_lTensor_eq_smul N hN s w0, hz2,
      show (⟨LinearMap.lTensor A (DistribSMul.toLinearMap R E s) y0, hsy⟩ : N.toSubmodule) =
        ⟨(((1 : A) ⊗ₜ[R] s) • (⟨y0, hy⟩ : N.quotSubmodule hN)).1,
          (mem_quotSubmodule N hN).1 (((1 : A) ⊗ₜ[R] s) • (⟨y0, hy⟩ : N.quotSubmodule hN)).2⟩ from
        Subtype.ext (lTensor_toLinearMap_eq_one_tmul_smul s y0)]
    exact (hθ s ⟨y0, hy⟩).symm

/-- **Classification of Quot square-zero deformations** over `TrivSqZeroExt A M`. -/
noncomputable def quotSquareZeroFiberEquiv
    (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥) :
    (N.quotSubmodule hN →ₗ[A ⊗[R] S] (M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN))) ≃
      {N' : G(k, TrivSqZeroExt A M ⊗[R] E; TrivSqZeroExt A M) //
        map (TrivSqZeroExt.fstHom R A M) N' = N ∧ N'.quotSubmoduleLocus S = ⊥} where
  toFun φ := ⟨squareZeroLift N (quotDeformationLinearEquiv N hN (φ.restrictScalars A)),
    map_fstHom_squareZeroLift N _, (quotSubmoduleLocus_squareZeroLift_eq_bot_iff N hN _).2
      fun x y ↦ by rw [LinearEquiv.symm_apply_apply]; exact φ.map_smul x y⟩
  invFun N' :=
    { toFun := (quotDeformationLinearEquiv N hN).symm
        ((squareZeroFiberEquiv N).symm ⟨N'.1, N'.2.1⟩)
      map_add' := map_add _
      map_smul' x y := by
        rw [RingHom.id_apply]; have h := N'.2.2
        rw [← squareZeroLift_squareZeroFiberEquiv_symm N ⟨N'.1, N'.2.1⟩,
          quotSubmoduleLocus_squareZeroLift_eq_bot_iff N hN] at h; exact h x y }
  left_inv φ := by
    ext y; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (⟨squareZeroLift N (quotDeformationLinearEquiv N hN (φ.restrictScalars A)),
        map_fstHom_squareZeroLift N _⟩ : {N' // map (TrivSqZeroExt.fstHom R A M) N' = N}) =
        squareZeroFiberEquiv N (quotDeformationLinearEquiv N hN (φ.restrictScalars A)) from
      (squareZeroFiberEquiv_def N _).symm,
      Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]; rfl
  right_inv N' := Subtype.ext <| by
    change squareZeroLift N (quotDeformationLinearEquiv N hN
      ((quotDeformationLinearEquiv N hN).symm ((squareZeroFiberEquiv N).symm ⟨N'.1, N'.2.1⟩))) = _
    rw [LinearEquiv.apply_symm_apply, squareZeroLift_squareZeroFiberEquiv_symm]

/-- Defining formula for `Module.Grassmannian.quotSquareZeroFiberEquiv`. -/
theorem quotSquareZeroFiberEquiv_def (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥)
    (φ : N.quotSubmodule hN →ₗ[A ⊗[R] S] (M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN))) :
    quotSquareZeroFiberEquiv N hN φ =
      ⟨squareZeroLift N (quotDeformationLinearEquiv N hN (φ.restrictScalars A)),
        map_fstHom_squareZeroLift N _, (quotSubmoduleLocus_squareZeroLift_eq_bot_iff N hN _).2
          fun x y ↦ by rw [LinearEquiv.symm_apply_apply]; exact φ.map_smul x y⟩ := (rfl)

/-- The underlying Grassmannian point of `quotSquareZeroFiberEquiv N hN φ` is the corresponding
`squareZeroLift`. -/
@[simp, grind =] theorem quotSquareZeroFiberEquiv_apply (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (φ : N.quotSubmodule hN →ₗ[A ⊗[R] S] (M ⊗[A] ((A ⊗[R] E) ⧸ N.quotSubmodule hN))) :
    (quotSquareZeroFiberEquiv N hN φ).1 =
      squareZeroLift N (quotDeformationLinearEquiv N hN (φ.restrictScalars A)) := (rfl)

/-- Pointwise evaluation of `(quotSquareZeroFiberEquiv N hN).symm` via `squareZeroFiberEquiv`. -/
@[simp, grind =] theorem quotSquareZeroFiberEquiv_symm_apply (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (N' : {N' : G(k, TrivSqZeroExt A M ⊗[R] E; TrivSqZeroExt A M) //
      map (TrivSqZeroExt.fstHom R A M) N' = N ∧ N'.quotSubmoduleLocus S = ⊥})
    (y : N.quotSubmodule hN) : (quotSquareZeroFiberEquiv N hN).symm N' y =
      (quotDeformationLinearEquiv N hN).symm ((squareZeroFiberEquiv N).symm ⟨N'.1, N'.2.1⟩) y :=
  (rfl)
end SquareZero

section DualNumber
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {E : Type w'} [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {k : ℕ}
/-- `(A ⊗[R] S)`-linearity criterion for a dual-number Grassmannian deformation to remain on the
Quot submodule locus. -/
theorem quotSubmoduleLocus_dualNumberFiberEquiv_eq_bot_iff
    (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥)
    (θ : N.toSubmodule →ₗ[A] ((A ⊗[R] E) ⧸ N.toSubmodule)) :
    (dualNumberFiberEquiv (M := E) N θ).1.quotSubmoduleLocus S = ⊥ ↔
      ∀ (x : A ⊗[R] S) (y : N.quotSubmodule hN),
        (quotDualDeformationLinearEquiv N hN).symm θ (x • y) =
          x • (quotDualDeformationLinearEquiv N hN).symm θ y := by
  rw [dualNumberFiberEquiv_apply, quotSubmoduleLocus_squareZeroLift_eq_bot_iff N hN]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [← (TensorProduct.lid A ((A ⊗[R] E) ⧸ N.quotSubmodule hN)).injective.eq_iff]
  simp only [quotDeformationLinearEquiv_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply, LinearMap.lTensor_tmul, smul_tmul_quotientQuotSubmodule,
    TensorProduct.lid_tmul, one_smul, quotDualDeformationLinearEquiv_symm_apply]

/-- **Quot Zariski tangent space bijection** over `DualNumber A`. -/
noncomputable def quotDualNumberFiberEquiv
    (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥) :
    (N.quotSubmodule hN →ₗ[A ⊗[R] S] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) ≃
      {N' : G(k, DualNumber A ⊗[R] E; DualNumber A) //
        map (TrivSqZeroExt.fstHom R A A) N' = N ∧ N'.quotSubmoduleLocus S = ⊥} where
  toFun φ :=
    ⟨(dualNumberFiberEquiv N (quotDualDeformationLinearEquiv N hN (φ.restrictScalars A))).1,
      (dualNumberFiberEquiv N _).2, (quotSubmoduleLocus_dualNumberFiberEquiv_eq_bot_iff N hN _).2
        fun x y ↦ by rw [LinearEquiv.symm_apply_apply]; exact φ.map_smul x y⟩
  invFun N' :=
    { toFun := (quotDualDeformationLinearEquiv N hN).symm
        ((dualNumberFiberEquiv N).symm ⟨N'.1, N'.2.1⟩)
      map_add' := map_add _
      map_smul' x y := by
        rw [RingHom.id_apply]; have h := N'.2.2
        rw [← congrArg Subtype.val ((dualNumberFiberEquiv N).apply_symm_apply ⟨N'.1, N'.2.1⟩),
          quotSubmoduleLocus_dualNumberFiberEquiv_eq_bot_iff N hN] at h; exact h x y }
  left_inv φ := by
    ext y; change (quotDualDeformationLinearEquiv N hN).symm ((dualNumberFiberEquiv N).symm
      (dualNumberFiberEquiv N (quotDualDeformationLinearEquiv N hN (φ.restrictScalars A)))) y = φ y
    rw [Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]; rfl
  right_inv N' := Subtype.ext <| by
    change (dualNumberFiberEquiv N (quotDualDeformationLinearEquiv N hN
      ((quotDualDeformationLinearEquiv N hN).symm
        ((dualNumberFiberEquiv N).symm ⟨N'.1, N'.2.1⟩)))).1 = N'.1
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val ((dualNumberFiberEquiv N).apply_symm_apply ⟨N'.1, N'.2.1⟩)

/-- Defining formula for `Module.Grassmannian.quotDualNumberFiberEquiv`. -/
theorem quotDualNumberFiberEquiv_def (N : G(k, A ⊗[R] E; A)) (hN : N.quotSubmoduleLocus S = ⊥)
    (φ : N.quotSubmodule hN →ₗ[A ⊗[R] S] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) :
    quotDualNumberFiberEquiv N hN φ =
      ⟨(dualNumberFiberEquiv N (quotDualDeformationLinearEquiv N hN (φ.restrictScalars A))).1,
        (dualNumberFiberEquiv N _).2, (quotSubmoduleLocus_dualNumberFiberEquiv_eq_bot_iff N hN _).2
          fun x y ↦ by rw [LinearEquiv.symm_apply_apply]; exact φ.map_smul x y⟩ := (rfl)

/-- The underlying Grassmannian point of `quotDualNumberFiberEquiv N hN φ` is given by
`dualNumberFiberEquiv`. -/
@[simp, grind =] theorem quotDualNumberFiberEquiv_apply (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (φ : N.quotSubmodule hN →ₗ[A ⊗[R] S] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) :
    (quotDualNumberFiberEquiv N hN φ).1 = (dualNumberFiberEquiv N
      (quotDualDeformationLinearEquiv N hN (φ.restrictScalars A))).1 := (rfl)

/-- Pointwise evaluation of `(quotDualNumberFiberEquiv N hN).symm` via `dualNumberFiberEquiv`. -/
@[simp, grind =] theorem quotDualNumberFiberEquiv_symm_apply (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (N' : {N' : G(k, DualNumber A ⊗[R] E; DualNumber A) //
      map (TrivSqZeroExt.fstHom R A A) N' = N ∧ N'.quotSubmoduleLocus S = ⊥})
    (y : N.quotSubmodule hN) : (quotDualNumberFiberEquiv N hN).symm N' y =
      (quotDualDeformationLinearEquiv N hN).symm ((dualNumberFiberEquiv N).symm ⟨N'.1, N'.2.1⟩) y :=
  (rfl)

/-- **Base-change naturality of `quotDualNumberFiberEquiv` along `f : A →ₐ[R] B`.** -/
theorem quotDualNumberFiberEquiv_naturality (f : A →ₐ[R] B) (N : G(k, A ⊗[R] E; A))
    (hN : N.quotSubmoduleLocus S = ⊥)
    (φ : N.quotSubmodule hN →ₗ[A ⊗[R] S] ((A ⊗[R] E) ⧸ N.quotSubmodule hN)) :
    ∃ hN' : map (TrivSqZeroExt.fstHom R B B)
          (map f.dualNumberMap (quotDualNumberFiberEquiv N hN φ).1) = map f N ∧
        (map f.dualNumberMap (quotDualNumberFiberEquiv N hN φ).1).quotSubmoduleLocus S = ⊥,
      ∀ y : N.quotSubmodule hN,
        let : Algebra A B := f.toRingHom.toAlgebra
        let : IsScalarTower R A B :=
          IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
        quotSubmoduleMapLinearEquiv (B := B) hN
          (Submodule.quotEquivOfEq _ _ (congrArg (fun g : A →ₐ[R] B ↦
            (map g N).quotSubmodule (quotSubmoduleLocus_map_eq_bot hN g))
            (AlgHom.ext fun _ ↦ rfl : f = IsScalarTower.toAlgHom R A B))
            (((quotDualNumberFiberEquiv (map f N) (quotSubmoduleLocus_map_eq_bot hN f)).symm
              ⟨map f.dualNumberMap (quotDualNumberFiberEquiv N hN φ).1, hN'⟩)
              ⟨f.toLinearMap.rTensor E y.1,
                (mem_quotSubmodule _ _).2 (rTensor_mem_map f ((mem_quotSubmodule N hN).1 y.2))⟩)) =
          (1 : B) ⊗ₜ[A] φ y := by
  let θ := quotDualDeformationLinearEquiv N hN (φ.restrictScalars A)
  obtain ⟨hN'1, hnat⟩ := dualNumberFiberEquiv_naturality f N θ
  refine ⟨⟨hN'1, quotSubmoduleLocus_map_eq_bot (quotDualNumberFiberEquiv N hN φ).2.2 _⟩, fun y ↦ ?_⟩
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
  set qB := ((dualNumberFiberEquiv (map f N)).symm ⟨map f.dualNumberMap
    (dualNumberFiberEquiv N θ).1, hN'1⟩)
    ⟨f.toLinearMap.rTensor E y.1, rTensor_mem_map f ((mem_quotSubmodule N hN).1 y.2)⟩
  change quotSubmoduleMapLinearEquiv (B := B) hN (Submodule.quotEquivOfEq _ _ _
    ((quotSubmoduleLinearEquiv (map f N) (quotSubmoduleLocus_map_eq_bot hN f)).symm qB)) = _
  obtain ⟨zB, hqB⟩ := Submodule.Quotient.mk_surjective _ qB
  rw [← hqB, quotSubmoduleLinearEquiv_symm_mk, Submodule.quotEquivOfEq_mk,
    quotSubmoduleMapLinearEquiv_def]
  have hnat_y := hnat ⟨y.1, (mem_quotSubmodule N hN).1 y.2⟩
  change ((baseChangeMkQ B N.toSubmodule).quotKerEquivOfSurjective
      (baseChangeMkQ_surjective N.toSubmodule))
    ((Submodule.quotEquivOfEq _ _ (map_toSubmodule f N)) qB) = (1 : B) ⊗ₜ[A] θ ⟨y.1, _⟩ at hnat_y
  rw [← hqB, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk] at hnat_y
  rw [hnat_y, LinearEquiv.baseChange_tmul]; exact congrArg ((1 : B) ⊗ₜ[A] ·) (by simp [θ])
end DualNumber

section IntPolyProdWitnesses
open Polynomial
private noncomputable def quotIntCoeffMap : ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (LinearMap.pi fun i : Fin 2 ↦ if i = 0 then lcoeff ℤ 0 ∘ₗ LinearMap.fst ℤ ℤ[X] ℤ[X]
    else lcoeff ℤ 0 ∘ₗ LinearMap.snd ℤ ℤ[X] ℤ[X]) ∘ₗ (TensorProduct.lid ℤ (ℤ[X] × ℤ[X])).toLinearMap

private theorem quotIntCoeffMap_apply (z : ℤ ⊗[ℤ] (ℤ[X] × ℤ[X])) (i : Fin 2) :
    quotIntCoeffMap z i = if i = 0 then (TensorProduct.lid ℤ (ℤ[X] × ℤ[X]) z).1.coeff 0
      else (TensorProduct.lid ℤ (ℤ[X] × ℤ[X]) z).2.coeff 0 := by fin_cases i <;> rfl

private theorem quotIntCoeffMap_surjective : Function.Surjective quotIntCoeffMap := fun w ↦
  ⟨(1 : ℤ) ⊗ₜ[ℤ] (C (w 0), C (w 1)), by
    ext i; rw [quotIntCoeffMap_apply, TensorProduct.lid_tmul, one_smul]; fin_cases i <;> simp⟩

/-- Positive witness in `G(2, ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]); ℤ)`: the kernel of `(P, Q) ↦ (P(0), Q(0))`,
corresponding to `(X) × (X) ≤ ℤ[X] × ℤ[X]` with free rank-`2` quotient `ℤ × ℤ`. -/
noncomputable def intPolyProdQuotPoint : G(2, ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]); ℤ) :=
  ofSurjective quotIntCoeffMap quotIntCoeffMap_surjective fun _ ↦ by simp

/-- `intPolyProdQuotPoint` (`(X) × (X)`) lies on the Quot submodule locus (`= ⊥`). -/
@[simp] theorem quotSubmoduleLocus_intPolyProdQuotPoint :
    intPolyProdQuotPoint.quotSubmoduleLocus ℤ[X] = ⊥ := by
  refine (quotSubmoduleLocus_eq_bot_iff_forall_lTensor_mem (S := ℤ[X]) _).2 fun P z hz ↦ ?_
  have hz0 : quotIntCoeffMap z = 0 := by
    rw [intPolyProdQuotPoint, toSubmodule_ofSurjective] at hz; exact hz
  have hgoal : quotIntCoeffMap (LinearMap.lTensor ℤ (DistribSMul.toLinearMap ℤ _ P) z) = 0 := by
    have hlin : TensorProduct.lid ℤ (ℤ[X] × ℤ[X])
        (LinearMap.lTensor ℤ (DistribSMul.toLinearMap ℤ (ℤ[X] × ℤ[X]) P) z) =
        P • TensorProduct.lid ℤ (ℤ[X] × ℤ[X]) z :=
      z.inductionOn (fun a _ ↦ by simp [smul_comm a P])
        (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, smul_add, hx, hy])
    ext i; have hz_i := congrFun hz0 i; rw [Pi.zero_apply, quotIntCoeffMap_apply] at hz_i
    rw [Pi.zero_apply, quotIntCoeffMap_apply, hlin]; fin_cases i <;> simp_all [mul_coeff_zero]
  rw [intPolyProdQuotPoint, toSubmodule_ofSurjective]; exact hgoal

private noncomputable def nonQuotIntCoeffMap : ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (LinearMap.pi fun i : Fin 2 ↦ if i = 0 then lcoeff ℤ 0 ∘ₗ LinearMap.fst ℤ ℤ[X] ℤ[X]
    else lcoeff ℤ 1 ∘ₗ LinearMap.snd ℤ ℤ[X] ℤ[X]) ∘ₗ (TensorProduct.lid ℤ (ℤ[X] × ℤ[X])).toLinearMap

private theorem nonQuotIntCoeffMap_apply (z : ℤ ⊗[ℤ] (ℤ[X] × ℤ[X])) (i : Fin 2) :
    nonQuotIntCoeffMap z i = if i = 0 then (TensorProduct.lid ℤ (ℤ[X] × ℤ[X]) z).1.coeff 0
      else (TensorProduct.lid ℤ (ℤ[X] × ℤ[X]) z).2.coeff 1 := by fin_cases i <;> rfl

private theorem nonQuotIntCoeffMap_surjective : Function.Surjective nonQuotIntCoeffMap := fun w ↦
  ⟨(1 : ℤ) ⊗ₜ[ℤ] (C (w 0), C (w 1) * X), by
    ext i; rw [nonQuotIntCoeffMap_apply, TensorProduct.lid_tmul, one_smul]; fin_cases i <;> simp⟩

/-- Negative witness in `G(2, ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]); ℤ)`: the `ℤ`-complemented submodule cut out by
`(P, Q) ↦ ![P.coeff 0, Q.coeff 1]`. -/
noncomputable def intPolyProdNonQuotPoint : G(2, ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]); ℤ) :=
  ofSurjective nonQuotIntCoeffMap nonQuotIntCoeffMap_surjective fun _ ↦ by simp

/-- `intPolyProdNonQuotPoint` has unit Quot submodule content locus `= ⊤`. -/
@[simp] theorem quotSubmoduleLocus_intPolyProdNonQuotPoint :
    intPolyProdNonQuotPoint.quotSubmoduleLocus ℤ[X] = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  let l : ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]) →ₗ[ℤ] ℤ := (LinearMap.proj (1 : Fin 2)).comp nonQuotIntCoeffMap
  have hker : intPolyProdNonQuotPoint.toSubmodule ≤ LinearMap.ker l := fun z hz ↦ by
    have hz' : nonQuotIntCoeffMap z = 0 := by
      rw [intPolyProdNonQuotPoint, toSubmodule_ofSurjective] at hz; exact hz
    exact congrFun hz' 1
  let φ : Module.Dual ℤ ((ℤ ⊗[ℤ] (ℤ[X] × ℤ[X])) ⧸ intPolyProdNonQuotPoint.toSubmodule) :=
    intPolyProdNonQuotPoint.toSubmodule.liftQ l hker
  let z : ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]) := (1 : ℤ) ⊗ₜ[ℤ] ((0 : ℤ[X]), (1 : ℤ[X]))
  have hz : z ∈ intPolyProdNonQuotPoint.toSubmodule := by
    have hz0 : nonQuotIntCoeffMap z = 0 := by
      ext i; rw [Pi.zero_apply, nonQuotIntCoeffMap_apply, TensorProduct.lid_tmul, one_smul]
      fin_cases i <;> simp [coeff_one]
    rw [intPolyProdNonQuotPoint, toSubmodule_ofSurjective]; exact hz0
  have heval : φ (intPolyProdNonQuotPoint.toSubmodule.mkQ
      (LinearMap.lTensor ℤ (DistribSMul.toLinearMap ℤ (ℤ[X] × ℤ[X]) (X : ℤ[X])) z)) = 1 := by
    change nonQuotIntCoeffMap
      (LinearMap.lTensor ℤ (DistribSMul.toLinearMap ℤ (ℤ[X] × ℤ[X]) (X : ℤ[X])) z) 1 = 1
    rw [LinearMap.lTensor_tmul, DistribSMul.toLinearMap_apply, nonQuotIntCoeffMap_apply,
      TensorProduct.lid_tmul, one_smul]; simp
  exact heval ▸ Ideal.mem_iSup_of_mem (X : ℤ[X]) (φ.apply_mem_minorsIdeal_one ⟨z, hz, rfl⟩)

/-- The Quot submodule content locus of `intPolyProdNonQuotPoint` is nonzero (`≠ ⊥`). -/
theorem quotSubmoduleLocus_intPolyProdNonQuotPoint_ne_bot :
    intPolyProdNonQuotPoint.quotSubmoduleLocus ℤ[X] ≠ ⊥ := by
  rw [quotSubmoduleLocus_intPolyProdNonQuotPoint]; exact top_ne_bot

/-- Positive non-vacuity witness for `quotSubmoduleLocus ℤ[X] = ⊥` on `ℤ[X] × ℤ[X]` at `k = 2`. -/
theorem exists_quotSubmoduleLocus_eq_bot_int :
    ∃ N : G(2, ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]); ℤ), N.quotSubmoduleLocus ℤ[X] = ⊥ :=
  ⟨intPolyProdQuotPoint, quotSubmoduleLocus_intPolyProdQuotPoint⟩

/-- Negative non-vacuity witness for `quotSubmoduleLocus ℤ[X] ≠ ⊥` on `ℤ[X] × ℤ[X]` at `k = 2`. -/
theorem exists_quotSubmoduleLocus_ne_bot_int :
    ∃ N : G(2, ℤ ⊗[ℤ] (ℤ[X] × ℤ[X]); ℤ), N.quotSubmoduleLocus ℤ[X] ≠ ⊥ :=
  ⟨intPolyProdNonQuotPoint, quotSubmoduleLocus_intPolyProdNonQuotPoint_ne_bot⟩
end IntPolyProdWitnesses
end Module.Grassmannian
