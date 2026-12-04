/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Homological.RelativeProjectivity.CohomologicalDimension
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Homological.Augmentation.Basic

/-!
# Infinite Cyclic Resolution and Cohomological Dimension One

This module constructs the canonical two-term free resolution of the trivial representation of
`Multiplicative ℤ` over an arbitrary commutative ring `k`, computes its homology and cohomology in
all positive degrees, and determines its discrete cohomological dimension, all proved under
standard Lean axioms:

- **Two-term free resolution**: the generator-minus-identity differential
  `PaperLib.Rep.infiniteCyclicDiff`, short exact sequence `PaperLib.Rep.infiniteCyclicSES`
  (`PaperLib.Rep.infiniteCyclicSES_shortExact`), and length-one projective resolution
  `PaperLib.Rep.infiniteCyclicProjectiveResolution`.
- **Vanishing and degree-one computations**: vanishing in degrees `≥ 2`
  (`PaperLib.Rep.isZero_groupCohomology_infiniteCyclic_add_two`,
  `PaperLib.Rep.isZero_groupHomology_infiniteCyclic_add_two`), `H^1(Z, A) ≅ A_Z`
  (`PaperLib.Rep.groupCohomologyOneInfiniteCyclicIso`), and `H_1(Z, A) ≅ A^Z`
  (`PaperLib.Rep.groupHomologyOneInfiniteCyclicIso`).
- **Cohomological dimension one and separation**:
  `PaperLib.Rep.cohomologicalDimension_infiniteCyclic_eq_one` over nontrivial commutative rings
  `k`, together with nontrivial existence theorems separating
  `Rep.HasCohomologicalDimensionLE _ _ 0` from `Rep.HasCohomologicalDimensionLE _ _ 1`.

## Main definitions

- `PaperLib.Rep.infiniteCyclicDiff`: the generator-minus-identity differential `γ - 1` on the
  left regular representation of `Multiplicative ℤ`.
- `PaperLib.Rep.infiniteCyclicSES`: the two-term short complex
  `k[Z] --(γ - 1)--> k[Z] --ε--> k` in `Rep k (Multiplicative ℤ)`.
- `PaperLib.Rep.infiniteCyclicProjectiveResolution`: the canonical length-one projective
  resolution of the trivial representation `Rep.trivial k (Multiplicative ℤ) k`.
- `PaperLib.Rep.groupCohomologyOneInfiniteCyclicIso`,
  `PaperLib.Rep.groupCohomologyOneInfiniteCyclicLinearEquiv`: canonical identification
  `H^1(Multiplicative ℤ, A) ≅ A_Z`.
- `PaperLib.Rep.groupHomologyOneInfiniteCyclicIso`,
  `PaperLib.Rep.groupHomologyOneInfiniteCyclicLinearEquiv`: canonical identification
  `H_1(Multiplicative ℤ, A) ≅ A^Z`.

## Main results

- `PaperLib.Rep.infiniteCyclicDiff_injective`,
  `PaperLib.Rep.range_infiniteCyclicDiff_eq_ker_augmentation`,
  `PaperLib.Rep.infiniteCyclicSES_shortExact`: injectivity of `γ - 1`, image-kernel
  identification with the augmentation ideal, and short exactness of the two-term sequence.
- `PaperLib.Rep.isZero_groupCohomology_infiniteCyclic_add_two`,
  `PaperLib.Rep.isZero_groupHomology_infiniteCyclic_add_two`: vanishing of `H^{m+2}(Z, A)` and
  `H_{m+2}(Z, A)` for all representations `A`.
- `PaperLib.Rep.hasCohomologicalDimensionLE_one_infiniteCyclic`,
  `PaperLib.Rep.cohomologicalDimension_infiniteCyclic_le_one`,
  `PaperLib.Rep.not_isZero_groupCohomology_one_trivial_infiniteCyclic`,
  `PaperLib.Rep.cohomologicalDimension_infiniteCyclic_eq_one`: `cohomologicalDimension k Z = 1`
  for every nontrivial commutative ring `k`.
- `PaperLib.Rep.exists_nontrivial_hasCohomologicalDimensionLE_zero`,
  `PaperLib.Rep.exists_nontrivial_not_hasCohomologicalDimensionLE_zero`: nontrivial separation
  between cohomological dimension `0` and cohomological dimension `1`.

## References

- L. Evens, *The Cohomology of Groups*, Oxford University Press, 1991,
  doi:10.1093/oso/9780198535805.001.0001, ISBN 978-0-19-853580-5.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136,
  ISBN 0-521-43500-5, MR1269324.
- S. Mac Lane, *Homology*, Springer, 1963, doi:10.1007/978-3-642-62029-4,
  ISBN 978-3-540-58662-3.
-/

public section

open CategoryTheory CategoryTheory.Limits Rep

namespace PaperLib.Rep

noncomputable section

section InfiniteCyclic

private lemma coinvariantsKer_eq_range_of_zpowers {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Representation.Coinvariants.ker ρ = LinearMap.range (ρ g - LinearMap.id) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  swap
  · rintro _ ⟨v, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker g v
  rintro _ ⟨⟨γ, v⟩, rfl⟩
  change ρ γ v - v ∈ LinearMap.range (ρ g - LinearMap.id)
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg γ)
  have hnat (n : ℕ) (w : V) : ρ (g ^ n) w - w ∈ LinearMap.range (ρ g - LinearMap.id) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u + ρ (g ^ n) w, ?_⟩
      rw [map_add, hu, LinearMap.sub_apply, LinearMap.id_apply, pow_succ', map_mul,
        Module.End.mul_eq_comp, LinearMap.comp_apply]
      abel
  cases z with
  | ofNat n => simpa using hnat n v
  | negSucc n =>
    have hw : ρ (g ^ Int.negSucc n) v - v =
        -(ρ (g ^ (n + 1)) (ρ (g ^ Int.negSucc n) v) - ρ (g ^ Int.negSucc n) v) := by
      rw [zpow_negSucc, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
        mul_inv_cancel, map_one, Module.End.one_eq_id, LinearMap.id_apply, neg_sub]
    rw [hw]
    exact Submodule.neg_mem _ (hnat (n + 1) _)

private lemma forall_mem_zpowers_ofAdd_one (x : Multiplicative ℤ) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) :=
  ⟨Multiplicative.toAdd x, by
    change Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd x = x
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]⟩

private lemma forall_mem_zpowers_ofAdd_one_inv (x : Multiplicative ℤ) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ))⁻¹ :=
  ⟨-Multiplicative.toAdd x, by
    change (Multiplicative.ofAdd (1 : ℤ))⁻¹ ^ (-Multiplicative.toAdd x) = x
    rw [inv_zpow, zpow_neg, inv_inv, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]⟩

/-- The generator-minus-identity differential `γ - 1 : k[Z] ⟶ k[Z]` on the left regular
representation of `Z := Multiplicative ℤ`, where `γ = .ofAdd 1`. -/
def infiniteCyclicDiff (k : Type) [CommRing k] :
    leftRegular k (Multiplicative ℤ) ⟶ leftRegular k (Multiplicative ℤ) :=
  applyAsHom (leftRegular k (Multiplicative ℤ)) (Multiplicative.ofAdd 1) -
    𝟙 (leftRegular k (Multiplicative ℤ))

/-- Definitional unfolding of `PaperLib.Rep.infiniteCyclicDiff`. -/
theorem infiniteCyclicDiff_def (k : Type) [CommRing k] :
    infiniteCyclicDiff k =
      applyAsHom (leftRegular k (Multiplicative ℤ)) (Multiplicative.ofAdd 1) -
        𝟙 (leftRegular k (Multiplicative ℤ)) := by
  rfl

private lemma applyAsHom_leftRegular_coeff {k : Type} [CommRing k]
    (f : MonoidAlgebra k (Multiplicative ℤ)) (m : ℤ) :
    ((applyAsHom (leftRegular k (Multiplicative ℤ)) (Multiplicative.ofAdd 1)).hom f).coeff
      (Multiplicative.ofAdd (m + 1)) = f.coeff (Multiplicative.ofAdd m) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | single g r =>
    have h1 : (applyAsHom (leftRegular k (Multiplicative ℤ)) (Multiplicative.ofAdd 1)).hom
        (MonoidAlgebra.single g r) = MonoidAlgebra.single (Multiplicative.ofAdd 1 * g) r :=
      (Representation.ofMulAction_single (k := k) (Multiplicative.ofAdd 1) g r).trans
        (by rw [smul_eq_mul])
    rw [h1, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have heq : Multiplicative.ofAdd 1 * g = Multiplicative.ofAdd (m + 1) ↔
        g = Multiplicative.ofAdd m := by
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
      rw [← ofAdd_add, Multiplicative.ofAdd.injective.eq_iff,
        Multiplicative.ofAdd.injective.eq_iff]
      omega
    by_cases hg : g = Multiplicative.ofAdd m
    · rw [ite_eq_left (heq.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (mt heq.mp hg), ite_eq_right hg]

/-- Multiplication by `γ - 1` on `k[Multiplicative ℤ]` is injective. -/
theorem infiniteCyclicDiff_injective {k : Type} [CommRing k] :
    Function.Injective (infiniteCyclicDiff k).hom.toLinearMap := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have hne : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ hf0 (MonoidAlgebra.coeff_inj.mp h)
  let s : Finset ℤ := f.coeff.support.image Multiplicative.toAdd
  have hs : s.Nonempty := hne.image Multiplicative.toAdd
  set M : ℤ := s.max' hs with hM_def
  have hM_mem : Multiplicative.ofAdd M ∈ f.coeff.support := by
    obtain ⟨g, hg, hMg⟩ := Finset.mem_image.mp (hM_def ▸ Finset.max'_mem s hs)
    rwa [← hMg, ofAdd_toAdd]
  have hval : ((infiniteCyclicDiff k).hom f).coeff (Multiplicative.ofAdd (M + 1)) = 0 := by
    change ((infiniteCyclicDiff k).hom.toLinearMap f).coeff (Multiplicative.ofAdd (M + 1)) = 0
    rw [hf]; rfl
  have hnotMem : Multiplicative.ofAdd (M + 1) ∉ f.coeff.support := fun hm ↦ by
    have hle := Finset.le_max' s (M + 1)
      (Finset.mem_image.mpr ⟨Multiplicative.ofAdd (M + 1), hm, toAdd_ofAdd (M + 1)⟩)
    omega
  have hsub : ((infiniteCyclicDiff k).hom f).coeff (Multiplicative.ofAdd (M + 1)) =
      ((applyAsHom (leftRegular k (Multiplicative ℤ)) (Multiplicative.ofAdd 1)).hom f).coeff
        (Multiplicative.ofAdd (M + 1)) - f.coeff (Multiplicative.ofAdd (M + 1)) := rfl
  rw [hsub, applyAsHom_leftRegular_coeff, Finsupp.notMem_support_iff.mp hnotMem, sub_zero] at hval
  exact Finsupp.mem_support_iff.mp hM_mem hval

/-- The image of `γ - 1` on `k[Multiplicative ℤ]` equals the kernel of the augmentation
`Rep.augmentation k (Multiplicative ℤ)`. -/
theorem range_infiniteCyclicDiff_eq_ker_augmentation {k : Type} [CommRing k] :
    LinearMap.range (infiniteCyclicDiff k).hom.toLinearMap =
      LinearMap.ker (augmentation k (Multiplicative ℤ)).hom.toLinearMap := by
  have h1 : LinearMap.range (infiniteCyclicDiff k).hom.toLinearMap =
      Representation.Coinvariants.ker (Representation.leftRegular k (Multiplicative ℤ)) :=
    (coinvariantsKer_eq_range_of_zpowers (Representation.leftRegular k (Multiplicative ℤ))
      forall_mem_zpowers_ofAdd_one).symm
  rw [h1]
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨⟨g, y⟩, rfl⟩
    change (augmentation k (Multiplicative ℤ)).hom
      (((leftRegular k (Multiplicative ℤ)).ρ g) y - y) = 0
    rw [map_sub, hom_comm_apply (augmentation k (Multiplicative ℤ)) g y]
    simp
  · have hx0 : MonoidAlgebra.augmentation k (Multiplicative ℤ) x = 0 :=
      (augmentation_hom_apply k (Multiplicative ℤ) x).symm.trans (LinearMap.mem_ker.mp hx)
    have hx' (w : MonoidAlgebra k (Multiplicative ℤ)) :
        w - MonoidAlgebra.single 1 (MonoidAlgebra.augmentation k (Multiplicative ℤ) w) ∈
          Representation.Coinvariants.ker (Representation.leftRegular k (Multiplicative ℤ)) := by
      induction w using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simpa only [map_add, MonoidAlgebra.single_add, add_sub_add_comm] using
          Submodule.add_mem _ ha hb
      | single g r =>
        simpa only [MonoidAlgebra.augmentation_single] using
          Representation.Coinvariants.mem_ker_of_eq g (MonoidAlgebra.single 1 r) _ (by simp)
    simpa only [hx0, MonoidAlgebra.single_zero, sub_zero] using hx' x

/-- Composing `PaperLib.Rep.infiniteCyclicDiff k` with `Rep.augmentation k (Multiplicative ℤ)`
gives `0`. -/
@[reassoc (attr := simp)]
theorem infiniteCyclicDiff_comp_augmentation (k : Type) [CommRing k] :
    infiniteCyclicDiff k ≫ augmentation k (Multiplicative ℤ) = 0 := by
  refine (leftRegularHomEquiv _).injective ?_
  simp [infiniteCyclicDiff, homEquiv, sub_hom, applyAsHom]

/-- The short complex `k[Z] --(γ - 1)--> k[Z] --ε--> k` in `Rep k (Multiplicative ℤ)`. -/
def infiniteCyclicSES (k : Type) [CommRing k] : ShortComplex (Rep k (Multiplicative ℤ)) :=
  ShortComplex.mk (infiniteCyclicDiff k) (augmentation k (Multiplicative ℤ))
    (infiniteCyclicDiff_comp_augmentation k)

/-- Definitional unfolding of `PaperLib.Rep.infiniteCyclicSES`. -/
theorem infiniteCyclicSES_def (k : Type) [CommRing k] :
    infiniteCyclicSES k =
      ShortComplex.mk (infiniteCyclicDiff k) (augmentation k (Multiplicative ℤ))
        (infiniteCyclicDiff_comp_augmentation k) := by
  rfl

/-- **Exactness of the two-term free sequence for `Multiplicative ℤ`**:
`0 → k[Z] --(γ - 1)--> k[Z] --ε--> k → 0` is short exact in `Rep k (Multiplicative ℤ)`. -/
theorem infiniteCyclicSES_shortExact (k : Type) [CommRing k] :
    (infiniteCyclicSES k).ShortExact where
  exact := by
    apply (forget₂ (Rep k (Multiplicative ℤ)) (ModuleCat k)).reflects_exact_of_faithful
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact range_infiniteCyclicDiff_eq_ker_augmentation
  mono_f := (mono_iff_injective (infiniteCyclicDiff k)).mpr infiniteCyclicDiff_injective
  epi_g := augmentation_epi k (Multiplicative ℤ)

private def infiniteCyclicComplex (k : Type) [CommRing k] :
    ChainComplex (Rep k (Multiplicative ℤ)) ℕ where
  X
    | 0 => leftRegular k (Multiplicative ℤ)
    | 1 => leftRegular k (Multiplicative ℤ)
    | _ + 2 => trivial k (Multiplicative ℤ) PUnit
  d
    | 1, 0 => infiniteCyclicDiff k
    | _, _ => 0
  shape
    | 1, 0, h => absurd rfl h
    | 0, _, _ => rfl
    | _ + 2, _, _ => rfl
    | 1, _ + 1, _ => rfl
  d_comp_d'
    | _, _, _, _, _ => by
      rename_i i j l hij hjl
      rcases l with _ | l
      · subst hjl; subst hij; exact zero_comp
      · cases i <;> cases j <;> simp

private lemma isZero_infiniteCyclicComplex_X_add_two {k : Type} [CommRing k] (m : ℕ) :
    IsZero ((infiniteCyclicComplex k).X (m + 2)) := by
  change IsZero (trivial k (Multiplicative ℤ) PUnit)
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
  exact Subsingleton.elim _ _

/-- **Length-one projective resolution of the trivial representation of `Multiplicative ℤ`**:
resolves `Rep.trivial k (Multiplicative ℤ) k` by `leftRegular k (Multiplicative ℤ)` in degrees `0`
and `1` (with differential `γ - 1`) and `0` in all degrees `≥ 2`. -/
def infiniteCyclicProjectiveResolution (k : Type) [CommRing k] :
    ProjectiveResolution (trivial k (Multiplicative ℤ) k) where
  complex := infiniteCyclicComplex k
  projective
    | 0 => inferInstanceAs (Projective (leftRegular k (Multiplicative ℤ)))
    | 1 => inferInstanceAs (Projective (leftRegular k (Multiplicative ℤ)))
    | m + 2 => (isZero_infiniteCyclicComplex_X_add_two m).projective
  π := ((infiniteCyclicComplex k).toSingle₀Equiv (trivial k (Multiplicative ℤ) k)).symm
    ⟨augmentation k (Multiplicative ℤ), infiniteCyclicDiff_comp_augmentation k⟩
  quasiIso := by
    constructor
    intro n
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      exact ⟨(infiniteCyclicSES_shortExact k).exact, augmentation_epi k (Multiplicative ℤ)⟩
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
      cases m with
      | zero =>
        apply (forget₂ (Rep k (Multiplicative ℤ)) (ModuleCat k)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change LinearMap.range
            (0 : trivial k (Multiplicative ℤ) PUnit ⟶
              leftRegular k (Multiplicative ℤ)).hom.toLinearMap =
          LinearMap.ker (infiniteCyclicDiff k).hom.toLinearMap
        rw [LinearMap.ker_eq_bot.mpr infiniteCyclicDiff_injective]
        exact LinearMap.range_eq_bot.mpr rfl
      | succ m =>
        exact ShortComplex.exact_of_isZero_X₂ _ (isZero_infiniteCyclicComplex_X_add_two m)

/-- **Vanishing of infinite cyclic cohomology in degrees `≥ 2`**: for every commutative ring `k`,
every representation `A : Rep k (Multiplicative ℤ)`, and every `m : ℕ`, `H^{m+2}(Z, A) = 0`. -/
theorem isZero_groupCohomology_infiniteCyclic_add_two {k : Type} [CommRing k]
    (A : Rep k (Multiplicative ℤ)) (m : ℕ) :
    IsZero (groupCohomology A (m + 2)) := by
  let P := infiniteCyclicProjectiveResolution k
  have hzX : IsZero ((P.complex.linearYonedaObj k A).X (m + 2)) := by
    rw [IsZero.iff_id_eq_zero]; apply ModuleCat.hom_ext
    ext (f : (infiniteCyclicComplex k).X (m + 2) ⟶ A)
    exact (isZero_infiniteCyclicComplex_X_add_two m).eq_of_src _ _
  exact (ShortComplex.isZero_homology_of_isZero_X₂ _ hzX).of_iso (groupCohomologyIso A (m + 2) P)

/-- **Vanishing of infinite cyclic homology in degrees `≥ 2`**: for every commutative ring `k`,
every representation `A : Rep k (Multiplicative ℤ)`, and every `m : ℕ`, `H_{m+2}(Z, A) = 0`. -/
theorem isZero_groupHomology_infiniteCyclic_add_two {k : Type} [CommRing k]
    (A : Rep k (Multiplicative ℤ)) (m : ℕ) :
    IsZero (groupHomology A (m + 2)) := by
  classical
  let P := infiniteCyclicProjectiveResolution k
  have hzX : IsZero ((P.complex.coinvariantsTensorObj A).X (m + 2)) :=
    ((coinvariantsTensor k (Multiplicative ℤ)).obj A).map_isZero
      (isZero_infiniteCyclicComplex_X_add_two m)
  exact (ShortComplex.isZero_homology_of_isZero_X₂ _ hzX).of_iso (groupHomologyIso A (m + 2) P)

/-- **Degree-one cohomology of `Multiplicative ℤ` is coinvariants**: for every commutative ring `k`
and representation `A : Rep k (Multiplicative ℤ)`, `H^1(Z, A) ≅ A_Z` in `ModuleCat k`. -/
def groupCohomologyOneInfiniteCyclicIso {k : Type} [CommRing k]
    (A : Rep k (Multiplicative ℤ)) :
    groupCohomology A 1 ≅ (coinvariantsFunctor k (Multiplicative ℤ)).obj A := by
  -- Step 1: Isolate the degree-1 short complex and verify its degree-2 term vanishes.
  let S1 := ((infiniteCyclicComplex k).linearYonedaObj k A).sc' 0 1 2
  have hz3 : IsZero S1.X₃ := by
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    ext (f : (infiniteCyclicComplex k).X 2 ⟶ A)
    exact (isZero_infiniteCyclicComplex_X_add_two 0).eq_of_src _ _
  -- Step 2: Identify the differential with `ρ(γ) - id` via the left-regular adjunction.
  let eL : S1.X₁ ≅ ModuleCat.of k A.V := (leftRegularHomEquiv A).toModuleIso
  let eM : S1.X₂ ≅ ModuleCat.of k A.V := (leftRegularHomEquiv A).toModuleIso
  let fA : ModuleCat.of k A.V ⟶ ModuleCat.of k A.V :=
    ModuleCat.ofHom (A.ρ (Multiplicative.ofAdd 1) - LinearMap.id)
  have hf_comm : S1.f ≫ eM.hom = eL.hom ≫ fA := by
    apply ModuleCat.hom_ext
    ext (f : leftRegular k (Multiplicative ℤ) ⟶ A)
    have hL : (S1.f ≫ eM.hom).hom f =
        (infiniteCyclicDiff k ≫ f).hom (MonoidAlgebra.single 1 1) := rfl
    have hR : (eL.hom ≫ fA).hom f =
        A.ρ (Multiplicative.ofAdd 1) (f.hom (MonoidAlgebra.single 1 1)) -
          f.hom (MonoidAlgebra.single 1 1) := rfl
    rw [hL, hR]
    simp [infiniteCyclicDiff, sub_hom, applyAsHom, ← hom_comm_apply f]
  -- Step 3: Compose the homology-as-cokernel and coinvariant-quotient isomorphisms.
  have hran : LinearMap.range fA.hom = Representation.Coinvariants.ker A.ρ :=
    (coinvariantsKer_eq_range_of_zpowers A.ρ forall_mem_zpowers_ofAdd_one).symm
  have hcomp : (infiniteCyclicProjectiveResolution k).complex = infiniteCyclicComplex k := rfl
  exact groupCohomologyIso A 1 (infiniteCyclicProjectiveResolution k) ≪≫
    eqToIso (by rw [hcomp]) ≪≫
    (((infiniteCyclicComplex k).linearYonedaObj k A).homologyIsoSc' 0 1 2 (by simp) (by simp)) ≪≫
    (ShortComplex.LeftHomologyData.ofHasCokernel S1 (hz3.eq_of_tgt S1.g 0)).homologyIso ≪≫
    cokernel.mapIso S1.f fA eL eM hf_comm ≪≫
    ModuleCat.cokernelIsoRangeQuotient fA ≪≫
    (Submodule.quotEquivOfEq _ _ hran).toModuleIso

/-- Linear equivalence `H^1(Multiplicative ℤ, A) ≃ₗ[k] A.ρ.Coinvariants`. -/
def groupCohomologyOneInfiniteCyclicLinearEquiv {k : Type} [CommRing k]
    (A : Rep k (Multiplicative ℤ)) :
    groupCohomology A 1 ≃ₗ[k] Representation.Coinvariants A.ρ :=
  (groupCohomologyOneInfiniteCyclicIso A).toLinearEquiv

/-- **Degree-one homology of `Multiplicative ℤ` is invariants**: for every commutative ring `k` and
representation `A : Rep k (Multiplicative ℤ)`, `H_1(Z, A) ≅ A^Z` in `ModuleCat k`. -/
def groupHomologyOneInfiniteCyclicIso {k : Type} [CommRing k]
    (A : Rep k (Multiplicative ℤ)) :
    groupHomology A 1 ≅ (invariantsFunctor k (Multiplicative ℤ)).obj A := by
  classical
  -- Step 1: Isolate the degree-1 short complex and verify its degree-2 term vanishes.
  let γZ : Multiplicative ℤ := Multiplicative.ofAdd 1
  let S1 := ((infiniteCyclicComplex k).coinvariantsTensorObj A).sc' 2 1 0
  have hz1 : IsZero S1.X₁ :=
    ((coinvariantsTensor k (Multiplicative ℤ)).obj A).map_isZero
      (isZero_infiniteCyclicComplex_X_add_two 0)
  -- Step 2: Identify the differential with `ρ(γ⁻¹) - id` under `(A ⊗ k[Z])_Z ≅ A`.
  let eM : S1.X₂ ≅ ModuleCat.of k A.V :=
    (Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso
  let eR : S1.X₃ ≅ ModuleCat.of k A.V :=
    (Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso
  let gA : ModuleCat.of k A.V ⟶ ModuleCat.of k A.V :=
    ModuleCat.ofHom (A.ρ γZ⁻¹ - LinearMap.id)
  have hg_comm :
      ((coinvariantsTensor k (Multiplicative ℤ)).obj A).map (infiniteCyclicDiff k) ≫
        (Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso.hom =
      (Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso.hom ≫ gA := by
    refine coinvariantsTensor_hom_ext (LinearMap.ext fun a ↦
      MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_)
    have hLHS : (((A.coinvariantsTensorMk (leftRegular k (Multiplicative ℤ))).compr₂
        (ModuleCat.Hom.hom
          (((coinvariantsTensor k (Multiplicative ℤ)).obj A).map (infiniteCyclicDiff k) ≫
            (Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso.hom))) a ∘ₗ
        MonoidAlgebra.lsingle g) 1 =
        A.ρ.ofCoinvariantsTprodLeftRegular
          (Representation.Coinvariants.mk
            (A.ρ.tprod (Representation.ofMulAction k (Multiplicative ℤ) (Multiplicative ℤ)))
            (a ⊗ₜ[k] (infiniteCyclicDiff k).hom (MonoidAlgebra.single g 1))) := rfl
    have hRHS : (((A.coinvariantsTensorMk (leftRegular k (Multiplicative ℤ))).compr₂
        (ModuleCat.Hom.hom
          ((Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso.hom ≫ gA))) a ∘ₗ
        MonoidAlgebra.lsingle g) 1 =
        A.ρ γZ⁻¹ (A.ρ g⁻¹ a) - A.ρ g⁻¹ a := by
      simp [coinvariantsTensorMk, gA]
    have hsub_single : (infiniteCyclicDiff k).hom (MonoidAlgebra.single g 1) =
        MonoidAlgebra.single (γZ * g) 1 - MonoidAlgebra.single g 1 := by
      simp [infiniteCyclicDiff, sub_hom, applyAsHom, γZ]
    rw [hLHS, hRHS, hsub_single, TensorProduct.tmul_sub, map_sub, map_sub]
    simp only [Representation.ofCoinvariantsTprodLeftRegular_mk_tmul_single, one_smul, mul_inv_rev]
    rw [mul_comm g⁻¹ γZ⁻¹, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  -- Step 3: Match `ker (ρ(γ⁻¹) - id)` with `A^Z` and assemble the homology isomorphism.
  have hker : LinearMap.ker gA.hom = A.ρ.invariants := by
    ext v
    have hmem : v ∈ LinearMap.ker gA.hom ↔ A.ρ γZ⁻¹ v - v = 0 := Iff.rfl
    rw [hmem, sub_eq_zero,
      ← A.ρ.mem_invariants_iff_of_forall_mem_zpowers γZ⁻¹ forall_mem_zpowers_ofAdd_one_inv]
  have hcomp : (infiniteCyclicProjectiveResolution k).complex = infiniteCyclicComplex k := rfl
  exact groupHomologyIso A 1 (infiniteCyclicProjectiveResolution k) ≪≫
    eqToIso (by rw [hcomp]) ≪≫
    (((infiniteCyclicComplex k).coinvariantsTensorObj A).homologyIsoSc' 2 1 0
      (by simp) (by simp)) ≪≫
    (ShortComplex.LeftHomologyData.ofHasKernel S1 (hz1.eq_of_src S1.f 0)).homologyIso ≪≫
    kernel.mapIso S1.g gA eM eR hg_comm ≪≫
    ModuleCat.kernelIsoKer gA ≪≫
    (LinearEquiv.ofEq _ _ hker).toModuleIso

/-- Linear equivalence `H_1(Multiplicative ℤ, A) ≃ₗ[k] A.ρ.invariants`. -/
def groupHomologyOneInfiniteCyclicLinearEquiv {k : Type} [CommRing k]
    (A : Rep k (Multiplicative ℤ)) :
    groupHomology A 1 ≃ₗ[k] A.ρ.invariants :=
  (groupHomologyOneInfiniteCyclicIso A).toLinearEquiv

/-- For every commutative ring `k`, `Multiplicative ℤ` has `k`-cohomological dimension `≤ 1`. -/
theorem hasCohomologicalDimensionLE_one_infiniteCyclic (k : Type) [CommRing k] :
    HasCohomologicalDimensionLE k (Multiplicative ℤ) 1 :=
  (hasCohomologicalDimensionLE_iff_isZero_succ 1).mpr fun A ↦
    isZero_groupCohomology_infiniteCyclic_add_two A 0

/-- For every commutative ring `k`, `cohomologicalDimension k (Multiplicative ℤ) ≤ 1`. -/
theorem cohomologicalDimension_infiniteCyclic_le_one (k : Type) [CommRing k] :
    cohomologicalDimension k (Multiplicative ℤ) ≤ 1 := by
  exact_mod_cast (cohomologicalDimension_le_nat_iff (k := k) (G := Multiplicative ℤ) 1).mpr
    (hasCohomologicalDimensionLE_one_infiniteCyclic k)

/-- Over any nontrivial commutative ring `k`, `H^1(Multiplicative ℤ, k)` is nonzero for the trivial
representation `k`. -/
theorem not_isZero_groupCohomology_one_trivial_infiniteCyclic {k : Type} [CommRing k]
    [Nontrivial k] :
    ¬ IsZero (groupCohomology (trivial k (Multiplicative ℤ) k) 1) := by
  intro hz
  have hzC : IsZero ((coinvariantsFunctor k (Multiplicative ℤ)).obj
      (trivial k (Multiplicative ℤ) k)) :=
    hz.of_iso (groupCohomologyOneInfiniteCyclicIso (trivial k (Multiplicative ℤ) k)).symm
  have hsub : Subsingleton (Representation.Coinvariants
      (trivial k (Multiplicative ℤ) k).ρ) :=
    ModuleCat.subsingleton_of_isZero hzC
  have h01 : Representation.Coinvariants.mk
      (trivial k (Multiplicative ℤ) k).ρ (1 : k) = 0 := hsub.elim _ 0
  rw [← map_zero (Representation.Coinvariants.mk _),
    Representation.Coinvariants.mk_eq_iff, sub_zero] at h01
  have hker : Representation.Coinvariants.ker
      (trivial k (Multiplicative ℤ) k).ρ = ⊥ := by
    rw [eq_bot_iff, Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, x⟩, rfl⟩
    change (trivial k (Multiplicative ℤ) k).ρ g x - x = 0
    simp
  rw [hker, Submodule.mem_bot] at h01
  exact one_ne_zero h01

/-- **Cohomological dimension of `Multiplicative ℤ`**: for every nontrivial commutative ring `k`,
`cohomologicalDimension k (Multiplicative ℤ) = 1`. -/
@[simp]
theorem cohomologicalDimension_infiniteCyclic_eq_one (k : Type) [CommRing k] [Nontrivial k] :
    cohomologicalDimension k (Multiplicative ℤ) = 1 := by
  refine le_antisymm (cohomologicalDimension_infiniteCyclic_le_one k) ?_
  have hne0 : cohomologicalDimension k (Multiplicative ℤ) ≠ 0 := by
    rw [Ne, cohomologicalDimension_eq_zero_iff]
    intro h0
    exact not_isZero_groupCohomology_one_trivial_infiniteCyclic
      (h0 (trivial k (Multiplicative ℤ) k))
  exact Order.one_le_iff_ne_zero.mpr hne0

/-- Nontrivial positive witness: `Multiplicative (ZMod 2)` over `ℚ` satisfies
`HasCohomologicalDimensionLE ℚ (Multiplicative (ZMod 2)) 0`. -/
theorem exists_nontrivial_hasCohomologicalDimensionLE_zero :
    ∃ G : Type, ∃ inst : Group G,
      @Nontrivial G ∧ @HasCohomologicalDimensionLE ℚ G _ inst 0 := by
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, ?_⟩
  rw [← cohomologicalDimension_le_nat_iff, Nat.cast_zero, nonpos_iff_eq_zero]
  refine cohomologicalDimension_eq_zero_of_isUnit_natCard ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Nontrivial negative witness: `Multiplicative ℤ` over `ℤ` satisfies
`HasCohomologicalDimensionLE ℤ (Multiplicative ℤ) 1` but not
`HasCohomologicalDimensionLE ℤ (Multiplicative ℤ) 0`. -/
theorem exists_nontrivial_not_hasCohomologicalDimensionLE_zero :
    ∃ G : Type, ∃ inst : Group G,
      @Nontrivial G ∧ ¬ @HasCohomologicalDimensionLE ℤ G _ inst 0 ∧
        @HasCohomologicalDimensionLE ℤ G _ inst 1 := by
  refine ⟨Multiplicative ℤ, inferInstance, inferInstance, ?_,
    hasCohomologicalDimensionLE_one_infiniteCyclic ℤ⟩
  rw [← cohomologicalDimension_le_nat_iff, Nat.cast_zero, nonpos_iff_eq_zero,
    cohomologicalDimension_infiniteCyclic_eq_one ℤ]
  exact one_ne_zero

end InfiniteCyclic

end

end PaperLib.Rep
