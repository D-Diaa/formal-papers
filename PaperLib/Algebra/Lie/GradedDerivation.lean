module

public import PaperLib.Algebra.Lie.OuterDerivation.Complete
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.Cohomology.LowDegree
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded Lie Derivations, Farnsteiner's Grading Theorem, and Graded Tensor Products

This module develops graded Lie derivations and module gradings on tensor products of graded Lie
modules over an arbitrary commutative ring `R`:

1. **Graded tensor-product Lie modules** (`TensorProduct.LieModule.gradedBracket_tensorProduct` and
   `TensorProduct.LieModule.instGradedBracketTensorProduct`): for a `ℤ`-graded Lie algebra `L` and
   internally `ℤ`-graded `L`-modules `M` and `N`, the total-degree grading
   `TauCeti.InternalGrading.tensorProduct G H` respects the tensor-product Lie module action, and
   `TensorProduct.LieModule.commEquiv` gives an `L`-equivariant swap equivalence
   `(M ⊗ N) ≃ (N ⊗ M)`.
2. **Homogeneous Lie derivations and projections** (`LieDerivation.homogeneousSubmodule`,
   `LieDerivation.homogeneousProj`, `LieDerivation.euler_smul_eq_bracket`): for a Lie algebra `L`
   and Lie module `M` graded by an abelian group `G`, derivations of degree `g : G` form an
   `R`-submodule, homogeneous projections `D ↦ D_g` preserve the Leibniz identity, derivations
   vanish identically when they agree on homogeneous pieces, and any derivation of degree `g` whose
   degree scalar `φ g` under an Euler element `e ∈ L` is invertible is inner.
3. **Farnsteiner's grading theorem and Euler degree-zero reduction**
   (`LieDerivation.homogeneousSubmodule_isInternal`, `LieDerivation.homogeneousProj_sum_eq`,
   `LieDerivation.exists_degZero_add_inner_of_euler`,
   `LieDerivation.firstCohomologyMk_degZero_surjective`): whenever `L` is finitely generated over
   `R` (`∃ S : Finset L, LieSubalgebra.lieSpan R L S = ⊤`), every `D : LieDerivation R L M` has
   finitely many nonzero homogeneous components `D_g` and decomposes uniquely as their sum,
   yielding `DirectSum.IsInternal (LieDerivation.homogeneousSubmodule R L M ℒ ℳ)`. If in addition
   an Euler element `e ∈ L` acts by `φ : G →+ R` with `IsUnit (φ g)` for all `g ≠ 0`, then every
   derivation differs from its degree-zero projection by an inner derivation, so degree-zero
   derivations surject onto first Lie algebra cohomology.

## Main declarations

* `TensorProduct.LieModule.gradedBracket_tensorProduct`,
  `TensorProduct.LieModule.instGradedBracketTensorProduct`, `TensorProduct.LieModule.commEquiv`:
  tensor-product Lie module grading and `L`-module swap isomorphism.
* `LieDerivation.homogeneousSubmodule`, `LieDerivation.homogeneousProj`,
  `LieDerivation.homogeneousProj_apply_of_mem`, `LieDerivation.homogeneousProj_of_mem`,
  `LieDerivation.sum_homogeneousProj_eq`, `LieDerivation.homogeneousProj_sum_eq`,
  `LieDerivation.homogeneousSubmodule_isInternal`:
  homogeneous derivation submodules, homogeneous projection operators, and Farnsteiner's
  direct-sum decomposition.
* `LieDerivation.euler_smul_eq_bracket`, `LieDerivation.equivOneCocycle_euler_eq_d₀₁Cocycle`,
  `LieDerivation.exists_eq_homogeneousProj_zero_add_bracket`,
  `LieDerivation.exists_degZero_add_inner_of_euler`,
  `LieDerivation.firstCohomologyMk_degZero_surjective`:
  Euler-element coboundary criterion and degree-zero reduction for derivations and first
  cohomology.
* `LieDerivation.affineLineGrading`, `LieDerivation.affineLine_euler_witness`:
  concrete `ℤ`-grading and Euler eigenspace witness on `AffineLine R`.
-/

public section

open scoped DirectSum TensorProduct

/-! ### 1. Graded tensor-product Lie modules and equivariant swap -/

namespace TensorProduct.LieModule

section Comm

variable (R L M N : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The tensor-product commutativity equivalence `(M ⊗[R] N) ≃ₗ[R] (N ⊗[R] M)` is an
equivalence of `L`-Lie modules. -/
def commEquiv : (M ⊗[R] N) ≃ₗ⁅R, L⁆ (N ⊗[R] M) :=
  { TensorProduct.comm R M N with
    map_lie' := fun {x t} ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul m n =>
        change (TensorProduct.comm R M N) ⁅x, m ⊗ₜ[R] n⁆ =
          ⁅x, (TensorProduct.comm R M N) (m ⊗ₜ[R] n)⁆
        simp only [lie_tmul_right, map_add, comm_tmul]
        abel
      | add t₁ t₂ h₁ h₂ =>
        change (TensorProduct.comm R M N) ⁅x, t₁ + t₂⁆ =
          ⁅x, (TensorProduct.comm R M N) (t₁ + t₂)⁆
        simp only [lie_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂ }

@[simp, grind =]
theorem commEquiv_tmul (m : M) (n : N) :
    commEquiv R L M N (m ⊗ₜ[R] n) = n ⊗ₜ[R] m := (rfl)

@[simp, grind =]
theorem commEquiv_symm_tmul (m : M) (n : N) :
    (commEquiv R L M N).symm (n ⊗ₜ[R] m) = m ⊗ₜ[R] n := (rfl)

@[simp]
theorem toLinearEquiv_commEquiv :
    (commEquiv R L M N).toLinearEquiv = TensorProduct.comm R M N := (rfl)

end Comm

section Graded

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- If `M` and `N` are internally `ℤ`-graded `L`-Lie modules over a `ℤ`-graded Lie algebra `L`,
then the total-degree grading `G.tensorProduct H` on `M ⊗[R] N` respects the `L`-bracket. -/
theorem gradedBracket_tensorProduct (ℒ : ℤ → Submodule R L)
    (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ)
    [SetLike.GradedBracket ℒ G.piece] [SetLike.GradedBracket ℒ H.piece] :
    SetLike.GradedBracket ℒ (G.tensorProduct H).piece where
  bracket_mem := by
    intro i j gi hj hgi hhj
    change hj ∈ ((G.tensorProduct H).piece (i + j)).comap (LieModule.toEnd R L (M ⊗[R] N) gi)
    refine TauCeti.InternalGrading.tensorProduct_piece_le G H (fun p x hx y hy ↦ ?_) hhj
    rw [Submodule.mem_comap, LieModule.toEnd_apply_apply, lie_tmul_right]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 : i + j = (i + p) + (j - p) := by ring
      rw [h1]
      exact TauCeti.InternalGrading.tmul_mem_tensorProduct G H
        (SetLike.GradedBracket.bracket_mem hgi hx) hy
    · have h2 : i + j = p + (i + (j - p)) := by ring
      rw [h2]
      exact TauCeti.InternalGrading.tmul_mem_tensorProduct G H
        hx (SetLike.GradedBracket.bracket_mem hgi hy)

/-- Typeclass instance equipping the total-degree tensor-product grading `G.tensorProduct H` with
its graded Lie bracket structure. -/
instance instGradedBracketTensorProduct (ℒ : ℤ → Submodule R L)
    (G : TauCeti.InternalGrading R M ℤ) (H : TauCeti.InternalGrading R N ℤ)
    [SetLike.GradedBracket ℒ G.piece] [SetLike.GradedBracket ℒ H.piece] :
    SetLike.GradedBracket ℒ (G.tensorProduct H).piece :=
  gradedBracket_tensorProduct ℒ G H

end Graded

end TensorProduct.LieModule

/-! ### 2. Homogeneous Lie derivations, projections, and Farnsteiner's theorem -/

namespace LieDerivation

section HomogeneousSubmodule

variable (R L M : Type*) {G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommMonoid G] (ℒ : G → Submodule R L) (ℳ : G → Submodule R M)

/-- The `R`-submodule of `G`-graded Lie derivations `L → M` of homogeneous degree `g : G`, namely
derivations `D` sending `ℒ i` into `ℳ (i + g)` for all `i : G`. -/
def homogeneousSubmodule (g : G) : Submodule R (LieDerivation R L M) where
  carrier := { D | TauCeti.LinearMap.IsHomogeneous D.toLinearMap ℒ ℳ g }
  zero_mem' := TauCeti.LinearMap.isHomogeneous_zero ℒ ℳ g
  add_mem' hD hE := hD.add hE
  smul_mem' r _ hD := hD.smul r

variable {R L M ℒ ℳ}

/-- Definitional carrier formula for `homogeneousSubmodule`. -/
theorem homogeneousSubmodule_def (g : G) :
    homogeneousSubmodule R L M ℒ ℳ g =
      { carrier := { D | TauCeti.LinearMap.IsHomogeneous D.toLinearMap ℒ ℳ g }
        zero_mem' := TauCeti.LinearMap.isHomogeneous_zero ℒ ℳ g
        add_mem' := fun hD hE ↦ hD.add hE
        smul_mem' := fun r _ hD ↦ hD.smul r } := (rfl)

@[simp, grind =]
theorem mem_homogeneousSubmodule {g : G} {D : LieDerivation R L M} :
    D ∈ homogeneousSubmodule R L M ℒ ℳ g ↔
      ∀ (i : G) (x : L), x ∈ ℒ i → D x ∈ ℳ (i + g) :=
  TauCeti.LinearMap.isHomogeneous_def

/-- Applying a homogeneous derivation of degree `g` to an element of degree `i` yields an element
of degree `i + g`. -/
theorem map_mem_of_mem_homogeneousSubmodule {g i : G} {D : LieDerivation R L M}
    (hD : D ∈ homogeneousSubmodule R L M ℒ ℳ g) {x : L} (hx : x ∈ ℒ i) :
    D x ∈ ℳ (i + g) :=
  TauCeti.LinearMap.IsHomogeneous.map_mem hD hx

private theorem toEnd_isHomogeneous [SetLike.GradedBracket ℒ ℳ]
    {i : G} {a : L} (ha : a ∈ ℒ i) :
    TauCeti.LinearMap.IsHomogeneous (LieModule.toEnd R L M a) ℳ ℳ i :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hm ↦ by
    rw [LieModule.toEnd_apply_apply, add_comm]
    exact SetLike.GradedBracket.bracket_mem ha hm

end HomogeneousSubmodule

section GradedProj

variable {G R L M : Type*} [DecidableEq G] [AddCommGroup G]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (ℒ : G → Submodule R L) (ℳ : G → Submodule R M)

private theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → LieDerivation R L M)
    (x : L) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  have h := congrFun (map_sum (coeFnAddMonoidHom (R := R) (L := L) (M := M)) f s) x
  simpa only [coeFnAddMonoidHom_apply, Finset.sum_apply] using h

private theorem toEnd_decompose [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℳ]
    {i : G} {a : L} (ha : a ∈ ℒ i) (k : G) (m : M) :
    (DirectSum.decompose ℳ ⁅a, m⁆ (k + i) : M) = ⁅a, (DirectSum.decompose ℳ m k : M)⁆ :=
  (DirectSum.map_decompose_shift ℳ ℳ (LieModule.toEnd R L M a).toAddMonoidHom (· + i)
    (add_left_injective i) (fun _ _ hm ↦ (toEnd_isHomogeneous (ℳ := ℳ) ha).map_mem hm) k m).symm

private noncomputable def homogeneousProjFun [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] (D : LieDerivation R L M) (g : G) : L →ₗ[R] M :=
  DirectSum.coeLinearMap ℳ ∘ₗ
    DirectSum.toModule R G (⨁ k : G, ℳ k) (fun i ↦
      DirectSum.lof R G (fun k ↦ ℳ k) (i + g) ∘ₗ
        DirectSum.component R G (fun k ↦ ℳ k) (i + g) ∘ₗ
        (DirectSum.decomposeLinearEquiv ℳ).toLinearMap ∘ₗ
        D.toLinearMap ∘ₗ (ℒ i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℒ).toLinearMap

private theorem homogeneousProjFun_apply_of_mem [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] (D : LieDerivation R L M) (g i : G) {x : L} (hx : x ∈ ℒ i) :
    homogeneousProjFun ℒ ℳ D g x = (DirectSum.decompose ℳ (D x) (i + g) : M) := by
  simp only [homogeneousProjFun, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hx,
    ← DirectSum.lof_eq_of R G (fun k ↦ ℒ k), DirectSum.toModule_lof, Submodule.coe_subtype,
    coeFn_coe, DirectSum.coeLinearMap_lof]
  rfl

private theorem homogeneousProjFun_leibniz [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (D : LieDerivation R L M) (g : G) (x y : L) :
    homogeneousProjFun ℒ ℳ D g ⁅x, y⁆ =
      ⁅x, homogeneousProjFun ℒ ℳ D g y⁆ - ⁅y, homogeneousProjFun ℒ ℳ D g x⁆ := by
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [add_lie, lie_add, map_add, h₁, h₂]
    abel
  | @homogeneous i x =>
    induction y using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [lie_add, add_lie, map_add, h₁, h₂]
      abel
    | @homogeneous j y =>
      have hx : (x : L) ∈ ℒ i := x.2
      have hy : (y : L) ∈ ℒ j := y.2
      have hxy : ⁅(x : L), (y : L)⁆ ∈ ℒ (i + j) := by
        simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hx hy
      rw [homogeneousProjFun_apply_of_mem ℒ ℳ D g (i + j) hxy,
        homogeneousProjFun_apply_of_mem ℒ ℳ D g j hy,
        homogeneousProjFun_apply_of_mem ℒ ℳ D g i hx,
        D.apply_lie_eq_sub, DirectSum.decompose_sub, DFinsupp.coe_sub, Pi.sub_apply,
        Submodule.coe_sub]
      have h1 : (DirectSum.decompose ℳ ⁅(x : L), D (y : L)⁆ ((j + g) + i) : M) =
          ⁅(x : L), (DirectSum.decompose ℳ (D (y : L)) (j + g) : M)⁆ :=
        toEnd_decompose ℒ ℳ hx (j + g) (D (y : L))
      have h2 : (DirectSum.decompose ℳ ⁅(y : L), D (x : L)⁆ ((i + g) + j) : M) =
          ⁅(y : L), (DirectSum.decompose ℳ (D (x : L)) (i + g) : M)⁆ :=
        toEnd_decompose ℒ ℳ hy (i + g) (D (x : L))
      have hi1 : i + j + g = (j + g) + i := by abel
      have hi2 : i + j + g = (i + g) + j := by abel
      rw [hi1, h1, ← hi1, hi2, h2]

variable (R L M)

/-- The homogeneous degree-`g` projection `D ↦ D_g` on Lie derivations `L → M`, sending `x ∈ ℒ i`
to the degree-`(i + g)` component of `D x`. -/
noncomputable def homogeneousProj [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ] (g : G) :
    LieDerivation R L M →ₗ[R] LieDerivation R L M where
  toFun D :=
    { toLinearMap := homogeneousProjFun ℒ ℳ D g
      leibniz' := homogeneousProjFun_leibniz ℒ ℳ D g }
  map_add' D₁ D₂ := by
    refine LieDerivation.ext fun x ↦ ?_
    induction x using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | @homogeneous i x =>
      change homogeneousProjFun ℒ ℳ (D₁ + D₂) g (x : L) =
        homogeneousProjFun ℒ ℳ D₁ g (x : L) + homogeneousProjFun ℒ ℳ D₂ g (x : L)
      simp only [homogeneousProjFun_apply_of_mem ℒ ℳ _ g i x.2, add_apply, DirectSum.decompose_add,
        DirectSum.add_apply, Submodule.coe_add]
  map_smul' r D := by
    refine LieDerivation.ext fun x ↦ ?_
    induction x using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | @homogeneous i x =>
      change homogeneousProjFun ℒ ℳ (r • D) g (x : L) = r • homogeneousProjFun ℒ ℳ D g (x : L)
      simp only [homogeneousProjFun_apply_of_mem ℒ ℳ _ g i x.2, smul_apply,
        DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]

variable {R L M ℒ ℳ}

/-- On a homogeneous element `x ∈ ℒ i`, `homogeneousProj R L M ℒ ℳ g D x` is the degree-`(i + g)`
component of `D x`. -/
theorem homogeneousProj_apply_of_mem [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (D : LieDerivation R L M) (g i : G) {x : L} (hx : x ∈ ℒ i) :
    homogeneousProj R L M ℒ ℳ g D x = (DirectSum.decompose ℳ (D x) (i + g) : M) :=
  homogeneousProjFun_apply_of_mem ℒ ℳ D g i hx

/-- Each homogeneous projection `homogeneousProj R L M ℒ ℳ g D` lies in `homogeneousSubmodule` of
degree `g`. -/
theorem homogeneousProj_mem_homogeneousSubmodule [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (D : LieDerivation R L M) (g : G) :
    homogeneousProj R L M ℒ ℳ g D ∈ homogeneousSubmodule R L M ℒ ℳ g := by
  rw [mem_homogeneousSubmodule]
  intro i x hx
  rw [homogeneousProj_apply_of_mem D g i hx]
  exact (DirectSum.decompose ℳ (D x) (i + g)).2

/-- On a derivation that is already homogeneous of degree `g`, the degree-`h` projection equals
`D` if `h = g` and `0` otherwise. -/
theorem homogeneousProj_of_mem [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    {D : LieDerivation R L M} {g : G} (hD : D ∈ homogeneousSubmodule R L M ℒ ℳ g) (h : G) :
    homogeneousProj R L M ℒ ℳ h D = if h = g then D else 0 := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | @homogeneous i x =>
    rw [homogeneousProj_apply_of_mem D h i x.2]
    have hDx : D (x : L) ∈ ℳ (i + g) := map_mem_of_mem_homogeneousSubmodule hD x.2
    by_cases hhg : h = g
    · subst hhg
      simp only [↓reduceIte, DirectSum.decompose_of_mem_same ℳ hDx]
    · simp only [hhg, ↓reduceIte, zero_apply]
      exact DirectSum.decompose_of_mem_ne ℳ hDx fun heq ↦ hhg (add_left_cancel heq).symm

/-- Each homogeneous projection `homogeneousProj R L M ℒ ℳ g` is idempotent. -/
@[simp]
theorem homogeneousProj_idem [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (D : LieDerivation R L M) (g : G) :
    homogeneousProj R L M ℒ ℳ g (homogeneousProj R L M ℒ ℳ g D) =
      homogeneousProj R L M ℒ ℳ g D := by
  simpa only [↓reduceIte] using
    homogeneousProj_of_mem (homogeneousProj_mem_homogeneousSubmodule D g) g

omit [AddCommGroup G] in
/-- Two Lie derivations out of a `G`-graded Lie algebra agree whenever they agree on every
homogeneous piece `ℒ i`. -/
theorem ext_of_mem_piece [DirectSum.Decomposition ℒ] {D₁ D₂ : LieDerivation R L M}
    (h : ∀ (i : G) (x : L), x ∈ ℒ i → D₁ x = D₂ x) : D₁ = D₂ := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add x₁ x₂ hx hy => simp only [map_add, hx, hy]
  | @homogeneous i x => exact h i x x.2

/-- **Injectivity of the direct sum of homogeneous derivation pieces** (valid without any finite
generation hypothesis): if a finite sum of homogeneous derivations vanishes, each summand is `0`. -/
theorem directSum_coeLinearMap_homogeneousSubmodule_injective [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] :
    Function.Injective (DirectSum.coeLinearMap (homogeneousSubmodule R L M ℒ ℳ)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro d hd
  refine DFinsupp.ext fun g ↦ Subtype.ext ?_
  refine ext_of_mem_piece (ℒ := ℒ) fun i x hx ↦ ?_
  have hsum : (∑ h ∈ d.support, (d h : LieDerivation R L M)) = 0 := by
    calc ∑ h ∈ d.support, (d h : LieDerivation R L M)
        = ∑ h ∈ d.support,
            DirectSum.coeLinearMap (homogeneousSubmodule R L M ℒ ℳ)
              (DirectSum.of (fun k ↦ homogeneousSubmodule R L M ℒ ℳ k) h (d h)) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [DirectSum.coeLinearMap_of]
      _ = DirectSum.coeLinearMap (homogeneousSubmodule R L M ℒ ℳ)
            (∑ h ∈ d.support,
              DirectSum.of (fun k ↦ homogeneousSubmodule R L M ℒ ℳ k) h (d h)) :=
          (map_sum _ _ _).symm
      _ = DirectSum.coeLinearMap (homogeneousSubmodule R L M ℒ ℳ) d := by
          rw [DirectSum.sum_support_of]
      _ = 0 := hd
  have hsum_x : (∑ h ∈ d.support, (d h : LieDerivation R L M) x) = 0 := by
    rw [← finset_sum_apply, hsum, zero_apply]
  have hcomp :
      (∑ h ∈ d.support,
        (DirectSum.decompose ℳ ((d h : LieDerivation R L M) x) (i + g) : M)) = 0 := by
    calc (∑ h ∈ d.support,
            (DirectSum.decompose ℳ ((d h : LieDerivation R L M) x) (i + g) : M))
        = (DirectSum.decompose ℳ
            (∑ h ∈ d.support, (d h : LieDerivation R L M) x) (i + g) : M) := by
            rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
      _ = (DirectSum.decompose ℳ (0 : M) (i + g) : M) := by rw [hsum_x]
      _ = 0 := by simp
  rw [DirectSum.zero_apply, ZeroMemClass.coe_zero, zero_apply, ← hcomp]
  by_cases hg : g ∈ d.support
  · rw [Finset.sum_eq_single g (fun h _ hhg ↦ ?_) fun hng ↦ (hng hg).elim]
    · exact (DirectSum.decompose_of_mem_same ℳ
        (map_mem_of_mem_homogeneousSubmodule (d g).2 hx)).symm
    · exact DirectSum.decompose_of_mem_ne ℳ
        (map_mem_of_mem_homogeneousSubmodule (d h).2 hx)
        fun heq ↦ hhg (add_left_cancel heq)
  · have hdg : d g = 0 := DFinsupp.notMem_support_iff.mp hg
    rw [hdg, ZeroMemClass.coe_zero, zero_apply]
    symm
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hhg : h ≠ g := by rintro rfl; exact hg hh
    exact DirectSum.decompose_of_mem_ne ℳ
      (map_mem_of_mem_homogeneousSubmodule (d h).2 hx)
      fun heq ↦ hhg (add_left_cancel heq)

section Farnsteiner

variable (ℒ ℳ)

private noncomputable def projSupportFinset [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] (S : Finset L) (D : LieDerivation R L M) : Finset G := by
  classical
  exact S.biUnion fun s ↦
    (DirectSum.decompose ℒ s).support.biUnion fun i ↦
      (DirectSum.decompose ℳ (D (DirectSum.decompose ℒ s i : L))).support.image (· - i)

private theorem homogeneousProj_eq_zero_of_notMem [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    {S : Finset L} (hS : LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    (D : LieDerivation R L M) {g : G} (hg : g ∉ projSupportFinset ℒ ℳ S D) :
    homogeneousProj R L M ℒ ℳ g D = 0 := by
  classical
  refine LieDerivation.ext_of_lieSpan_eq_top (S : Set L) hS fun s hs ↦ ?_
  rw [zero_apply]
  have hs_sum : ∑ i ∈ (DirectSum.decompose ℒ s).support, (DirectSum.decompose ℒ s i : L) = s :=
    DirectSum.sum_support_decompose ℒ s
  rw [← hs_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [homogeneousProj_apply_of_mem D g i (DirectSum.decompose ℒ s i).2]
  have hnot : i + g ∉ (DirectSum.decompose ℳ (D (DirectSum.decompose ℒ s i : L))).support := by
    intro hmem
    apply hg
    rw [projSupportFinset]
    refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr ⟨i, hi,
      Finset.mem_image.mpr ⟨i + g, hmem, by abel⟩⟩⟩
  rw [DFinsupp.notMem_support_iff.mp hnot, Submodule.coe_zero]

/-- **Farnsteiner's homogeneous support finiteness theorem**: if `L` is finitely generated over `R`
by a finite subset `S`, then any Lie derivation `D : LieDerivation R L M` has only finitely many
nonzero homogeneous projections `homogeneousProj R L M ℒ ℳ g D`. -/
theorem finite_support_homogeneousProj [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (hfg : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤) (D : LieDerivation R L M) :
    { g : G | homogeneousProj R L M ℒ ℳ g D ≠ 0 }.Finite := by
  obtain ⟨S, hS⟩ := hfg
  refine (projSupportFinset ℒ ℳ S D).finite_toSet.subset fun g hg ↦ ?_
  by_contra hnot
  exact hg (homogeneousProj_eq_zero_of_notMem ℒ ℳ hS D hnot)

/-- **Homogeneous decomposition formula**: any `D : LieDerivation R L M` equals the sum of its
homogeneous projections over any finite set `T : Finset G` containing `{ g | D_g ≠ 0 }`. -/
theorem sum_homogeneousProj_eq [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (D : LieDerivation R L M) {T : Finset G}
    (hT : ∀ g : G, homogeneousProj R L M ℒ ℳ g D ≠ 0 → g ∈ T) :
    (∑ g ∈ T, homogeneousProj R L M ℒ ℳ g D) = D := by
  classical
  refine ext_of_mem_piece (ℒ := ℒ) fun i x hx ↦ ?_
  rw [finset_sum_apply]
  simp_rw [homogeneousProj_apply_of_mem D _ i hx]
  rw [← Finset.sum_image (f := fun k ↦ (DirectSum.decompose ℳ (D x) k : M))
    (g := fun g ↦ i + g) fun _ _ _ _ h ↦ add_left_cancel h]
  have hsub : (DirectSum.decompose ℳ (D x)).support ⊆ T.image (fun g ↦ i + g) := by
    intro k hk
    refine Finset.mem_image.mpr ⟨k - i, ?_, by abel⟩
    by_contra hmem
    have hzero : homogeneousProj R L M ℒ ℳ (k - i) D = 0 := by
      by_contra hne
      exact hmem (hT _ hne)
    have hDx : (DirectSum.decompose ℳ (D x) k : M) = 0 := by
      have hcomp := DFunLike.congr_fun hzero x
      rw [homogeneousProj_apply_of_mem D (k - i) i hx, show i + (k - i) = k by abel,
        zero_apply] at hcomp
      exact hcomp
    exact absurd (Submodule.coe_eq_zero.mp hDx) (DFinsupp.mem_support_iff.mp hk)
  rw [← Finset.sum_subset hsub fun k _ hk ↦ ?_]
  · exact DirectSum.sum_support_decompose ℳ (D x)
  · rw [DFinsupp.notMem_support_iff.mp hk, Submodule.coe_zero]

/-- Variant of `sum_homogeneousProj_eq` summed over `(finite_support_homogeneousProj ...).toFinset`.
-/
theorem homogeneousProj_sum_eq [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (hfg : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤) (D : LieDerivation R L M) :
    ∑ g ∈ (finite_support_homogeneousProj ℒ ℳ hfg D).toFinset,
      homogeneousProj R L M ℒ ℳ g D = D :=
  sum_homogeneousProj_eq ℒ ℳ D fun _ hg ↦
    (finite_support_homogeneousProj ℒ ℳ hfg D).mem_toFinset.mpr hg

/-- **Farnsteiner's grading theorem**: if `L` is finitely generated over `R` as a Lie algebra, then
`LieDerivation R L M` is internally `G`-graded by its homogeneous derivation submodules
`LieDerivation.homogeneousSubmodule R L M ℒ ℳ`. -/
theorem homogeneousSubmodule_isInternal [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (hfg : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤) :
    DirectSum.IsInternal (homogeneousSubmodule R L M ℒ ℳ) := by
  refine ⟨directSum_coeLinearMap_homogeneousSubmodule_injective (ℒ := ℒ) (ℳ := ℳ), fun D ↦ ?_⟩
  let hfin := finite_support_homogeneousProj ℒ ℳ hfg D
  refine ⟨∑ g ∈ hfin.toFinset,
    DirectSum.lof R G (fun k ↦ homogeneousSubmodule R L M ℒ ℳ k) g
      ⟨homogeneousProj R L M ℒ ℳ g D, homogeneousProj_mem_homogeneousSubmodule D g⟩, ?_⟩
  change DirectSum.coeLinearMap (homogeneousSubmodule R L M ℒ ℳ) _ = D
  simp only [map_sum, DirectSum.coeLinearMap_lof]
  exact homogeneousProj_sum_eq ℒ ℳ hfg D

end Farnsteiner

end GradedProj

section Euler

open TauCeti.LieModule.Cohomology

variable {G R L M : Type*} [DecidableEq G] [AddCommGroup G]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (ℒ : G → Submodule R L) (ℳ : G → Submodule R M)

/-- **Euler scaling identity for homogeneous derivations**: if an element `e : L` acts semisimply
by `φ i` on `ℒ i` and `φ k` on `ℳ k` for an additive homomorphism `φ : G →+ R`, then any
homogeneous derivation `D` of degree `g` satisfies `(φ g) • D x = ⁅x, D e⁆` for all `x ∈ L`. -/
theorem euler_smul_eq_bracket [DirectSum.Decomposition ℒ]
    (e : L) (φ : G →+ R)
    (heL : ∀ (i : G) (x : L), x ∈ ℒ i → ⁅e, x⁆ = φ i • x)
    (heM : ∀ (k : G) (m : M), m ∈ ℳ k → ⁅e, m⁆ = φ k • m)
    {g : G} {D : LieDerivation R L M} (hD : D ∈ homogeneousSubmodule R L M ℒ ℳ g) (x : L) :
    φ g • D x = ⁅x, D e⁆ := by
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, smul_add, add_lie, h₁, h₂]
  | @homogeneous i x =>
    have hx : (x : L) ∈ ℒ i := x.2
    have hDx : D (x : L) ∈ ℳ (i + g) := map_mem_of_mem_homogeneousSubmodule hD hx
    have h1 : D ⁅e, (x : L)⁆ = φ i • D (x : L) := by rw [heL i (x : L) hx, map_smul]
    have h2 : D ⁅e, (x : L)⁆ = (φ i + φ g) • D (x : L) - ⁅(x : L), D e⁆ := by
      rw [D.apply_lie_eq_sub, heM (i + g) (D (x : L)) hDx, map_add]
    have h3 : (φ i + φ g) • D (x : L) - ⁅(x : L), D e⁆ = φ i • D (x : L) := h2.symm.trans h1
    rw [add_smul, sub_eq_iff_eq_add] at h3
    have h4 : φ g • D (x : L) = ⁅(x : L), D e⁆ := by
      have := congrArg (fun v : M ↦ v - φ i • D (x : L)) h3
      simpa only [add_sub_cancel_left] using this
    exact h4

/-- If `φ g` is invertible in `R`, every homogeneous derivation `D` of degree `g` is inner with
explicit potential `⅟(φ g) • D e`. -/
theorem equivOneCocycle_euler_eq_d₀₁Cocycle [DirectSum.Decomposition ℒ]
    (e : L) (φ : G →+ R)
    (heL : ∀ (i : G) (x : L), x ∈ ℒ i → ⁅e, x⁆ = φ i • x)
    (heM : ∀ (k : G) (m : M), m ∈ ℳ k → ⁅e, m⁆ = φ k • m)
    {g : G} [Invertible (φ g)]
    {D : LieDerivation R L M} (hD : D ∈ homogeneousSubmodule R L M ℒ ℳ g) :
    equivOneCocycle R L M D = d₀₁Cocycle R L M (⅟(φ g) • D e) := by
  apply Subtype.ext
  ext x
  rw [coe_equivOneCocycle_apply, d₀₁Cocycle_coe, d₀₁_apply, lie_smul]
  rw [← euler_smul_eq_bracket ℒ ℳ e φ heL heM hD x, smul_smul, invOf_mul_self, one_smul]

/-- **Euler reduction to degree zero (explicit projection)**: if `L` is finitely generated over `R`
and an Euler element `e ∈ L` acts via `φ : G →+ R` with `IsUnit (φ g)` for all `g ≠ 0`, then
every derivation `D : LieDerivation R L M` differs from its degree-zero homogeneous projection
`homogeneousProj R L M ℒ ℳ 0 D` by an inner derivation `x ↦ ⁅x, m⁆`. -/
theorem exists_eq_homogeneousProj_zero_add_bracket [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (hfg : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    (e : L) (φ : G →+ R)
    (heL : ∀ (i : G) (x : L), x ∈ ℒ i → ⁅e, x⁆ = φ i • x)
    (heM : ∀ (k : G) (m : M), m ∈ ℳ k → ⁅e, m⁆ = φ k • m)
    (hφ : ∀ g : G, g ≠ 0 → IsUnit (φ g)) (D : LieDerivation R L M) :
    ∃ m : M, ∀ x : L, D x = homogeneousProj R L M ℒ ℳ 0 D x + ⁅x, m⁆ := by
  let T : Finset G := (finite_support_homogeneousProj ℒ ℳ hfg D).toFinset
  let T' : Finset G := T.erase 0
  have hDsum : D = homogeneousProj R L M ℒ ℳ 0 D +
      ∑ g ∈ T', homogeneousProj R L M ℒ ℳ g D := by
    have hsum : (∑ g ∈ insert 0 T', homogeneousProj R L M ℒ ℳ g D) = D := by
      refine sum_homogeneousProj_eq ℒ ℳ D fun g hg ↦ ?_
      have hgT : g ∈ T := (finite_support_homogeneousProj ℒ ℳ hfg D).mem_toFinset.mpr hg
      by_cases hg0 : g = 0
      · subst hg0; exact Finset.mem_insert_self 0 T'
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hg0, hgT⟩)
    exact hsum.symm.trans (Finset.sum_insert (Finset.notMem_erase 0 T))
  let m : M := ∑ g ∈ T'.attach,
    (((hφ g.1 (Finset.ne_of_mem_erase g.2)).unit⁻¹ : Rˣ) : R) •
      homogeneousProj R L M ℒ ℳ g.1 D e
  refine ⟨m, fun x ↦ ?_⟩
  have hDx : D x = homogeneousProj R L M ℒ ℳ 0 D x +
      ∑ g ∈ T', homogeneousProj R L M ℒ ℳ g D x := by
    have hx := DFunLike.congr_fun hDsum x
    rwa [add_apply, finset_sum_apply] at hx
  rw [hDx]
  congr 1
  have hbr : ⁅x, m⁆ = ∑ g ∈ T'.attach,
      ⁅x, (((hφ g.1 (Finset.ne_of_mem_erase g.2)).unit⁻¹ : Rˣ) : R) •
        homogeneousProj R L M ℒ ℳ g.1 D e⁆ := by
    simpa only [LieModule.toEnd_apply_apply] using
      map_sum (LieModule.toEnd R L M x) (fun g : { g // g ∈ T' } ↦
        (((hφ g.1 (Finset.ne_of_mem_erase g.2)).unit⁻¹ : Rˣ) : R) •
          homogeneousProj R L M ℒ ℳ g.1 D e) T'.attach
  rw [hbr]
  have hterm : ∀ g : { g // g ∈ T' },
      ⁅x, (((hφ g.1 (Finset.ne_of_mem_erase g.2)).unit⁻¹ : Rˣ) : R) •
        homogeneousProj R L M ℒ ℳ g.1 D e⁆ = homogeneousProj R L M ℒ ℳ g.1 D x := by
    intro g
    have hg0 : g.1 ≠ 0 := Finset.ne_of_mem_erase g.2
    rw [lie_smul, ← euler_smul_eq_bracket ℒ ℳ e φ heL heM
      (homogeneousProj_mem_homogeneousSubmodule D g.1) x, smul_smul]
    have hinv : (((hφ g.1 hg0).unit⁻¹ : Rˣ) : R) * φ g.1 = 1 := by
      simpa only [Units.val_mul, Units.val_one, IsUnit.unit_spec] using
        congrArg Units.val (inv_mul_cancel (hφ g.1 hg0).unit)
    rw [hinv, one_smul]
  simp_rw [hterm]
  exact (Finset.sum_attach T' fun g ↦ homogeneousProj R L M ℒ ℳ g D x).symm

/-- **Euler reduction to degree zero**: if `L` is finitely generated over `R` and an Euler element
`e ∈ L` acts via `φ : G →+ R` with `IsUnit (φ g)` for all `g ≠ 0`, then every derivation
`D : LieDerivation R L M` is the sum of a degree-zero homogeneous derivation (specifically
`homogeneousProj R L M ℒ ℳ 0 D`) and an inner derivation `x ↦ ⁅x, m⁆`. -/
theorem exists_degZero_add_inner_of_euler [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (hfg : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    (e : L) (φ : G →+ R)
    (heL : ∀ (i : G) (x : L), x ∈ ℒ i → ⁅e, x⁆ = φ i • x)
    (heM : ∀ (k : G) (m : M), m ∈ ℳ k → ⁅e, m⁆ = φ k • m)
    (hφ : ∀ g : G, g ≠ 0 → IsUnit (φ g)) (D : LieDerivation R L M) :
    ∃ (D₀ : LieDerivation R L M) (m : M),
      D₀ ∈ homogeneousSubmodule R L M ℒ ℳ 0 ∧ ∀ x : L, D x = D₀ x + ⁅x, m⁆ := by
  obtain ⟨m, hm⟩ := exists_eq_homogeneousProj_zero_add_bracket ℒ ℳ hfg e φ heL heM hφ D
  exact ⟨homogeneousProj R L M ℒ ℳ 0 D, m, homogeneousProj_mem_homogeneousSubmodule D 0, hm⟩

/-- **Degree-zero surjectivity onto first cohomology**: under the hypotheses of
`exists_degZero_add_inner_of_euler`, every class in `firstCohomology R L M` is represented by a
degree-zero homogeneous Lie derivation. -/
theorem firstCohomologyMk_degZero_surjective [DirectSum.Decomposition ℒ]
    [DirectSum.Decomposition ℳ] [SetLike.GradedBracket ℒ ℒ] [SetLike.GradedBracket ℒ ℳ]
    (hfg : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    (e : L) (φ : G →+ R)
    (heL : ∀ (i : G) (x : L), x ∈ ℒ i → ⁅e, x⁆ = φ i • x)
    (heM : ∀ (k : G) (m : M), m ∈ ℳ k → ⁅e, m⁆ = φ k • m)
    (hφ : ∀ g : G, g ≠ 0 → IsUnit (φ g)) (c : firstCohomology R L M) :
    ∃ D₀ : LieDerivation R L M,
      D₀ ∈ homogeneousSubmodule R L M ℒ ℳ 0 ∧
        firstCohomologyMk R L M (equivOneCocycle R L M D₀) = c := by
  obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective R L M c
  obtain ⟨D₀, m, hD₀, hEq⟩ := exists_degZero_add_inner_of_euler ℒ ℳ hfg e φ heL heM hφ
    ((equivOneCocycle R L M).symm f)
  refine ⟨D₀, hD₀, ((firstCohomologyMk_eq_iff R L M f (equivOneCocycle R L M D₀)).mpr
    ⟨m, Subtype.ext <| LinearMap.ext fun x ↦ ?_⟩).symm⟩
  rw [d₀₁Cocycle_coe, d₀₁_apply, Submodule.coe_sub, LinearMap.sub_apply, coe_equivOneCocycle_apply,
    ← equivOneCocycle_symm_apply R L M f x, hEq x, add_sub_cancel_left]

end Euler

section Witnesses

open TauCeti.LieAlgebra TauCeti.LieModule.Cohomology

/-- Canonical `ℤ`-grading of `AffineLine R` placing `dilation R` in degree `0` and
`translation R` in degree `1`. -/
def affineLineGrading (R : Type*) [CommRing R] : ℤ → Submodule R (AffineLine R)
  | 0 => Submodule.span R {AffineLine.dilation R}
  | 1 => Submodule.span R {AffineLine.translation R}
  | _ => ⊥

@[simp, grind =]
theorem affineLineGrading_zero (R : Type*) [CommRing R] :
    affineLineGrading R 0 = Submodule.span R {AffineLine.dilation R} := (rfl)

@[simp, grind =]
theorem affineLineGrading_one (R : Type*) [CommRing R] :
    affineLineGrading R 1 = Submodule.span R {AffineLine.translation R} := (rfl)

/-- Off degrees `0` and `1`, the canonical `ℤ`-grading of `AffineLine R` is `⊥`. -/
theorem affineLineGrading_of_ne (R : Type*) [CommRing R] {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    affineLineGrading R i = ⊥ := by
  cases i with
  | ofNat n =>
    match n with
    | 0 => exact absurd rfl h0
    | 1 => exact absurd rfl h1
    | _ + 2 => rfl
  | negSucc _ => rfl

/-- Witness on `AffineLine R`: for any `[Nontrivial R]`, `AffineLine R` is nonzero, finitely
generated (`lieSpan`), and satisfies the Euler eigenspace relation with `e = dilation R` and
`φ = Int.castAddMonoidHom R`. -/
theorem affineLine_euler_witness (R : Type*) [CommRing R] [Nontrivial R] :
    (AffineLine.translation R ≠ 0) ∧
      LieSubalgebra.lieSpan R (AffineLine R)
        ({AffineLine.dilation R, AffineLine.translation R} : Set (AffineLine R)) = ⊤ ∧
      (∀ (i : ℤ) (x : AffineLine R), x ∈ affineLineGrading R i →
        ⁅AffineLine.dilation R, x⁆ = (i : R) • x) := by
  refine ⟨AffineLine.translation_ne_zero R, eq_top_iff.mpr fun u _ ↦ ?_, ?_⟩
  · have hu : u = u.1 • AffineLine.dilation R + u.2 • AffineLine.translation R := by
      ext <;> simp
    rw [hu]
    exact add_mem
      (LieSubalgebra.smul_mem _ u.1 (LieSubalgebra.subset_lieSpan (by simp)))
      (LieSubalgebra.smul_mem _ u.2 (LieSubalgebra.subset_lieSpan (by simp)))
  · intro i x hx
    by_cases h0 : i = 0
    · subst h0
      rw [affineLineGrading_zero] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp [lie_smul]
    · by_cases h1 : i = 1
      · subst h1
        rw [affineLineGrading_one] at hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simp [lie_smul, AffineLine.lie_dilation_translation]
      · rw [affineLineGrading_of_ne R h0 h1] at hx
        rw [(Submodule.mem_bot R).mp hx, lie_zero, smul_zero]

end Witnesses

end LieDerivation
