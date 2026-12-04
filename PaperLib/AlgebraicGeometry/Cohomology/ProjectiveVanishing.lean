module

public import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import Mathlib.RingTheory.Noetherian.Basic
import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Projective Cohomology Finiteness and Positive Serre Vanishing (under standard Lean axioms)

This module proves, completely under standard Lean axioms (without relying on any megatheorem
axiom):

1. **Twisting-sheaf surjections on projective space**: every quasi-coherent `𝒪_P`-module of finite
   type on `P = Proj (Sym_R M)` (where `M` is a free `R`-module of finite rank) admits an
   epimorphism `⨁_{Fin r} 𝒪(-a) ⟶ F` for some `a, r : ℕ`.
2. **Projective cohomology finiteness**: for a Noetherian commutative ring `R`, a scheme `X`
   projective over `R`, and a coherent `𝒪_X`-module `F`, every cohomology group `H^q(X, F)` is a
   finitely generated `R`-module.
3. **Positive Serre vanishing**: for a Noetherian commutative ring `R`, a scheme `X` projective
   over `R`, a coherent `𝒪_X`-module `F`, and an ample invertible sheaf `L` on `X`, there exists
   `m₀ : ℕ` such that `H^q(X, F ⊗ L^{⊗ m}) = 0` for all `m ≥ m₀` and all `q > 0`.

## Main declarations

All declarations below live in namespace `AlgebraicGeometry.Cohomology.ProjectiveVanishing`
(abbreviated `Cohomology.ProjectiveVanishing.` where full qualification exceeds 100 characters).

* `AlgebraicGeometry.Cohomology.ProjectiveVanishing.subsingleton_cohomology_congr`:
  invariance of cohomology vanishing under `𝒪_X`-module isomorphisms.
* `AlgebraicGeometry.Cohomology.ProjectiveVanishing.moduleFinite_of_exact`:
  extension property of finite generation for exact sequences of modules over a Noetherian ring.
* `AlgebraicGeometry.Cohomology.ProjectiveVanishing.epi_of_surjective_on_affineCover`:
  epimorphism criterion from section surjectivity on an affine open cover into a quasi-coherent
  `𝒪_X`-module.
* `AlgebraicGeometry.Cohomology.ProjectiveVanishing.exists_epi_biproduct_twistingSheaf`:
  twisting-sheaf surjection `(⨁ _ : Fin r, 𝒪(-a)) ⟶ F` for a quasi-coherent finite-type module on
  `Proj (Sym_R M)`.
* `AlgebraicGeometry.Cohomology.ProjectiveVanishing.moduleFinite_cohomology_proj_of_isCoherent`:
  finiteness of `H^q(ℙ, F)` for a coherent module `F` on projective space `ℙ = Proj (Sym_R M)`
  over a Noetherian commutative ring `R`.
* `Cohomology.ProjectiveVanishing.exists_subsingleton_cohomology_proj_tensor_twistingSheaf`:
  positive Serre vanishing on projective space `Proj (Sym_R M)`.
* `AlgebraicGeometry.Cohomology.ProjectiveVanishing.exists_closedImmersion_proj_fin_succ_succ`:
  closed `Spec R`-immersion of any projective `R`-scheme into `ℙ^{n+1}_R`.
* `AlgebraicGeometry.Cohomology.ProjectiveVanishing.moduleFinite_cohomology_of_isProjectiveOver`:
  finiteness of `H^q(X, F)` for a coherent module `F` on any projective scheme `X` over a
  Noetherian commutative ring `R`.
* `Cohomology.ProjectiveVanishing.exists_closedImmersion_proj_pullback_twistingOne`:
  closed `Spec R`-immersion into `ℙ^{n+1}_R` pulling back `𝒪(1)` to a given very ample invertible
  sheaf on a proper `R`-scheme.
* `Cohomology.ProjectiveVanishing.exists_subsingleton_cohomology_tensor_npow_of_isAmple`:
  positive Serre vanishing for coherent modules twisted by natural powers of an ample invertible
  sheaf on a projective scheme over a Noetherian commutative ring.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry MonoidalCategory
  BraidedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Cohomology.ProjectiveVanishing

/-! ### 1. Exactness and Module Finiteness Helpers -/

section LinearHelpers

/-- Isomorphic `𝒪_X`-modules have equivalent vanishing of cohomology in every degree. -/
theorem subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- Over a Noetherian commutative ring `R`, if `A →[f] B →[g] C` is an exact sequence of
`R`-modules with `A` and `C` finitely generated, then `B` is finitely generated. -/
theorem moduleFinite_of_exact {R : Type*} [CommRing R] [IsNoetherianRing R]
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hex : Function.Exact f g)
    [Module.Finite R A] [Module.Finite R C] : Module.Finite R B := by
  have hkerEq : LinearMap.range f = LinearMap.ker g := hex.linearMap_ker_eq.symm
  have : Module.Finite R (LinearMap.ker g) := by
    rw [← hkerEq]
    exact Module.Finite.range f
  have : Module.Finite R (LinearMap.range g) :=
    Module.Finite.of_injective (LinearMap.range g).subtype Subtype.val_injective
  have : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- On a scheme `X`, a morphism `φ : M ⟶ N` into a quasi-coherent `𝒪_X`-module `N` that is
surjective on sections over every member of an affine open cover is an epimorphism in
`X.Modules`. -/
theorem epi_of_surjective_on_affineCover {X : Scheme.{u}} {M N : X.Modules}
    [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hsurj : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  have : Sheaf.IsLocallySurjective
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map φ) := by
    constructor
    intro W s x hx
    have hxtop : x ∈ ⨆ i, U i := by rw [hcov]; trivial
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxtop
    obtain ⟨g, hg_le, hxg⟩ := (hU i).exists_basicOpen_le (V := W ⊓ U i) ⟨x, ⟨hx, hxi⟩⟩ hxi
    have hVU : X.basicOpen g ≤ U i := X.basicOpen_le g
    have hVW : X.basicOpen g ≤ W := hg_le.trans inf_le_left
    obtain ⟨k, y, hy⟩ := N.exists_pow_smul_eq_map (hU i) g rfl hVU
      (N.presheaf.map (homOfLE hVW).op s)
    obtain ⟨z, hz⟩ := hsurj i y
    obtain ⟨ug, hug⟩ := X.toRingedSpace.isUnit_res_basicOpen g
    let ug' : Γ(X, X.basicOpen g)ˣ := ug
    let zV : Γ(M, X.basicOpen g) :=
      ((ug'⁻¹ : Γ(X, X.basicOpen g)ˣ) : Γ(X, X.basicOpen g)) ^ k •
        M.presheaf.map (homOfLE hVU).op z
    refine ⟨X.basicOpen g, homOfLE hVW, ⟨zV, ?_⟩, hxg⟩
    change φ.app (X.basicOpen g) zV = N.presheaf.map (homOfLE hVW).op s
    dsimp only [zV]
    have hnat : φ.app (X.basicOpen g) (M.presheaf.map (homOfLE hVU).op z) =
        N.presheaf.map (homOfLE hVU).op (φ.app (U i) z) :=
      ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hVU).op) z
    rw [φ.app_smul, hnat, hz, ← hy, smul_smul, ← mul_pow]
    have hug' : (ug' : Γ(X, X.basicOpen g)) = X.presheaf.map (homOfLE hVU).op g := hug
    rw [← hug', Units.inv_mul, one_pow, one_smul]
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).epi_of_epi_map
    (Sheaf.epi_of_isLocallySurjective _)

end LinearHelpers

/-! ### 2. Twisting-Sheaf Surjection on Projective Space -/

section ProjectiveSpaceSurjection

variable {R M κ : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
  (b : Module.Basis κ R M)

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-- The `i`-th homogeneous coordinate `X_i = ι(b_i) ∈ Sym_R(M)_1`. -/
private def coord (i : κ) : _root_.SymmetricAlgebra R M :=
  _root_.SymmetricAlgebra.ι R M (b i)

private lemma coord_mem (i : κ) : coord b i ∈ 𝒜 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b i)

/-- The `i`-th standard affine open chart `D_+(X_i)` of `Proj (Sym_R M)`. -/
private abbrev chart (i : κ) : (Proj 𝒜).Opens :=
  Proj.basicOpen 𝒜 (coord b i)

private lemma isAffineOpen_chart (i : κ) : IsAffineOpen (chart b i) :=
  Proj.isAffineOpen_basicOpen 𝒜 (coord b i) (coord_mem b i) one_pos

private lemma iSup_chart_eq_top : ⨆ i, chart b i = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq

private lemma isAffineOpen_chart_inf (i j : κ) : IsAffineOpen (chart b i ⊓ chart b j) := by
  have heq : chart b i ⊓ chart b j = Proj.basicOpen 𝒜 (coord b i * coord b j) :=
    (Proj.basicOpen_mul 𝒜 (coord b i) (coord b j)).symm
  rw [heq]
  exact Proj.isAffineOpen_basicOpen 𝒜 (coord b i * coord b j)
    (by simpa using SetLike.mul_mem_graded (coord_mem b i) (coord_mem b j)) (by omega)

/-- The coordinate ratio `X_i / X_j ∈ Γ(Proj 𝒜, D_+(X_j))`. -/
private def ratio (i j : κ) : Γ(Proj 𝒜, chart b j) :=
  Proj.awayToSection 𝒜 (coord b j)
    (HomogeneousLocalization.Away.mk 𝒜 (coord_mem b j) 1 (coord b i)
      (by simpa only [smul_eq_mul, mul_one] using coord_mem b i))

private lemma basicOpen_ratio (i j : κ) :
    (Proj 𝒜).basicOpen (ratio b i j) = chart b j ⊓ chart b i := by
  dsimp only [ratio]
  rw [Proj.basicOpen_awayToSection_mk (coord_mem b j) 1 (coord b i) _, Proj.basicOpen_mul]

private lemma val_ratio_apply (i j : κ) (x : chart b j) :
    ((ratio b i j).1 x).val =
      Localization.mk (coord b i) ⟨coord b j ^ 1, fun h ↦ by
        have hx : coord b j ∉ x.1.asHomogeneousIdeal := x.2
        exact hx (by simpa using h)⟩ := by
  simpa only [ratio] using Proj.val_awayToSection_mk_apply (coord_mem b j) 1 (coord b i)
    (by simpa only [smul_eq_mul, mul_one] using coord_mem b i) x

private lemma ratio_self (i : κ) : ratio b i i = 1 := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  erw [val_ratio_apply b i i x, HomogeneousLocalization.val_one]
  have := x.1.isPrime
  have hden : (⟨coord b i ^ 1, fun h ↦ x.2 (by simpa using h)⟩ :
      x.1.asHomogeneousIdeal.toIdeal.primeCompl) = ⟨coord b i, x.2⟩ :=
    Subtype.ext (pow_one (coord b i))
  change Localization.mk (coord b i) ⟨coord b i ^ 1, _⟩ = 1
  rw [hden]
  exact Localization.mk_self ⟨coord b i, x.2⟩

private lemma res_ratio_mul (i j l : κ) {W : (Proj 𝒜).Opens}
    (hWj : W ≤ chart b j) (hWl : W ≤ chart b l) :
    (Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b j l) *
      (Proj 𝒜).presheaf.map (homOfLE hWj).op (ratio b i j) =
    (Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b i l) := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have hx1 : (((Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b j l) *
      (Proj 𝒜).presheaf.map (homOfLE hWj).op (ratio b i j)).1 x).val =
      ((ratio b j l).1 ⟨x.1, hWl x.2⟩).val * ((ratio b i j).1 ⟨x.1, hWj x.2⟩).val :=
    HomogeneousLocalization.val_mul _ _
  have hx2 : (((Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b i l)).1 x).val =
      ((ratio b i l).1 ⟨x.1, hWl x.2⟩).val := rfl
  erw [hx1, hx2, val_ratio_apply, val_ratio_apply, val_ratio_apply, Localization.mk_mul]
  have := x.1.isPrime
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change coord b l ^ 1 * (coord b j * coord b i) = (coord b l ^ 1 * coord b j ^ 1) * coord b i
  ring

private lemma chartSectionsLinearEquiv_symm_ratio (k : ℕ) (j l : κ) {W : (Proj 𝒜).Opens}
    (hWj : W ≤ chart b j) (hWl : W ≤ chart b l)
    (s : Γ(Proj.twistingSheaf 𝒜 (-(k : ℤ)), W)) :
    (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b j) (coord_mem b j) W hWj).symm
        s =
      (Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b j l) ^ k *
        (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b l) (coord_mem b l) W
          hWl).symm s := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have hlhs :
      (((Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b j) (coord_mem b j) W
        hWj).symm s).1 x).val =
      s.1 x * (Proj.twistingSheaf.chartGenerator (-(-(k : ℤ))) (coord b j) (coord_mem b j) W
        hWj).1 x :=
    Proj.twistingSheaf.chartSectionsLinearEquiv_symm_apply_val (-(k : ℤ)) (coord b j)
      (coord_mem b j) W hWj s x
  have hpow : (((Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b j l) ^ k).1 x).val =
      ((ratio b j l).1 ⟨x.1, hWl x.2⟩).val ^ k := by
    clear s hlhs
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact HomogeneousLocalization.val_one
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (HomogeneousLocalization.val_mul _ _).trans (congrArg (· * _) ih)
  have hrhs :
      ((((Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b j l) ^ k *
        (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b l) (coord_mem b l) W
          hWl).symm s)).1 x).val =
      ((ratio b j l).1 ⟨x.1, hWl x.2⟩).val ^ k *
        (s.1 x * (Proj.twistingSheaf.chartGenerator (-(-(k : ℤ))) (coord b l) (coord_mem b l) W
          hWl).1 x) := by
    have hmul :
        ((((Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b j l) ^ k *
          (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b l) (coord_mem b l) W
            hWl).symm s)).1 x).val =
        (((Proj 𝒜).presheaf.map (homOfLE hWl).op (ratio b j l) ^ k).1 x).val *
          (((Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b l) (coord_mem b l) W
            hWl).symm s).1 x).val :=
      HomogeneousLocalization.val_mul _ _
    rw [hmul, hpow]
    erw [Proj.twistingSheaf.chartSectionsLinearEquiv_symm_apply_val]
  erw [hlhs, hrhs, val_ratio_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply]
  rw [neg_neg, mul_left_comm]
  congr 1
  have := x.1.isPrime
  have h1 : (Localization.mk (coord b j) ⟨coord b l ^ 1, fun h ↦ hWl x.2 (by simpa using h)⟩ :
      Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) ^ k =
      Localization.mk (coord b j ^ k) ⟨coord b l ^ k, fun h ↦
        hWl x.2 (x.1.isPrime.mem_of_pow_mem k h)⟩ := by
    clear s hlhs hpow hrhs
    induction k with
    | zero =>
      simp only [pow_zero]
      exact (Localization.mk_self 1).symm
    | succ m ih =>
      rw [pow_succ, ih, Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      change coord b l ^ (m + 1) * (coord b j ^ m * coord b j) =
        (coord b l ^ m * coord b l ^ 1) * coord b j ^ (m + 1)
      ring
  rw [h1, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  have htoNat1 : (k : ℤ).toNat = k := Int.toNat_natCast k
  have htoNat2 : (-(k : ℤ)).toNat = 0 := by omega
  change (coord b l ^ k * coord b l ^ (-(k : ℤ)).toNat) * coord b j ^ (k : ℤ).toNat =
    coord b j ^ (-(k : ℤ)).toNat * (coord b j ^ k * coord b l ^ (k : ℤ).toNat)
  rw [htoNat1, htoNat2, pow_zero]
  ring

private lemma existsUnique_compatibleSection (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j))
    (hy : ∀ j l : κ,
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op
        (ratio b j l) ^ k •
        F.presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b l ≤ chart b j)).op (y j) =
      F.presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op (y l))
    (W : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 (-(k : ℤ)), W)) :
    ∃! t : Γ(F, W), ∀ j : κ,
      F.presheaf.map (homOfLE (inf_le_left : W ⊓ chart b j ≤ W)).op t =
        (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b j) (coord_mem b j)
          (W ⊓ chart b j) inf_le_right).symm
            ((Proj.twistingSheaf 𝒜 (-(k : ℤ))).presheaf.map
              (homOfLE (inf_le_left : W ⊓ chart b j ≤ W)).op s) •
          F.presheaf.map (homOfLE (inf_le_right : W ⊓ chart b j ≤ chart b j)).op (y j) := by
  let S_F : TopCat.Sheaf AddCommGrpCat.{u} (Proj 𝒜) := ⟨F.presheaf, F.isSheaf⟩
  have hcovW : W ≤ ⨆ j : κ, W ⊓ chart b j := by
    rw [← inf_iSup_eq, iSup_chart_eq_top, inf_top_eq]
  exact S_F.existsUnique_gluing' (fun j : κ ↦ W ⊓ chart b j) W
    (fun j ↦ homOfLE inf_le_left) hcovW
    (fun j ↦
      (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b j) (coord_mem b j)
        (W ⊓ chart b j) inf_le_right).symm
          ((Proj.twistingSheaf 𝒜 (-(k : ℤ))).presheaf.map
            (homOfLE (inf_le_left : W ⊓ chart b j ≤ W)).op s) •
        F.presheaf.map (homOfLE (inf_le_right : W ⊓ chart b j ≤ chart b j)).op (y j))
    (fun j l ↦ by
      let V : (Proj 𝒜).Opens := (W ⊓ chart b j) ⊓ (W ⊓ chart b l)
      have hVW : V ≤ W := inf_le_left.trans inf_le_left
      have hVj : V ≤ chart b j := inf_le_left.trans inf_le_right
      have hVl : V ≤ chart b l := inf_le_right.trans inf_le_right
      have hVjl : V ≤ chart b j ⊓ chart b l := le_inf hVj hVl
      change F.presheaf.map (homOfLE inf_le_left : V ⟶ W ⊓ chart b j).op _ =
        F.presheaf.map (homOfLE inf_le_right : V ⟶ W ⊓ chart b l).op _
      rw [F.map_smul, F.map_smul, ← F.presheaf.map_comp_apply, ← F.presheaf.map_comp_apply]
      have ha_res : ∀ (m : κ) (hWm : V ≤ W ⊓ chart b m) (hm : V ≤ chart b m),
          (Proj 𝒜).presheaf.map (homOfLE hWm).op
            ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b m) (coord_mem b m)
              (W ⊓ chart b m) inf_le_right).symm
                ((Proj.twistingSheaf 𝒜 (-(k : ℤ))).presheaf.map
                  (homOfLE (inf_le_left : W ⊓ chart b m ≤ W)).op s)) =
            (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b m) (coord_mem b m)
              V hm).symm
                ((Proj.twistingSheaf 𝒜 (-(k : ℤ))).presheaf.map (homOfLE hVW).op s) := by
        intro m hWm hm
        apply (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b m) (coord_mem b m)
          V hm).injective
        rw [LinearEquiv.apply_symm_apply,
          ← Proj.twistingSheaf.res_chartSectionsLinearEquiv (hU := inf_le_right),
          LinearEquiv.apply_symm_apply, ← Functor.map_comp_apply]
        rfl
      rw [ha_res j inf_le_left hVj, ha_res l inf_le_right hVl,
        chartSectionsLinearEquiv_symm_ratio b k j l hVj hVl, mul_comm, mul_smul]
      congr 1
      have hyl := congrArg (F.presheaf.map (homOfLE hVjl).op) (hy j l)
      rw [F.map_smul, map_pow, ← (Proj 𝒜).presheaf.map_comp_apply, ← F.presheaf.map_comp_apply,
        ← F.presheaf.map_comp_apply] at hyl
      exact hyl)

private def compatibleSection (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j))
    (hy : ∀ j l : κ,
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op
        (ratio b j l) ^ k •
        F.presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b l ≤ chart b j)).op (y j) =
      F.presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op (y l))
    (W : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 (-(k : ℤ)), W)) : Γ(F, W) :=
  (existsUnique_compatibleSection b F k y hy W s).choose

private lemma compatibleSection_spec (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j)) (hy)
    (W : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 (-(k : ℤ)), W)) (j : κ) :
    F.presheaf.map (homOfLE (inf_le_left : W ⊓ chart b j ≤ W)).op
        (compatibleSection b F k y hy W s) =
      (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b j) (coord_mem b j)
        (W ⊓ chart b j) inf_le_right).symm
          ((Proj.twistingSheaf 𝒜 (-(k : ℤ))).presheaf.map
            (homOfLE (inf_le_left : W ⊓ chart b j ≤ W)).op s) •
        F.presheaf.map (homOfLE (inf_le_right : W ⊓ chart b j ≤ chart b j)).op (y j) :=
  (existsUnique_compatibleSection b F k y hy W s).choose_spec.1 j

private lemma eq_of_locally_eq_chart (F : (Proj 𝒜).Modules) (W : (Proj 𝒜).Opens)
    {t₁ t₂ : Γ(F, W)}
    (h : ∀ j : κ, F.presheaf.map (homOfLE (inf_le_left : W ⊓ chart b j ≤ W)).op t₁ =
      F.presheaf.map (homOfLE (inf_le_left : W ⊓ chart b j ≤ W)).op t₂) : t₁ = t₂ := by
  let S_F : TopCat.Sheaf AddCommGrpCat.{u} (Proj 𝒜) := ⟨F.presheaf, F.isSheaf⟩
  have hcovW : W ≤ ⨆ j : κ, W ⊓ chart b j := by
    rw [← inf_iSup_eq, iSup_chart_eq_top, inf_top_eq]
  exact S_F.eq_of_locally_eq' (fun j : κ ↦ W ⊓ chart b j) W
    (fun j ↦ homOfLE inf_le_left) hcovW t₁ t₂ h

private lemma compatibleSection_zero (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j)) (hy) (W : (Proj 𝒜).Opens) :
    compatibleSection b F k y hy W 0 = 0 :=
  eq_of_locally_eq_chart b F W fun j ↦ by
    rw [compatibleSection_spec, map_zero, map_zero, map_zero, zero_smul]

private lemma compatibleSection_add (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j)) (hy) (W : (Proj 𝒜).Opens)
    (s₁ s₂ : Γ(Proj.twistingSheaf 𝒜 (-(k : ℤ)), W)) :
    compatibleSection b F k y hy W (s₁ + s₂) =
      compatibleSection b F k y hy W s₁ + compatibleSection b F k y hy W s₂ :=
  eq_of_locally_eq_chart b F W fun j ↦ by
    rw [map_add, compatibleSection_spec, compatibleSection_spec, compatibleSection_spec,
      map_add, map_add, add_smul]

private lemma compatibleSection_map (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j)) (hy) {W₁ W₂ : (Proj 𝒜).Opens} (hW : W₂ ≤ W₁)
    (s : Γ(Proj.twistingSheaf 𝒜 (-(k : ℤ)), W₁)) :
    F.presheaf.map (homOfLE hW).op (compatibleSection b F k y hy W₁ s) =
      compatibleSection b F k y hy W₂
        ((Proj.twistingSheaf 𝒜 (-(k : ℤ))).presheaf.map (homOfLE hW).op s) :=
  eq_of_locally_eq_chart b F W₂ fun j ↦ by
    rw [compatibleSection_spec, ← F.presheaf.map_comp_apply]
    have hle : W₂ ⊓ chart b j ≤ W₁ ⊓ chart b j := inf_le_inf_right _ hW
    have hcomp : F.presheaf.map ((homOfLE hW).op ≫ (homOfLE inf_le_left).op)
        (compatibleSection b F k y hy W₁ s) =
      F.presheaf.map ((homOfLE (inf_le_left : W₁ ⊓ chart b j ≤ W₁)).op ≫
        (homOfLE hle).op) (compatibleSection b F k y hy W₁ s) := rfl
    rw [hcomp, F.presheaf.map_comp_apply, compatibleSection_spec, F.map_smul,
      ← F.presheaf.map_comp_apply]
    congr 1
    apply (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b j) (coord_mem b j)
      (W₂ ⊓ chart b j) inf_le_right).injective
    rw [LinearEquiv.apply_symm_apply,
      ← Proj.twistingSheaf.res_chartSectionsLinearEquiv (hU := inf_le_right),
      LinearEquiv.apply_symm_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    rfl

private lemma compatibleSection_smul (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j)) (hy) (W : (Proj 𝒜).Opens)
    (r : Γ(Proj 𝒜, W)) (s : Γ(Proj.twistingSheaf 𝒜 (-(k : ℤ)), W)) :
    compatibleSection b F k y hy W (r • s) = r • compatibleSection b F k y hy W s :=
  eq_of_locally_eq_chart b F W fun j ↦ by
    rw [F.map_smul, compatibleSection_spec, compatibleSection_spec,
      (Proj.twistingSheaf 𝒜 (-(k : ℤ))).map_smul, map_smul, smul_eq_mul, mul_smul]

/-- Given a compatible family of sections `y j : Γ(F, chart b j)` satisfying
`(ratio b j l)^k • y_j = y_l` on `chart b j ⊓ chart b l`, construct a global morphism
`Proj.twistingSheaf 𝒜 (-k) ⟶ F` in `(Proj 𝒜).Modules`. -/
private def homFromCompatibleSections (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j))
    (hy : ∀ j l : κ,
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op
        (ratio b j l) ^ k •
        F.presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b l ≤ chart b j)).op (y j) =
      F.presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op (y l)) :
    Proj.twistingSheaf 𝒜 (-(k : ℤ)) ⟶ F :=
  ⟨PresheafOfModules.homMk
    (M₁ := (Proj.twistingSheaf 𝒜 (-(k : ℤ))).val) (M₂ := F.val)
    { app := fun W ↦ AddCommGrpCat.ofHom
        { toFun := compatibleSection b F k y hy W.unop
          map_zero' := compatibleSection_zero b F k y hy W.unop
          map_add' := compatibleSection_add b F k y hy W.unop }
      naturality := fun {_ _} i ↦ AddCommGrpCat.ext fun s ↦
        (compatibleSection_map b F k y hy i.unop.le s).symm }
    fun W r s ↦ compatibleSection_smul b F k y hy W.unop r s⟩

private lemma homFromCompatibleSections_app_chartGenerator (F : (Proj 𝒜).Modules) (k : ℕ)
    (y : ∀ j : κ, Γ(F, chart b j)) (hy) (i : κ) :
    (homFromCompatibleSections b F k y hy).app (chart b i)
      (Proj.twistingSheaf.chartGenerator (-(k : ℤ)) (coord b i) (coord_mem b i) (chart b i)
        le_rfl) = y i := by
  refine eq_of_locally_eq_chart b F (chart b i) fun j ↦ ?_
  change F.presheaf.map (homOfLE inf_le_left).op
      (compatibleSection b F k y hy (chart b i)
        (Proj.twistingSheaf.chartGenerator (-(k : ℤ)) (coord b i) (coord_mem b i) (chart b i)
          le_rfl)) =
    F.presheaf.map (homOfLE inf_le_left).op (y i)
  rw [compatibleSection_spec b F k y hy (chart b i) _ j,
    chartSectionsLinearEquiv_symm_ratio b k j i inf_le_right inf_le_left,
    Proj.twistingSheaf.res_chartGenerator]
  have hone : (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b i) (coord_mem b i)
      (chart b i ⊓ chart b j) inf_le_left).symm
        (Proj.twistingSheaf.chartGenerator (-(k : ℤ)) (coord b i) (coord_mem b i)
          (chart b i ⊓ chart b j) inf_le_left) = 1 := by
    apply (Proj.twistingSheaf.chartSectionsLinearEquiv (-(k : ℤ)) (coord b i) (coord_mem b i)
      (chart b i ⊓ chart b j) inf_le_left).injective
    rw [LinearEquiv.apply_symm_apply, Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]
  rw [hone, mul_one]
  have hyji := congrArg (F.presheaf.map (homOfLE (le_inf inf_le_right inf_le_left :
    chart b i ⊓ chart b j ≤ chart b j ⊓ chart b i)).op) (hy j i)
  rw [F.map_smul, map_pow, ← (Proj 𝒜).presheaf.map_comp_apply, ← F.presheaf.map_comp_apply,
    ← F.presheaf.map_comp_apply] at hyji
  exact hyji

private lemma smul_compat_aux {S A : Type*} [CommRing S] [AddCommGroup A] [Module S A]
    {r_jl r_ij r_il : S} {zj zl : A} {k₁ m m₀ : ℕ}
    (hmul : r_jl * r_ij = r_il) (hm : m₀ ≤ m)
    (hkill : r_il ^ m₀ • (r_jl ^ k₁ • zj - zl) = 0) :
    r_jl ^ (k₁ + m) • (r_ij ^ m • zj) = r_il ^ m • zl := by
  rw [smul_smul, pow_add, mul_assoc, ← mul_pow, hmul, mul_comm (r_jl ^ k₁), mul_smul,
    ← sub_eq_zero, ← smul_sub, ← Nat.sub_add_cancel hm, pow_add, mul_smul, hkill, smul_zero]

private lemma exists_pow_smul_compat_diff_eq_zero
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent] (i : κ) (t : Γ(F, chart b i)) (k₁ : ℕ)
    (z : ∀ j : κ, Γ(F, chart b j))
    (hz_eq : ∀ j : κ,
      F.presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b i ≤ chart b j)).op (z j) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b i ≤ chart b j)).op
        (ratio b i j) ^ k₁ •
        F.presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b i ≤ chart b i)).op t)
    (j l : κ) : ∃ m : ℕ,
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op
      (ratio b i l) ^ m •
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op
        (ratio b j l) ^ k₁ •
          F.presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b l ≤ chart b j)).op (z j) -
        F.presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op (z l)) =
      0 := by
  let g_jl : Γ(Proj 𝒜, chart b j ⊓ chart b l) :=
    (Proj 𝒜).presheaf.map (homOfLE inf_le_right).op (ratio b i l)
  refine F.exists_pow_smul_eq_zero_of_isCompact (isAffineOpen_chart_inf b j l).isCompact g_jl _ ?_
  have hbg : (Proj 𝒜).basicOpen g_jl ≤ chart b j ⊓ chart b l ⊓ chart b i := by
    have h1 : (Proj 𝒜).basicOpen g_jl =
        (chart b j ⊓ chart b l) ⊓ (Proj 𝒜).basicOpen (ratio b i l) := by
      simp [g_jl]
    rw [h1, basicOpen_ratio]
    exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
      (inf_le_right.trans inf_le_right)
  let V := (Proj 𝒜).basicOpen g_jl
  have hVj : V ≤ chart b j := hbg.trans (inf_le_left.trans inf_le_left)
  have hVl : V ≤ chart b l := hbg.trans (inf_le_left.trans inf_le_right)
  have hVi : V ≤ chart b i := hbg.trans inf_le_right
  have hVji : V ≤ chart b j ⊓ chart b i := le_inf hVj hVi
  have hVli : V ≤ chart b l ⊓ chart b i := le_inf hVl hVi
  rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, F.map_smul, map_pow,
    ← (Proj 𝒜).presheaf.map_comp_apply, ← F.presheaf.map_comp_apply, ← F.presheaf.map_comp_apply]
  have hzjV := congrArg (F.presheaf.map (homOfLE hVji).op) (hz_eq j)
  simp only [F.map_smul, map_pow, ← (Proj 𝒜).presheaf.map_comp_apply,
    ← F.presheaf.map_comp_apply] at hzjV
  have hzlV := congrArg (F.presheaf.map (homOfLE hVli).op) (hz_eq l)
  simp only [F.map_smul, map_pow, ← (Proj 𝒜).presheaf.map_comp_apply,
    ← F.presheaf.map_comp_apply] at hzlV
  have hEq1 : F.presheaf.map ((homOfLE (inf_le_left : chart b j ⊓ chart b l ≤ chart b j)).op ≫
      (homOfLE ((Proj 𝒜).basicOpen_le g_jl)).op) (z j) =
    (Proj 𝒜).presheaf.map (homOfLE hVj).op (ratio b i j) ^ k₁ •
      F.presheaf.map (homOfLE hVi).op t := hzjV
  have hEq2 : F.presheaf.map ((homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op ≫
      (homOfLE ((Proj 𝒜).basicOpen_le g_jl)).op) (z l) =
    (Proj 𝒜).presheaf.map (homOfLE hVl).op (ratio b i l) ^ k₁ •
      F.presheaf.map (homOfLE hVi).op t := hzlV
  rw [hEq1, hEq2, smul_smul, ← mul_pow]
  have hmul : (Proj 𝒜).presheaf.map ((homOfLE (inf_le_right : chart b j ⊓ chart b l ≤
      chart b l)).op ≫ (homOfLE ((Proj 𝒜).basicOpen_le g_jl)).op) (ratio b j l) *
      (Proj 𝒜).presheaf.map (homOfLE hVj).op (ratio b i j) =
    (Proj 𝒜).presheaf.map (homOfLE hVl).op (ratio b i l) := res_ratio_mul b i j l hVj hVl
  rw [hmul, sub_self]

/-- **Section extension on projective space**: for any quasi-coherent `𝒪_ℙ`-module `F`, chart
index `i : κ`, and section `t ∈ Γ(F, D_+(X_i))`, there exist `k : ℕ` and a morphism
`φ : 𝒪(-k) ⟶ F` hitting `t` on `D_+(X_i)` at `chartGenerator (-k) X_i`. Moreover, the same holds
for every `k' ≥ k`. -/
private theorem exists_hom_twistingSheaf_hits_section [Finite κ]
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent] (i : κ) (t : Γ(F, chart b i)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ φ : Proj.twistingSheaf 𝒜 (-(k : ℤ)) ⟶ F,
        φ.app (chart b i)
          (Proj.twistingSheaf.chartGenerator (-(k : ℤ)) (coord b i) (coord_mem b i)
            (chart b i) le_rfl) = t := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  have hext (j : κ) : ∃ (k_j : ℕ) (w : Γ(F, chart b j)),
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b i ≤ chart b j)).op
        (ratio b i j) ^ k_j •
        F.presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b i ≤ chart b i)).op t =
      F.presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b i ≤ chart b j)).op w :=
    F.exists_pow_smul_eq_map (isAffineOpen_chart b j) (ratio b i j) (basicOpen_ratio b i j)
      inf_le_left (F.presheaf.map (homOfLE inf_le_right).op t)
  choose kj wj hwj using hext
  let k₁ : ℕ := Finset.univ.sup kj
  let z (j : κ) : Γ(F, chart b j) := ratio b i j ^ (k₁ - kj j) • wj j
  have hz_eq (j : κ) :
      F.presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b i ≤ chart b j)).op (z j) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b i ≤ chart b j)).op
        (ratio b i j) ^ k₁ •
        F.presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b i ≤ chart b i)).op t := by
    dsimp only [z]
    rw [F.map_smul, map_pow, ← hwj j, smul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (f := kj) (Finset.mem_univ j))]
  choose mjl hmjl using exists_pow_smul_compat_diff_eq_zero b F i t k₁ z hz_eq
  have hzi : z i = t := by
    have hinf : chart b i ⊓ chart b i = chart b i := inf_idem _
    have h2 : F.presheaf.map (homOfLE (le_of_eq hinf)).op (z i) =
        F.presheaf.map (homOfLE (le_of_eq hinf)).op t := by
      have h3 := hz_eq i
      rw [ratio_self, map_one, one_pow, one_smul] at h3
      exact h3
    have hcomp := congrArg (F.presheaf.map (homOfLE (le_of_eq hinf.symm)).op) h2
    rw [← F.presheaf.map_comp_apply, ← F.presheaf.map_comp_apply] at hcomp
    simpa only [← op_comp, homOfLE_comp, homOfLE_refl, op_id, F.presheaf.map_id,
      ConcreteCategory.id_apply] using hcomp
  let m₀ : ℕ := Finset.univ.sup fun p : κ × κ ↦ mjl p.1 p.2
  refine ⟨k₁ + m₀, fun k hk ↦ ?_⟩
  let m : ℕ := k - k₁
  have hm_ge : ∀ j l : κ, mjl j l ≤ m := fun j l ↦
    (Finset.le_sup (f := fun p : κ × κ ↦ mjl p.1 p.2) (Finset.mem_univ (j, l))).trans (by omega)
  have hk_eq : k₁ + m = k := by omega
  let y (j : κ) : Γ(F, chart b j) := ratio b i j ^ m • z j
  have hy (j l : κ) :
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op
        (ratio b j l) ^ k •
        F.presheaf.map (homOfLE (inf_le_left : chart b j ⊓ chart b l ≤ chart b j)).op (y j) =
      F.presheaf.map (homOfLE (inf_le_right : chart b j ⊓ chart b l ≤ chart b l)).op (y l) := by
    dsimp only [y]
    conv_lhs => rw [F.map_smul, map_pow]
    conv_rhs => rw [F.map_smul, map_pow]
    rw [← hk_eq]
    exact smul_compat_aux (res_ratio_mul b i j l inf_le_left inf_le_right) (hm_ge j l) (hmjl j l)
  refine ⟨homFromCompatibleSections b F k y hy, ?_⟩
  rw [homFromCompatibleSections_app_chartGenerator b F k y hy i]
  dsimp only [y]
  rw [ratio_self, one_pow, one_smul, hzi]

/-- **Twisting-sheaf surjection on projective space**: for any quasi-coherent finite-type
`𝒪_ℙ`-module `F` on `ℙ = Proj (Sym_R M)` (where `M` is free with finite basis `b`), there exist
`a, r : ℕ` and an epimorphism `(⨁ _ : Fin r, 𝒪(-a)) ⟶ F` in `(Proj 𝒜).Modules`. -/
theorem exists_epi_biproduct_twistingSheaf [Finite κ] (b : Module.Basis κ R M)
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    let : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
    ∃ (a r : ℕ) (π : (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) ⟶ F), Epi π := by
  classical
  have : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  let : Fintype κ := Fintype.ofFinite κ
  have hfin (i : κ) : Module.Finite Γ(Proj 𝒜, chart b i) Γ(F, chart b i) :=
    (Scheme.Modules.isFiniteType_iff_finite_sections F).mp inferInstance (chart b i)
      (isAffineOpen_chart b i)
  have hgen (i : κ) : ∃ (s : ℕ) (t : Fin s → Γ(F, chart b i)),
      Submodule.span Γ(Proj 𝒜, chart b i) (Set.range t) = ⊤ := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Γ(Proj 𝒜, chart b i)) (M := Γ(F, chart b i))
    let eS := S.equivFin
    refine ⟨S.card, fun ν ↦ (eS.symm ν).1, ?_⟩
    have hrange : Set.range (fun ν : Fin S.card ↦ (eS.symm ν).1) = (S : Set Γ(F, chart b i)) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨ν, hν⟩ ↦ hν ▸ (eS.symm ν).2, fun hx ↦ ⟨eS ⟨x, hx⟩, by simp⟩⟩
    rw [hrange, hS]
  choose s t ht using hgen
  have hext (p : Σ i : κ, Fin (s i)) :
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∃ φ : Proj.twistingSheaf 𝒜 (-(k : ℤ)) ⟶ F,
          φ.app (chart b p.1)
            (Proj.twistingSheaf.chartGenerator (-(k : ℤ)) (coord b p.1) (coord_mem b p.1)
              (chart b p.1) le_rfl) = t p.1 p.2 :=
    exists_hom_twistingSheaf_hits_section b F p.1 (t p.1 p.2)
  choose k₀ hk₀ using hext
  let a : ℕ := Finset.univ.sup k₀
  have hφ (p : Σ i : κ, Fin (s i)) :
      ∃ φ : Proj.twistingSheaf 𝒜 (-(a : ℤ)) ⟶ F,
        φ.app (chart b p.1)
          (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) (coord b p.1) (coord_mem b p.1)
            (chart b p.1) le_rfl) = t p.1 p.2 :=
    hk₀ p a (Finset.le_sup (f := k₀) (Finset.mem_univ p))
  choose φ hφ using hφ
  let eIdx : (Σ i : κ, Fin (s i)) ≃ Fin (Fintype.card (Σ i : κ, Fin (s i))) :=
    Fintype.equivFin (Σ i : κ, Fin (s i))
  let r : ℕ := Fintype.card (Σ i : κ, Fin (s i))
  let π : (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) ⟶ F :=
    biproduct.desc fun q : Fin r ↦ φ (eIdx.symm q)
  refine ⟨a, r, π, ?_⟩
  have : (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
      (fun _ ↦ inferInstanceAs (Proj.twistingSheaf 𝒜 (-(a : ℤ))).IsQuasicoherent)
      (biproduct.isColimit (fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))))
  refine epi_of_surjective_on_affineCover π (chart b) (isAffineOpen_chart b)
    (iSup_chart_eq_top b) fun i x ↦ ?_
  have hxmem : x ∈ Submodule.span Γ(Proj 𝒜, chart b i) (Set.range (t i)) := by
    rw [ht i]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxmem
  · rintro _ ⟨ν, rfl⟩
    let q : Fin r := eIdx ⟨i, ν⟩
    refine ⟨(biproduct.ι (fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) q).app (chart b i)
      (Proj.twistingSheaf.chartGenerator (-(a : ℤ)) (coord b i) (coord_mem b i)
        (chart b i) le_rfl), ?_⟩
    change ((biproduct.ι (fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))) q ≫ π).app
      (chart b i)) _ = t i ν
    rw [biproduct.ι_desc]
    change (φ (eIdx.symm (eIdx ⟨i, ν⟩))).app (chart b i) _ = t i ν
    rw [Equiv.symm_apply_apply]
    exact hφ ⟨i, ν⟩
  · exact ⟨0, map_zero _⟩
  · rintro _ _ _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
  · rintro c _ _ ⟨u, hu⟩
    exact ⟨c • u, by rw [π.app_smul, hu]⟩

end ProjectiveSpaceSurjection

/-! ### 3. Projective Finiteness and Positive Serre Vanishing on Projective Space -/

section ProjectiveSpaceTheorems

variable {R M κ : Type u} [CommRing R] [IsNoetherianRing R]
  [AddCommMonoid M] [Module R M]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

private lemma isLocallyNoetherian_proj [Finite κ] (b : Module.Basis κ R M) :
    IsLocallyNoetherian (Proj 𝒜) := by
  have : Module.Finite R M := Module.Finite.of_basis b
  exact inferInstance

private lemma isCoherent_biproduct_twistingSheaf [Finite κ] (b : Module.Basis κ R M)
    (a : ℤ) (r : ℕ) :
    let : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
    (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a).IsCoherent := by
  have : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  have : IsLocallyNoetherian (Proj 𝒜) := isLocallyNoetherian_proj b
  have hTw : (Proj.twistingSheaf 𝒜 a).IsCoherent := by
    rw [Scheme.Modules.isCoherent_iff_isFinitePresentation_of_isLocallyNoetherian]
    have : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
        (Proj.twistingSheaf 𝒜 a) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top (coord b) (coord_mem b)
        (iSup_chart_eq_top b) a
    exact TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := Proj.twistingSheaf 𝒜 a)
  exact (Scheme.Modules.isCoherent (Proj 𝒜)).prop_of_isLimit (biproduct.isLimit _) fun _ ↦ hTw

omit [IsNoetherianRing R] in
private lemma moduleFinite_cohomology_biproduct_twistingSheaf [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R M) (a : ℤ) (r q : ℕ) :
    let : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
    Module.Finite R
      (Cohomology (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a) q) := by
  have : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  have : ∀ _ : Fin r, Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 a) q) :=
    fun _ ↦ b.finite_cohomology_twistingSheaf a q
  exact Module.Finite.equiv (Scheme.Modules.cohomologyBiproductLinearEquiv R
    (fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a) q).symm

/-- **Coherent cohomology finiteness on projective space** (under standard Lean axioms): for a
Noetherian commutative
ring `R`, a free `R`-module `M` of finite rank `≥ 2`, and a coherent `𝒪_ℙ`-module `F`, every
cohomology group `H^q(ℙ, F)` is a finitely generated `R`-module. -/
theorem moduleFinite_cohomology_proj_of_isCoherent [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R M) (F : (Proj 𝒜).Modules) [F.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology F q) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  have : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  have : IsLocallyNoetherian (Proj 𝒜) := isLocallyNoetherian_proj b
  have hdesc : ∀ t : ℕ, ∀ (q : ℕ), Fintype.card κ ≤ q + t →
      ∀ (G : (Proj 𝒜).Modules), [G.IsCoherent] → Module.Finite R (Cohomology G q) := by
    intro t
    induction t with
    | zero =>
      intro q hq G _
      have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.toIsQuasicoherent G
      have : Subsingleton (Cohomology G q) :=
        b.subsingleton_cohomology_proj_of_card_le G q (by omega)
      infer_instance
    | succ t ih =>
      intro q hq G _
      have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.toIsQuasicoherent G
      obtain ⟨a, r, π, hπ⟩ := exists_epi_biproduct_twistingSheaf b G
      let E : (Proj 𝒜).Modules := ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))
      have : E.IsCoherent := isCoherent_biproduct_twistingSheaf b (-(a : ℤ)) r
      let K : (Proj 𝒜).Modules := kernel π
      have : K.IsCoherent := inferInstance
      let S : ShortComplex (Proj 𝒜).Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact :=
        .mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π)) inferInstance hπ
      have : Module.Finite R (Cohomology E q) :=
        moduleFinite_cohomology_biproduct_twistingSheaf b (-(a : ℤ)) r q
      have : Module.Finite R (Cohomology K (q + 1)) := ih (q + 1) (by omega) K
      exact moduleFinite_of_exact
        (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜) S.g q)
        (cohomologyδBaseLinear R (Proj 𝒜) hS q (q + 1) rfl)
        (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R (Proj 𝒜) hS q)
  exact hdesc (Fintype.card κ) q (by omega) F

omit [IsNoetherianRing R] in
private lemma subsingleton_cohomology_biproduct_twistingSheaf_tensor [Finite κ]
    (b : Module.Basis κ R M) (a : ℤ) (r : ℕ)
    {m : ℤ} (hm : -(Nat.card κ : ℤ) < a + m) {q : ℕ} (hq : 0 < q) :
    let : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
    Subsingleton
      (Cohomology ((⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a) ⊗ Proj.twistingSheaf 𝒜 m) q) := by
  let : Fintype κ := Fintype.ofFinite κ
  have : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  have : MonoidalPreadditive (Proj 𝒜).Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive (Proj 𝒜).sheaf
  let T := tensorRight (Proj.twistingSheaf 𝒜 m)
  have : T.Additive := inferInstance
  have : PreservesBiproduct (fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a) T :=
    ⟨fun {c} hc ↦ ⟨isBilimitOfTotal _ (by
      change (∑ i, T.map (c.π i) ≫ T.map (c.ι i)) = 𝟙 _
      simpa only [← T.map_comp, ← T.map_sum, T.map_id] using
        congrArg T.map (IsBilimit.total hc))⟩⟩
  let E : (Proj 𝒜).Modules := ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 a
  let e1 : E ⊗ Proj.twistingSheaf 𝒜 m ≅
      ⨁ fun _ : Fin r ↦ (Proj.twistingSheaf 𝒜 a ⊗ Proj.twistingSheaf 𝒜 m) :=
    T.mapBiproduct _
  let e2 : (⨁ fun _ : Fin r ↦ (Proj.twistingSheaf 𝒜 a ⊗ Proj.twistingSheaf 𝒜 m)) ≅
      ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (a + m) :=
    biproduct.mapIso fun _ ↦
      Proj.twistingSheafMonoidalIso (coord b) (coord_mem b) (iSup_chart_eq_top b) a m
  have hsub : Subsingleton
      (Cohomology (⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (a + m)) q) := by
    have hm' : -(Fintype.card κ : ℤ) < a + m := by simpa [Nat.card_eq_fintype_card] using hm
    have : ∀ _ : Fin r, Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (a + m)) q) :=
      fun _ ↦ b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hm' hq
    exact (Scheme.Modules.cohomologyBiproductLinearEquiv R
      (fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (a + m)) q).toEquiv.subsingleton
  exact (subsingleton_cohomology_congr (e1 ≪≫ e2) q).mpr hsub

/-- **Positive Serre vanishing on projective space** (under standard Lean axioms): for a
Noetherian commutative ring
`R`, a free `R`-module `M` of finite rank `≥ 1`, and a coherent `𝒪_ℙ`-module `F`, there exists
`m₀ : ℕ` such that `H^q(ℙ, F ⊗ 𝒪(m)) = 0` for all `m ≥ m₀` and all `q > 0`. -/
theorem exists_subsingleton_cohomology_proj_tensor_twistingSheaf [Finite κ] [Nonempty κ]
    (b : Module.Basis κ R M) (F : (Proj 𝒜).Modules) [F.IsCoherent] :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (F ⊗ Proj.twistingSheaf 𝒜 (m : ℤ)) q) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  have : HasFiniteBiproducts (Proj 𝒜).Modules := .of_hasFiniteProducts
  have : IsLocallyNoetherian (Proj 𝒜) := isLocallyNoetherian_proj b
  have hdesc : ∀ t : ℕ, ∀ (q : ℕ), 0 < q → Fintype.card κ ≤ q + t →
      ∀ (G : (Proj 𝒜).Modules), [G.IsCoherent] →
        ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
          Subsingleton (Cohomology (G ⊗ Proj.twistingSheaf 𝒜 (m : ℤ)) q) := by
    intro t
    induction t with
    | zero =>
      intro q _ hq G _
      refine ⟨0, fun m _ ↦ ?_⟩
      have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.toIsQuasicoherent G
      exact b.subsingleton_cohomology_proj_of_card_le _ q (by omega)
    | succ t ih =>
      intro q hq hqt G _
      have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.toIsQuasicoherent G
      obtain ⟨a, r, π, hπ⟩ := exists_epi_biproduct_twistingSheaf b G
      let E : (Proj 𝒜).Modules := ⨁ fun _ : Fin r ↦ Proj.twistingSheaf 𝒜 (-(a : ℤ))
      have : E.IsCoherent := isCoherent_biproduct_twistingSheaf b (-(a : ℤ)) r
      let K : (Proj 𝒜).Modules := kernel π
      have : K.IsCoherent := inferInstance
      let S : ShortComplex (Proj 𝒜).Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact :=
        .mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π)) inferInstance hπ
      obtain ⟨mK, hmK⟩ := ih (q + 1) (Nat.succ_pos q) (by omega) K
      refine ⟨max a mK, fun m hm ↦ ?_⟩
      have hSm : (S.map (tensorRight (Proj.twistingSheaf 𝒜 (m : ℤ)))).ShortExact := by
        have : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
            (Proj.twistingSheaf 𝒜 (m : ℤ)) :=
          Proj.isInvertible_twistingSheaf_of_iSup_eq_top (coord b) (coord_mem b)
            (iSup_chart_eq_top b) (m : ℤ)
        let M_tw : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := Proj.twistingSheaf 𝒜 (m : ℤ)
        have : (Proj.twistingSheaf 𝒜 (m : ℤ)).IsLocallyFree := inferInstanceAs M_tw.IsLocallyFree
        have : (Proj.twistingSheaf 𝒜 (m : ℤ)).IsFiniteType := inferInstanceAs M_tw.IsFiniteType
        exact Scheme.Modules.shortExact_map_tensorRight (Proj.twistingSheaf 𝒜 (m : ℤ)) hS
      have hEq : Subsingleton (Cohomology (E ⊗ Proj.twistingSheaf 𝒜 (m : ℤ)) q) :=
        subsingleton_cohomology_biproduct_twistingSheaf_tensor b (-(a : ℤ)) r
          (by
            have hpos : 0 < Nat.card κ := by
              rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
            have hma : a ≤ m := le_trans (le_max_left a mK) hm
            omega) hq
      have hKq : Subsingleton (Cohomology (K ⊗ Proj.twistingSheaf 𝒜 (m : ℤ)) (q + 1)) :=
        hmK m (le_trans (le_max_right a mK) hm)
      exact subsingleton_cohomology_X₃ hSm q (q + 1) rfl hEq hKq
  have hq_all (q : Fin (Fintype.card κ)) :
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        Subsingleton (Cohomology (F ⊗ Proj.twistingSheaf 𝒜 (m : ℤ)) (q.1 + 1)) :=
    hdesc (Fintype.card κ) (q.1 + 1) (Nat.succ_pos _) (by omega) F
  choose mQ hmQ using hq_all
  refine ⟨Finset.univ.sup mQ, fun m hm q hq ↦ ?_⟩
  by_cases hqlt : q < Fintype.card κ
  · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    let qFin : Fin (Fintype.card κ) := ⟨q', by omega⟩
    exact hmQ qFin m (le_trans (Finset.le_sup (f := mQ) (Finset.mem_univ qFin)) hm)
  · have : F.IsQuasicoherent := Scheme.Modules.IsCoherent.toIsQuasicoherent F
    exact b.subsingleton_cohomology_proj_of_card_le _ q (by omega)

end ProjectiveSpaceTheorems

/-! ### 4. General Projective Schemes over a Noetherian Ring -/

section GeneralProjective

/-- Every projective scheme `X` over `R` embeds via a closed `Spec R`-immersion into
`ℙ^{n+1}_R = Proj (Sym_R (Fin (n + 2) → R))` for some `n : ℕ`. -/
theorem exists_closedImmersion_proj_fin_succ_succ (R : Type u) [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ (n : ℕ)
      (ι : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R))),
      IsClosedImmersion ι ∧ ι.IsOver (Spec (.of R)) := by
  obtain ⟨M, _, _, _, f₀, hf₀Closed, hf₀Over⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin' R M
  let π₁ : (Fin (n + 2) → R) →ₗ[R] (Fin n → R) :=
    LinearMap.funLeft R R (fun i : Fin n ↦ i.castAdd 2)
  have hπ₁ : Function.Surjective π₁ := fun w ↦ by
    refine ⟨fun j : Fin (n + 2) ↦ if h : j.1 < n then w ⟨j.1, h⟩ else 0, ?_⟩
    ext i
    simp [π₁, i.2]
  let g : (Fin (n + 2) → R) →ₗ[R] M := g₀.comp π₁
  have hg : Function.Surjective g := hg₀.comp hπ₁
  let φ := _root_.SymmetricAlgebra.gradedMap R g
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := _root_.SymmetricAlgebra.map_surjective R g hg x
    exact ⟨y, _root_.SymmetricAlgebra.gradedMap_apply R g y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let jProj : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R)) :=
    Proj.map φ hφ_irrel
  have : IsClosedImmersion jProj := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  have hj_over : jProj.IsOver (Spec (.of R)) := ⟨by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
    change φ (algebraMap R _ r) = algebraMap R _ r
    rw [_root_.SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
  exact ⟨n, f₀ ≫ jProj, inferInstance, inferInstance⟩

/-- **Projective cohomology finiteness** (under standard Lean axioms): for a Noetherian
commutative ring `R`,
a scheme `X` projective over `R`, and a coherent `𝒪_X`-module `F`, every cohomology group
`H^q(X, F)` is a finitely generated `R`-module. -/
theorem moduleFinite_cohomology_of_isProjectiveOver (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (F : X.Modules) [F.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology F q) := by
  obtain ⟨n, ι, hιClosed, hιOver⟩ := exists_closedImmersion_proj_fin_succ_succ R (X := X)
  let b := (Pi.basisFun R (Fin (n + 2))).reindex Equiv.ulift.{u}.symm
  let ℙ := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R))
  have : IsLocallyNoetherian ℙ := isLocallyNoetherian_proj b
  have : ((Scheme.Modules.pushforward ι).obj F).IsCoherent := inferInstance
  have hfin : Module.Finite R (Cohomology ((Scheme.Modules.pushforward ι).obj F) q) :=
    moduleFinite_cohomology_proj_of_isCoherent b ((Scheme.Modules.pushforward ι).obj F) q
  exact (ι.moduleFinite_cohomology_pushforward_iff R F q).mp hfin

/-- Auxiliary closed immersion into `ℙ^{n+1}_R = Proj (Sym_R (Fin (n + 2) → R))` with `n ≥ 0`
pulling back `𝒪(1)` to a given very ample invertible sheaf `V` on a proper `R`-scheme `X`. -/
theorem exists_closedImmersion_proj_pullback_twistingOne (R : Type u) [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (V : InvertibleSheaf X) (hV : V.IsVeryAmple R) :
    ∃ (n : ℕ)
      (ι : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R))),
      IsClosedImmersion ι ∧ ι.IsOver (Spec (.of R)) ∧
        Nonempty (V.obj ≅ (Scheme.Modules.pullback ι).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R))
            1)) := by
  obtain ⟨m, i, hiClosed, hiOver, ⟨hiIso⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mp hV
  let bₘ := Pi.basisFun R (Fin (m + 1))
  let eₘ := projSymmetricAlgebraIsoProjectiveSpace bₘ
  let i₁ : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R)) :=
    i ≫ eₘ.inv
  have : IsClosedImmersion i₁ := inferInstance
  have : i₁.IsOver (Spec (.of R)) := inferInstance
  let projLin : (Fin (m + 2) → R) →ₗ[R] (Fin (m + 1) → R) :=
    LinearMap.funLeft R R Fin.castSucc
  have hprojSurj : Function.Surjective projLin := fun w ↦
    ⟨Fin.snoc w 0, funext fun k ↦ by simp [projLin]⟩
  let φ := _root_.SymmetricAlgebra.gradedMap R projLin
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := _root_.SymmetricAlgebra.map_surjective R projLin hprojSurj x
    exact ⟨y, _root_.SymmetricAlgebra.gradedMap_apply R projLin y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let jHyp : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R)) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 2) → R)) :=
    Proj.map φ hφ_irrel
  have : IsClosedImmersion jHyp := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  have : jHyp.IsOver (Spec (.of R)) := ⟨by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
    change φ (algebraMap R _ r) = algebraMap R _ r
    rw [_root_.SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
  let ι := i₁ ≫ jHyp
  refine ⟨m, ι, inferInstance, inferInstance, ?_⟩
  let 𝒜₁ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R)
  let 𝒜₂ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 2) → R)
  let hjPull : (Scheme.Modules.pullback jHyp).obj (Proj.twistingSheaf 𝒜₂ 1) ≅
      Proj.twistingSheaf 𝒜₁ 1 :=
    asIso (Proj.pullbackTwistingSheafMap φ hφ_irrel 1)
  let hePull : (Scheme.Modules.pullback eₘ.inv).obj (Proj.twistingSheaf 𝒜₁ 1) ≅
      (projectiveSpaceTwistingOne R m).obj :=
    Iso.refl _
  let e1 : V.obj ≅ (Scheme.Modules.pullback i).obj
      ((Scheme.Modules.pullback eₘ.inv).obj (Proj.twistingSheaf 𝒜₁ 1)) :=
    hiIso ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj i (projectiveSpaceTwistingOne R m)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso hePull.symm
  let e2 : (Scheme.Modules.pullback i).obj
      ((Scheme.Modules.pullback eₘ.inv).obj (Proj.twistingSheaf 𝒜₁ 1)) ≅
      (Scheme.Modules.pullback i₁).obj (Proj.twistingSheaf 𝒜₁ 1) :=
    (Scheme.Modules.pullbackComp i eₘ.inv).app _
  let e3 : (Scheme.Modules.pullback i₁).obj (Proj.twistingSheaf 𝒜₁ 1) ≅
      (Scheme.Modules.pullback i₁).obj
        ((Scheme.Modules.pullback jHyp).obj (Proj.twistingSheaf 𝒜₂ 1)) :=
    (Scheme.Modules.pullback i₁).mapIso hjPull.symm
  let e4 : (Scheme.Modules.pullback i₁).obj
      ((Scheme.Modules.pullback jHyp).obj (Proj.twistingSheaf 𝒜₂ 1)) ≅
      (Scheme.Modules.pullback ι).obj (Proj.twistingSheaf 𝒜₂ 1) :=
    (Scheme.Modules.pullbackComp i₁ jHyp).app _
  exact ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩

/-- **Positive Serre vanishing** (under standard Lean axioms): for a Noetherian commutative ring
`R`, a scheme `X`
projective over `R`, a coherent `𝒪_X`-module `F`, and an ample invertible sheaf `L` on `X`, there
exists `m₀ : ℕ` such that `H^q(X, F ⊗ L^{⊗ m}) = 0` for all `m ≥ m₀` and all `q > 0`. -/
theorem exists_subsingleton_cohomology_tensor_npow_of_isAmple (R : Type u) [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (F : X.Modules) [F.IsCoherent] (L : InvertibleSheaf X) (hL : L.IsAmple) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (F ⊗ (L.npow m).obj) q) := by
  classical
  have : IsProper (X ↘ Spec (.of R)) := inferInstance
  have : LocallyOfFiniteType (X ↘ Spec (.of R)) := inferInstance
  obtain ⟨e, hePos, heVeryAmple⟩ :=
    InvertibleSheaf.IsAmple.exists_forall_ge_npow_isVeryAmple R hL
  have hLe : (L.npow e).IsVeryAmple R := heVeryAmple e le_rfl
  obtain ⟨n, ι, hιClosed, hιOver, ⟨hιIso⟩⟩ :=
    exists_closedImmersion_proj_pullback_twistingOne R (L.npow e) hLe
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R)
  let b := (Pi.basisFun R (Fin (n + 2))).reindex Equiv.ulift.{u}.symm
  have : IsLocallyNoetherian (Proj 𝒜) := isLocallyNoetherian_proj b
  have hrem (r : Fin e) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology
        ((Scheme.Modules.pushforward ι).obj (F ⊗ (L.npow r.1).obj) ⊗
          Proj.twistingSheaf 𝒜 (k : ℤ)) q) := by
    have : (L.npow r.1).obj.IsFinitePresentation :=
      have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) (L.npow r.1).obj :=
        (L.npow r.1).property
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (L.npow r.1).obj)
    have : (F ⊗ (L.npow r.1).obj).IsCoherent :=
      Scheme.Modules.isCoherent_tensorObj_of_left F (L.npow r.1).obj
    have : ((Scheme.Modules.pushforward ι).obj (F ⊗ (L.npow r.1).obj)).IsCoherent :=
      inferInstance
    exact exists_subsingleton_cohomology_proj_tensor_twistingSheaf b
      ((Scheme.Modules.pushforward ι).obj (F ⊗ (L.npow r.1).obj))
  choose kR hkR using hrem
  let kMax : ℕ := Finset.univ.sup kR
  refine ⟨e * kMax, fun m hm q hq ↦ ?_⟩
  let k : ℕ := m / e
  let r : Fin e := ⟨m % e, Nat.mod_lt m hePos⟩
  have hk_ge : kR r ≤ k :=
    (Finset.le_sup (f := kR) (Finset.mem_univ r)).trans (Nat.le_div_iff_mul_le hePos |>.mpr
      (by rwa [mul_comm]))
  have hm_eq : r.1 + e * k = m := by
    change m % e + e * (m / e) = m
    rw [add_comm]
    exact Nat.div_add_mod m e
  let O1 : InvertibleSheaf (Proj 𝒜) :=
    ⟨Proj.twistingSheaf 𝒜 1,
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top (coord b) (coord_mem b)
        (iSup_chart_eq_top b) 1⟩
  let Ok : InvertibleSheaf (Proj 𝒜) :=
    ⟨Proj.twistingSheaf 𝒜 (k : ℤ),
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top (coord b) (coord_mem b)
        (iSup_chart_eq_top b) (k : ℤ)⟩
  have hOk_mk : LineBundleClass.mk Ok = LineBundleClass.mk O1 ^ k := by
    have h := Proj.lineBundleClass_twistingSheaf_eq_zpow (coord b) (coord_mem b)
      (iSup_chart_eq_top b) (k : ℤ)
    rw [zpow_natCast] at h
    exact h
  have hpull_mk : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj Ok) =
      LineBundleClass.mk (L.npow (e * k)) := by
    rw [← LineBundleClass.pullback_mk, hOk_mk, ← LineBundleClass.pullbackHom_apply, map_pow,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
    have hO1_eq : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj O1) =
        LineBundleClass.mk (L.npow e) := by
      rw [LineBundleClass.mk_eq_mk_iff]
      exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj ι O1) ≪≫ hιIso.symm⟩
    rw [hO1_eq, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, pow_mul]
  have hmk_tot : LineBundleClass.mk
      (InvertibleSheaf.tensorProduct (L.npow r.1) ((InvertibleSheaf.pullback ι).obj Ok)) =
      LineBundleClass.mk (L.npow m) := by
    rw [LineBundleClass.mk_tensorProduct, hpull_mk, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_add, hm_eq]
  obtain ⟨eLine⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_tot
  let eLine' : (L.npow r.1).obj ⊗ ((InvertibleSheaf.pullback ι).obj Ok).obj ≅ (L.npow m).obj :=
    (InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ eLine
  let OkFLF : FiniteLocallyFreeSheaf (Proj 𝒜) :=
    (InvertibleSheaf.toFiniteLocallyFree (Proj 𝒜)).obj Ok
  let ePullObj : ((FiniteLocallyFreeSheaf.pullback ι).obj OkFLF).obj ≅
      ((InvertibleSheaf.pullback ι).obj Ok).obj :=
    eqToIso (by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]
      rfl)
  have hproj : ((Scheme.Modules.pushforward ι).obj (F ⊗ (L.npow r.1).obj) ⊗
      Proj.twistingSheaf 𝒜 (k : ℤ)) ≅
      (Scheme.Modules.pushforward ι).obj (F ⊗ (L.npow m).obj) :=
    (β_ ((Scheme.Modules.pushforward ι).obj (F ⊗ (L.npow r.1).obj)) OkFLF.obj) ≪≫
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso ι OkFLF).app (F ⊗ (L.npow r.1).obj) ≪≫
    (Scheme.Modules.pushforward ι).mapIso
      (whiskerRightIso ePullObj (F ⊗ (L.npow r.1).obj) ≪≫
        (β_ ((InvertibleSheaf.pullback ι).obj Ok).obj (F ⊗ (L.npow r.1).obj)) ≪≫
        (α_ F (L.npow r.1).obj ((InvertibleSheaf.pullback ι).obj Ok).obj) ≪≫
        whiskerLeftIso F eLine')
  have : Subsingleton
      (Cohomology ((Scheme.Modules.pushforward ι).obj (F ⊗ (L.npow m).obj)) q) :=
    (subsingleton_cohomology_congr hproj q).mp (hkR r k hk_ge q hq)
  exact (ι.cohomologyPushforwardBaseLinearEquiv R (F ⊗ (L.npow m).obj) q).symm.toEquiv.subsingleton

end GeneralProjective

end AlgebraicGeometry.Cohomology.ProjectiveVanishing
