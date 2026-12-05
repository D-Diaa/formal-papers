module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Basic
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.Algebra.Homology.Ext.LeftDerived

/-!
# Weyl Algebra Transposition, Homological Duality, and Biduality on Finite Resolutions

Homological duality for left `WeylAlgebra R σ`-modules via Bernstein transposition under standard
Lean axioms.

## Main definitions

* `PaperLib.WeylAlgebra.twist`: Bernstein transposition anti-involution on `WeylAlgebra R σ`.
* `PaperLib.WeylAlgebra.WeylDualHom`: left `WeylAlgebra R σ`-module structure on
  `P →ₗ[WeylAlgebra R σ] WeylAlgebra R σ` twisted by `twist`, with contravariant pullback
  `precomp` and bidual evaluation `bidualEval` / `bidualEvalEquiv`.
* `PaperLib.WeylAlgebra.rightTransposeEndHom`: right multiplication by `twist w` as a morphism in
  `ModuleCat (WeylAlgebra R σ)`.
* `PaperLib.WeylAlgebra.FiniteProjResolution`: bounded finite projective resolution of length at
  most `n`, together with its categorical conversion `toProjectiveResolution`.
* `PaperLib.WeylAlgebra.dualProjCochainH`, `PaperLib.WeylAlgebra.dualFiniteProjResolution`:
  cohomology of the dual cochain complex and dual resolution under lower cohomology vanishing.

## Main results

* `PaperLib.WeylAlgebra.twist_mem_bernsteinFiltration_iff`: invariance of the Bernstein filtration
  under `twist`.
* `PaperLib.WeylAlgebra.WeylDualHom.bidualEval_bijective_of_finite_projective`: preservation of
  finite projectivity and biduality for finitely generated projective `WeylAlgebra R σ`-modules.
* `PaperLib.WeylAlgebra.FiniteProjResolution.exists_of_hasProjectiveDimensionLE`: existence of
  bounded finite projective resolutions for finitely generated modules of bounded projective
  dimension over a left Noetherian ring.
* `PaperLib.WeylAlgebra.dualProjCochainHEquivExt`,
  `PaperLib.WeylAlgebra.dualProjCochainHEquivExt_smul`: equivariant additive identification of
  `dualProjCochainH` with `Ext^j(M, WeylAlgebra R σ)`.
* `PaperLib.WeylAlgebra.bidualEquivOfFiniteProjResolution`,
  `PaperLib.WeylAlgebra.nonempty_bidual_linearEquiv_of_extEquiv`: homological biduality on finite
  projective resolutions and via equivariant `Ext` identifications.
* `PaperLib.WeylAlgebra.exists_lengthOne_quotient_D_bidual_rat_fin_one`: length-`1` quotient
  biduality example `WeylAlgebra ℚ (Fin 1) ⧸ (WeylAlgebra ℚ (Fin 1) · D ℚ 0)`.

## References

* Jan-Erik Roos, *Détermination de la dimension homologique globale des algèbres de Weyl*,
  C. R. Acad. Sci. Paris (1972).
* Jan-Erik Björk, *Rings of Differential Operators*, North-Holland Mathematical Library, 1979,
  Chapter 2, Theorem 7.10.
* Ryoshi Hotta, Kiyoshi Takeuchi, and Toshiyuki Tanisaki, *D-Modules, Perverse Sheaves, and
  Representation Theory*, Progress in Mathematics, Birkhäuser, 2008, Section 2.6.
-/

public section

universe u v

namespace PaperLib.WeylAlgebra

open _root_.WeylAlgebra

/-! ### 1. Bernstein Transposition Anti-Involution -/
section Twist
variable {R σ : Type*} [CommRing R]

/-- Bernstein transposition anti-involution `(transposeAlgEquiv R σ w).unop` on
`WeylAlgebra R σ`, fixing `X R i`, negating `D R i`, and reversing multiplication. -/
@[expose] def twist (w : WeylAlgebra R σ) : WeylAlgebra R σ := (transposeAlgEquiv R σ w).unop

@[simp, grind =] theorem twist_zero : twist (0 : WeylAlgebra R σ) = 0 := by simp [twist]

@[simp, grind =] theorem twist_one : twist (1 : WeylAlgebra R σ) = 1 := by simp [twist]

@[simp, grind =] theorem twist_add (u v : WeylAlgebra R σ) :
    twist (u + v) = twist u + twist v := by simp [twist]

@[simp, grind =] theorem twist_neg (w : WeylAlgebra R σ) : twist (-w) = -twist w := by simp [twist]

@[simp, grind =] theorem twist_sub (u v : WeylAlgebra R σ) :
    twist (u - v) = twist u - twist v := by simp [twist]

@[simp, grind =] theorem twist_mul (u v : WeylAlgebra R σ) :
    twist (u * v) = twist v * twist u := by simp [twist]

@[simp, grind =] theorem twist_smul (r : R) (w : WeylAlgebra R σ) :
    twist (r • w) = r • twist w := by simp [twist]

@[simp, grind =] theorem twist_algebraMap (r : R) :
    twist (algebraMap R (WeylAlgebra R σ) r) = algebraMap R (WeylAlgebra R σ) r := by simp [twist]

@[simp, grind =] theorem twist_X (i : σ) : twist (X R i) = X R i := by simp [twist]

@[simp, grind =] theorem twist_D (i : σ) : twist (D R i) = -D R i := by simp [twist]

/-- `twist` is an involution on `WeylAlgebra R σ`. -/
@[simp, grind =] theorem twist_twist (w : WeylAlgebra R σ) : twist (twist w) = w := by
  induction w using induction_on with
  | halg _ | hX _ | hD _ => simp
  | hadd _ _ ha hb | hmul _ _ ha hb => simp_all

private theorem twist_mem_bf1 {g : WeylAlgebra R σ}
    (hg : g ∈ (1 : Submodule R (WeylAlgebra R σ)) ⊔ Submodule.span R (generators R σ)) :
    twist g ∈ (1 : Submodule R (WeylAlgebra R σ)) ⊔ Submodule.span R (generators R σ) := by
  rcases Submodule.mem_sup.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
  rcases Submodule.mem_one.mp hg₁ with ⟨r, rfl⟩; rw [twist_add, twist_algebraMap]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_one.mpr ⟨r, rfl⟩))
    (Submodule.mem_sup_right (Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [twist_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ hu ↦ by rw [twist_smul]; exact Submodule.smul_mem _ c hu) hg₂))
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [twist_X]; exact Submodule.subset_span (X_mem_generators i)
  · rw [twist_D]; exact neg_mem (Submodule.subset_span (D_mem_generators i))

private theorem twist_mem_bf {w : WeylAlgebra R σ} {m : ℕ}
    (hw : w ∈ bernsteinFiltration R σ m) : twist w ∈ bernsteinFiltration R σ m := by
  rw [bernsteinFiltration_eq_pow_generators] at hw ⊢
  induction m generalizing w with
  | zero => rcases Submodule.mem_one.mp (by simpa using hw) with ⟨r, rfl⟩
            rw [pow_zero, twist_algebraMap]; exact Submodule.mem_one.mpr ⟨r, rfl⟩
  | succ m ihm =>
    rw [pow_succ] at hw; rw [pow_succ']
    exact Submodule.mul_induction_on hw (C := fun z ↦ twist z ∈
        (1 ⊔ Submodule.span R (generators R σ)) * (1 ⊔ Submodule.span R (generators R σ)) ^ m)
      (fun _ hu _ hv ↦ by rw [twist_mul]; exact Submodule.mul_mem_mul (twist_mem_bf1 hv) (ihm hu))
      (fun _ _ hx hy ↦ by rw [twist_add]; exact Submodule.add_mem _ hx hy)

/-- The Bernstein filtration `bernsteinFiltration R σ m` is invariant under `twist`. -/
@[simp, grind =] theorem twist_mem_bernsteinFiltration_iff (w : WeylAlgebra R σ) (m : ℕ) :
    twist w ∈ bernsteinFiltration R σ m ↔ w ∈ bernsteinFiltration R σ m :=
  ⟨fun h ↦ by simpa only [twist_twist] using twist_mem_bf h, twist_mem_bf⟩
end Twist

/-! ### 2. Left `WeylAlgebra`-Module `WeylDualHom` & Biduality on Finite Projectives -/
section WeylDualHom
/-- Left `WeylAlgebra R σ`-linear maps `P →ₗ[WeylAlgebra R σ] WeylAlgebra R σ`, with left
`WeylAlgebra R σ`-action given by right multiplication twisted by `twist`. -/
@[ext] structure WeylDualHom (R σ P : Type*) [CommRing R] [AddCommGroup P]
    [Module (WeylAlgebra R σ) P] where
  /-- Underlying `WeylAlgebra R σ`-linear functional. -/
  toLinearMap : P →ₗ[WeylAlgebra R σ] WeylAlgebra R σ
namespace WeylDualHom
section Instances
variable (R σ P : Type*) [CommRing R] [AddCommGroup P] [Module (WeylAlgebra R σ) P]

/-- Equivalence between `WeylDualHom R σ P` and `P →ₗ[WeylAlgebra R σ] WeylAlgebra R σ`. -/
@[expose] def valEquiv : WeylDualHom R σ P ≃ (P →ₗ[WeylAlgebra R σ] WeylAlgebra R σ) :=
  { toFun := toLinearMap, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
variable {R σ P}
@[simp] theorem valEquiv_apply (φ : WeylDualHom R σ P) : valEquiv R σ P φ = φ.toLinearMap := rfl

@[simp] theorem valEquiv_symm_apply (f : P →ₗ[WeylAlgebra R σ] WeylAlgebra R σ) :
    (valEquiv R σ P).symm f = ⟨f⟩ := rfl

instance instZero : Zero (WeylDualHom R σ P) := ⟨⟨0⟩⟩

instance instAdd : Add (WeylDualHom R σ P) := ⟨fun φ ψ ↦ ⟨φ.toLinearMap + ψ.toLinearMap⟩⟩

instance instNeg : Neg (WeylDualHom R σ P) := ⟨fun φ ↦ ⟨-φ.toLinearMap⟩⟩

instance instSub : Sub (WeylDualHom R σ P) := ⟨fun φ ψ ↦ ⟨φ.toLinearMap - ψ.toLinearMap⟩⟩

instance instNSMul : SMul ℕ (WeylDualHom R σ P) := ⟨fun n φ ↦ ⟨n • φ.toLinearMap⟩⟩

instance instZSMul : SMul ℤ (WeylDualHom R σ P) := ⟨fun z φ ↦ ⟨z • φ.toLinearMap⟩⟩

@[simp] theorem zero_toLinearMap : (0 : WeylDualHom R σ P).toLinearMap = 0 := rfl

@[simp] theorem add_toLinearMap (φ ψ : WeylDualHom R σ P) :
    (φ + ψ).toLinearMap = φ.toLinearMap + ψ.toLinearMap := rfl

@[simp] theorem neg_toLinearMap (φ : WeylDualHom R σ P) : (-φ).toLinearMap = -φ.toLinearMap := rfl

@[simp] theorem sub_toLinearMap (φ ψ : WeylDualHom R σ P) :
    (φ - ψ).toLinearMap = φ.toLinearMap - ψ.toLinearMap := rfl

instance instAddCommGroup : AddCommGroup (WeylDualHom R σ P) := Function.Injective.addCommGroup
  toLinearMap (fun _ _ h ↦ WeylDualHom.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMulWeylAlgebra : SMul (WeylAlgebra R σ) (WeylDualHom R σ P) := ⟨fun w φ ↦
  ⟨{ toFun := fun p ↦ φ.toLinearMap p * twist w, map_add' := fun _ _ ↦ by simp [add_mul],
     map_smul' := fun _ _ ↦ by simp [mul_assoc] }⟩⟩

@[simp] theorem smul_toLinearMap_apply (w : WeylAlgebra R σ) (φ : WeylDualHom R σ P) (p : P) :
    (w • φ).toLinearMap p = φ.toLinearMap p * twist w := rfl

instance instModuleWeylAlgebra : Module (WeylAlgebra R σ) (WeylDualHom R σ P) :=
  { one_smul := fun _ ↦ by ext p; simp, mul_smul := fun _ _ _ ↦ by ext p; simp [mul_assoc],
    smul_zero := fun _ ↦ by ext p; simp, smul_add := fun _ _ _ ↦ by ext p; simp [add_mul],
    add_smul := fun _ _ _ ↦ by ext p; simp [mul_add], zero_smul := fun _ ↦ by ext p; simp }

instance instSMulR : SMul R (WeylDualHom R σ P) := ⟨fun r φ ↦
  ⟨{ toFun := fun p ↦ r • φ.toLinearMap p, map_add' := fun _ _ ↦ by simp [smul_add],
     map_smul' := fun _ _ ↦ by simp [Algebra.mul_smul_comm] }⟩⟩

@[simp] theorem smulR_toLinearMap_apply (r : R) (φ : WeylDualHom R σ P) (p : P) :
    (r • φ).toLinearMap p = r • φ.toLinearMap p := rfl

instance instModuleR : Module R (WeylDualHom R σ P) := Function.Injective.module R
  ⟨⟨toLinearMap, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ h ↦ WeylDualHom.ext h) (fun _ _ ↦ rfl)

instance instIsScalarTowerR : IsScalarTower R (WeylAlgebra R σ) (WeylDualHom R σ P) :=
  ⟨fun _ _ _ ↦ by ext p; simp [Algebra.mul_smul_comm]⟩
end Instances
section Operations
variable {R σ P Q S : Type*} [CommRing R] [AddCommGroup P] [Module (WeylAlgebra R σ) P]
  [AddCommGroup Q] [Module (WeylAlgebra R σ) Q] [AddCommGroup S] [Module (WeylAlgebra R σ) S]

/-- Contravariant pullback along a `WeylAlgebra R σ`-linear map `f : P →ₗ[WeylAlgebra R σ] Q`. -/
@[expose] def precomp (f : P →ₗ[WeylAlgebra R σ] Q) :
    WeylDualHom R σ Q →ₗ[WeylAlgebra R σ] WeylDualHom R σ P :=
  { toFun := fun φ ↦ ⟨φ.toLinearMap.comp f⟩, map_add' := fun _ _ ↦ by ext p; simp,
    map_smul' := fun _ _ ↦ by ext p; simp }

@[simp] theorem precomp_apply (f : P →ₗ[WeylAlgebra R σ] Q) (φ : WeylDualHom R σ Q) (p : P) :
    (precomp f φ).toLinearMap p = φ.toLinearMap (f p) := rfl

@[simp] theorem precomp_id :
    precomp (LinearMap.id : P →ₗ[WeylAlgebra R σ] P) = LinearMap.id := by ext φ p; rfl

/-- Contravariant functoriality of `precomp` with respect to linear map composition. -/
theorem precomp_comp (g : Q →ₗ[WeylAlgebra R σ] S) (f : P →ₗ[WeylAlgebra R σ] Q) :
    precomp (g.comp f) = (precomp f).comp (precomp g) := by ext φ p; rfl

/-- Converting a `WeylAlgebra R σ`-linear equivalence `P ≃ₗ Q` into a dual linear equivalence. -/
@[expose] def precompEquiv (e : P ≃ₗ[WeylAlgebra R σ] Q) :
    WeylDualHom R σ Q ≃ₗ[WeylAlgebra R σ] WeylDualHom R σ P where
  toLinearMap := precomp e.toLinearMap; invFun := precomp e.symm.toLinearMap
  left_inv _ := by ext p; simp
  right_inv _ := by ext q; simp

@[simp] theorem precompEquiv_apply (e : P ≃ₗ[WeylAlgebra R σ] Q) (φ : WeylDualHom R σ Q) :
    precompEquiv e φ = precomp e.toLinearMap φ := rfl

variable (R σ P) in
/-- Canonical bidual evaluation `P →ₗ[WeylAlgebra R σ] WeylDualHom R σ (WeylDualHom R σ P)`. -/
@[expose] def bidualEval : P →ₗ[WeylAlgebra R σ] WeylDualHom R σ (WeylDualHom R σ P) where
  toFun p := ⟨{ toFun := fun φ ↦ twist (φ.toLinearMap p),
                map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }⟩
  map_add' _ _ := by ext φ; simp
  map_smul' _ _ := by ext φ; simp

@[simp] theorem bidualEval_apply (p : P) (φ : WeylDualHom R σ P) :
    (bidualEval R σ P p).toLinearMap φ = twist (φ.toLinearMap p) := rfl

/-- Naturality of `bidualEval` with respect to `WeylAlgebra R σ`-linear maps `f : P →ₗ Q`. -/
theorem precomp_precomp_bidualEval (f : P →ₗ[WeylAlgebra R σ] Q) (p : P) :
    precomp (precomp f) (bidualEval R σ P p) = bidualEval R σ Q (f p) := rfl
end Operations
section FiniteProjective
private def finDualEquiv (R σ : Type*) [CommRing R] (r : ℕ) :
    WeylDualHom R σ (Fin r → WeylAlgebra R σ) ≃ₗ[WeylAlgebra R σ] (Fin r → WeylAlgebra R σ) where
  toFun φ i := twist (φ.toLinearMap (Pi.single i 1))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun v := ⟨{ toFun := fun x ↦ ∑ i : Fin r, x i * twist (v i),
                 map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib],
                 map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul,
                   RingHom.id_apply, Finset.mul_sum, mul_assoc] }⟩
  left_inv φ := WeylDualHom.ext (LinearMap.ext fun x ↦ by
    classical
    have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : WeylAlgebra R σ) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hx]
    simp [map_sum, smul_eq_mul])
  right_inv v := by classical ext i; simp [Pi.single_apply]

private theorem bidualEval_bijective_fin (R σ : Type*) [CommRing R] (r : ℕ) :
    Function.Bijective (bidualEval R σ (Fin r → WeylAlgebra R σ)) := by
  let e := finDualEquiv R σ r; let f := e.toLinearMap.comp (precomp e.symm.toLinearMap)
  have hcomp : f.comp (bidualEval R σ (Fin r → WeylAlgebra R σ)) = LinearMap.id := by
    classical
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simp [f, e, finDualEquiv, Pi.single_apply, apply_ite]
  have hbij : Function.Bijective (f ∘ bidualEval R σ (Fin r → WeylAlgebra R σ)) := by
    rw [← LinearMap.coe_comp, hcomp]; exact Function.bijective_id
  exact (Function.Bijective.of_comp_iff'
    (e.bijective.comp (precompEquiv e.symm).bijective) _).mp hbij

variable {R σ : Type*} [CommRing R]
private theorem exists_fin_retract (P : Type*) [AddCommGroup P] [Module (WeylAlgebra R σ) P]
    [Module.Finite (WeylAlgebra R σ) P] [Module.Projective (WeylAlgebra R σ) P] :
    ∃ (r : ℕ) (π : (Fin r → WeylAlgebra R σ) →ₗ[WeylAlgebra R σ] P)
      (s : P →ₗ[WeylAlgebra R σ] Fin r → WeylAlgebra R σ), π.comp s = LinearMap.id := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' (WeylAlgebra R σ) P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ; exact ⟨r, π, s, hs⟩

/-- If `P` is finite projective over `WeylAlgebra R σ`, then so is `WeylDualHom R σ P`. -/
instance instModuleFinite {P : Type*} [AddCommGroup P] [Module (WeylAlgebra R σ) P]
    [Module.Finite (WeylAlgebra R σ) P] [Module.Projective (WeylAlgebra R σ) P] :
    Module.Finite (WeylAlgebra R σ) (WeylDualHom R σ P) := by
  obtain ⟨r, π, s, hs⟩ := exists_fin_retract (R := R) (σ := σ) P
  have := Module.Finite.equiv (finDualEquiv R σ r).symm
  exact Module.Finite.of_surjective (precomp s) fun φ ↦
    ⟨precomp π φ, by ext p; exact congrArg φ.toLinearMap (LinearMap.congr_fun hs p)⟩

/-- If `P` is finite projective over `WeylAlgebra R σ`, then `WeylDualHom R σ P` is projective. -/
instance instModuleProjective {P : Type*} [AddCommGroup P] [Module (WeylAlgebra R σ) P]
    [Module.Finite (WeylAlgebra R σ) P] [Module.Projective (WeylAlgebra R σ) P] :
    Module.Projective (WeylAlgebra R σ) (WeylDualHom R σ P) := by
  obtain ⟨r, π, s, hs⟩ := exists_fin_retract (R := R) (σ := σ) P
  have := Module.Projective.of_equiv' (finDualEquiv R σ r).symm
  exact Module.Projective.of_split (precomp π) (precomp s) (by rw [← precomp_comp, hs, precomp_id])

/-- On any finite projective left `WeylAlgebra R σ`-module `P`, `bidualEval R σ P` is bijective. -/
theorem bidualEval_bijective_of_finite_projective (P : Type*) [AddCommGroup P]
    [Module (WeylAlgebra R σ) P] [Module.Finite (WeylAlgebra R σ) P]
    [Module.Projective (WeylAlgebra R σ) P] : Function.Bijective (bidualEval R σ P) := by
  obtain ⟨r, π, s, hs⟩ := exists_fin_retract (R := R) (σ := σ) P
  have hbij := bidualEval_bijective_fin R σ r
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun Φ ↦ ?_⟩
  · have hq : bidualEval R σ (Fin r → WeylAlgebra R σ) (s p₁) =
        bidualEval R σ (Fin r → WeylAlgebra R σ) (s p₂) := by
      rw [← precomp_precomp_bidualEval s p₁, ← precomp_precomp_bidualEval s p₂, hp]
    exact ((LinearMap.congr_fun hs p₁).symm.trans (congrArg π (hbij.1 hq))).trans
      (LinearMap.congr_fun hs p₂)
  · obtain ⟨q, hq⟩ := hbij.2 (precomp (precomp s) Φ)
    have hpre : (precomp (precomp π)).comp (precomp (precomp s)) = LinearMap.id := by
      rw [← precomp_comp, ← precomp_comp, hs, precomp_id, precomp_id]
    exact ⟨π q, by rw [← precomp_precomp_bidualEval π q, hq]; exact LinearMap.congr_fun hpre Φ⟩

/-- Canonical biduality equivalence for a finite projective left `WeylAlgebra R σ`-module `P`. -/
noncomputable def bidualEvalEquiv (P : Type*) [AddCommGroup P] [Module (WeylAlgebra R σ) P]
    [Module.Finite (WeylAlgebra R σ) P] [Module.Projective (WeylAlgebra R σ) P] :
    P ≃ₗ[WeylAlgebra R σ] WeylDualHom R σ (WeylDualHom R σ P) :=
  LinearEquiv.ofBijective (bidualEval R σ P) (bidualEval_bijective_of_finite_projective P)

@[simp] theorem bidualEvalEquiv_apply (P : Type*) [AddCommGroup P] [Module (WeylAlgebra R σ) P]
    [Module.Finite (WeylAlgebra R σ) P] [Module.Projective (WeylAlgebra R σ) P] (p : P) :
    bidualEvalEquiv P p = bidualEval R σ P p := by simp [bidualEvalEquiv]
end FiniteProjective
end WeylDualHom
end WeylDualHom

/-! ### 3. Finite Projective Resolutions, `Ext` Identification, and Dual-Resolution Biduality -/

section HomologicalDuality
open CategoryTheory Limits CochainComplex

/-- Right multiplication by `twist w` as a morphism in `ModuleCat (WeylAlgebra R σ)`. -/
@[expose] def rightTransposeEndHom (R σ : Type u) [CommRing R] (w : WeylAlgebra R σ) :
    ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ) ⟶
      ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ) := ModuleCat.ofHom
  { toFun := fun x ↦ x * (transposeAlgEquiv R σ w).unop, map_add' := fun _ _ ↦ add_mul _ _ _,
    map_smul' := fun _ _ ↦ by simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }

@[simp] theorem rightTransposeEndHom_apply (R σ : Type u) [CommRing R] (w x : WeylAlgebra R σ) :
    rightTransposeEndHom R σ w x = x * twist w := rfl

/-- Bounded projective resolution of length at most `n` of a left `A`-module `M` by finitely
generated projective `A`-modules. -/
structure FiniteProjResolution (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module A M]
    (n : ℕ) where
  /-- Degree-`k` module in the projective resolution. -/
  obj : ℕ → Type v
  /-- `AddCommGroup` structure on each `obj k`. -/
  addCommGroup : ∀ k, AddCommGroup (obj k)
  /-- Left `A`-module structure on each `obj k`. -/
  module : ∀ k, Module A (obj k)
  /-- Finite generation of each `obj k` over `A`. -/
  finite : ∀ k, Module.Finite A (obj k)
  /-- Projectivity of each `obj k` over `A`. -/
  projective : ∀ k, Module.Projective A (obj k)
  /-- Vanishing (`Subsingleton`) beyond degree `n`. -/
  subsingleton_of_gt : ∀ k, n < k → Subsingleton (obj k)
  /-- Augmentation homomorphism `obj 0 →ₗ[A] M`. -/
  aug : obj 0 →ₗ[A] M
  /-- Differential `obj (k + 1) →ₗ[A] obj k` at degree `k`. -/
  diff : ∀ k, obj (k + 1) →ₗ[A] obj k
  /-- Surjectivity of the augmentation `aug`. -/
  surjective_aug : Function.Surjective aug
  /-- Exactness of `obj 1 → obj 0 → M`. -/
  exact_zero : Function.Exact (diff 0) aug
  /-- Exactness of `obj (k + 2) → obj (k + 1) → obj k`. -/
  exact_succ : ∀ k, Function.Exact (diff (k + 1)) (diff k)

attribute [instance] FiniteProjResolution.addCommGroup FiniteProjResolution.module
  FiniteProjResolution.finite FiniteProjResolution.projective

namespace FiniteProjResolution

/-- Existence of a finite projective resolution of length `n` for any finitely generated module `M`
over a Noetherian ring `A` with `HasProjectiveDimensionLE (ModuleCat.of A M) n`. -/
theorem exists_of_hasProjectiveDimensionLE {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    [Module A M] [Small.{v} A] [IsNoetherianRing A] [Module.Finite A M] (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of A M) n] : Nonempty (FiniteProjResolution A M n) := by
  induction n generalizing M with
  | zero =>
    have hproj : Module.Projective A M := (IsProjective.iff_projective (R := A) M).mpr
      ((CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of A M)).mpr
        inferInstance)
    refine ⟨{
      obj := (fun | 0 => M | _ + 1 => PUnit.{v + 1})
      addCommGroup := (fun | 0 => inferInstance | _ + 1 => inferInstance)
      module := (fun | 0 => inferInstance | _ + 1 => inferInstance)
      finite := (fun | 0 => inferInstance | _ + 1 => Module.Finite.of_finite)
      projective := (fun | 0 => hproj | _ + 1 => ⟨⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩)
      subsingleton_of_gt := (fun
        | 0, hk => (Nat.not_lt_zero 0 hk).elim
        | _ + 1, _ => inferInstance)
      aug := LinearMap.id, diff := fun _ ↦ 0, surjective_aug := Function.surjective_id
      exact_zero := fun _ ↦ ⟨fun hm ↦ ⟨PUnit.unit, by simpa using hm.symm⟩,
        fun ⟨_, hy⟩ ↦ by simpa using hy.symm⟩
      exact_succ := fun _ _ ↦ ⟨fun _ ↦ ⟨PUnit.unit, rfl⟩, fun _ ↦ rfl⟩ }⟩
  | succ n ih =>
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A M
    let e := Shrink.linearEquiv.{v} A (Fin r → A); let g := f.comp e.toLinearMap
    have hg : Function.Surjective g := hf.comp e.surjective
    have _ : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker g)) n :=
      (LinearMap.hasProjectiveDimensionLE_succ_iff_ker hg n).mp inferInstance
    obtain ⟨PK⟩ := ih (M := LinearMap.ker g)
    refine ⟨{
      obj := (fun | 0 => Shrink.{v} (Fin r → A) | k + 1 => PK.obj k)
      addCommGroup := (fun | 0 => inferInstance | k + 1 => PK.addCommGroup k)
      module := (fun | 0 => inferInstance | k + 1 => PK.module k)
      finite := (fun | 0 => Module.Finite.equiv e.symm | k + 1 => PK.finite k)
      projective := (fun | 0 => Module.Projective.of_equiv' e.symm | k + 1 => PK.projective k)
      subsingleton_of_gt := (fun
        | 0, hk => (Nat.not_lt_zero _ hk).elim
        | k + 1, hk => PK.subsingleton_of_gt k (Nat.succ_lt_succ_iff.mp hk))
      aug := g, diff := (fun | 0 => (LinearMap.ker g).subtype.comp PK.aug | k + 1 => PK.diff k)
      surjective_aug := hg
      exact_zero := fun x ↦ ⟨fun hx ↦ let ⟨y, hy⟩ := PK.surjective_aug ⟨x, hx⟩
        ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ by subst hy; exact (PK.aug y).2⟩
      exact_succ := (fun
        | 0 => fun y ↦ ⟨fun hy ↦ (PK.exact_zero y).mp (Subtype.ext hy),
          fun ⟨z, hz⟩ ↦ by subst hz; exact congrArg Subtype.val ((PK.exact_zero _).mpr ⟨z, rfl⟩)⟩
        | k + 1 => PK.exact_succ k) }⟩

/-- Transfer a `FiniteProjResolution` across a linear equivalence `M ≃ₗ[A] N`. -/
@[expose] def mapEquiv {A : Type u} [Ring A] {M N : Type v} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {n : ℕ} (e : M ≃ₗ[A] N)
    (P : FiniteProjResolution A M n) : FiniteProjResolution A N n where
  obj := P.obj; addCommGroup := P.addCommGroup; module := P.module; finite := P.finite
  projective := P.projective; subsingleton_of_gt := P.subsingleton_of_gt
  aug := e.toLinearMap.comp P.aug; diff := P.diff
  surjective_aug := e.surjective.comp P.surjective_aug
  exact_zero x := by simpa [LinearMap.comp_apply, e.map_eq_zero_iff] using P.exact_zero x
  exact_succ := P.exact_succ

private theorem toComplex_zero {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (P : FiniteProjResolution A M n) (k : ℕ) :
    ModuleCat.ofHom (P.diff (k + 1)) ≫ ModuleCat.ofHom (P.diff k) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp [(P.exact_succ k).apply_apply_eq_zero x])

private noncomputable def toComplex {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    [Module A M] {n : ℕ} (P : FiniteProjResolution A M n) : ChainComplex (ModuleCat.{v} A) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of A (P.obj k)) (fun k ↦ ModuleCat.ofHom (P.diff k))
    (toComplex_zero P)

private theorem toComplex_d {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]
    {n : ℕ} (P : FiniteProjResolution A M n) (k : ℕ) :
    (toComplex P).d (k + 1) k = ModuleCat.ofHom (P.diff k) :=
  ChainComplex.of_d (fun k ↦ ModuleCat.of A (P.obj k)) (fun k ↦ ModuleCat.ofHom (P.diff k)) k

/-- Convert a `FiniteProjResolution A M n` into a `CategoryTheory.ProjectiveResolution`. -/
noncomputable def toProjectiveResolution {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    [Module A M] {n : ℕ} (P : FiniteProjResolution A M n) :
    CategoryTheory.ProjectiveResolution (ModuleCat.of A M) where
  complex := toComplex P
  projective k := ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A (P.obj k))
  π := (ChainComplex.toSingle₀Equiv (toComplex P) (ModuleCat.of A M)).symm ⟨ModuleCat.ofHom P.aug,
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
      have hx : ((toComplex P).d 1 0) x = P.diff 0 x := by rw [toComplex_d]; rfl
      change P.aug (((toComplex P).d 1 0) x) = 0; rw [hx]
      exact P.exact_zero.apply_apply_eq_zero x)⟩
  quasiIso := @ChainComplex.quasiIso_toSingle₀Equiv_symm _ _ _ _ (toComplex P)
    (ModuleCat.ofHom P.aug) _ ((ModuleCat.epi_iff_surjective _).mpr P.surjective_aug)
    (ChainComplex.of_exact_d_one_zero _ _ (toComplex_zero P) _ (ModuleCat.hom_ext (LinearMap.ext
      P.exact_zero.apply_apply_eq_zero)) ((ShortComplex.moduleCat_exact_iff _).mpr fun x hx ↦
        (P.exact_zero x).mp hx)) fun k ↦ ChainComplex.of_exactAt_succ _ _ (toComplex_zero P) k
      ((ShortComplex.moduleCat_exact_iff _).mpr fun x hx ↦ (P.exact_succ k x).mp hx)
end FiniteProjResolution

section DualResolution
variable {R σ : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
  [Module (WeylAlgebra R σ) M] {n : ℕ}

/-- Dual differential `precomp (P.diff j)` along a finite projective resolution `P`. -/
@[expose] def dualProjDiff (P : FiniteProjResolution (WeylAlgebra R σ) M n) (j : ℕ) :
    WeylDualHom R σ (P.obj j) →ₗ[WeylAlgebra R σ] WeylDualHom R σ (P.obj (j + 1)) :=
  WeylDualHom.precomp (P.diff j)

@[simp] theorem dualProjDiff_apply (P : FiniteProjResolution (WeylAlgebra R σ) M n) (j : ℕ)
    (φ : WeylDualHom R σ (P.obj j)) (x : P.obj (j + 1)) :
    (dualProjDiff P j φ).toLinearMap x = φ.toLinearMap (P.diff j x) := rfl

/-- Ambient coboundary submodule in `WeylDualHom R σ (P.obj j)`. -/
@[expose] def dualProjCoboundarySubmodule (P : FiniteProjResolution (WeylAlgebra R σ) M n) :
    (j : ℕ) → Submodule (WeylAlgebra R σ) (WeylDualHom R σ (P.obj j))
  | 0 => ⊥ | j + 1 => LinearMap.range (dualProjDiff P j)

/-- Coboundaries as a submodule of `LinearMap.ker (dualProjDiff P j)`. -/
@[expose] def dualProjCoboundaries (P : FiniteProjResolution (WeylAlgebra R σ) M n) (j : ℕ) :
    Submodule (WeylAlgebra R σ) (LinearMap.ker (dualProjDiff P j)) :=
  (dualProjCoboundarySubmodule P j).comap (LinearMap.ker (dualProjDiff P j)).subtype

/-- Degree-`j` cohomology module `ker (dualProjDiff P j) ⧸ coboundaries` of the dual complex. -/
abbrev dualProjCochainH (P : FiniteProjResolution (WeylAlgebra R σ) M n) (j : ℕ) : Type u :=
  LinearMap.ker (dualProjDiff P j) ⧸ dualProjCoboundaries P j

private theorem extMk_zero_eq_zero_iff {C : Type*} [Category C] [Abelian C] [HasExt C]
    {X Y : C} (Q : ProjectiveResolution X) (f : Q.complex.X 0 ⟶ Y) (hf : Q.complex.d 1 0 ≫ f = 0) :
    Q.extMk f 1 rfl hf = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  simp only [ProjectiveResolution.extMk, ← Q.extEquivCohomologyClass.apply_eq_iff_eq,
    Equiv.apply_symm_apply, ProjectiveResolution.extEquivCohomologyClass_zero,
    HomComplex.CohomologyClass.mk_eq_zero_iff] at h
  rw [HomComplex.Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by lia)] at h; obtain ⟨g,
    hg⟩ := h
  rw [(CochainComplex.isZero_of_isStrictlyLE Q.cochainComplex 0 1 (by lia)).eq_of_src g 0,
    Limits.comp_zero] at hg
  exact (cancel_epi (Q.cochainComplexXIso (-0) 0 rfl).hom).mp (by simpa using hg.symm)

private abbrev dualToComplexMor (P : FiniteProjResolution (WeylAlgebra R σ) M n) (j : ℕ)
    (φ : WeylDualHom R σ (P.obj j)) : P.toProjectiveResolution.complex.X j ⟶
      ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ) := ModuleCat.ofHom φ.toLinearMap

private theorem dualProjDiff_eq_comp (P : FiniteProjResolution (WeylAlgebra R σ) M n) (j : ℕ)
    (g : P.toProjectiveResolution.complex.X j ⟶ ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) :
    dualProjDiff P j ⟨g.hom⟩ = ⟨(P.toProjectiveResolution.complex.d (j + 1) j ≫ g).hom⟩ := by
  change dualProjDiff P j ⟨g.hom⟩ = ⟨((FiniteProjResolution.toComplex P).d (j + 1) j ≫ g).hom⟩
  rw [FiniteProjResolution.toComplex_d]; rfl

private theorem dualProjToExtCycle_cond (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (j : ℕ) (φ : LinearMap.ker (dualProjDiff P j)) :
    P.toProjectiveResolution.complex.d (j + 1) j ≫ dualToComplexMor P j φ.1 = 0 :=
  ModuleCat.hom_ext (congrArg WeylDualHom.toLinearMap
    ((dualProjDiff_eq_comp P j (dualToComplexMor P j φ.1)).symm.trans (LinearMap.mem_ker.mp φ.2)))

private noncomputable def dualProjToExtCycle (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (j : ℕ) : LinearMap.ker (dualProjDiff P j) →+ CategoryTheory.Abelian.Ext.{u}
      (ModuleCat.of (WeylAlgebra R σ) M) (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) j where
  toFun φ := P.toProjectiveResolution.extMk (dualToComplexMor P j φ.1) (j + 1) rfl
    (dualProjToExtCycle_cond P j φ)
  map_zero' := by change P.toProjectiveResolution.extMk (dualToComplexMor P j 0) (j + 1) rfl _ = 0
                  simp [show dualToComplexMor P j 0 = 0 from rfl]
  map_add' _ _ := by rw [ProjectiveResolution.add_extMk]; rfl

private theorem dualProjToExtCycle_smul (P : FiniteProjResolution (WeylAlgebra R σ) M n) (j : ℕ)
    (w : WeylAlgebra R σ) (φ : LinearMap.ker (dualProjDiff P j)) :
    dualProjToExtCycle P j (w • φ) = (dualProjToExtCycle P j φ).comp
      (CategoryTheory.Abelian.Ext.mk₀ (rightTransposeEndHom R σ w)) (add_zero j) := by
  change _ = (P.toProjectiveResolution.extMk (dualToComplexMor P j φ.1) (j + 1) rfl
    (dualProjToExtCycle_cond P j φ)).comp (CategoryTheory.Abelian.Ext.mk₀ (rightTransposeEndHom
      R σ w)) (add_zero j); rw [ProjectiveResolution.extMk_comp_mk₀]; rfl

private theorem dualProjToExtCycle_surjective (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (j : ℕ) : Function.Surjective (dualProjToExtCycle P j) := by
  intro α; obtain ⟨f, hf, hα⟩ := P.toProjectiveResolution.extMk_surjective α (j + 1) rfl
  exact ⟨⟨⟨f.hom⟩, by rw [LinearMap.mem_ker, dualProjDiff_eq_comp P j f, hf]; rfl⟩,
    by simpa [dualProjToExtCycle, show dualToComplexMor P j ⟨f.hom⟩ = f from rfl] using hα⟩

private theorem dualProjToExtCycle_eq_zero_iff (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (j : ℕ) (φ : LinearMap.ker (dualProjDiff P j)) :
    dualProjToExtCycle P j φ = 0 ↔ φ ∈ dualProjCoboundaries P j := by
  cases j with
  | zero =>
    change P.toProjectiveResolution.extMk (dualToComplexMor P 0 φ.1) 1 rfl
      (dualProjToExtCycle_cond P 0 φ) = 0 ↔ _; rw [extMk_zero_eq_zero_iff]
    refine ⟨fun h ↦ by rw [show φ = 0 from Subtype.ext (WeylDualHom.ext
        (congrArg ModuleCat.Hom.hom h))]; exact zero_mem _, fun h ↦ by
      have h0 : φ.1 = 0 := by simpa [dualProjCoboundaries, dualProjCoboundarySubmodule] using h
      exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp [dualToComplexMor, h0]; rfl)⟩
  | succ j =>
    change P.toProjectiveResolution.extMk (dualToComplexMor P (j + 1) φ.1) (j + 2) rfl
      (dualProjToExtCycle_cond P (j + 1) φ) = 0 ↔ _
    rw [P.toProjectiveResolution.extMk_eq_zero_iff _ _ rfl _ j rfl]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g.hom⟩, by rw [dualProjDiff_eq_comp P j g, hg]; rfl⟩,
      fun ⟨ψ, hψ⟩ ↦ ⟨dualToComplexMor P j ψ, ModuleCat.hom_ext (congrArg WeylDualHom.toLinearMap
        ((dualProjDiff_eq_comp P j (dualToComplexMor P j ψ)).symm.trans hψ))⟩⟩

/-- Canonical `AddEquiv` identifying `dualProjCochainH P j` with `Ext^j(M, WeylAlgebra R σ)`. -/
noncomputable def dualProjCochainHEquivExt (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (j : ℕ) : dualProjCochainH P j ≃+ CategoryTheory.Abelian.Ext.{u}
      (ModuleCat.of (WeylAlgebra R σ) M) (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) j :=
  AddEquiv.ofBijective (QuotientAddGroup.lift (dualProjCoboundaries P j).toAddSubgroup
    (dualProjToExtCycle P j) fun x hx ↦ (dualProjToExtCycle_eq_zero_iff P j x).mpr hx)
    ⟨(injective_iff_map_eq_zero _).mpr (fun x hx ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [Submodule.Quotient.mk_eq_zero]; exact (dualProjToExtCycle_eq_zero_iff P j x).mp hx),
      fun α ↦ let ⟨x, hx⟩ := dualProjToExtCycle_surjective P j α; ⟨Submodule.Quotient.mk x, hx⟩⟩

/-- Equivariance of `dualProjCochainHEquivExt` with respect to `rightTransposeEndHom`. -/
theorem dualProjCochainHEquivExt_smul (P : FiniteProjResolution (WeylAlgebra R σ) M n) (j : ℕ)
    (w : WeylAlgebra R σ) (x : dualProjCochainH P j) :
    dualProjCochainHEquivExt P j (w • x) = (dualProjCochainHEquivExt P j x).comp
      (CategoryTheory.Abelian.Ext.mk₀ (rightTransposeEndHom R σ w)) (add_zero j) := by
  induction x using Submodule.Quotient.induction_on with | H φ => exact dualProjToExtCycle_smul ..

private def dualHomCast (P : FiniteProjResolution (WeylAlgebra R σ) M n) {a b : ℕ} (h : a = b) :
    WeylDualHom R σ (P.obj a) ≃ₗ[WeylAlgebra R σ] WeylDualHom R σ (P.obj b) := by
  subst h; exact .refl _ _

private theorem dualHomCast_trans (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : WeylDualHom R σ (P.obj a)) :
    dualHomCast P h₂ (dualHomCast P h₁ x) = dualHomCast P (h₁.trans h₂) x := by subst h₁ h₂; rfl

private abbrev dualResObj (P : FiniteProjResolution (WeylAlgebra R σ) M n) (k : ℕ) : Type u :=
  ↥(if k ≤ n then (⊤ : Submodule (WeylAlgebra R σ) (WeylDualHom R σ (P.obj (n - k)))) else ⊥)

private noncomputable def dualResObjEquiv (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    {k : ℕ} (hk : k ≤ n) : dualResObj P k ≃ₗ[WeylAlgebra R σ] WeylDualHom R σ (P.obj (n - k)) :=
  (LinearEquiv.ofEq _ _ (ite_eq_left_iff.mpr fun h ↦ absurd hk h)).trans Submodule.topEquiv

private noncomputable def dualResObjBotEquiv (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    {k : ℕ} (hk : n < k) : dualResObj P k ≃ₗ[WeylAlgebra R σ] (Fin 0 → WeylAlgebra R σ) :=
  have : Subsingleton (dualResObj P k) := (LinearEquiv.ofEq _ _
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_lt hk))).subsingleton
  { toFun := 0, invFun := 0, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
    left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }

private theorem dualProjDiff_top_eq_zero (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (φ : WeylDualHom R σ (P.obj n)) : dualProjDiff P n φ = 0 := by
  have := P.subsingleton_of_gt (n + 1) (Nat.lt_succ_self n)
  ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]

private noncomputable def dualResAug (P : FiniteProjResolution (WeylAlgebra R σ) M n) :
    dualResObj P 0 →ₗ[WeylAlgebra R σ] dualProjCochainH P n :=
  (dualProjCoboundaries P n).mkQ.comp ((LinearMap.id.codRestrict _ fun φ ↦
    LinearMap.mem_ker.mpr (dualProjDiff_top_eq_zero P φ)).comp ((dualHomCast P
      (Nat.sub_zero n)).toLinearMap.comp (dualResObjEquiv P (Nat.zero_le n)).toLinearMap))

private noncomputable def dualResDiff (P : FiniteProjResolution (WeylAlgebra R σ) M n) (k : ℕ) :
    dualResObj P (k + 1) →ₗ[WeylAlgebra R σ] dualResObj P k :=
  if hk : k + 1 ≤ n then (dualResObjEquiv P (Nat.le_of_succ_le hk)).symm.toLinearMap.comp
    ((dualHomCast P (by omega : n - (k + 1) + 1 = n - k)).toLinearMap.comp
      ((dualProjDiff P (n - (k + 1))).comp (dualResObjEquiv P hk).toLinearMap)) else 0

private theorem dualResDiff_eq_zero (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    {k : ℕ} (hk : ¬k + 1 ≤ n) : dualResDiff P k = 0 :=
  by rw [dualResDiff, dite_eq_right_of_eq_false (eq_false hk)]

private theorem dualHomCast_dualResDiff (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    {k j : ℕ} (hk : k + 1 ≤ n) (hj : n - (k + 1) = j) (y : dualResObj P (k + 1)) :
    dualHomCast P (by omega : n - k = j + 1) (dualResObjEquiv P (Nat.le_of_succ_le hk)
      (dualResDiff P k y)) = dualProjDiff P j (dualHomCast P hj (dualResObjEquiv P hk y)) := by
  rw [dualResDiff, dite_eq_left_of_eq_true (eq_true hk), LinearMap.comp_apply, LinearEquiv.coe_coe,
    (dualResObjEquiv P _).apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    dualHomCast_trans]; subst hj; rfl

private theorem dualResDiff_eq_zero_ker (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    {k j : ℕ} (hk : k + 1 ≤ n) (hj : n - (k + 1) = j) {y : dualResObj P (k + 1)}
    (hy : dualResDiff P k y = 0) :
    dualHomCast P hj (dualResObjEquiv P hk y) ∈ LinearMap.ker (dualProjDiff P j) := by
  rw [LinearMap.mem_ker, ← dualHomCast_dualResDiff P hk hj y, hy, map_zero, map_zero]

private theorem dualRes_exact_succ (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvan : ∀ j < n, Subsingleton (dualProjCochainH P j)) (k : ℕ) (y : dualResObj P (k + 1)) :
    dualResDiff P k y = 0 ↔ ∃ z : dualResObj P (k + 2), dualResDiff P (k + 1) z = y := by
  by_cases hk1 : k + 1 ≤ n
  · by_cases hk2 : k + 2 ≤ n
    · obtain ⟨j, hj⟩ : ∃ j, n - (k + 2) = j := ⟨_, rfl⟩; have hj1 : n - (k + 1) = j + 1 := by omega
      refine ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · have : Subsingleton (dualProjCochainH P (j + 1)) := hvan (j + 1) (by omega)
        obtain ⟨χ, hχ⟩ : (⟨dualHomCast P hj1 (dualResObjEquiv P hk1 y), dualResDiff_eq_zero_ker P
            hk1 hj1 hy⟩ : LinearMap.ker (dualProjDiff P (j + 1))) ∈ dualProjCoboundaries P (j +
              1) := (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
        exact ⟨(dualResObjEquiv P hk2).symm ((dualHomCast P hj).symm χ), (dualResObjEquiv P
          hk1).injective ((dualHomCast P hj1).injective
            (by rw [dualHomCast_dualResDiff P hk2 hj]; simpa using hχ))⟩
      · subst hz; apply (dualResObjEquiv P (Nat.le_of_succ_le hk1)).injective
        apply (dualHomCast P (by omega : n - k = j + 2)).injective
        rw [dualHomCast_dualResDiff P hk1 hj1, dualHomCast_dualResDiff P hk2 hj, map_zero]
        ext x; simp [(P.exact_succ j).apply_apply_eq_zero x]
    · rw [dualResDiff_eq_zero P hk2]; refine ⟨fun hy ↦ ⟨0, ?_⟩, fun ⟨_, hz⟩ ↦ by subst hz; simp⟩
      have h0 : n - (k + 1) = 0 := by omega
      have : Subsingleton (dualProjCochainH P 0) := hvan 0 (by omega)
      have hψ0 : dualHomCast P h0 (dualResObjEquiv P hk1 y) = 0 := by
        simpa [dualProjCoboundaries, dualProjCoboundarySubmodule] using
          (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim (Submodule.Quotient.mk
            ⟨_, dualResDiff_eq_zero_ker P hk1 h0 hy⟩ : dualProjCochainH P 0) 0)
      exact ((dualResObjEquiv P hk1).injective ((dualHomCast P h0).injective
        (by simpa using hψ0))).symm
  · have := (dualResObjBotEquiv P (Nat.lt_of_not_ge hk1)).subsingleton
    rw [dualResDiff_eq_zero P hk1, dualResDiff_eq_zero P (by omega : ¬k + 2 ≤ n)]
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩

private noncomputable def dualResRaw (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvan : ∀ j < n, Subsingleton (dualProjCochainH P j)) :
    FiniteProjResolution (WeylAlgebra R σ) (dualProjCochainH P n) n where
  obj := dualResObj P; addCommGroup := inferInstance; module := inferInstance
  finite k := if hk : k ≤ n then Module.Finite.equiv (dualResObjEquiv P hk).symm
    else Module.Finite.equiv (dualResObjBotEquiv P (Nat.lt_of_not_ge hk)).symm
  projective k := if hk : k ≤ n then Module.Projective.of_equiv' (dualResObjEquiv P hk).symm
    else Module.Projective.of_equiv' (dualResObjBotEquiv P (Nat.lt_of_not_ge hk)).symm
  subsingleton_of_gt _ hk := (dualResObjBotEquiv P hk).subsingleton
  aug := dualResAug P; diff := dualResDiff P
  surjective_aug := fun q ↦ by
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨(dualResObjEquiv P (Nat.zero_le n)).symm ((dualHomCast P (Nat.sub_zero n)).symm φ),
      by change Submodule.Quotient.mk (⟨_, _⟩ : LinearMap.ker (dualProjDiff P n)) =
           Submodule.Quotient.mk ⟨φ, hφ⟩
         simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
           LinearMap.id_apply]⟩
  exact_zero x := by
    let φ := dualHomCast P (Nat.sub_zero n) (dualResObjEquiv P (Nat.zero_le n) x)
    change Submodule.Quotient.mk (⟨φ, LinearMap.mem_ker.mpr (dualProjDiff_top_eq_zero P φ)⟩ :
      LinearMap.ker (dualProjDiff P n)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]; cases n with
    | zero =>
      rw [dualResDiff_eq_zero P (by omega)]; simp only [dualProjCoboundaries,
        dualProjCoboundarySubmodule, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot]
      exact ⟨fun h ↦ ⟨0, ((dualResObjEquiv P (Nat.zero_le 0)).injective
        (by simpa [φ] using h)).symm⟩, fun ⟨_, hy⟩ ↦ by subst hy; simp [φ]⟩
    | succ m =>
      simp only [dualProjCoboundaries, dualProjCoboundarySubmodule, Submodule.mem_comap,
        Submodule.coe_subtype, LinearMap.mem_range]
      have hk1 : (1 : ℕ) ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hm : m + 1 - 1 = m := by omega
      exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(dualResObjEquiv P hk1).symm ((dualHomCast P hm).symm ψ),
        (dualResObjEquiv P (Nat.zero_le (m + 1))).injective ((dualHomCast P (Nat.sub_zero
          (m + 1))).injective (by rw [dualHomCast_dualResDiff P hk1 hm]; simpa [φ] using hψ))⟩,
        fun ⟨y, hy⟩ ↦ by subst hy; exact ⟨dualHomCast P hm (dualResObjEquiv P hk1 y),
          (dualHomCast_dualResDiff P hk1 hm y).symm⟩⟩
  exact_succ := dualRes_exact_succ P hvan

/-- Construct a finite projective resolution of `dualProjCochainH P n` of length `n` from a
resolution `P` of `M` whose lower dual cohomology vanishes (`j < n`). -/
noncomputable def dualFiniteProjResolution (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvan : ∀ j < n, Subsingleton (dualProjCochainH P j)) :
    FiniteProjResolution (WeylAlgebra R σ) (dualProjCochainH P n) n := dualResRaw P hvan

private noncomputable def bidualTopEquiv (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvan : ∀ j < n, Subsingleton (dualProjCochainH P j)) :
    P.obj 0 ≃ₗ[WeylAlgebra R σ] WeylDualHom R σ ((dualResRaw P hvan).obj n) :=
  (WeylDualHom.bidualEvalEquiv (P.obj 0)).trans (WeylDualHom.precompEquiv
    ((dualResObjEquiv P (le_refl n)).trans (dualHomCast P (Nat.sub_self n))))

private noncomputable def bidualTopQmap (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvan : ∀ j < n, Subsingleton (dualProjCochainH P j)) :
    P.obj 0 →ₗ[WeylAlgebra R σ] dualProjCochainH (dualResRaw P hvan) n :=
  let Q := dualResRaw P hvan
  (dualProjCoboundaries Q n).mkQ.comp ((LinearMap.id.codRestrict _ fun φ ↦
    LinearMap.mem_ker.mpr (dualProjDiff_top_eq_zero Q φ)).comp (bidualTopEquiv P hvan).toLinearMap)

private theorem bidual_ker_eq (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvan : ∀ j < n, Subsingleton (dualProjCochainH P j)) :
    LinearMap.ker P.aug = LinearMap.ker (bidualTopQmap P hvan) := by
  let Q := dualResRaw P hvan; let e₀ := bidualTopEquiv P hvan
  rw [LinearMap.exact_iff.mp P.exact_zero]; ext p
  change p ∈ LinearMap.range (P.diff 0) ↔
    (Submodule.Quotient.mk (⟨e₀ p, _⟩ : LinearMap.ker (dualProjDiff Q n))) = 0
  rw [Submodule.Quotient.mk_eq_zero]; cases n with
  | zero =>
    have := P.subsingleton_of_gt 1 (Nat.lt_succ_self 0); simp only [dualProjCoboundaries,
      dualProjCoboundarySubmodule, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
      EmbeddingLike.map_eq_zero_iff, LinearMap.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ by simpa [Subsingleton.elim y 0] using hy.symm, fun h ↦ ⟨0, by simp [h]⟩⟩
  | succ m =>
    let e₁ : P.obj 1 ≃ₗ[WeylAlgebra R σ] WeylDualHom R σ (Q.obj m) :=
      (WeylDualHom.bidualEvalEquiv (P.obj 1)).trans (WeylDualHom.precompEquiv
        ((dualResObjEquiv P (Nat.le_succ m)).trans (dualHomCast P (by omega : m + 1 - m = 1))))
    simp only [dualProjCoboundaries, dualProjCoboundarySubmodule, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range]
    have hc (p₁ : P.obj 1) (qn : Q.obj (m + 1)) :
        (dualProjDiff Q m (e₁ p₁)).toLinearMap qn = (e₀ (P.diff 0 p₁)).toLinearMap qn :=
      congrArg (fun f : P.obj 1 →ₗ[WeylAlgebra R σ] WeylAlgebra R σ ↦ twist (f p₁))
        (congrArg WeylDualHom.toLinearMap
          (dualHomCast_dualResDiff P (le_refl (m + 1)) (Nat.sub_self _) qn))
    exact ⟨fun ⟨p₁, hp₁⟩ ↦ ⟨e₁ p₁, by subst hp₁; ext qn; exact hc p₁ qn⟩,
      fun ⟨Φ, hΦ⟩ ↦ let ⟨p₁, hp₁⟩ := e₁.surjective Φ
        ⟨p₁, e₀.injective (by ext qn; rw [← hc p₁ qn, hp₁, hΦ])⟩⟩

private noncomputable def bidualEquivRaw (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvan : ∀ j < n, Subsingleton (dualProjCochainH P j)) :
    M ≃ₗ[WeylAlgebra R σ] dualProjCochainH (dualResRaw P hvan) n :=
  have hsurj : Function.Surjective (bidualTopQmap P hvan) := fun q ↦ by
    obtain ⟨⟨Φ, hΦ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨p, hp⟩ := (bidualTopEquiv P hvan).surjective Φ
    exact ⟨p, by change Submodule.Quotient.mk (⟨bidualTopEquiv P hvan p, _⟩ : LinearMap.ker
      (dualProjDiff (dualResRaw P hvan) n)) = Submodule.Quotient.mk ⟨Φ, hΦ⟩; simp [hp]⟩
  (P.aug.quotKerEquivOfSurjective P.surjective_aug).symm.trans ((Submodule.quotEquivOfEq _ _
    (bidual_ker_eq P hvan)).trans ((bidualTopQmap P hvan).quotKerEquivOfSurjective hsurj))

/-- Biduality `M ≃ₗ dualProjCochainH (dualFiniteProjResolution P hvan) n`. -/
noncomputable def bidualEquivOfFiniteProjResolution
    (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvan : ∀ j < n, Subsingleton (dualProjCochainH P j)) :
    M ≃ₗ[WeylAlgebra R σ] dualProjCochainH (dualFiniteProjResolution P hvan) n := by
  unfold dualFiniteProjResolution; exact bidualEquivRaw P hvan

/-- If `D ≃+ Ext(M, A, n)` and `DD ≃+ Ext(D, A, n)` are equivariant and `Ext^j(M, A) = 0` for
`j < n` on a length-`n` finite projective resolution `P` of `M`, then `M ≃ₗ[WeylAlgebra R σ] DD`. -/
theorem nonempty_bidual_linearEquiv_of_extEquiv
    {D DD : Type u} [AddCommGroup D] [Module (WeylAlgebra R σ) D]
    [AddCommGroup DD] [Module (WeylAlgebra R σ) DD]
    (P : FiniteProjResolution (WeylAlgebra R σ) M n)
    (hvanExt : ∀ j < n, Subsingleton (CategoryTheory.Abelian.Ext.{u}
      (ModuleCat.of (WeylAlgebra R σ) M) (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) j))
    (eD : D ≃+ CategoryTheory.Abelian.Ext.{u}
      (ModuleCat.of (WeylAlgebra R σ) M) (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) n)
    (heD : ∀ (w : WeylAlgebra R σ) (d : D), eD (w • d) =
      (eD d).comp (CategoryTheory.Abelian.Ext.mk₀ (rightTransposeEndHom R σ w)) (add_zero n))
    (eDD : DD ≃+ CategoryTheory.Abelian.Ext.{u}
      (ModuleCat.of (WeylAlgebra R σ) D) (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) n)
    (heDD : ∀ (w : WeylAlgebra R σ) (dd : DD), eDD (w • dd) =
      (eDD dd).comp (CategoryTheory.Abelian.Ext.mk₀ (rightTransposeEndHom R σ w)) (add_zero n)) :
    Nonempty (M ≃ₗ[WeylAlgebra R σ] DD) := by
  have hvan : ∀ j < n, Subsingleton (dualProjCochainH P j) := fun j hj ↦
    (dualProjCochainHEquivExt P j).toEquiv.subsingleton_congr.mpr (hvanExt j hj)
  let hD : D ≃ₗ[WeylAlgebra R σ] dualProjCochainH P n :=
    { toAddEquiv := eD.trans (dualProjCochainHEquivExt P n).symm
      map_smul' := fun w d ↦ (dualProjCochainHEquivExt P n).injective
        (by simp [heD, dualProjCochainHEquivExt_smul]) }
  let QD := (dualFiniteProjResolution P hvan).mapEquiv hD.symm
  exact ⟨(bidualEquivOfFiniteProjResolution P hvan).trans
    { toAddEquiv := (dualProjCochainHEquivExt QD n).trans eDD.symm
      map_smul' := fun w x ↦ eDD.injective (by
        change eDD (eDD.symm (dualProjCochainHEquivExt QD n (w • x))) =
          eDD (w • eDD.symm (dualProjCochainHEquivExt QD n x))
        rw [eDD.apply_symm_apply, heDD, eDD.apply_symm_apply]
        exact dualProjCochainHEquivExt_smul QD n w x) }⟩
end DualResolution
end HomologicalDuality

/-! ### 4. Length-One Quotient Example over `WeylAlgebra ℚ (Fin 1)` -/

section LengthOneQuotient
private theorem pbwLinearMap_mul_D {K σ : Type*} [CommRing K]
    (c : MvPolynomial σ (MvPolynomial σ K)) (i : σ) :
    pbwLinearMap K σ c * D K i = pbwLinearMap K σ (c * MvPolynomial.X i) := by
  induction c using MvPolynomial.induction_on' with
  | monomial _ _ => rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      pbwLinearMap_monomial, pbwLinearMap_monomial, mul_assoc, ← DMonomial_single_one,
      ← DMonomial_add]
  | add _ _ hc₁ hc₂ => rw [add_mul, map_add, add_mul, map_add, hc₁, hc₂]

private theorem mul_D_injective_rat (i : Fin 1) :
    Function.Injective fun w : WeylAlgebra ℚ (Fin 1) ↦ w * D ℚ i := by
  intro w₁ w₂ h; obtain ⟨c₁, rfl⟩ := pbwLinearMap_surjective ℚ (Fin 1) w₁
  obtain ⟨c₂, rfl⟩ := pbwLinearMap_surjective ℚ (Fin 1) w₂
  exact congrArg (pbwLinearMap ℚ (Fin 1)) (mul_right_cancel₀ (MvPolynomial.X_ne_zero i)
    (pbwLinearMap_injective ℚ (Fin 1) (by simpa only [pbwLinearMap_mul_D] using h)))

private theorem one_notMem_span_D_rat : (1 : WeylAlgebra ℚ (Fin 1)) ∉
    Submodule.span (WeylAlgebra ℚ (Fin 1)) ({D ℚ 0} : Set (WeylAlgebra ℚ (Fin 1))) := by
  intro hm; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  have hev := congrArg (fun w : WeylAlgebra ℚ (Fin 1) ↦ toPolynomialEndAlgHom ℚ (Fin 1) w 1) ha
  simp only [smul_eq_mul, map_mul, toPolynomialEndAlgHom_D, mul_apply_eq_comp,
    MvPolynomial.weylPderiv_apply, map_one] at hev
  exact (by simpa using congrArg MvPolynomial.constantCoeff hev : False)

private theorem mulD_dual_twist (χ : WeylDualHom ℚ (Fin 1) (WeylAlgebra ℚ (Fin 1))) :
    twist (χ.toLinearMap (LinearMap.mulRight (WeylAlgebra ℚ (Fin 1)) (D ℚ 0) 1)) =
      -(twist (χ.toLinearMap 1) * D ℚ 0) := by
  have hm : χ.toLinearMap (D ℚ (0 : Fin 1) • (1 : WeylAlgebra ℚ (Fin 1))) =
      χ.toLinearMap (LinearMap.mulRight (WeylAlgebra ℚ (Fin 1)) (D ℚ 0) 1) := by simp
  rw [map_smul, smul_eq_mul] at hm; simpa [twist_mul, twist_D, mul_neg] using congrArg twist hm.symm

/-- Over `WeylAlgebra ℚ (Fin 1)`, the quotient module by the left ideal generated by `D ℚ 0`
admits a length-`1` finite projective resolution whose degree-`1` dual and bidual are nontrivial
and isomorphic to the quotient. -/
theorem exists_lengthOne_quotient_D_bidual_rat_fin_one :
    let I : Submodule (WeylAlgebra ℚ (Fin 1)) (WeylAlgebra ℚ (Fin 1)) :=
      Submodule.span (WeylAlgebra ℚ (Fin 1)) {D ℚ 0}
    ∃ (P : FiniteProjResolution (WeylAlgebra ℚ (Fin 1)) (WeylAlgebra ℚ (Fin 1) ⧸ I) 1)
      (hvan : ∀ j < 1, Subsingleton (dualProjCochainH P j)),
      Nontrivial (WeylAlgebra ℚ (Fin 1) ⧸ I) ∧ Nontrivial (dualProjCochainH P 1) ∧
        Nontrivial (dualProjCochainH (dualFiniteProjResolution P hvan) 1) ∧
        Nonempty ((WeylAlgebra ℚ (Fin 1) ⧸ I) ≃ₗ[WeylAlgebra ℚ (Fin 1)]
          dualProjCochainH (dualFiniteProjResolution P hvan) 1) := by
  intro I; let A := WeylAlgebra ℚ (Fin 1); let mulD : A →ₗ[A] A := LinearMap.mulRight A (D ℚ 0)
  have hMnt : Nontrivial (A ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr fun htop ↦
    one_notMem_span_D_rat ((Submodule.eq_top_iff'.mp htop) 1)
  let P : FiniteProjResolution A (A ⧸ I) 1 := {
    obj := (fun | 0 | 1 => A | _ + 2 => (Fin 0 → A))
    addCommGroup := (fun | 0 | 1 => inferInstance | _ + 2 => inferInstance)
    module := (fun | 0 | 1 => inferInstance | _ + 2 => inferInstance)
    finite := (fun | 0 | 1 => inferInstance | _ + 2 => inferInstance)
    projective := (fun | 0 | 1 => inferInstance | _ + 2 => inferInstance)
    subsingleton_of_gt := (fun | 0, hk | 1, hk => (by omega) | _ + 2, _ => inferInstance)
    aug := I.mkQ, diff := (fun | 0 => mulD | _ + 1 => 0), surjective_aug := I.mkQ_surjective
    exact_zero := fun x ↦ by simp only [I.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range,
      mulD, LinearMap.mulRight_apply]; exact Submodule.mem_span_singleton
    exact_succ := (fun
      | 0 => fun x ↦ ⟨fun hx ↦ ⟨0, (mul_D_injective_rat 0 ((hx : x * D ℚ 0 = 0).trans
          (zero_mul _).symm)).symm⟩, fun ⟨_, hy⟩ ↦ by subst hy; simp⟩
      | _ + 1 => fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ rfl⟩) }
  have hvan : ∀ j < 1, Subsingleton (dualProjCochainH P j) := by
    intro j hj; obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun ⟨φ, hφ⟩ _ ↦ ?_)
    have h0 : φ.toLinearMap (mulD 1) = 0 := congrArg
      (fun ψ : WeylDualHom ℚ (Fin 1) (P.obj 1) ↦ ψ.toLinearMap 1) (LinearMap.mem_ker.mp hφ)
    have htw := mulD_dual_twist φ; change twist (φ.toLinearMap (mulD 1)) = _ at htw
    rw [h0, twist_zero, zero_eq_neg] at htw
    have hφ1 : φ.toLinearMap 1 = 0 := by
      simpa [twist_twist] using congrArg twist (mul_D_injective_rat 0 (htw.trans (zero_mul _).symm))
    simp [show (⟨φ, hφ⟩ : LinearMap.ker (dualProjDiff P 0)) = 0 from Subtype.ext (WeylDualHom.ext
      (LinearMap.ext fun a ↦ by rw [← mul_one a, ← smul_eq_mul, map_smul, hφ1, smul_zero]; rfl))]
  let e := bidualEquivOfFiniteProjResolution P hvan; let φ₁ : WeylDualHom ℚ (Fin 1) A := ⟨.id⟩
  have hφ₁_ne : (Submodule.Quotient.mk ⟨φ₁, LinearMap.mem_ker.mpr
      (dualProjDiff_top_eq_zero P φ₁)⟩ : dualProjCochainH P 1) ≠ 0 := fun hz ↦ by
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    have h1 : ψ.toLinearMap (mulD 1) = 1 := by
      simpa [φ₁] using congrArg (fun k : WeylDualHom ℚ (Fin 1) (P.obj 1) ↦ k.toLinearMap 1) hψ
    have htw := mulD_dual_twist ψ; change twist (ψ.toLinearMap (mulD 1)) = _ at htw
    rw [h1, twist_one] at htw
    exact one_notMem_span_D_rat (Submodule.mem_span_singleton.mpr
      ⟨-twist (ψ.toLinearMap 1), by simpa [neg_mul] using htw.symm⟩)
  exact ⟨P, hvan, hMnt, ⟨⟨_, 0, hφ₁_ne⟩⟩, e.toEquiv.nontrivial_congr.mp hMnt, ⟨e⟩⟩
end LengthOneQuotient
end PaperLib.WeylAlgebra
