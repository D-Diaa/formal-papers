module

public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Anticanonical
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Basic
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.PolarizedModel
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity

/-!
# Kovács's Exterior Tangent Conjecture

This module formalizes **Kovács's exterior tangent conjecture** (1999) as canonical (Lean with
standard axioms)
`Prop` predicates following the `Mathlib` `RiemannHypothesis` pattern (`PaperLib/CONJECTURES.md`)
on top of `PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle`, together with its
constant-rank tangent bundle infrastructure, (under standard Lean axioms) conditional unification
corollaries, and
unconditional positive and sharpness witnesses:

1. **Dual rank invariance and the constant-rank tangent bundle**
   (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_dual_apply`,
   `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual`,
   `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerOneIso`,
   `AlgebraicGeometry.fixedRankRelativeTangent`):
   dualization preserves local rank for finite locally free sheaves, lifting to fixed-rank vector
   bundles and bundling $\mathcal{T}_{X/K} = (\Omega^1_{X/K})^\vee$ at constant rank $n$ whenever
   $X / K$ is smooth of relative dimension $n$.
2. **Canonical open conjecture predicates**
   (`AlgebraicGeometry.Scheme.KovacsExteriorTangentAt`,
   `AlgebraicGeometry.KovacsExteriorTangentConjecture`):
   for a smooth $K$-scheme $X$ of dimension $n$, `X.KovacsExteriorTangentAt K n` asserts that
   whenever a constant-rank ample vector bundle $\mathcal{E}$ of rank $r \ge p \ge 1$ admits a
   monomorphism $\bigwedge^p \mathcal{E} \hookrightarrow \bigwedge^p \mathcal{T}_{X/K}$, either
   $X \cong \mathbb{P}^n_K$ or ($2 \le n$, $p = n$, and $X$ is a smooth $n$-dimensional
   hyperquadric over $K$). `KovacsExteriorTangentConjecture K` quantifies this predicate over all
   smooth projective varieties of relative dimension $n \ge 1$ over an algebraically closed field
   $K$ of characteristic zero.
3. **Under standard Lean axioms, conditional unification corollaries**:
   specializing `KovacsExteriorTangentAt` at $p = 1$ rules out the hyperquadric branch and yields
   weak Andreatta–Wiśniewski
   (`isProjectiveSpaceOver_of_ample_tangent_subsheaf_of_kovacsExteriorTangentAt`),
   weak Wahl
   (`isProjectiveSpaceOver_of_ample_tangent_lineSubsheaf_of_kovacsExteriorTangentAt`),
   and Mori's theorem (`mori_of_kovacsExteriorTangentAt`,
   `mori_of_kovacsExteriorTangentConjecture`); specializing to
   $\mathcal{E} = \mathcal{L}^{\oplus p}$ yields the line-bundle direct-sum dichotomy
   (`isProjectiveSpaceOver_or_hyperquadric_of_lineSum_of_kovacsExteriorTangentAt`).
4. **Unconditional witnesses under standard Lean axioms and sharpness counterexample**:
   `projectiveSpace K n` and `projectiveLine K` satisfy `KovacsExteriorTangentAt` unconditionally,
   smooth hyperquadrics discharge the $p = n$ branch for $n \ge 2$
   (`kovacsExteriorTangentAt_of_isSmoothHyperquadricOver`), and the affine line
   $\mathbb{A}^1_K = \mathrm{Spec}(K[T_0])$ refutes `KovacsExteriorTangentAt K 1`
   (`not_kovacsExteriorTangentAt_mvPolynomial_one`), proving that properness is strictly necessary.

## Main declarations

- `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_dual_apply`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerOneIso`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerOneIso_hom_app_hom`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerOneIso_inv_app_hom`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual_def`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual_obj`.
- `AlgebraicGeometry.fixedRankRelativeTangent`,
  `AlgebraicGeometry.fixedRankRelativeTangent_def`,
  `AlgebraicGeometry.fixedRankRelativeTangent_obj`.
- `AlgebraicGeometry.Scheme.KovacsExteriorTangentAt`,
  `AlgebraicGeometry.Scheme.kovacsExteriorTangentAt_def`,
  `AlgebraicGeometry.Scheme.kovacsExteriorTangentAt_iff`,
  `AlgebraicGeometry.KovacsExteriorTangentConjecture`,
  `AlgebraicGeometry.kovacsExteriorTangentConjecture_def`,
  `AlgebraicGeometry.kovacsExteriorTangentConjecture_iff`.
- `AlgebraicGeometry.isProjectiveSpaceOver_of_kovacsExteriorTangentAt_of_ne`,
  `AlgebraicGeometry.isProjectiveSpaceOver_of_kovacsExteriorTangentAt_one`,
  `isProjectiveSpaceOver_of_ample_tangent_subsheaf_of_kovacsExteriorTangentAt`,
  `isProjectiveSpaceOver_of_ample_tangent_lineSubsheaf_of_kovacsExteriorTangentAt`,
  `AlgebraicGeometry.mori_of_kovacsExteriorTangentAt`,
  `AlgebraicGeometry.mori_of_kovacsExteriorTangentConjecture`,
  `isProjectiveSpaceOver_or_hyperquadric_of_lineSum_of_kovacsExteriorTangentAt`.
- `AlgebraicGeometry.kovacsExteriorTangentAt_of_isProjectiveSpaceOver`,
  `AlgebraicGeometry.kovacsExteriorTangentAt_projectiveSpace`,
  `AlgebraicGeometry.kovacsExteriorTangentAt_projectiveLine`,
  `AlgebraicGeometry.kovacsExteriorTangentAt_of_isSmoothHyperquadricOver`,
  `AlgebraicGeometry.not_kovacsExteriorTangentAt_mvPolynomial_one`.
-/

@[expose] public section

open CategoryTheory MonoidalClosed
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

/-! ### 1. Dual Rank Invariance, First Exterior Power Comparison, and Fixed-Rank Tangent Bundle -/

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

section DualAndExteriorOne

variable {X : Scheme.{u}}

/-- The dual $\mathcal{E}^\vee = \mathcal{H}om_{\mathcal{O}_X}(\mathcal{E}, \mathcal{O}_X)$ of a
finite locally free sheaf $\mathcal{E}$ has the same rank as $\mathcal{E}$ at every point. -/
@[simp, grind =]
theorem rank_dual_apply (E : FiniteLocallyFreeSheaf X) (x : X) :
    (dual E).rank x = E.rank x := by
  obtain ⟨U, hx, σ, hσ, hI⟩ := E.exists_generatingSections x
  let _ : Limits.HasBinaryProducts (Over U) :=
    Over.ConstructProducts.over_binaryProduct_of_pullback
  let _ : MonoidalCategory (_root_.SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf
      X.sheaf).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over U)
  let _ : MonoidalClosed (_root_.SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf
      X.sheaf).over U)) :=
    TauCeti.SheafOfModules.monoidalClosed (X.sheaf.over U)
  let eFree := asIso σ.π
  let uU := _root_.SheafOfModules.unit (X.ringCatSheaf.over U)
  let ePre : (ihom (_root_.SheafOfModules.free (R := X.ringCatSheaf.over U) σ.I)).obj uU ≅
      (ihom (E.obj.over U)).obj uU :=
    { hom := (pre eFree.inv).app uU
      inv := (pre eFree.hom).app uU
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, eFree.hom_inv_id, pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, eFree.inv_hom_id, pre_id]; rfl }
  let eDual : E.obj.over U ≅ (dual E).obj.over U :=
    eFree.symm ≪≫ (TauCeti.SheafOfModules.dualFreeIso (R := X.sheaf.over U) σ.I).symm ≪≫
      ePre ≪≫ (E.obj.overDualIso X.sheaf U).symm
  have : IsIso (σ.ofEpi eDual.hom).π :=
    SheafOfModules.GeneratingSections.isIso_ofEpi_π σ eDual.hom hσ
  rw [E.rank_apply_eq_natCard hx σ,
    (dual E).rank_apply_eq_natCard hx (σ.ofEpi eDual.hom),
    SheafOfModules.GeneratingSections.ofEpi_I]

end DualAndExteriorOne

/-- The first exterior power of finite locally free sheaves is naturally isomorphic to the identity
functor: $\bigwedge^1 \mathcal{E} \cong \mathcal{E}$. -/
noncomputable def exteriorPowerOneIso (X : Scheme.{u}) :
    exteriorPower X 1 ≅ 𝟭 (FiniteLocallyFreeSheaf X) :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ (eqToIso (exteriorPower_obj_obj 1 E) ≪≫
      (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).app E.obj))
    fun {E F} f ↦ by
      apply ObjectProperty.hom_ext
      let α (G : FiniteLocallyFreeSheaf X) :
          ((_root_.SheafOfModules.exteriorPower X.sheaf 1).obj G.obj : X.Modules) ⟶ G.obj :=
        (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).hom.app G.obj
      let m : ((_root_.SheafOfModules.exteriorPower X.sheaf 1).obj E.obj : X.Modules) ⟶
          ((_root_.SheafOfModules.exteriorPower X.sheaf 1).obj F.obj : X.Modules) :=
        (_root_.SheafOfModules.exteriorPower X.sheaf 1).map f.hom
      have hnat : m ≫ α F = α E ≫ f.hom :=
        (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).hom.naturality f.hom
      change ((exteriorPower X 1).map f).hom ≫ (eqToHom (exteriorPower_obj_obj 1 F) ≫ α F) =
        (eqToHom (exteriorPower_obj_obj 1 E) ≫ α E) ≫ f.hom
      have hcancel :
          eqToHom (exteriorPower_obj_obj 1 F).symm ≫ eqToHom (exteriorPower_obj_obj 1 F) ≫ α F =
            α F :=
        (eqToHom_trans_assoc _ _ _).trans ((congrArg (· ≫ α F) (eqToHom_refl _ rfl)).trans
          (Category.id_comp _))
      calc ((exteriorPower X 1).map f).hom ≫ (eqToHom (exteriorPower_obj_obj 1 F) ≫ α F)
          = (eqToHom (exteriorPower_obj_obj 1 E) ≫ m ≫ eqToHom (exteriorPower_obj_obj 1 F).symm) ≫
              (eqToHom (exteriorPower_obj_obj 1 F) ≫ α F) :=
              congrArg (· ≫ (eqToHom (exteriorPower_obj_obj 1 F) ≫ α F))
                (exteriorPower_map_hom 1 f)
        _ = eqToHom (exteriorPower_obj_obj 1 E) ≫ (m ≫ α F) :=
              (Category.assoc _ _ _).trans
                (congrArg (eqToHom (exteriorPower_obj_obj 1 E) ≫ ·)
                  ((Category.assoc _ _ _).trans (congrArg (m ≫ ·) hcancel)))
        _ = eqToHom (exteriorPower_obj_obj 1 E) ≫ (α E ≫ f.hom) :=
              congrArg (eqToHom (exteriorPower_obj_obj 1 E) ≫ ·) hnat
        _ = (eqToHom (exteriorPower_obj_obj 1 E) ≫ α E) ≫ f.hom :=
              (Category.assoc _ _ _).symm

/-- On underlying module sheaves, the forward component of `exteriorPowerOneIso` is
`SheafOfModules.exteriorPowerOneIso`. -/
@[simp]
theorem exteriorPowerOneIso_hom_app_hom (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((exteriorPowerOneIso X).hom.app E).hom =
      eqToHom (exteriorPower_obj_obj 1 E) ≫
        (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).hom.app E.obj := rfl

/-- On underlying module sheaves, the inverse component of `exteriorPowerOneIso` is the inverse of
`SheafOfModules.exteriorPowerOneIso`. -/
@[simp]
theorem exteriorPowerOneIso_inv_app_hom (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((exteriorPowerOneIso X).inv.app E).hom =
      (_root_.SheafOfModules.exteriorPowerOneIso X.sheaf).inv.app E.obj ≫
        eqToHom (exteriorPower_obj_obj 1 E).symm := rfl

namespace FixedRank

variable {X : Scheme.{u}}

/-- The dual $\mathcal{E}^\vee$ of a finite locally free sheaf of constant rank $r$, bundled at
constant rank $r$. -/
noncomputable def dual {r : ℕ} (E : FixedRank X r) : FixedRank X r :=
  ⟨FiniteLocallyFreeSheaf.dual E.obj,
    (isConstantRank_iff _ r).mpr fun x ↦ by rw [rank_dual_apply, rank_apply]⟩

/-- Definitional equality unfolding `FixedRank.dual`. -/
theorem dual_def {r : ℕ} (E : FixedRank X r) :
    E.dual = ⟨FiniteLocallyFreeSheaf.dual E.obj,
      (isConstantRank_iff _ r).mpr fun x ↦ by rw [rank_dual_apply, rank_apply]⟩ := rfl

/-- Underlying finite locally free sheaf of `FixedRank.dual E`. -/
@[simp, grind =]
theorem dual_obj {r : ℕ} (E : FixedRank X r) :
    E.dual.obj = FiniteLocallyFreeSheaf.dual E.obj := rfl

end FixedRank

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-! ### 2. Constant-Rank Tangent Bundle and Kovács's Exterior Tangent Conjecture -/

namespace AlgebraicGeometry

section FixedRankTangent

variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- The relative tangent bundle $\mathcal{T}_{X/K} = (\Omega^1_{X/K})^\vee$ bundled at constant
rank $n$ when $X \to \mathrm{Spec}\,K$ is smooth of relative dimension $n$. -/
noncomputable def fixedRankRelativeTangent (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] :
    FiniteLocallyFreeSheaf.FixedRank X n :=
  (fixedRankRelativeDifferentials K X n).dual

/-- Definitional equality unfolding `AlgebraicGeometry.fixedRankRelativeTangent`. -/
theorem fixedRankRelativeTangent_def (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] :
    fixedRankRelativeTangent K X n = (fixedRankRelativeDifferentials K X n).dual := rfl

/-- Underlying finite locally free sheaf of `AlgebraicGeometry.fixedRankRelativeTangent`. -/
@[simp, grind =]
theorem fixedRankRelativeTangent_obj (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
    (fixedRankRelativeTangent K X n).obj = relativeTangentSheaf K X := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
  rw [fixedRankRelativeTangent_def, FiniteLocallyFreeSheaf.FixedRank.dual_obj,
    fixedRankRelativeDifferentials_obj, relativeTangentSheaf_def]

end FixedRankTangent

namespace Scheme

/-- **Object-wise Kovács exterior tangent property at dimension $n$.** A smooth $K$-scheme $X$
satisfies `X.KovacsExteriorTangentAt K n` if whenever a constant-rank ample finite locally free
sheaf $\mathcal{E}$ of rank $r \ge p \ge 1$ admits a monomorphism
$\bigwedge^p \mathcal{E} \hookrightarrow \bigwedge^p \mathcal{T}_{X/K}$, either
$X \cong \mathbb{P}^n_K$ or ($2 \le n$, $p = n$, and $X$ is a smooth $n$-dimensional hyperquadric
over $K$). -/
def KovacsExteriorTangentAt (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (n : ℕ) : Prop :=
  ∀ (r p : ℕ) (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r),
    1 ≤ p → p ≤ r → E.obj.IsAmple →
    (∃ φ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X p).obj E.obj ⟶
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X p).obj
          (relativeTangentSheaf K X),
      Mono φ) →
    X.IsProjectiveSpaceOver K n ∨ (2 ≤ n ∧ p = n ∧ X.IsSmoothHyperquadricOver K n)

/-- Definitional equality unfolding `AlgebraicGeometry.Scheme.KovacsExteriorTangentAt`. -/
theorem kovacsExteriorTangentAt_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] (n : ℕ) :
    X.KovacsExteriorTangentAt K n =
      (∀ (r p : ℕ) (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r),
        1 ≤ p → p ≤ r → E.obj.IsAmple →
        (∃ φ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X p).obj E.obj ⟶
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X p).obj
              (relativeTangentSheaf K X),
          Mono φ) →
        X.IsProjectiveSpaceOver K n ∨ (2 ≤ n ∧ p = n ∧ X.IsSmoothHyperquadricOver K n)) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.KovacsExteriorTangentAt` by exterior-power
monomorphisms from ample constant-rank vector bundles into $\bigwedge^p \mathcal{T}_{X/K}$. -/
@[grind =]
theorem kovacsExteriorTangentAt_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n : ℕ} :
    X.KovacsExteriorTangentAt K n ↔
      ∀ (r p : ℕ) (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r),
        1 ≤ p → p ≤ r → E.obj.IsAmple →
        (∃ φ : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X p).obj E.obj ⟶
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower X p).obj
              (relativeTangentSheaf K X),
          Mono φ) →
        X.IsProjectiveSpaceOver K n ∨ (2 ≤ n ∧ p = n ∧ X.IsSmoothHyperquadricOver K n) := Iff.rfl

end Scheme

/-- **Kovács's exterior tangent conjecture** (open): over an algebraically closed field $K$ of
characteristic zero, every smooth projective variety $X / K$ of relative dimension $n \ge 1$
satisfies `X.KovacsExteriorTangentAt K n`. -/
def KovacsExteriorTangentConjecture (K : Type u) [Field K] : Prop :=
  CharZero K → IsAlgClosed K →
    ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K] (n : ℕ)
      [SmoothOfRelativeDimension n (X ↘ Spec (.of K))],
      1 ≤ n → X.KovacsExteriorTangentAt K n

/-- Definitional equality unfolding `AlgebraicGeometry.KovacsExteriorTangentConjecture`. -/
theorem kovacsExteriorTangentConjecture_def (K : Type u) [Field K] :
    KovacsExteriorTangentConjecture K =
      (CharZero K → IsAlgClosed K →
        ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K] (n : ℕ)
          [SmoothOfRelativeDimension n (X ↘ Spec (.of K))],
          1 ≤ n → X.KovacsExteriorTangentAt K n) := rfl

/-- Characterization of `AlgebraicGeometry.KovacsExteriorTangentConjecture` as universal validity
of `Scheme.KovacsExteriorTangentAt` for smooth projective varieties over an algebraically closed
field of characteristic zero. -/
@[grind =]
theorem kovacsExteriorTangentConjecture_iff (K : Type u) [Field K] :
    KovacsExteriorTangentConjecture K ↔
      CharZero K → IsAlgClosed K →
        ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K] (n : ℕ)
          [SmoothOfRelativeDimension n (X ↘ Spec (.of K))],
          1 ≤ n → X.KovacsExteriorTangentAt K n := Iff.rfl

/-! ### 3. standard Lean axioms Conditional Unification Corollaries -/

section ConditionalCorollaries

/-- Whenever $p \neq n$ and `X.KovacsExteriorTangentAt K n` holds, an exterior monomorphism
$\bigwedge^p \mathcal{E} \hookrightarrow \bigwedge^p \mathcal{T}_{X/K}$ from an ample rank-$r$
bundle ($1 \le p \le r$) rules out the hyperquadric branch and forces
$X \cong \mathbb{P}^n_K$. -/
theorem isProjectiveSpaceOver_of_kovacsExteriorTangentAt_of_ne (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n r p : ℕ}
    (hp : 1 ≤ p) (hpr : p ≤ r) (hpn : p ≠ n) (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (hE : E.obj.IsAmple)
    (φ : (FiniteLocallyFreeSheaf.exteriorPower X p).obj E.obj ⟶
      (FiniteLocallyFreeSheaf.exteriorPower X p).obj (relativeTangentSheaf K X))
    [Mono φ] (hK : X.KovacsExteriorTangentAt K n) :
    X.IsProjectiveSpaceOver K n := by
  rcases hK r p E hp hpr hE ⟨φ, inferInstance⟩ with hP | ⟨_, heq, _⟩
  · exact hP
  · exact absurd heq hpn

/-- At exterior degree $p = 1$, `X.KovacsExteriorTangentAt K n` always excludes the hyperquadric
branch ($2 \le n \wedge 1 = n$) and forces $X \cong \mathbb{P}^n_K$. -/
theorem isProjectiveSpaceOver_of_kovacsExteriorTangentAt_one (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n r : ℕ}
    (hr : 1 ≤ r) (E : FiniteLocallyFreeSheaf.FixedRank X r) (hE : E.obj.IsAmple)
    (φ : (FiniteLocallyFreeSheaf.exteriorPower X 1).obj E.obj ⟶
      (FiniteLocallyFreeSheaf.exteriorPower X 1).obj (relativeTangentSheaf K X))
    [Mono φ] (hK : X.KovacsExteriorTangentAt K n) :
    X.IsProjectiveSpaceOver K n := by
  rcases hK r 1 E le_rfl hr hE ⟨φ, inferInstance⟩ with hP | ⟨hn2, h1n, _⟩
  · exact hP
  · omega

/-- **Conditional weak Andreatta–Wiśniewski:** under `X.KovacsExteriorTangentAt K n`, any
monomorphism $\mathcal{E} \hookrightarrow \mathcal{T}_{X/K}$ from an ample finite locally free
sheaf $\mathcal{E}$ of constant rank $r \ge 1$ forces $X \cong \mathbb{P}^n_K$. -/
theorem isProjectiveSpaceOver_of_ample_tangent_subsheaf_of_kovacsExteriorTangentAt
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] {n r : ℕ} (hr : 1 ≤ r)
    (E : FiniteLocallyFreeSheaf.FixedRank X r) (hE : E.obj.IsAmple)
    (φ : E.obj ⟶ relativeTangentSheaf K X) [Mono φ]
    (hK : X.KovacsExteriorTangentAt K n) :
    X.IsProjectiveSpaceOver K n := by
  let φ₁ : (FiniteLocallyFreeSheaf.exteriorPower X 1).obj E.obj ⟶
      (FiniteLocallyFreeSheaf.exteriorPower X 1).obj (relativeTangentSheaf K X) :=
    (FiniteLocallyFreeSheaf.exteriorPowerOneIso X).hom.app E.obj ≫ φ ≫
      (FiniteLocallyFreeSheaf.exteriorPowerOneIso X).inv.app (relativeTangentSheaf K X)
  exact isProjectiveSpaceOver_of_kovacsExteriorTangentAt_one K hr E hE φ₁ hK

/-- **Conditional weak Wahl:** under `X.KovacsExteriorTangentAt K n`, any monomorphism
$\mathcal{L} \hookrightarrow \mathcal{T}_{X/K}$ from an ample invertible sheaf $\mathcal{L}$
forces $X \cong \mathbb{P}^n_K$. -/
theorem isProjectiveSpaceOver_of_ample_tangent_lineSubsheaf_of_kovacsExteriorTangentAt
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] {n : ℕ} (L : InvertibleSheaf X) (hL : L.IsAmple)
    (φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X) [Mono φ]
    (hK : X.KovacsExteriorTangentAt K n) :
    X.IsProjectiveSpaceOver K n := by
  let E : FiniteLocallyFreeSheaf.FixedRank X 1 := (InvertibleSheaf.toFixedRankOne X).obj L
  have hEq : E.obj = (InvertibleSheaf.toFiniteLocallyFree X).obj L :=
    InvertibleSheaf.toFixedRankOne_obj_obj X L
  have hE : E.obj.IsAmple := by
    rw [hEq]
    exact (FiniteLocallyFreeSheaf.isAmple_toFiniteLocallyFree_iff L).mpr hL
  let φ' : E.obj ⟶ relativeTangentSheaf K X := eqToHom hEq ≫ φ
  exact isProjectiveSpaceOver_of_ample_tangent_subsheaf_of_kovacsExteriorTangentAt
    K le_rfl E hE φ' hK

/-- **Conditional Mori / Hartshorne (object-wise):** if $X / K$ is smooth of relative dimension
$n \ge 1$ with ample tangent bundle $\mathcal{T}_{X/K}$ and satisfies
`X.KovacsExteriorTangentAt K n`, then $X \cong \mathbb{P}^n_K$. -/
theorem mori_of_kovacsExteriorTangentAt (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hT : (relativeTangentSheaf K X).IsAmple)
    (hK : X.KovacsExteriorTangentAt K n) :
    X.IsProjectiveSpaceOver K n := by
  have hEq : (fixedRankRelativeTangent K X n).obj = relativeTangentSheaf K X :=
    fixedRankRelativeTangent_obj K X n
  have hE : (fixedRankRelativeTangent K X n).obj.IsAmple := by rwa [hEq]
  let φ : (fixedRankRelativeTangent K X n).obj ⟶ relativeTangentSheaf K X := eqToHom hEq
  exact isProjectiveSpaceOver_of_ample_tangent_subsheaf_of_kovacsExteriorTangentAt K hn
    (fixedRankRelativeTangent K X n) hE φ hK

/-- **Conditional Mori / Hartshorne (global):** Kovács's exterior tangent conjecture implies that
every smooth projective variety $X / K$ of relative dimension $n \ge 1$ with ample tangent bundle
is isomorphic to $\mathbb{P}^n_K$. -/
theorem mori_of_kovacsExteriorTangentConjecture (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] (hConj : KovacsExteriorTangentConjecture K) (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K] (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hT : (relativeTangentSheaf K X).IsAmple) :
    X.IsProjectiveSpaceOver K n :=
  mori_of_kovacsExteriorTangentAt K hn hT (hConj ‹CharZero K› ‹IsAlgClosed K› X n hn)

/-- **Conditional line-sum exterior dichotomy:** applying `X.KovacsExteriorTangentAt K n` to the
$p$-fold direct sum $\mathcal{L}^{\oplus p}$ ($1 \le p$) yields $X \cong \mathbb{P}^n_K$ or
($2 \le n$, $p = n$, and $X$ is a smooth $n$-dimensional hyperquadric). -/
theorem isProjectiveSpaceOver_or_hyperquadric_of_lineSum_of_kovacsExteriorTangentAt
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] {n p : ℕ} (hp : 1 ≤ p) (L : InvertibleSheaf X)
    (hL : (FiniteLocallyFreeSheaf.FixedRank.lineSum L p).obj.IsAmple)
    (φ : (FiniteLocallyFreeSheaf.exteriorPower X p).obj
        (FiniteLocallyFreeSheaf.FixedRank.lineSum L p).obj ⟶
      (FiniteLocallyFreeSheaf.exteriorPower X p).obj (relativeTangentSheaf K X))
    [Mono φ] (hK : X.KovacsExteriorTangentAt K n) :
    X.IsProjectiveSpaceOver K n ∨ (2 ≤ n ∧ p = n ∧ X.IsSmoothHyperquadricOver K n) :=
  hK p p (FiniteLocallyFreeSheaf.FixedRank.lineSum L p) hp le_rfl hL ⟨φ, inferInstance⟩

end ConditionalCorollaries

/-! ### 4. Unconditional Witnesses and Sharpness (under standard Lean axioms) Counterexample -/

section Witnesses

/-- Any smooth $K$-scheme isomorphic to $\mathbb{P}^n_K$ satisfies
`KovacsExteriorTangentAt K n` unconditionally. -/
theorem kovacsExteriorTangentAt_of_isProjectiveSpaceOver (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n : ℕ}
    (hX : X.IsProjectiveSpaceOver K n) :
    X.KovacsExteriorTangentAt K n :=
  fun _ _ _ _ _ _ _ ↦ Or.inl hX

/-- Projective $n$-space $\mathbb{P}^n_K$ over any field $K$ satisfies
`KovacsExteriorTangentAt K n` unconditionally. -/
theorem kovacsExteriorTangentAt_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    (projectiveSpace K n).KovacsExteriorTangentAt K n :=
  kovacsExteriorTangentAt_of_isProjectiveSpaceOver K (Scheme.isProjectiveSpaceOver_self K n)

/-- The projective line $\mathbb{P}^1_K$ over any field $K$ satisfies
`KovacsExteriorTangentAt K 1` unconditionally. -/
theorem kovacsExteriorTangentAt_projectiveLine (K : Type u) [Field K] :
    (projectiveLine K).KovacsExteriorTangentAt K 1 :=
  kovacsExteriorTangentAt_of_isProjectiveSpaceOver K (Scheme.isProjectiveSpaceOver_projectiveLine K)

/-- For a smooth $n$-dimensional hyperquadric $X / K$ with $n \ge 2$, the $p = n$ branch of
`KovacsExteriorTangentAt K n` holds automatically; hence $X$ satisfies
`X.KovacsExteriorTangentAt K n` as soon as no ample constant-rank bundle admits an exterior
embedding $\bigwedge^p \mathcal{E} \hookrightarrow \bigwedge^p \mathcal{T}_{X/K}$ in degrees
$p \neq n$. -/
theorem kovacsExteriorTangentAt_of_isSmoothHyperquadricOver (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n : ℕ}
    (hn : 2 ≤ n) (hQ : X.IsSmoothHyperquadricOver K n)
    (hno : ∀ (r p : ℕ) (E : FiniteLocallyFreeSheaf.FixedRank X r),
      1 ≤ p → p ≤ r → p ≠ n → E.obj.IsAmple →
      ¬ ∃ φ : (FiniteLocallyFreeSheaf.exteriorPower X p).obj E.obj ⟶
          (FiniteLocallyFreeSheaf.exteriorPower X p).obj (relativeTangentSheaf K X),
        Mono φ) :
    X.KovacsExteriorTangentAt K n := by
  intro r p E hp hpr hE hφ
  by_cases hpn : p = n
  · exact Or.inr ⟨hn, hpn, hQ⟩
  · exact absurd hφ (hno r p E hp hpr hpn hE)

/-- **Properness sharpness counterexample:** over any field $K$, the affine line
$\mathbb{A}^1_K = \mathrm{Spec}(K[T_0])$ is smooth of relative dimension $1$ with ample tangent
bundle, yet fails `KovacsExteriorTangentAt K 1`, showing that properness/projectivity in
Kovács's conjecture cannot be dropped. -/
theorem not_kovacsExteriorTangentAt_mvPolynomial_one (K : Type u) [Field K] :
    ¬ (Spec (.of (MvPolynomial (Fin 1) K))).KovacsExteriorTangentAt K 1 := fun hK ↦
  Scheme.not_isProjectiveSpaceOver_mvPolynomial K (m := 1) le_rfl 1
    (mori_of_kovacsExteriorTangentAt K le_rfl
      (isAmple_relativeTangentSheaf_mvPolynomial_one K) hK)

end Witnesses

end AlgebraicGeometry
