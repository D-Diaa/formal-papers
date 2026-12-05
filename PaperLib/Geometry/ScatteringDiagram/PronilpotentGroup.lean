module

public import PaperLib.Geometry.ScatteringDiagram.LogDerivation
public import PaperLib.Geometry.ScatteringDiagram.NilpotentBCH
public import TauCeti.Algebra.Lie.Graded.Sign
public import TauCeti.Algebra.Lie.Graded.Truncation
public import TauCeti.GroupTheory.CompletedGroup.Basic

import TauCeti.Algebra.Lie.Rat

/-!
# Pronilpotent Lie Groups, Completed Lie Algebras, and Sign-Chamber Factorization

Applying `TauCeti.NilpotentBCHGroup` across the nilpotent truncation tower `d.truncatedLie ℒ k` of a
positively $d$-graded Lie $R$-algebra $L$ over a commutative $\mathbb{Q}$-algebra $R$ yields the
pronilpotent group tower `TauCeti.pronilpotentGroupTower` and its inverse-limit completed group
`TauCeti.PronilpotentGroup`. This module also constructs the completed Lie algebra
`TauCeti.CompletedLie`, its levelwise exponential/logarithm bijection with `PronilpotentGroup` and
faithful embedding of $L$, finite-order and pronilpotent sign subgroups attached to an additive
functional $\theta \colon \Gamma \to A$, unique sign-chamber triangular factorization
$\widehat{G}_d^{\theta, -} \times \widehat{G}_d^{\theta, 0} \times \widehat{G}_d^{\theta, +}
\xrightarrow{\sim} \widehat{G}_d$, and rank-two tropical vertex `[Nontrivial]` witnesses.

## Main declarations
* `TauCeti.pronilpotentGroupTower`, `TauCeti.PronilpotentGroup`,
  `TauCeti.PronilpotentGroup.projection_surjective`,
  `TauCeti.PronilpotentGroup.quotientDegreeFiltrationEquiv`,
  `TauCeti.ker_map_truncationMap_succ_le_center`
* `TauCeti.CompletedLie`, `TauCeti.CompletedLie.proj`, `TauCeti.CompletedLie.ofLie`,
  `TauCeti.CompletedLie.exp`, `TauCeti.PronilpotentGroup.log`, `TauCeti.CompletedLie.expEquiv`
* `TauCeti.truncatedSignSubgroup`, `TauCeti.pronilpotentSignSubgroup`,
  `TauCeti.truncatedSignMul`, `TauCeti.pronilpotentSignMul_bijective`,
  `TauCeti.pronilpotentSignFactorEquiv`
* `TauCeti.nonnegQuadrantPositiveDegrees`, `TauCeti.RankTwoPronilpotentGroup`,
  `TauCeti.RankTwoCompletedLie`
-/

@[expose] public section

open CategoryTheory Opposite
open scoped DirectSum

namespace TauCeti

/-! ### 1. Pronilpotent BCH Group Tower and Completed Group -/
section PronilpotentTower
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] (d : PositiveDegrees Γ)
  (ℒ : Γ → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
/-- The pronilpotent Baker--Campbell--Hausdorff group tower $\mathbb{N}^{\mathrm{op}} \to
\mathsf{Grp}$ sending $k$ to $\mathrm{Exp}(\mathfrak{g}_{\le k})$ and $(k \le l)^{\mathrm{op}}$ to
$\mathrm{Exp}(\tau_{k, l})$. -/
noncomputable def pronilpotentGroupTower : ℕᵒᵖ ⥤ GrpCat where
  obj k := GrpCat.of (NilpotentBCHGroup (d.truncatedLie ℒ k.unop))
  map f := GrpCat.ofHom (NilpotentBCHGroup.map (d.truncationMap ℒ (leOfHom f.unop)))
  map_id k := GrpCat.ext fun g ↦ by
    change NilpotentBCHGroup.map (d.truncationMap ℒ (le_refl k.unop)) g = g
    rw [d.truncationMap_refl ℒ k.unop, NilpotentBCHGroup.map_id, MonoidHom.id_apply]
  map_comp f g := GrpCat.ext fun x ↦ by
    change NilpotentBCHGroup.map (d.truncationMap ℒ (leOfHom (g.unop ≫ f.unop))) x =
      NilpotentBCHGroup.map (d.truncationMap ℒ (leOfHom g.unop))
        (NilpotentBCHGroup.map (d.truncationMap ℒ (leOfHom f.unop)) x)
    rw [← MonoidHom.comp_apply, ← NilpotentBCHGroup.map_comp, d.truncationMap_comp]

/-- Object evaluation of `pronilpotentGroupTower d ℒ` at `op k`. -/
@[simp, grind =] theorem pronilpotentGroupTower_obj (k : ℕ) :
    (pronilpotentGroupTower d ℒ).obj (op k) = GrpCat.of (NilpotentBCHGroup (d.truncatedLie ℒ k)) :=
  rfl

/-- Morphism evaluation of `pronilpotentGroupTower d ℒ`. -/
@[simp, grind =] theorem pronilpotentGroupTower_map {k l : ℕ} (f : op l ⟶ op k) :
    (pronilpotentGroupTower d ℒ).map f =
      GrpCat.ofHom (NilpotentBCHGroup.map (d.truncationMap ℒ (leOfHom f.unop))) := rfl

/-- The pronilpotent Lie group $\widehat{G}_d(\mathfrak{g}) = \varprojlim_k
\mathrm{Exp}(\mathfrak{g}_{\le k})$ realized as the carrier of `TauCeti.completedGroup` on
`TauCeti.pronilpotentGroupTower`. -/
abbrev PronilpotentGroup : Type _ := ↥(completedGroup (pronilpotentGroupTower d ℒ))

/-- Every group transition $\mathrm{Exp}(\tau_{k, l})$ in the pronilpotent BCH tower is
surjective. -/
theorem pronilpotentGroupTower_map_surjective {k l : ℕ} (h : k ≤ l) :
    Function.Surjective (NilpotentBCHGroup.map (d.truncationMap ℒ h)) :=
  NilpotentBCHGroup.map_surjective (d.truncationMap_surjective ℒ h)

/-- Every finite-order projection $\pi_k \colon \widehat{G}_d(\mathfrak{g}) \to
\mathrm{Exp}(\mathfrak{g}_{\le k})$ is surjective. -/
theorem PronilpotentGroup.projection_surjective (k : ℕ) :
    Function.Surjective (CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k) :=
  CompletedGroup.projection_surjective (pronilpotentGroupTower d ℒ)
    (fun n ↦ pronilpotentGroupTower_map_surjective d ℒ (Nat.le_succ n)) k

/-- Quotienting `PronilpotentGroup d ℒ` by the $(k + 1)$-st degree filtration subgroup recovers
$\mathrm{Exp}(\mathfrak{g}_{\le k})$. -/
noncomputable def PronilpotentGroup.quotientDegreeFiltrationEquiv (k : ℕ) :
    PronilpotentGroup d ℒ ⧸
        CompletedGroup.degreeFiltration (pronilpotentGroupTower d ℒ) (k + 1) ≃*
      NilpotentBCHGroup (d.truncatedLie ℒ k) :=
  CompletedGroup.quotientEquiv (pronilpotentGroupTower d ℒ)
    (fun n ↦ pronilpotentGroupTower_map_surjective d ℒ (Nat.le_succ n)) k

/-- Quotient equivalence `quotientDegreeFiltrationEquiv` sends `mk g` to `projection k g`. -/
@[simp, grind =]
theorem PronilpotentGroup.quotientDegreeFiltrationEquiv_mk (k : ℕ) (g : PronilpotentGroup d ℒ) :
    PronilpotentGroup.quotientDegreeFiltrationEquiv d ℒ k (QuotientGroup.mk g) =
      CompletedGroup.projection k g :=
  CompletedGroup.quotientEquiv_mk (pronilpotentGroupTower d ℒ)
    (fun n ↦ pronilpotentGroupTower_map_surjective d ℒ (Nat.le_succ n)) k g

/-- The degree filtration on `PronilpotentGroup d ℒ` is separated:
$\bigcap_{k \ge 0} F^k \widehat{G}_d(\mathfrak{g}) = \{1\}$. -/
theorem PronilpotentGroup.iInf_degreeFiltration :
    ⨅ k, CompletedGroup.degreeFiltration (pronilpotentGroupTower d ℒ) k = ⊥ :=
  CompletedGroup.iInf_degreeFiltration (pronilpotentGroupTower d ℒ)

/-- At each step $k$, the kernel of the one-step group transition
$\mathrm{Exp}(\tau_{k, k + 1}) \colon \mathrm{Exp}(\mathfrak{g}_{\le k + 1}) \to
\mathrm{Exp}(\mathfrak{g}_{\le k})$ is central in $\mathrm{Exp}(\mathfrak{g}_{\le k + 1})$. -/
theorem ker_map_truncationMap_succ_le_center (k : ℕ) :
    (NilpotentBCHGroup.map (d.truncationMap ℒ (Nat.le_succ k))).ker ≤
      Subgroup.center (NilpotentBCHGroup (d.truncatedLie ℒ (k + 1))) := fun _ hg ↦
  (NilpotentBCHGroup.mem_center_iff R).mpr
    (d.ker_truncationMap_succ_le_center ℒ k ((NilpotentBCHGroup.mem_ker_map_iff _ _).mp hg))
end PronilpotentTower

/-! ### 2. Completed Lie Algebra and Canonical Lie Inclusion -/
section CompletedLieAlgebra
/-- The completed Lie algebra $\widehat{\mathfrak{g}}_d = \varprojlim_k \mathfrak{g}_{\le k}$ of a
positively $d$-graded Lie $R$-algebra $L$, consisting of compatible threads across the nilpotent
truncations `d.truncatedLie ℒ k`. -/
@[ext]
structure CompletedLie {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L)
    [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] where
  /-- Component of the completed Lie element at truncation order `k`. -/
  toTrunc : ∀ k : ℕ, d.truncatedLie ℒ k
  /-- Compatibility of truncation components under `d.truncationMap ℒ h` for `k ≤ l`. -/
  compat' : ∀ ⦃k l : ℕ⦄ (h : k ≤ l), d.truncationMap ℒ h (toTrunc l) = toTrunc k
namespace CompletedLie

section AlgebraicInstances
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [LieRing L]
  [LieAlgebra R L] {d : PositiveDegrees Γ} {ℒ : Γ → Submodule R L}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
private theorem truncationMap_smul {S : Type*} [Semiring S] [SMul S R] [Module S L]
    [IsScalarTower S R L] {k l : ℕ} (h : k ≤ l) (s : S) (y : d.truncatedLie ℒ l) :
    d.truncationMap ℒ h (s • y) = s • d.truncationMap ℒ h y := by
  obtain ⟨w, rfl⟩ := (d.degreeIdeal ℒ l).surjective_mkQ y
  have hmk : ∀ (m : ℕ) (u : L), (d.degreeIdeal ℒ m).mkQ u = LieSubmodule.Quotient.mk u :=
    fun m u ↦ LieIdeal.mkQ_apply (d.degreeIdeal ℒ m) u
  have hsmul : ∀ (m : ℕ) (u : L), s • (d.degreeIdeal ℒ m).mkQ u = (d.degreeIdeal ℒ m).mkQ (s • u) :=
    fun m u ↦ ((d.degreeIdeal ℒ m).toSubmodule.mkQ.map_smul_of_tower s u).symm
  rw [hsmul l w, hmk l (s • w), hmk l w, d.truncationMap_mk ℒ h (s • w), d.truncationMap_mk ℒ h w,
    ← hmk k (s • w), ← hmk k w, hsmul k w]

/-- Zero element of `CompletedLie d ℒ`, given by `0` in every truncation. -/
instance instZero : Zero (CompletedLie d ℒ) := ⟨⟨0, fun _ _ _ ↦ map_zero _⟩⟩

/-- Componentwise addition on `CompletedLie d ℒ`. -/
instance instAdd : Add (CompletedLie d ℒ) :=
  ⟨fun x y ↦ ⟨x.toTrunc + y.toTrunc, fun _ _ h ↦ by
    simp only [Pi.add_apply, map_add, x.compat' h, y.compat' h]⟩⟩

/-- Componentwise negation on `CompletedLie d ℒ`. -/
instance instNeg : Neg (CompletedLie d ℒ) :=
  ⟨fun x ↦ ⟨-x.toTrunc, fun _ _ h ↦ by simp only [Pi.neg_apply, map_neg, x.compat' h]⟩⟩

/-- Componentwise subtraction on `CompletedLie d ℒ`. -/
instance instSub : Sub (CompletedLie d ℒ) :=
  ⟨fun x y ↦ ⟨x.toTrunc - y.toTrunc, fun _ _ h ↦ by
    simp only [Pi.sub_apply, map_sub, x.compat' h, y.compat' h]⟩⟩

/-- Natural scalar multiplication on `CompletedLie d ℒ`. -/
instance instSMulNat : SMul ℕ (CompletedLie d ℒ) :=
  ⟨fun n x ↦ ⟨n • x.toTrunc, fun _ _ h ↦ by simp only [Pi.smul_apply, map_nsmul, x.compat' h]⟩⟩

/-- Integer scalar multiplication on `CompletedLie d ℒ`. -/
instance instSMulInt : SMul ℤ (CompletedLie d ℒ) :=
  ⟨fun n x ↦ ⟨n • x.toTrunc, fun _ _ h ↦ by simp only [Pi.smul_apply, map_zsmul, x.compat' h]⟩⟩

/-- Componentwise additive commutative group structure on `CompletedLie d ℒ`. -/
instance instAddCommGroup : AddCommGroup (CompletedLie d ℒ) :=
  Function.Injective.addCommGroup toTrunc (fun _ _ ↦ CompletedLie.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Default zero element of `CompletedLie d ℒ`. -/
instance instInhabited : Inhabited (CompletedLie d ℒ) := ⟨0⟩

/-- Compatible scalar action of any semiring `S` with `[SMul S R] [Module S L]
[IsScalarTower S R L]` on `CompletedLie d ℒ` (covering both `R` and `ℚ`). -/
instance instSMul {S : Type*} [Semiring S] [SMul S R] [Module S L] [IsScalarTower S R L] :
    SMul S (CompletedLie d ℒ) :=
  ⟨fun s x ↦ ⟨s • x.toTrunc, fun _ _ h ↦ by
    simp only [Pi.smul_apply, truncationMap_smul h, x.compat' h]⟩⟩

/-- Level-`k` truncation of `0` in `CompletedLie d ℒ` is `0`. -/
@[simp, grind =] theorem toTrunc_zero (k : ℕ) : (0 : CompletedLie d ℒ).toTrunc k = 0 := rfl

/-- Level-`k` truncation of `x + y` in `CompletedLie d ℒ` is componentwise addition. -/
@[simp, grind =] theorem toTrunc_add (x y : CompletedLie d ℒ) (k : ℕ) :
    (x + y).toTrunc k = x.toTrunc k + y.toTrunc k := rfl

/-- Level-`k` truncation of `-x` in `CompletedLie d ℒ` is componentwise negation. -/
@[simp, grind =] theorem toTrunc_neg (x : CompletedLie d ℒ) (k : ℕ) :
    (-x).toTrunc k = -x.toTrunc k := rfl

/-- Level-`k` truncation of `x - y` in `CompletedLie d ℒ` is componentwise subtraction. -/
@[simp, grind =] theorem toTrunc_sub (x y : CompletedLie d ℒ) (k : ℕ) :
    (x - y).toTrunc k = x.toTrunc k - y.toTrunc k := rfl

/-- Level-`k` truncation of `s • x` in `CompletedLie d ℒ` is componentwise scalar action. -/
@[simp, grind =] theorem toTrunc_smul {S : Type*} [Semiring S] [SMul S R] [Module S L]
    [IsScalarTower S R L] (s : S) (x : CompletedLie d ℒ) (k : ℕ) :
    (s • x).toTrunc k = s • x.toTrunc k := rfl

/-- Componentwise `S`-module structure on `CompletedLie d ℒ` (synthesizing both `Module R` and
`Module ℚ` cleanly without diamonds). -/
instance instModule {S : Type*} [Semiring S] [SMul S R] [Module S L] [IsScalarTower S R L] :
    Module S (CompletedLie d ℒ) :=
  Function.Injective.module S ⟨⟨toTrunc, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ CompletedLie.ext)
    (fun _ _ ↦ rfl)

/-- Scalar tower compatibility on `CompletedLie d ℒ` (in particular `IsScalarTower ℚ R`). -/
instance instIsScalarTower {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂] [SMul S₁ S₂]
    [SMul S₁ R] [SMul S₂ R] [Module S₁ L] [Module S₂ L]
    [IsScalarTower S₁ R L] [IsScalarTower S₂ R L] [IsScalarTower S₁ S₂ L] :
    IsScalarTower S₁ S₂ (CompletedLie d ℒ) where
  smul_assoc s₁ s₂ x := by
    ext k; obtain ⟨w, hw⟩ := (d.degreeIdeal ℒ k).surjective_mkQ (x.toTrunc k)
    let q := (d.degreeIdeal ℒ k).toSubmodule.mkQ
    have hq : ∀ u : L, (d.degreeIdeal ℒ k).mkQ u = q u := fun _ ↦
      DFunLike.congr_fun (LieIdeal.coe_mkQ (d.degreeIdeal ℒ k)) _
    rw [toTrunc_smul, toTrunc_smul, toTrunc_smul, ← hw, hq w, ← q.map_smul_of_tower (s₁ • s₂) w,
      ← q.map_smul_of_tower s₂ w, ← q.map_smul_of_tower s₁ (s₂ • w), smul_assoc]

/-- Componentwise Lie bracket on `CompletedLie d ℒ`. -/
instance instBracket : Bracket (CompletedLie d ℒ) (CompletedLie d ℒ) :=
  ⟨fun x y ↦ ⟨fun k ↦ ⁅x.toTrunc k, y.toTrunc k⁆, fun _ _ h ↦ by
    rw [LieHom.map_lie, x.compat' h, y.compat' h]⟩⟩

/-- Level-`k` truncation of `⁅x, y⁆` in `CompletedLie d ℒ` is the componentwise bracket. -/
@[simp, grind =] theorem toTrunc_lie (x y : CompletedLie d ℒ) (k : ℕ) :
    ⁅x, y⁆.toTrunc k = ⁅x.toTrunc k, y.toTrunc k⁆ := rfl

/-- Componentwise Lie ring structure on `CompletedLie d ℒ`. -/
instance instLieRing : LieRing (CompletedLie d ℒ) where
  add_lie a b c := by ext k; exact add_lie (a.toTrunc k) (b.toTrunc k) (c.toTrunc k)
  lie_add a b c := by ext k; exact lie_add (a.toTrunc k) (b.toTrunc k) (c.toTrunc k)
  lie_self a := by ext k; exact lie_self (a.toTrunc k)
  leibniz_lie a b c := by ext k; exact leibniz_lie (a.toTrunc k) (b.toTrunc k) (c.toTrunc k)

/-- Componentwise `R`-Lie algebra structure on `CompletedLie d ℒ`. -/
instance instLieAlgebra : LieAlgebra R (CompletedLie d ℒ) where
  lie_smul r x y := by ext k; exact lie_smul r (x.toTrunc k) (y.toTrunc k)

/-- Compatible `ℚ`-Lie algebra structure on `CompletedLie d ℒ` over a `ℚ`-algebra `R`. -/
instance instLieAlgebraRat [Algebra ℚ R] [Module ℚ L] [IsScalarTower ℚ R L] :
    LieAlgebra ℚ (CompletedLie d ℒ) where lie_smul := by exact lie_rat_smul

/-- Level-`k` Lie projection $\widehat{\mathfrak{g}}_d \to \mathfrak{g}_{\le k}$. -/
def proj (k : ℕ) : CompletedLie d ℒ →ₗ⁅R⁆ d.truncatedLie ℒ k where
  toFun x := x.toTrunc k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Definitional expansion of `CompletedLie.proj`. -/
theorem proj_def (k : ℕ) (x : CompletedLie d ℒ) : x.proj k = x.toTrunc k := rfl

/-- Evaluating `CompletedLie.proj k` extracts `toTrunc k`. -/
@[simp, grind =] theorem proj_apply (k : ℕ) (x : CompletedLie d ℒ) : proj k x = x.toTrunc k := rfl

/-- Compatibility of `CompletedLie.proj` with transition maps `d.truncationMap ℒ h`. -/
@[grind =] theorem truncationMap_proj {k l : ℕ} (h : k ≤ l) (x : CompletedLie d ℒ) :
    d.truncationMap ℒ h (x.proj l) = x.proj k := x.compat' h

/-- Compatibility of `CompletedLie.toTrunc` with transition maps `d.truncationMap ℒ h`. -/
@[simp, grind =] theorem truncationMap_toTrunc {k l : ℕ} (h : k ≤ l) (x : CompletedLie d ℒ) :
    d.truncationMap ℒ h (x.toTrunc l) = x.toTrunc k := x.compat' h

/-- Extensionality of `CompletedLie d ℒ` via `CompletedLie.proj`. -/
theorem ext_proj {x y : CompletedLie d ℒ} (h : ∀ k, x.proj k = y.proj k) : x = y :=
  CompletedLie.ext (funext h)

/-- Canonical Lie algebra homomorphism $\eta \colon L \to \widehat{\mathfrak{g}}_d$ sending $x$ to
its thread of residue classes `(x mod 𝔤_{> k})_k`. -/
def ofLie : L →ₗ⁅R⁆ CompletedLie d ℒ where
  toFun x := ⟨fun _ ↦ LieSubmodule.Quotient.mk x, fun _ _ h ↦ d.truncationMap_mk ℒ h x⟩
  map_add' x y := by ext k; exact (d.degreeIdeal ℒ k).mkQ.map_add x y
  map_smul' r x := by ext k; exact (d.degreeIdeal ℒ k).mkQ.map_smul r x
  map_lie' {x y} := by ext k; exact (d.degreeIdeal ℒ k).mkQ.map_lie x y

/-- Definitional expansion of `CompletedLie.ofLie`. -/
theorem ofLie_def (x : L) :
    ofLie (d := d) (ℒ := ℒ) x =
      ⟨fun _ ↦ LieSubmodule.Quotient.mk x, fun _ _ h ↦ d.truncationMap_mk ℒ h x⟩ := rfl

/-- Level-`k` truncation of `CompletedLie.ofLie x` is the residue class of `x`. -/
@[simp, grind =] theorem toTrunc_ofLie (x : L) (k : ℕ) :
    (ofLie (d := d) (ℒ := ℒ) x).toTrunc k = LieSubmodule.Quotient.mk x := rfl

/-- Level-`k` projection of `CompletedLie.ofLie x` is the residue class of `x`. -/
@[simp, grind =] theorem proj_ofLie (x : L) (k : ℕ) :
    (ofLie (d := d) (ℒ := ℒ) x).proj k = LieSubmodule.Quotient.mk x := rfl

/-- Every level-`k` projection `CompletedLie.proj k : CompletedLie d ℒ →ₗ⁅R⁆ d.truncatedLie ℒ k`
is surjective. -/
theorem proj_surjective (k : ℕ) : Function.Surjective (proj (d := d) (ℒ := ℒ) k) := fun y ↦ by
  obtain ⟨x, rfl⟩ := (d.degreeIdeal ℒ k).surjective_mkQ y; exact ⟨ofLie x, rfl⟩

/-- The canonical Lie homomorphism `CompletedLie.ofLie : L →ₗ⁅R⁆ CompletedLie d ℒ` is injective
because the degree ideals `d.degreeIdeal ℒ k` have trivial intersection. -/
theorem ofLie_injective : Function.Injective (ofLie (d := d) (ℒ := ℒ)) := by
  intro x y hxy; rw [← sub_eq_zero]
  have hsub : ofLie (d := d) (ℒ := ℒ) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  refine (DirectSum.decompose ℒ).injective (DirectSum.ext fun n ↦ Subtype.ext ?_)
  have hmem : x - y ∈ d.degreeIdeal ℒ (d.degree n).toNat := by
    rw [← LieSubmodule.Quotient.mk_eq_zero]
    exact congrArg (fun z ↦ z.toTrunc (d.degree n).toNat) hsub
  rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  exact (d.mem_degreeIdeal_iff ℒ).mp hmem n (Int.self_le_toNat (d.degree n))

/-- `CompletedLie d ℒ` is nontrivial whenever `L` is nontrivial. -/
instance instNontrivial [Nontrivial L] : Nontrivial (CompletedLie d ℒ) := ofLie_injective.nontrivial
end AlgebraicInstances

/-! ### 3. Levelwise Exponential/Logarithm Bijection and Commuting Laws -/
section ExpLog
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] {d : PositiveDegrees Γ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
private noncomputable def projBCH (k : ℕ) :
    PronilpotentGroup d ℒ →* NilpotentBCHGroup (d.truncatedLie ℒ k) :=
  CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k

/-- Formal exponential map $\widehat{\exp} \colon \widehat{\mathfrak{g}}_d \to
\widehat{G}_d(\mathfrak{g})$ acting levelwise by `NilpotentBCHGroup.exp`. -/
noncomputable def exp (x : CompletedLie d ℒ) : PronilpotentGroup d ℒ :=
  ⟨fun k ↦ NilpotentBCHGroup.exp (x.proj k),
    (mem_completedGroup_iff (pronilpotentGroupTower d ℒ) _).mpr fun k l h ↦ by
      change NilpotentBCHGroup.map (d.truncationMap ℒ h) (NilpotentBCHGroup.exp (x.proj l)) =
        NilpotentBCHGroup.exp (x.proj k)
      rw [NilpotentBCHGroup.map_exp, truncationMap_proj]⟩

/-- Definitional expansion of `CompletedLie.exp`. -/
theorem exp_def (x : CompletedLie d ℒ) : (exp x).val = fun k ↦ NilpotentBCHGroup.exp (x.proj k) :=
  rfl

/-- Formal logarithm $\widehat{\log} \colon \widehat{G}_d(\mathfrak{g}) \to
\widehat{\mathfrak{g}}_d$ acting levelwise by `NilpotentBCHGroup.log`. -/
noncomputable def _root_.TauCeti.PronilpotentGroup.log (g : PronilpotentGroup d ℒ) :
    CompletedLie d ℒ where
  toTrunc k := (CompletedGroup.projection k g).log
  compat' k l h := by
    have hproj : NilpotentBCHGroup.map (d.truncationMap ℒ h) (projBCH l g) = projBCH k g :=
      CompletedGroup.map_projection (F := pronilpotentGroupTower d ℒ) k l h g
    have hlog := congrArg NilpotentBCHGroup.log hproj; rwa [NilpotentBCHGroup.log_map] at hlog

/-- Level-`k` projection of `CompletedLie.exp x` equals `NilpotentBCHGroup.exp (x.proj k)`. -/
@[grind =] theorem projection_exp (k : ℕ) (x : CompletedLie d ℒ) :
    CompletedGroup.projection k (exp x) = NilpotentBCHGroup.exp (x.proj k) :=
  CompletedGroup.projection_apply k (exp x)

private theorem projBCH_exp (k : ℕ) (x : CompletedLie d ℒ) :
    projBCH k (exp x) = NilpotentBCHGroup.exp (x.proj k) := projection_exp k x

/-- Level-`k` truncation of `PronilpotentGroup.log g` is `(projection k g).log`. -/
@[simp, grind =] theorem toTrunc_log (g : PronilpotentGroup d ℒ) (k : ℕ) :
    (PronilpotentGroup.log g).toTrunc k = (CompletedGroup.projection k g).log := rfl

/-- Level-`k` projection of `PronilpotentGroup.log g` is `(projection k g).log`. -/
@[simp, grind =] theorem proj_log (g : PronilpotentGroup d ℒ) (k : ℕ) :
    (PronilpotentGroup.log g).proj k = (CompletedGroup.projection k g).log := rfl

/-- Left inverse: `PronilpotentGroup.log (CompletedLie.exp x) = x`. -/
@[simp, grind =] theorem log_exp (x : CompletedLie d ℒ) : PronilpotentGroup.log (exp x) = x := by
  ext k; rw [toTrunc_log, projection_exp, NilpotentBCHGroup.log_exp, proj_apply]

/-- Right inverse: `CompletedLie.exp (PronilpotentGroup.log g) = g`. -/
@[simp, grind =] theorem exp_log (g : PronilpotentGroup d ℒ) : exp (PronilpotentGroup.log g) = g :=
  CompletedGroup.ext fun k ↦ by
    change projBCH k (exp (PronilpotentGroup.log g)) = projBCH k g
    rw [projBCH_exp, proj_log]; exact NilpotentBCHGroup.exp_log (projBCH k g)

/-- The levelwise exponential/logarithm bijection $\widehat{\exp} \colon
\widehat{\mathfrak{g}}_d \xrightarrow{\sim} \widehat{G}_d(\mathfrak{g})$. -/
noncomputable def expEquiv : CompletedLie d ℒ ≃ PronilpotentGroup d ℒ :=
  ⟨exp, PronilpotentGroup.log, log_exp, exp_log⟩

/-- Definitional expansion of `CompletedLie.expEquiv`. -/
theorem expEquiv_def :
    expEquiv (d := d) (ℒ := ℒ) = ⟨exp, PronilpotentGroup.log, log_exp, exp_log⟩ := rfl

/-- Forward action of `CompletedLie.expEquiv` is `CompletedLie.exp`. -/
@[simp, grind =] theorem expEquiv_apply (x : CompletedLie d ℒ) : expEquiv x = exp x := rfl

/-- Inverse action of `CompletedLie.expEquiv` is `PronilpotentGroup.log`. -/
@[simp, grind =] theorem expEquiv_symm_apply (g : PronilpotentGroup d ℒ) :
    expEquiv.symm g = PronilpotentGroup.log g := rfl

/-- Formal exponential of `0` in `CompletedLie d ℒ` is `1`. -/
@[simp, grind =] theorem exp_zero : exp (0 : CompletedLie d ℒ) = 1 :=
  CompletedGroup.ext fun k ↦ by
    change projBCH k (exp 0) = projBCH k 1
    rw [projBCH_exp, map_zero, map_one, NilpotentBCHGroup.exp_zero]

/-- Formal logarithm of `1` in `PronilpotentGroup d ℒ` is `0`. -/
@[simp, grind =] theorem _root_.TauCeti.PronilpotentGroup.log_one :
    PronilpotentGroup.log (1 : PronilpotentGroup d ℒ) = 0 := by
  ext k; change (projBCH k 1).log = 0; rw [map_one, NilpotentBCHGroup.log_one]

/-- `CompletedLie.exp x = 1` if and only if `x = 0`. -/
@[simp, grind =] theorem exp_eq_one_iff {x : CompletedLie d ℒ} : exp x = 1 ↔ x = 0 :=
  ⟨fun h ↦ by simpa using congrArg PronilpotentGroup.log h, fun h ↦ by rw [h, exp_zero]⟩

/-- Inverse of a formal exponential in `PronilpotentGroup d ℒ` equals `exp (-x)`. -/
@[simp, grind =] theorem inv_exp (x : CompletedLie d ℒ) : (exp x)⁻¹ = exp (-x) :=
  CompletedGroup.ext fun k ↦ by
    change projBCH k (exp x)⁻¹ = projBCH k (exp (-x))
    rw [map_inv, projBCH_exp, projBCH_exp, map_neg, NilpotentBCHGroup.inv_exp]

/-- Formal exponential of `-x` equals the group inverse `(exp x)⁻¹`. -/
theorem exp_neg (x : CompletedLie d ℒ) : exp (-x) = (exp x)⁻¹ := (inv_exp x).symm

/-- Formal logarithm of `g⁻¹` in `PronilpotentGroup d ℒ` is `-g.log`. -/
@[simp, grind =] theorem _root_.TauCeti.PronilpotentGroup.log_inv (g : PronilpotentGroup d ℒ) :
    PronilpotentGroup.log g⁻¹ = -PronilpotentGroup.log g := by
  ext k; change (projBCH k g⁻¹).log = -(projBCH k g).log; rw [map_inv, NilpotentBCHGroup.log_inv]

/-- Whenever `⁅x, y⁆ = 0` in `CompletedLie d ℒ`, their formal exponentials multiply additively:
$\widehat{\exp}(x + y) = \widehat{\exp}(x)\, \widehat{\exp}(y)$. -/
theorem exp_add_of_lie_eq_zero {x y : CompletedLie d ℒ} (hxy : ⁅x, y⁆ = 0) :
    exp (x + y) = exp x * exp y :=
  CompletedGroup.ext fun k ↦ by
    have hk : ⁅x.proj k, y.proj k⁆ = 0 := by rw [← LieHom.map_lie, hxy, map_zero]
    change projBCH k (exp (x + y)) = projBCH k (exp x * exp y)
    rw [map_mul, projBCH_exp, projBCH_exp, projBCH_exp, map_add,
      NilpotentBCHGroup.exp_mul_exp, bchMul_of_commute hk]

/-- Two formal exponentials in `PronilpotentGroup d ℒ` commute if and only if their Lie bracket in
`CompletedLie d ℒ` vanishes. -/
@[simp, grind =] theorem commute_exp_iff {x y : CompletedLie d ℒ} :
    Commute (exp x) (exp y) ↔ ⁅x, y⁆ = 0 := by
  refine ⟨fun h ↦ ext_proj fun k ↦ ?_, fun hxy ↦ ?_⟩
  · have hk : Commute (projBCH k (exp x)) (projBCH k (exp y)) := h.map (projBCH k)
    rw [projBCH_exp, projBCH_exp, NilpotentBCHGroup.commute_exp_iff] at hk
    simpa only [LieHom.map_lie, map_zero] using hk
  · have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
    rw [Commute, SemiconjBy, ← exp_add_of_lie_eq_zero hxy, ← exp_add_of_lie_eq_zero hyx, add_comm]

/-- Natural powers of `CompletedLie.exp x` equal `exp (n • x)`. -/
@[simp, grind =] theorem exp_pow (x : CompletedLie d ℒ) (n : ℕ) : (exp x) ^ n = exp (n • x) :=
  CompletedGroup.ext fun k ↦ by
    change projBCH k ((exp x) ^ n) = projBCH k (exp (n • x))
    rw [map_pow, projBCH_exp, projBCH_exp, NilpotentBCHGroup.exp_pow]; rfl

/-- Integer powers of `CompletedLie.exp x` equal `exp (n • x)`. -/
@[simp, grind =] theorem exp_zpow (x : CompletedLie d ℒ) (n : ℤ) : (exp x) ^ n = exp (n • x) :=
  CompletedGroup.ext fun k ↦ by
    change projBCH k ((exp x) ^ n) = projBCH k (exp (n • x))
    rw [map_zpow, projBCH_exp, projBCH_exp, NilpotentBCHGroup.exp_zpow]; rfl
end ExpLog
end CompletedLie

namespace PronilpotentGroup
section NontrivialInstance
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] {d : PositiveDegrees Γ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
/-- `PronilpotentGroup d ℒ` is nontrivial whenever `L` is nontrivial. -/
instance instNontrivial [Nontrivial L] :
    Nontrivial (PronilpotentGroup d ℒ) := CompletedLie.expEquiv.symm.nontrivial
end NontrivialInstance
end PronilpotentGroup

end CompletedLieAlgebra

/-! ### 4. Sign Subgroups and Unique Sign-Chamber Triangular Factorization -/
section SignFactorization
section SignHelpers
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [LieRing L]
  [LieAlgebra R L] (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L) [GradedLieAlgebra ℒ]
  [IsPositiveGrading d ℒ] {A : Type*} [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A]
  (θ : Γ →+ A)
private theorem isNilpotent_lieSubalgebra {R' L' : Type*} [CommRing R'] [LieRing L']
    [LieAlgebra R' L'] [LieRing.IsNilpotent L'] (K : LieSubalgebra R' L') :
    LieRing.IsNilpotent K :=
  Function.Injective.lieAlgebra_isNilpotent (f := K.incl) Subtype.val_injective

private theorem ker_truncationMap_isHomogeneous {k l : ℕ} (h : k ≤ l) :
    DirectSum.SetLike.IsHomogeneous (d.truncatedGrading ℒ l)
      (d.truncationMap ℒ h).ker.toSubmodule := by
  intro m x hx; rw [d.ker_truncationMap_eq_iSup ℒ h] at hx ⊢
  refine Submodule.iSup_induction _
    (motive := fun x ↦ (DirectSum.decompose (d.truncatedGrading ℒ l) x m : d.truncatedLie ℒ l) ∈
      ⨆ n : {n : Γ // (k : ℤ) < d.degree n ∧ d.degree n ≤ l}, d.truncatedGrading ℒ l n)
    hx (fun n y hy ↦ ?_) (by simp)
    (fun y z hy hz ↦ by
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]; exact add_mem hy hz)
  by_cases hmn : m = n.val
  · subst hmn; rw [DirectSum.decompose_of_mem_same _ hy]; exact Submodule.mem_iSup_of_mem n hy
  · rw [DirectSum.decompose_of_mem_ne _ hy (Ne.symm hmn)]; exact Submodule.zero_mem _

private theorem truncationMap_mem_signSubalgebra {k l : ℕ} (h : k ≤ l) {s : SignType}
    {x : d.truncatedLie ℒ l} (hx : x ∈ signSubalgebra (d.truncatedGrading ℒ l) θ s) :
    d.truncationMap ℒ h x ∈ signSubalgebra (d.truncatedGrading ℒ k) θ s :=
  map_mem_signSubalgebra (d.truncatedGrading ℒ l) θ (d.truncatedGrading ℒ k)
    (d.truncationMap ℒ h).toAddMonoidHom
    (fun n _ hy ↦ d.map_truncationMap_truncatedGrading ℒ h n ▸ Submodule.mem_map_of_mem hy) hx

private theorem signDecomposition_neg_add_zero_add_pos (k : ℕ) (z : d.truncatedLie ℒ k) :
    (signDecomposition (d.truncatedGrading ℒ k) θ z .neg : d.truncatedLie ℒ k) +
      (signDecomposition (d.truncatedGrading ℒ k) θ z .zero : d.truncatedLie ℒ k) +
      (signDecomposition (d.truncatedGrading ℒ k) θ z .pos : d.truncatedLie ℒ k) = z := by
  let sd := signDecomposition (d.truncatedGrading ℒ k) θ z
  have h : (sd 0 : d.truncatedLie ℒ k) + ((sd (-1) : _) + (sd 1 : _)) = z := by
    simpa [sd, SignType.univ_eq] using sum_signDecomposition (d.truncatedGrading ℒ k) θ z
  exact (by rw [SignType.neg_eq_neg_one, SignType.zero_eq_zero, SignType.pos_eq_one]; abel :
    (sd .neg : d.truncatedLie ℒ k) + (sd .zero : _) + (sd .pos : _) =
      (sd 0 : _) + ((sd (-1) : _) + (sd 1 : _))).trans h

private theorem eq_zero_of_add_signSubalgebra_eq_zero (k : ℕ)
    {w_neg w_zero w_pos : d.truncatedLie ℒ k}
    (hneg : w_neg ∈ signSubalgebra (d.truncatedGrading ℒ k) θ .neg)
    (hzero : w_zero ∈ signSubalgebra (d.truncatedGrading ℒ k) θ .zero)
    (hpos : w_pos ∈ signSubalgebra (d.truncatedGrading ℒ k) θ .pos)
    (hsum : w_neg + w_zero + w_pos = 0) : w_neg = 0 ∧ w_zero = 0 ∧ w_pos = 0 := by
  have hcomp : ∀ (s t : SignType) {x : d.truncatedLie ℒ k},
      x ∈ signSubalgebra (d.truncatedGrading ℒ k) θ s →
      (signDecomposition (d.truncatedGrading ℒ k) θ x t : d.truncatedLie ℒ k) =
        if t = s then x else 0 := fun s t {x} hx ↦ by
    classical
    rw [signDecomposition_apply]
    by_cases hts : t = s
    · subst hts; simp only [↓reduceIte]
      conv_rhs => rw [← DirectSum.sum_support_decompose (d.truncatedGrading ℒ k) x]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hs; · rfl
      exact ((mem_signSubalgebra_iff (d.truncatedGrading ℒ k) θ).mp hx n hs).symm
    · simp only [hts, ↓reduceIte]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      split_ifs with ht
      · exact (mem_signSubalgebra_iff (d.truncatedGrading ℒ k) θ).mp hx n
          (fun hs ↦ hts (ht.symm.trans hs))
      · rfl
  have h0 : ∀ t : SignType,
      (signDecomposition (d.truncatedGrading ℒ k) θ w_neg t : d.truncatedLie ℒ k) +
        (signDecomposition (d.truncatedGrading ℒ k) θ w_zero t : d.truncatedLie ℒ k) +
        (signDecomposition (d.truncatedGrading ℒ k) θ w_pos t : d.truncatedLie ℒ k) = 0 :=
    fun t ↦ by
    simpa only [map_add, map_zero, DirectSum.add_apply, DirectSum.zero_apply,
      Submodule.coe_add, ZeroMemClass.coe_zero] using congrArg
      (fun z ↦ (signDecomposition (d.truncatedGrading ℒ k) θ z t : d.truncatedLie ℒ k)) hsum
  have heval (t : SignType) := by
    have ht := h0 t
    rw [hcomp .neg t hneg, hcomp .zero t hzero, hcomp .pos t hpos] at ht
    exact ht
  exact ⟨by simpa using heval .neg, by simpa using heval .zero, by simpa using heval .pos⟩

private theorem lie_eq_zero_of_mem_ker_truncationMap_succ {k : ℕ}
    {z : d.truncatedLie ℒ (k + 1)} (hz : z ∈ (d.truncationMap ℒ (Nat.le_succ k)).ker)
    (x : d.truncatedLie ℒ (k + 1)) : ⁅z, x⁆ = 0 := by
  have hc := d.ker_truncationMap_succ_le_center ℒ k hz
  rw [LieModule.mem_maxTrivSubmodule] at hc; rw [← lie_skew, hc x, neg_zero]
end SignHelpers

section SignGroups
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {R L : Type*} [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] (d : PositiveDegrees Γ)
  (ℒ : Γ → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {A : Type*}
  [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A] (θ : Γ →+ A)
/-- Finite-order sign subgroup $\mathrm{Exp}(\mathfrak{g}_{\le k}^{\theta, s}) \subseteq
\mathrm{Exp}(\mathfrak{g}_{\le k})$, consisting of elements whose formal logarithm belongs to
`signSubalgebra (d.truncatedGrading ℒ k) θ s`. -/
noncomputable def truncatedSignSubgroup (k : ℕ) (s : SignType) :
    Subgroup (NilpotentBCHGroup (d.truncatedLie ℒ k)) where
  carrier := {g | g.log ∈ signSubalgebra (d.truncatedGrading ℒ k) θ s}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    let K := signSubalgebra (d.truncatedGrading ℒ k) θ s
    let _ : LieRing.IsNilpotent K := isNilpotent_lieSubalgebra K
    have hmap := (NilpotentBCHGroup.map K.incl).map_mul
      (NilpotentBCHGroup.exp ⟨g.log, hg⟩) (NilpotentBCHGroup.exp ⟨h.log, hh⟩)
    rw [NilpotentBCHGroup.exp_mul_exp, NilpotentBCHGroup.map_exp, NilpotentBCHGroup.map_exp,
      NilpotentBCHGroup.map_exp, NilpotentBCHGroup.exp_mul_exp] at hmap
    have hlog := congrArg NilpotentBCHGroup.log hmap
    change (K.incl (bchMul ⟨g.log, hg⟩ ⟨h.log, hh⟩) : d.truncatedLie ℒ k) =
      bchMul g.log h.log at hlog
    rw [Set.mem_ofPred_eq, NilpotentBCHGroup.log_mul, ← hlog]
    exact (bchMul (⟨g.log, hg⟩ : K) ⟨h.log, hh⟩).property
  inv_mem' {g} hg := by rw [Set.mem_ofPred_eq, NilpotentBCHGroup.log_inv]; exact neg_mem hg

/-- Membership in `truncatedSignSubgroup` holds iff `g.log` lies in `signSubalgebra`. -/
@[simp, grind =] theorem mem_truncatedSignSubgroup_iff {k : ℕ} {s : SignType}
    {g : NilpotentBCHGroup (d.truncatedLie ℒ k)} :
    g ∈ truncatedSignSubgroup d ℒ θ k s ↔ g.log ∈ signSubalgebra (d.truncatedGrading ℒ k) θ s :=
  Iff.rfl

/-- Exponential `exp x` lies in `truncatedSignSubgroup` iff `x` lies in `signSubalgebra`. -/
@[grind =] theorem exp_mem_truncatedSignSubgroup_iff {k : ℕ} {s : SignType}
    {x : d.truncatedLie ℒ k} :
    NilpotentBCHGroup.exp x ∈ truncatedSignSubgroup d ℒ θ k s ↔
      x ∈ signSubalgebra (d.truncatedGrading ℒ k) θ s := Iff.rfl

/-- Pronilpotent sign subgroup $\widehat{G}_d^{\theta, s}(\mathfrak{g}) \subseteq
\widehat{G}_d(\mathfrak{g})$, consisting of compatible group threads whose level-$k$ logarithm lies
in `signSubalgebra (d.truncatedGrading ℒ k) θ s` for every $k \in \mathbb{N}$. -/
noncomputable def pronilpotentSignSubgroup (s : SignType) : Subgroup (PronilpotentGroup d ℒ) :=
  ⨅ k : ℕ, (truncatedSignSubgroup d ℒ θ k s).comap
    (CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k :
      PronilpotentGroup d ℒ →* NilpotentBCHGroup (d.truncatedLie ℒ k))

/-- Definitional expansion of `pronilpotentSignSubgroup`. -/
theorem pronilpotentSignSubgroup_def (s : SignType) :
    pronilpotentSignSubgroup d ℒ θ s =
      ⨅ k : ℕ, (truncatedSignSubgroup d ℒ θ k s).comap
        (CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k :
          PronilpotentGroup d ℒ →* NilpotentBCHGroup (d.truncatedLie ℒ k)) := rfl

/-- Membership in `pronilpotentSignSubgroup` holds iff every projection log has sign `s`. -/
@[simp, grind =] theorem mem_pronilpotentSignSubgroup_iff {s : SignType}
    {g : PronilpotentGroup d ℒ} :
    g ∈ pronilpotentSignSubgroup d ℒ θ s ↔
      ∀ k : ℕ, (CompletedGroup.projection k g).log ∈
        signSubalgebra (d.truncatedGrading ℒ k) θ s :=
by
  rw [pronilpotentSignSubgroup_def, Subgroup.mem_iInf]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- `CompletedLie.exp x` lies in `pronilpotentSignSubgroup` iff every `x.proj k` has sign `s`. -/
@[grind =] theorem exp_mem_pronilpotentSignSubgroup_iff {s : SignType}
    {x : CompletedLie d ℒ} :
    CompletedLie.exp x ∈ pronilpotentSignSubgroup d ℒ θ s ↔
      ∀ k : ℕ, x.proj k ∈ signSubalgebra (d.truncatedGrading ℒ k) θ s :=
  (mem_pronilpotentSignSubgroup_iff d ℒ θ).trans
    (forall_congr' fun k ↦ by rw [CompletedLie.projection_exp, NilpotentBCHGroup.log_exp])

/-- Finite-order sign-chamber triangular multiplication map
$(u_-, u_0, u_+) \mapsto \exp(u_-)\, \exp(u_0)\, \exp(u_+)$ into
$\mathrm{Exp}(\mathfrak{g}_{\le k})$. -/
noncomputable def truncatedSignMul (k : ℕ) :
    signSubalgebra (d.truncatedGrading ℒ k) θ .neg ×
      signSubalgebra (d.truncatedGrading ℒ k) θ .zero ×
      signSubalgebra (d.truncatedGrading ℒ k) θ .pos → NilpotentBCHGroup (d.truncatedLie ℒ k) :=
  fun ⟨u_neg, u_zero, u_pos⟩ ↦
    NilpotentBCHGroup.exp u_neg.1 * NilpotentBCHGroup.exp u_zero.1 * NilpotentBCHGroup.exp u_pos.1

/-- Definitional expansion of `truncatedSignMul`. -/
theorem truncatedSignMul_def (k : ℕ) (p) : truncatedSignMul d ℒ θ k p =
    NilpotentBCHGroup.exp p.1.1 * NilpotentBCHGroup.exp p.2.1.1 * NilpotentBCHGroup.exp p.2.2.1 :=
  rfl

/-- Evaluation of `truncatedSignMul` on a triple `(u_neg, u_zero, u_pos)`. -/
@[simp, grind =] theorem truncatedSignMul_apply (k : ℕ) (u_neg u_zero u_pos) :
    truncatedSignMul d ℒ θ k (u_neg, u_zero, u_pos) =
      NilpotentBCHGroup.exp u_neg.1 * NilpotentBCHGroup.exp u_zero.1 *
        NilpotentBCHGroup.exp u_pos.1 := rfl

private theorem exp_add_left_of_mem_ker_truncationMap_succ {k : ℕ}
    {z : d.truncatedLie ℒ (k + 1)} (hz : z ∈ (d.truncationMap ℒ (Nat.le_succ k)).ker)
    (x : d.truncatedLie ℒ (k + 1)) :
    NilpotentBCHGroup.exp (z + x) = NilpotentBCHGroup.exp z * NilpotentBCHGroup.exp x := by
  rw [NilpotentBCHGroup.exp_mul_exp,
    bchMul_of_commute (lie_eq_zero_of_mem_ker_truncationMap_succ d ℒ hz x)]

private theorem exp_add_right_of_mem_ker_truncationMap_succ {k : ℕ}
    {z : d.truncatedLie ℒ (k + 1)} (hz : z ∈ (d.truncationMap ℒ (Nat.le_succ k)).ker)
    (x : d.truncatedLie ℒ (k + 1)) :
    NilpotentBCHGroup.exp (x + z) = NilpotentBCHGroup.exp x * NilpotentBCHGroup.exp z := by
  rw [NilpotentBCHGroup.exp_mul_exp, bchMul_of_commute
    (by rw [← lie_skew, lie_eq_zero_of_mem_ker_truncationMap_succ d ℒ hz x, neg_zero])]

private theorem commute_exp_of_mem_ker_truncationMap_succ {k : ℕ}
    {z : d.truncatedLie ℒ (k + 1)} (hz : z ∈ (d.truncationMap ℒ (Nat.le_succ k)).ker)
    (g : NilpotentBCHGroup (d.truncatedLie ℒ (k + 1))) :
    Commute (NilpotentBCHGroup.exp z) g := by
  rw [← NilpotentBCHGroup.exp_log g]
  exact NilpotentBCHGroup.commute_exp_of_lie_eq_zero
    (lie_eq_zero_of_mem_ker_truncationMap_succ d ℒ hz g.log)

private theorem truncatedSignMul_injective_step {k : ℕ}
    (ih_inj : Function.Injective (truncatedSignMul d ℒ θ k)) :
    Function.Injective (truncatedSignMul d ℒ θ (k + 1)) := by
  let τ := d.truncationMap ℒ (Nat.le_succ k)
  let mapTr {s : SignType} (u : signSubalgebra (d.truncatedGrading ℒ (k + 1)) θ s) :
      signSubalgebra (d.truncatedGrading ℒ k) θ s :=
    ⟨τ u.1, truncationMap_mem_signSubalgebra d ℒ θ (Nat.le_succ k) u.2⟩
  rintro ⟨u_neg, u_zero, u_pos⟩ ⟨v_neg, v_zero, v_pos⟩ huv
  have heq_k := ih_inj (show truncatedSignMul d ℒ θ k (mapTr u_neg, mapTr u_zero, mapTr u_pos) =
      truncatedSignMul d ℒ θ k (mapTr v_neg, mapTr v_zero, mapTr v_pos) by
    simpa only [mapTr, truncatedSignMul, map_mul, NilpotentBCHGroup.map_exp] using
      congrArg (NilpotentBCHGroup.map τ) huv)
  let w_neg := v_neg.1 - u_neg.1; let w_zero := v_zero.1 - u_zero.1; let w_pos := v_pos.1 - u_pos.1
  have hτ_neg : τ u_neg.1 = τ v_neg.1 := congrArg (Subtype.val ∘ Prod.fst) heq_k
  have hτ_zero : τ u_zero.1 = τ v_zero.1 := congrArg (Subtype.val ∘ Prod.fst ∘ Prod.snd) heq_k
  have hτ_pos : τ u_pos.1 = τ v_pos.1 := congrArg (Subtype.val ∘ Prod.snd ∘ Prod.snd) heq_k
  have hw_neg : w_neg ∈ τ.ker := by rw [LieHom.mem_ker, map_sub, hτ_neg, sub_self]
  have hw_zero : w_zero ∈ τ.ker := by rw [LieHom.mem_ker, map_sub, hτ_zero, sub_self]
  have hw_pos : w_pos ∈ τ.ker := by rw [LieHom.mem_ker, map_sub, hτ_pos, sub_self]
  change NilpotentBCHGroup.exp u_neg.1 * NilpotentBCHGroup.exp u_zero.1 *
    NilpotentBCHGroup.exp u_pos.1 =
    NilpotentBCHGroup.exp v_neg.1 * NilpotentBCHGroup.exp v_zero.1 *
    NilpotentBCHGroup.exp v_pos.1 at huv
  have hsplit {u v : d.truncatedLie ℒ (k + 1)} (hw : v - u ∈ τ.ker) :
      NilpotentBCHGroup.exp v = NilpotentBCHGroup.exp u * NilpotentBCHGroup.exp (v - u) := by
    rw [← exp_add_right_of_mem_ker_truncationMap_succ d ℒ hw u, add_sub_cancel]
  rw [hsplit hw_neg, hsplit hw_zero, hsplit hw_pos] at huv
  have c1 := (commute_exp_of_mem_ker_truncationMap_succ d ℒ hw_neg
    (NilpotentBCHGroup.exp u_zero.1)).eq
  have c2 := (commute_exp_of_mem_ker_truncationMap_succ d ℒ hw_neg
    (NilpotentBCHGroup.exp u_pos.1)).eq
  have c3 := (commute_exp_of_mem_ker_truncationMap_succ d ℒ hw_zero
    (NilpotentBCHGroup.exp u_pos.1)).eq
  have hrearr {a₁ b₁ a₂ b₂ a₃ b₃ : NilpotentBCHGroup (d.truncatedLie ℒ (k + 1))}
      (hc1 : b₁ * a₂ = a₂ * b₁) (hc2 : b₁ * a₃ = a₃ * b₁) (hc3 : b₂ * a₃ = a₃ * b₂) :
      a₁ * b₁ * (a₂ * b₂) * (a₃ * b₃) = a₁ * a₂ * a₃ * (b₁ * b₂ * b₃) :=
    calc a₁ * b₁ * (a₂ * b₂) * (a₃ * b₃)
      _ = a₁ * (b₁ * a₂) * b₂ * a₃ * b₃ := by group
      _ = a₁ * a₂ * b₁ * (b₂ * a₃) * b₃ := by rw [hc1]; group
      _ = a₁ * a₂ * (b₁ * a₃) * b₂ * b₃ := by rw [hc3]; group
      _ = a₁ * a₂ * a₃ * (b₁ * b₂ * b₃) := by rw [hc2]; group
  rw [hrearr c1 c2 c3] at huv
  have hw_prod : NilpotentBCHGroup.exp w_neg * NilpotentBCHGroup.exp w_zero *
      NilpotentBCHGroup.exp w_pos = 1 := mul_left_cancel (huv.symm.trans (mul_one _).symm)
  rw [← exp_add_left_of_mem_ker_truncationMap_succ d ℒ hw_neg w_zero,
      ← exp_add_left_of_mem_ker_truncationMap_succ d ℒ (add_mem hw_neg hw_zero) w_pos,
      NilpotentBCHGroup.exp_eq_one_iff] at hw_prod
  obtain ⟨hw1, hw2, hw3⟩ := eq_zero_of_add_signSubalgebra_eq_zero d ℒ θ (k + 1)
    (sub_mem v_neg.2 u_neg.2) (sub_mem v_zero.2 u_zero.2) (sub_mem v_pos.2 u_pos.2) hw_prod
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hw1).symm)
    (Prod.ext (Subtype.ext (sub_eq_zero.mp hw2).symm) (Subtype.ext (sub_eq_zero.mp hw3).symm))

private theorem truncatedSignMul_surjective_step {k : ℕ}
    (ih_surj : Function.Surjective (truncatedSignMul d ℒ θ k)) :
    Function.Surjective (truncatedSignMul d ℒ θ (k + 1)) := by
  let τ := d.truncationMap ℒ (Nat.le_succ k)
  have hsurj_sign : ∀ (s : SignType) (u : signSubalgebra (d.truncatedGrading ℒ k) θ s),
      ∃ u' : signSubalgebra (d.truncatedGrading ℒ (k + 1)) θ s, τ u'.1 = u.1 := fun s u ↦ by
    have hmap := map_signSubalgebra (d.truncatedGrading ℒ (k + 1)) θ
      (d.truncatedGrading ℒ k) τ (d.map_truncationMap_truncatedGrading ℒ (Nat.le_succ k)) s
    have hu : u.1 ∈ ((signSubalgebra (d.truncatedGrading ℒ (k + 1)) θ s).map τ).toSubmodule := by
      rw [hmap]; exact u.2
    obtain ⟨w, hw, hτw⟩ := Submodule.mem_map.mp hu; exact ⟨⟨w, hw⟩, hτw⟩
  intro g
  obtain ⟨⟨u_neg_k, u_zero_k, u_pos_k⟩, hgk⟩ := ih_surj (NilpotentBCHGroup.map τ g)
  obtain ⟨u_neg', hτ_neg⟩ := hsurj_sign .neg u_neg_k
  obtain ⟨u_zero', hτ_zero⟩ := hsurj_sign .zero u_zero_k
  obtain ⟨u_pos', hτ_pos⟩ := hsurj_sign .pos u_pos_k
  let h : NilpotentBCHGroup (d.truncatedLie ℒ (k + 1)) :=
    (NilpotentBCHGroup.exp u_neg'.1)⁻¹ * g *
      (NilpotentBCHGroup.exp u_pos'.1)⁻¹ * (NilpotentBCHGroup.exp u_zero'.1)⁻¹
  have hh_ker : h.log ∈ τ.ker := by
    rw [← NilpotentBCHGroup.mem_ker_map_iff, MonoidHom.mem_ker]
    change NilpotentBCHGroup.map τ ((NilpotentBCHGroup.exp u_neg'.1)⁻¹ * g *
      (NilpotentBCHGroup.exp u_pos'.1)⁻¹ * (NilpotentBCHGroup.exp u_zero'.1)⁻¹) = 1
    simp only [map_mul, map_inv, NilpotentBCHGroup.map_exp, hτ_neg, hτ_zero, hτ_pos, ← hgk,
      truncatedSignMul]
    group
  let z := h.log
  let z_neg := signDecomposition (d.truncatedGrading ℒ (k + 1)) θ z .neg
  let z_zero := signDecomposition (d.truncatedGrading ℒ (k + 1)) θ z .zero
  let z_pos := signDecomposition (d.truncatedGrading ℒ (k + 1)) θ z .pos
  have hz_homog := ker_truncationMap_isHomogeneous d ℒ (Nat.le_succ k)
  have hz_neg : z_neg.1 ∈ τ.ker :=
    signDecomposition_mem (d.truncatedGrading ℒ (k + 1)) θ τ.ker.toSubmodule hz_homog hh_ker .neg
  have hz_zero : z_zero.1 ∈ τ.ker :=
    signDecomposition_mem (d.truncatedGrading ℒ (k + 1)) θ τ.ker.toSubmodule hz_homog hh_ker .zero
  have hz_pos : z_pos.1 ∈ τ.ker :=
    signDecomposition_mem (d.truncatedGrading ℒ (k + 1)) θ τ.ker.toSubmodule hz_homog hh_ker .pos
  have hexp_z : NilpotentBCHGroup.exp z =
      NilpotentBCHGroup.exp z_neg.1 * NilpotentBCHGroup.exp z_zero.1 *
        NilpotentBCHGroup.exp z_pos.1 := by
    rw [← signDecomposition_neg_add_zero_add_pos d ℒ θ (k + 1) z,
        exp_add_right_of_mem_ker_truncationMap_succ d ℒ hz_pos (z_neg.1 + z_zero.1),
        exp_add_left_of_mem_ker_truncationMap_succ d ℒ hz_neg z_zero.1]
  refine ⟨(⟨u_neg'.1 + z_neg.1, add_mem u_neg'.2 z_neg.2⟩,
           ⟨z_zero.1 + u_zero'.1, add_mem z_zero.2 u_zero'.2⟩,
           ⟨z_pos.1 + u_pos'.1, add_mem z_pos.2 u_pos'.2⟩), ?_⟩
  dsimp only [truncatedSignMul]
  rw [exp_add_right_of_mem_ker_truncationMap_succ d ℒ hz_neg u_neg'.1,
      exp_add_left_of_mem_ker_truncationMap_succ d ℒ hz_zero u_zero'.1,
      exp_add_left_of_mem_ker_truncationMap_succ d ℒ hz_pos u_pos'.1]
  have hc_pos := (commute_exp_of_mem_ker_truncationMap_succ d ℒ hz_pos
    (NilpotentBCHGroup.exp u_zero'.1)).eq
  have hrearr {a₁ b₁ b₂ a₂ b₃ a₃ : NilpotentBCHGroup (d.truncatedLie ℒ (k + 1))}
      (hc : b₃ * a₂ = a₂ * b₃) :
      a₁ * b₁ * (b₂ * a₂) * (b₃ * a₃) = a₁ * (b₁ * b₂ * b₃) * a₂ * a₃ :=
    calc a₁ * b₁ * (b₂ * a₂) * (b₃ * a₃)
      _ = a₁ * b₁ * b₂ * (a₂ * b₃) * a₃ := by group
      _ = a₁ * (b₁ * b₂ * b₃) * a₂ * a₃ := by rw [← hc]; group
  rw [hrearr hc_pos, ← hexp_z, NilpotentBCHGroup.exp_log]
  dsimp only [h]; group

/-- **Finite-order sign-chamber triangular factorization**: for every truncation order $k \in
\mathbb{N}$, the map $(u_-, u_0, u_+) \mapsto \exp(u_-)\, \exp(u_0)\, \exp(u_+)$ is a bijection
from $\mathfrak{g}_{\le k}^{\theta, -} \times \mathfrak{g}_{\le k}^{\theta, 0} \times
\mathfrak{g}_{\le k}^{\theta, +}$ onto $\mathrm{Exp}(\mathfrak{g}_{\le k})$. -/
theorem truncatedSignMul_bijective (k : ℕ) : Function.Bijective (truncatedSignMul d ℒ θ k) := by
  induction k with
  | zero =>
    have _ : Subsingleton (NilpotentBCHGroup (d.truncatedLie ℒ 0)) :=
      (NilpotentBCHGroup.expEquiv (d.truncatedLie ℒ 0)).symm.subsingleton
    exact ⟨fun _ _ _ ↦ Prod.ext (Subtype.ext (Subsingleton.elim _ _))
        (Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _))),
      fun _ ↦ ⟨(0, 0, 0), Subsingleton.elim _ _⟩⟩
  | succ _ ih =>
    exact ⟨truncatedSignMul_injective_step d ℒ θ ih.1, truncatedSignMul_surjective_step d ℒ θ ih.2⟩

private noncomputable def pronilpotentProjBCH (k : ℕ) :
    PronilpotentGroup d ℒ →* NilpotentBCHGroup (d.truncatedLie ℒ k) :=
  CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k

/-- **Unique sign-chamber triangular factorization in `PronilpotentGroup`**: the group
multiplication map
$\widehat{G}_d^{\theta, -}(\mathfrak{g}) \times \widehat{G}_d^{\theta, 0}(\mathfrak{g}) \times
\widehat{G}_d^{\theta, +}(\mathfrak{g}) \to \widehat{G}_d(\mathfrak{g})$,
$(g_-, g_0, g_+) \mapsto g_-\, g_0\, g_+$, is bijective. -/
theorem pronilpotentSignMul_bijective :
    Function.Bijective
      (fun p : pronilpotentSignSubgroup d ℒ θ .neg ×
          pronilpotentSignSubgroup d ℒ θ .zero ×
          pronilpotentSignSubgroup d ℒ θ .pos ↦
        (p.1 : PronilpotentGroup d ℒ) * p.2.1 * p.2.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g_neg, g_zero, g_pos⟩ ⟨h_neg, h_zero, h_pos⟩ heq
    have hk : ∀ k : ℕ,
        pronilpotentProjBCH d ℒ k g_neg.1 = pronilpotentProjBCH d ℒ k h_neg.1 ∧
        pronilpotentProjBCH d ℒ k g_zero.1 = pronilpotentProjBCH d ℒ k h_zero.1 ∧
        pronilpotentProjBCH d ℒ k g_pos.1 = pronilpotentProjBCH d ℒ k h_pos.1 := fun k ↦ by
      have hproj := congrArg (pronilpotentProjBCH d ℒ k) heq
      rw [map_mul, map_mul, map_mul, map_mul] at hproj
      let lg {s} (x : pronilpotentSignSubgroup d ℒ θ s) :
          signSubalgebra (d.truncatedGrading ℒ k) θ s :=
        ⟨(pronilpotentProjBCH d ℒ k x.1).log, (mem_pronilpotentSignSubgroup_iff d ℒ θ).mp x.2 k⟩
      have hinj := (truncatedSignMul_bijective d ℒ θ k).1
        (show truncatedSignMul d ℒ θ k (lg g_neg, lg g_zero, lg g_pos) =
            truncatedSignMul d ℒ θ k (lg h_neg, lg h_zero, lg h_pos) by
          simpa only [lg, truncatedSignMul, NilpotentBCHGroup.exp_log] using hproj)
      exact ⟨NilpotentBCHGroup.ext (congrArg (fun p ↦ p.1.1) hinj),
        NilpotentBCHGroup.ext (congrArg (fun p ↦ p.2.1.1) hinj),
        NilpotentBCHGroup.ext (congrArg (fun p ↦ p.2.2.1) hinj)⟩
    exact Prod.ext (Subtype.ext (CompletedGroup.ext fun k ↦ (hk k).1))
      (Prod.ext (Subtype.ext (CompletedGroup.ext fun k ↦ (hk k).2.1))
        (Subtype.ext (CompletedGroup.ext fun k ↦ (hk k).2.2)))
  · intro g
    choose t ht using fun k : ℕ ↦
      (truncatedSignMul_bijective d ℒ θ k).2 (pronilpotentProjBCH d ℒ k g)
    have hcompat : ∀ {k l : ℕ} (h : k ≤ l),
        d.truncationMap ℒ h (t l).1.1 = (t k).1.1 ∧
        d.truncationMap ℒ h (t l).2.1.1 = (t k).2.1.1 ∧
        d.truncationMap ℒ h (t l).2.2.1 = (t k).2.2.1 := fun {k l} h ↦ by
      let τ := d.truncationMap ℒ h
      have hmap_proj : NilpotentBCHGroup.map τ (pronilpotentProjBCH d ℒ l g) =
          pronilpotentProjBCH d ℒ k g :=
        CompletedGroup.map_projection (F := pronilpotentGroupTower d ℒ) k l h g
      let mapTr {s : SignType} (u : signSubalgebra (d.truncatedGrading ℒ l) θ s) :
          signSubalgebra (d.truncatedGrading ℒ k) θ s :=
        ⟨τ u.1, truncationMap_mem_signSubalgebra d ℒ θ h u.2⟩
      have h1 : truncatedSignMul d ℒ θ k (mapTr (t l).1, mapTr (t l).2.1, mapTr (t l).2.2) =
          NilpotentBCHGroup.map τ (truncatedSignMul d ℒ θ l (t l)) := by
        simp only [mapTr, truncatedSignMul, map_mul, NilpotentBCHGroup.map_exp]
      have hinj : (mapTr (t l).1, mapTr (t l).2.1, mapTr (t l).2.2) = t k :=
        (truncatedSignMul_bijective d ℒ θ k).1 (by rw [h1, ht l, hmap_proj, ← ht k])
      exact ⟨congrArg (fun p ↦ p.1.1) hinj, congrArg (fun p ↦ p.2.1.1) hinj,
        congrArg (fun p ↦ p.2.2.1) hinj⟩
    let u_neg : CompletedLie d ℒ := ⟨fun k ↦ (t k).1.1, fun _ _ h ↦ (hcompat h).1⟩
    let u_zero : CompletedLie d ℒ := ⟨fun k ↦ (t k).2.1.1, fun _ _ h ↦ (hcompat h).2.1⟩
    let u_pos : CompletedLie d ℒ := ⟨fun k ↦ (t k).2.2.1, fun _ _ h ↦ (hcompat h).2.2⟩
    let mkG {s} (u : CompletedLie d ℒ) (hu : ∀ k, u.proj k ∈ signSubalgebra _ θ s) :
        pronilpotentSignSubgroup d ℒ θ s :=
      ⟨CompletedLie.exp u, (exp_mem_pronilpotentSignSubgroup_iff d ℒ θ).mpr hu⟩
    refine ⟨(mkG u_neg fun k ↦ (t k).1.2, mkG u_zero fun k ↦ (t k).2.1.2,
      mkG u_pos fun k ↦ (t k).2.2.2), CompletedGroup.ext fun k ↦ ?_⟩
    have hexp_eq : ∀ x : CompletedLie d ℒ,
        pronilpotentProjBCH d ℒ k (CompletedLie.exp x) = NilpotentBCHGroup.exp (x.proj k) :=
      fun x ↦ CompletedLie.projection_exp k x
    change pronilpotentProjBCH d ℒ k
      (CompletedLie.exp u_neg * CompletedLie.exp u_zero * CompletedLie.exp u_pos) =
      pronilpotentProjBCH d ℒ k g
    rw [map_mul, map_mul, hexp_eq, hexp_eq, hexp_eq]
    exact ht k

/-- Equivalence packaging the unique sign-chamber triangular factorization
$\widehat{G}_d^{\theta, -}(\mathfrak{g}) \times \widehat{G}_d^{\theta, 0}(\mathfrak{g}) \times
\widehat{G}_d^{\theta, +}(\mathfrak{g}) \xrightarrow{\sim} \widehat{G}_d(\mathfrak{g})$. -/
noncomputable def pronilpotentSignFactorEquiv :
    (pronilpotentSignSubgroup d ℒ θ (-1) × pronilpotentSignSubgroup d ℒ θ 0 ×
      pronilpotentSignSubgroup d ℒ θ 1) ≃ PronilpotentGroup d ℒ :=
  Equiv.ofBijective (fun p ↦ (p.1 : PronilpotentGroup d ℒ) * p.2.1 * p.2.2)
    (pronilpotentSignMul_bijective d ℒ θ)

/-- Forward evaluation of `pronilpotentSignFactorEquiv` multiplies the three sign factors. -/
@[simp, grind =] theorem pronilpotentSignFactorEquiv_apply
    (p : pronilpotentSignSubgroup d ℒ θ (-1) × pronilpotentSignSubgroup d ℒ θ 0 ×
      pronilpotentSignSubgroup d ℒ θ 1) :
    pronilpotentSignFactorEquiv d ℒ θ p = (p.1 : PronilpotentGroup d ℒ) * p.2.1 * p.2.2 := rfl

/-- Multiplying the three sign components of `(pronilpotentSignFactorEquiv d ℒ θ).symm g`
recovers `g`. -/
@[simp, grind =] theorem mul_pronilpotentSignFactorEquiv_symm (g : PronilpotentGroup d ℒ) :
    (((pronilpotentSignFactorEquiv d ℒ θ).symm g).1 : PronilpotentGroup d ℒ) *
      (((pronilpotentSignFactorEquiv d ℒ θ).symm g).2.1 : PronilpotentGroup d ℒ) *
      (((pronilpotentSignFactorEquiv d ℒ θ).symm g).2.2 : PronilpotentGroup d ℒ) = g :=
  (pronilpotentSignFactorEquiv d ℒ θ).apply_symm_apply g
end SignGroups
end SignFactorization

/-! ### 5. Domain-Authentic Rank-Two Tropical Vertex Witnesses -/
section RankTwoWitnesses
/-- Positive degree structure on `ℤ × ℤ` supported on `nonnegQuadrant = ℕ²` with total-degree
functional `(a, b) ↦ a + b`. -/
def nonnegQuadrantPositiveDegrees : PositiveDegrees (ℤ × ℤ) where
  monoid := nonnegQuadrant
  degree := AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ
  degree_pos := by
    rintro ⟨a, b⟩ hab hne; obtain ⟨ha, hb⟩ := mem_nonnegQuadrant_iff.mp hab; change 0 < a + b
    rcases eq_or_lt_of_le ha with rfl | _ <;> rcases eq_or_lt_of_le hb with rfl | _
    · exact False.elim (hne rfl)
    all_goals omega
  finite_le k :=
    ((Set.finite_Icc (0 : ℤ) k).prod (Set.finite_Icc (0 : ℤ) k)).subset
      fun ⟨a, b⟩ ⟨hab, hd⟩ ↦ by
        obtain ⟨ha, hb⟩ := mem_nonnegQuadrant_iff.mp hab; change a + b ≤ k at hd
        dsimp only at ha hb; exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩

/-- Support submonoid of `nonnegQuadrantPositiveDegrees` is `nonnegQuadrant`. -/
@[simp, grind =] theorem nonnegQuadrantPositiveDegrees_monoid :
    nonnegQuadrantPositiveDegrees.monoid = nonnegQuadrant := rfl

/-- Degree functional of `nonnegQuadrantPositiveDegrees` sums coordinates `p.1 + p.2`. -/
@[simp, grind =] theorem nonnegQuadrantPositiveDegrees_degree (p : ℤ × ℤ) :
    nonnegQuadrantPositiveDegrees.degree p = p.1 + p.2 := rfl

/-- `tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant` is positively graded over
`nonnegQuadrantPositiveDegrees`. -/
instance instIsPositiveGradingNonnegQuadrant :
    IsPositiveGrading nonnegQuadrantPositiveDegrees
      (tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant) where
  eq_bot n hn := tropicalVertexGrade_eq_bot_of_not_mem_or_eq_zero n hn

/-- Completed Lie algebra of `TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant` with respect to
`nonnegQuadrantPositiveDegrees`. -/
abbrev RankTwoCompletedLie : Type :=
  CompletedLie nonnegQuadrantPositiveDegrees (tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant)

/-- Pronilpotent BCH Lie group of `TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant` with respect to
`nonnegQuadrantPositiveDegrees`. -/
abbrev RankTwoPronilpotentGroup : Type :=
  PronilpotentGroup nonnegQuadrantPositiveDegrees (tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant)

private theorem rankTwoFstWallGen_ne_zero : rankTwoFstWallGen ≠ 0 := fun h ↦ by
  have h01 := DFunLike.congr_fun (TropicalVertexLie.ofHomogeneous_eq_zero_iff.mp h) (0, 1)
  simp at h01

/-- Domain-authentic `[Nontrivial]` instance on `RankTwoCompletedLie`. -/
scoped instance instNontrivialRankTwoCompletedLie : Nontrivial RankTwoCompletedLie :=
  have : Nontrivial (TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant) :=
    ⟨⟨rankTwoFstWallGen, 0, rankTwoFstWallGen_ne_zero⟩⟩
  inferInstance

/-- Domain-authentic `[Nontrivial]` instance on `RankTwoPronilpotentGroup`. -/
scoped instance instNontrivialRankTwoPronilpotentGroup : Nontrivial RankTwoPronilpotentGroup :=
  have : Nontrivial (TropicalVertexLie ℚ (ℤ × ℤ) nonnegQuadrant) :=
    ⟨⟨rankTwoFstWallGen, 0, rankTwoFstWallGen_ne_zero⟩⟩
  inferInstance

/-- Non-commutativity witness in `RankTwoPronilpotentGroup`: the exponentials of the coordinate
wall generators in degrees `(1, 0)` and `(0, 1)` do not commute. -/
theorem exists_noncommuting_rankTwoPronilpotentGroup :
    ∃ g h : RankTwoPronilpotentGroup, g * h ≠ h * g := by
  let x : RankTwoCompletedLie := CompletedLie.ofLie rankTwoFstWallGen
  let y : RankTwoCompletedLie := CompletedLie.ofLie rankTwoSndWallGen
  refine ⟨CompletedLie.exp x, CompletedLie.exp y, fun hcomm ↦ ?_⟩
  have hc : Commute (CompletedLie.exp x) (CompletedLie.exp y) := hcomm
  rw [CompletedLie.commute_exp_iff] at hc
  have hbr : CompletedLie.ofLie (d := nonnegQuadrantPositiveDegrees)
      (ℒ := tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant)
      ⁅rankTwoFstWallGen, rankTwoSndWallGen⁆ = 0 := by rwa [LieHom.map_lie]
  exact lie_rankTwoFstWallGen_rankTwoSndWallGen_ne_zero
    (CompletedLie.ofLie_injective (hbr.trans (map_zero _).symm))

/-- Positive non-vacuity witness for `pronilpotentSignSubgroup`: under `(a, b) ↦ a - b`,
`exp (ofLie rankTwoFstWallGen)` is a non-identity element of the positive sign subgroup. -/
theorem exists_ne_one_mem_rankTwoPronilpotentSignSubgroup_pos :
    ∃ g : RankTwoPronilpotentGroup, g ≠ 1 ∧ g ∈ pronilpotentSignSubgroup
      nonnegQuadrantPositiveDegrees (tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant)
      (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) .pos := by
  let θ : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ
  let x : RankTwoCompletedLie := CompletedLie.ofLie rankTwoFstWallGen
  refine ⟨CompletedLie.exp x, fun hx ↦ rankTwoFstWallGen_ne_zero (CompletedLie.ofLie_injective
    ((CompletedLie.exp_eq_one_iff.mp hx).trans (map_zero _).symm)), ?_⟩
  rw [exp_mem_pronilpotentSignSubgroup_iff]; intro k; dsimp only [x]; rw [CompletedLie.proj_ofLie]
  have hsign : SignType.sign (θ (1, 0)) = .pos := by simp [θ, SignType.pos_eq_one]
  exact hsign ▸ le_signSubalgebra _ θ (1, 0)
    ((nonnegQuadrantPositiveDegrees.mem_truncatedGrading_iff _).mpr ⟨rankTwoFstWallGen,
      ofHomogeneous_mem_tropicalVertexGrade (1, 0) (by simp) (by decide) _ (by simp), rfl⟩)

/-- Negative non-vacuity witness for `pronilpotentSignSubgroup`: under `(a, b) ↦ a - b`,
`exp (ofLie rankTwoSndWallGen)` does not belong to the positive sign subgroup. -/
theorem exists_not_mem_rankTwoPronilpotentSignSubgroup_pos :
    ∃ g : RankTwoPronilpotentGroup, g ∉ pronilpotentSignSubgroup
      nonnegQuadrantPositiveDegrees (tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant)
      (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ) .pos := by
  let d₂ := nonnegQuadrantPositiveDegrees
  let ℒ₂ := tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant
  let θ : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ
  let y : RankTwoCompletedLie := CompletedLie.ofLie rankTwoSndWallGen
  refine ⟨CompletedLie.exp y, fun hy ↦ ?_⟩
  have hy1 := (exp_mem_pronilpotentSignSubgroup_iff d₂ ℒ₂ θ).mp hy 1
  dsimp only [y] at hy1; rw [CompletedLie.proj_ofLie] at hy1
  have hy_mem : rankTwoSndWallGen ∈ ℒ₂ (0, 1) :=
    ofHomogeneous_mem_tropicalVertexGrade (0, 1) (by simp) (by decide) _ (by simp)
  have hdeg : (LieSubmodule.Quotient.mk rankTwoSndWallGen : d₂.truncatedLie ℒ₂ 1) ∈
      d₂.truncatedGrading ℒ₂ 1 (0, 1) :=
    (d₂.mem_truncatedGrading_iff ℒ₂).mpr ⟨rankTwoSndWallGen, hy_mem, rfl⟩
  have hdec := (mem_signSubalgebra_iff _ θ).mp hy1 (0, 1) (by simp [θ, SignType.pos_eq_one])
  rw [DirectSum.decompose_of_mem_same _ hdeg] at hdec
  have hdec0 := (d₂.mem_degreeIdeal_iff ℒ₂).mp ((LieSubmodule.Quotient.mk_eq_zero _).mp hdec)
    (0, 1) (by simp [d₂])
  rw [DirectSum.decompose_of_mem_same ℒ₂ hy_mem] at hdec0
  simpa using DFunLike.congr_fun (TropicalVertexLie.ofHomogeneous_eq_zero_iff.mp hdec0) (1, 0)
end RankTwoWitnesses
end TauCeti
