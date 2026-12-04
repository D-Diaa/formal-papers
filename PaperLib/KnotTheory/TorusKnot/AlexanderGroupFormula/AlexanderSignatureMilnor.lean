module

public import PaperLib.KnotTheory.Concordance.LevineAlgebraicGroup.MetabolicSeifertTristramLevineHom
public import PaperLib.KnotTheory.TorusKnot.Group
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Presentation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.KnotTheory.TorusKnot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightLim
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.Matrix.HermitianSignature.Basic
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Torus Knot Groups, Alexander Polynomials, and Brieskorn–Litherland Signatures

Symmetry and group classification of $(p, q)$ torus knots, closed-form Alexander polynomial and
genus formula, and Brieskorn–Litherland Tristram–Levine signature/jump formulas yielding a
$\mathbb{Z}$-linearly independent family of $(2, p)$ torus knots in Levine's concordance group.
-/
public section
open Filter Topology Function Matrix LaurentPolynomial Polynomial
open scoped ComplexConjugate ContDiff Kronecker Manifold
open KnotTheory.ConcordanceTorusVassiliev
open PaperLib.KnotTheory (TorusKnotGroup)
open Monoid (CoprodI)
namespace PaperLib.KnotTheory.ConcordanceTorusVassiliev
/-! ### 1. Coprime Torus Knots and `T(p, q) ≅ T(q, p)` Symmetry -/
section TorusKnotSymmetry
/-- Smooth $S^3$-diffeomorphism swapping the two complex coordinates of $\mathbb{C}^2$. -/
noncomputable def torusKnotSwapDiffeomorph :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
    Diffeomorph (𝓡 3) (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  (TauCeti.complexProdToEuclideanFour.symm.trans ((LinearIsometryEquiv.withLpProdComm 2 ℝ ℂ ℂ).trans
    TauCeti.complexProdToEuclideanFour)).unitSphereDiffeomorph ∞
/-- Ambient smooth $S^3$-diffeomorphism carrying $T(p, q)$ to $T(q, p)$. -/
theorem torusKnot_symm_diffeomorph (p q : ℤ) (h : IsCoprime p q) :
    TauCeti.SmoothEmbedding.transDiffeomorph (TauCeti.torusKnot p q h)
      torusKnotSwapDiffeomorph = TauCeti.torusKnot q p h.symm :=
  TauCeti.transDiffeomorph_torusKnot_withLpProdComm h
/-- Reversing the orientation of $T(p, q)$ yields $T(-p, -q)$. -/
theorem torusKnot_reverse (p q : ℤ) (h : IsCoprime p q) : (TauCeti.torusKnot p q h).reverse =
    TauCeti.torusKnot (-p) (-q) h.neg_neg := TauCeti.reverse_torusKnot h
/-- Taking the mirror image of $T(p, q)$ yields $T(p, -q)$. -/
theorem torusKnot_mirror (p q : ℤ) (h : IsCoprime p q) : (TauCeti.torusKnot p q h).mirror =
    TauCeti.torusKnot p (-q) h.neg_right := TauCeti.mirror_torusKnot h
/-- The right-handed trefoil coincides with the $(2, 3)$ torus knot. -/
theorem torusKnot_rightHandedTrefoil : TauCeti.rightHandedTrefoil =
    TauCeti.torusKnot 2 3 (Int.isCoprime_iff_gcd_eq_one.2 rfl) :=
  TauCeti.rightHandedTrefoil_eq_torusKnot
private def mkMulEquiv {G H : Type*} [Group G] [Group H] (f : G →* H) (g : H →* G)
    (hfg : g.comp f = MonoidHom.id G) (hgf : f.comp g = MonoidHom.id H) : G ≃* H :=
  ⟨⟨f, g, DFunLike.congr_fun hfg, DFunLike.congr_fun hgf⟩, f.map_mul⟩
/-- Group isomorphism swapping generators of `TorusKnotGroup p q` and `TorusKnotGroup q p`. -/
def torusKnotGroupSymm (p q : ℕ) : TorusKnotGroup p q ≃* TorusKnotGroup q p :=
  mkMulEquiv (TorusKnotGroup.lift (TorusKnotGroup.y q p) (TorusKnotGroup.x q p)
      (TorusKnotGroup.x_pow_eq_y_pow q p).symm)
    (TorusKnotGroup.lift (TorusKnotGroup.y p q) (TorusKnotGroup.x p q)
      (TorusKnotGroup.x_pow_eq_y_pow p q).symm)
    (TorusKnotGroup.hom_ext (by simp) (by simp)) (TorusKnotGroup.hom_ext (by simp) (by simp))
/-- `torusKnotGroupSymm` sends `x` to `y`. -/
@[simp] theorem torusKnotGroupSymm_x (p q : ℕ) : torusKnotGroupSymm p q (TorusKnotGroup.x p q) =
    TorusKnotGroup.y q p := by simp [torusKnotGroupSymm, mkMulEquiv]
/-- `torusKnotGroupSymm` sends `y` to `x`. -/
@[simp] theorem torusKnotGroupSymm_y (p q : ℕ) : torusKnotGroupSymm p q (TorusKnotGroup.y p q) =
    TorusKnotGroup.x q p := by simp [torusKnotGroupSymm, mkMulEquiv]
/-- The inverse of `torusKnotGroupSymm p q` is `torusKnotGroupSymm q p`. -/
@[simp] theorem torusKnotGroupSymm_symm (p q : ℕ) : (torusKnotGroupSymm p q).symm =
    torusKnotGroupSymm q p := MulEquiv.toMonoidHom_injective (TorusKnotGroup.hom_ext
  (by simp [torusKnotGroupSymm, mkMulEquiv]) (by simp [torusKnotGroupSymm, mkMulEquiv]))
end TorusKnotSymmetry
/-! ### 2. Torus Knot Group Presentation, Center, `PSL₂(ℝ)`, and Classification -/
section TorusKnotGroupStructure
/-- Canonical presentation $\langle a, b \mid a^p = b^q \rangle$ of `TorusKnotGroup p q`. -/
@[expose] def torusKnotGroupPresentation (p q : ℕ) :
    Group.Presentation (TorusKnotGroup p q) (Fin 2) :=
  Group.Presentation.ofFreeGroupHom (PresentedGroup.mk (TorusKnotGroup.relSet p q))
    (QuotientGroup.mk'_surjective _) (TorusKnotGroup.relSet p q) (QuotientGroup.ker_mk' _)
/-- The relator set of `torusKnotGroupPresentation p q` is `TorusKnotGroup.relSet p q`. -/
@[simp] theorem torusKnotGroupPresentation_rel (p q : ℕ) :
    (torusKnotGroupPresentation p q).rel = TorusKnotGroup.relSet p q := rfl
/-- The first generator of `torusKnotGroupPresentation p q` is `x p q`. -/
@[simp] theorem torusKnotGroupPresentation_val_zero (p q : ℕ) :
  (torusKnotGroupPresentation p q).val 0 = TorusKnotGroup.x p q := by rw [TorusKnotGroup.x_def]; rfl
/-- The second generator of `torusKnotGroupPresentation p q` is `y p q`. -/
@[simp] theorem torusKnotGroupPresentation_val_one (p q : ℕ) :
  (torusKnotGroupPresentation p q).val 1 = TorusKnotGroup.y p q := by rw [TorusKnotGroup.y_def]; rfl
/-- Every torus knot group `TorusKnotGroup p q` is finitely presented. -/
theorem isFinitelyPresented_torusKnotGroup (p q : ℕ) : Group.IsFinitelyPresented
    (TorusKnotGroup p q) := by
  let S : Set (FreeGroup (Fin 2)) := {FreeGroup.of 0 ^ p * (FreeGroup.of (1 : Fin 2) ^ q)⁻¹}
  have hrel : PresentedGroup.of (rels := S) (0 : Fin 2) ^ p =
      PresentedGroup.of (rels := S) (1 : Fin 2) ^ q := by
    have h := PresentedGroup.one_of_mem (rels := S) (Set.mem_singleton _)
    rw [map_mul, map_inv, map_pow, map_pow] at h; exact mul_inv_eq_one.mp h
  let f : PresentedGroup S →* TorusKnotGroup p q := PresentedGroup.toGroup
    (f := ![TorusKnotGroup.x p q, TorusKnotGroup.y p q]) fun r hr => by
      rcases Set.mem_singleton_iff.mp hr with rfl; simp [TorusKnotGroup.x_pow_eq_y_pow]
  let g : TorusKnotGroup p q →* PresentedGroup S :=
    TorusKnotGroup.lift (PresentedGroup.of (rels := S) 0) (PresentedGroup.of (rels := S) 1) hrel
  let e := mkMulEquiv f g (PresentedGroup.ext fun i => by fin_cases i <;> simp [f, g])
    (TorusKnotGroup.hom_ext (by simp [f, g]) (by simp [f, g]))
  exact (Group.Presentation.ofFreeGroupHom (e.toMonoidHom.comp (PresentedGroup.mk S))
    (e.surjective.comp (QuotientGroup.mk'_surjective _)) S (by
      ext w; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        EmbeddingLike.map_eq_one_iff]; exact QuotientGroup.eq_one_iff w)).isFinitelyPresented
    (Set.finite_singleton _)
private def torusKnotGroupToInt (p q : ℕ) : TorusKnotGroup p q →* Multiplicative ℤ :=
  TorusKnotGroup.lift (Multiplicative.ofAdd (q : ℤ)) (Multiplicative.ofAdd (p : ℤ))
    (Multiplicative.toAdd.injective (by simp [mul_comm]))
/-- For coprime `p, q`, the abelianization of `TorusKnotGroup p q` is isomorphic to
`Multiplicative ℤ` via `x ↦ q`, `y ↦ p`. -/
def torusKnotGroupAbelianizationEquiv {p q : ℕ} (hcop : Nat.Coprime p q) :
    Group.Abelianization (TorusKnotGroup p q) ≃* Multiplicative ℤ :=
  let ax := Group.Abelianization.of (TorusKnotGroup.x p q)
  let ay := Group.Abelianization.of (TorusKnotGroup.y p q)
  let g := ax ^ Nat.gcdB p q * ay ^ Nat.gcdA p q
  have hbez : (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
    have h := Nat.gcd_eq_gcd_ab p q; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  have hxy : ax ^ (p : ℤ) = ay ^ (q : ℤ) := by
    rw [zpow_natCast, zpow_natCast, ← map_pow, ← map_pow, TorusKnotGroup.x_pow_eq_y_pow]
  mkMulEquiv (Group.Abelianization.lift (torusKnotGroupToInt p q)) (zpowersHom _ g)
    (Group.Abelianization.lift.symm.injective (TorusKnotGroup.hom_ext
      (by simp only [Group.Abelianization.lift_symm_apply, MonoidHom.comp_apply, MonoidHom.id_apply,
            Group.Abelianization.lift_apply_of, torusKnotGroupToInt, TorusKnotGroup.lift_x,
            zpowersHom_apply, toAdd_ofAdd, g, mul_zpow, ← _root_.zpow_mul]
          rw [mul_comm (Nat.gcdA p q) (q : ℤ), _root_.zpow_mul ay (q : ℤ), ← hxy,
            ← _root_.zpow_mul, ← _root_.zpow_add,
            show Nat.gcdB p q * (q : ℤ) + (p : ℤ) * Nat.gcdA p q = 1 by linarith, zpow_one])
      (by simp only [Group.Abelianization.lift_symm_apply, MonoidHom.comp_apply, MonoidHom.id_apply,
            Group.Abelianization.lift_apply_of, torusKnotGroupToInt, TorusKnotGroup.lift_y,
            zpowersHom_apply, toAdd_ofAdd, g, mul_zpow, ← _root_.zpow_mul]
          rw [mul_comm (Nat.gcdB p q) (p : ℤ), _root_.zpow_mul ax (p : ℤ), hxy,
            ← _root_.zpow_mul, ← _root_.zpow_add,
            show (q : ℤ) * Nat.gcdB p q + Nat.gcdA p q * (p : ℤ) = 1 by linarith, zpow_one])))
    (MonoidHom.ext fun m => Multiplicative.toAdd.injective (by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, zpowersHom_apply, g, ax, ay, map_zpow,
        map_mul, Group.Abelianization.lift_apply_of, torusKnotGroupToInt, TorusKnotGroup.lift_x,
        TorusKnotGroup.lift_y, toAdd_zpow, toAdd_mul, toAdd_ofAdd, smul_eq_mul]
      linear_combination Multiplicative.toAdd m * hbez))
/-- Action of `torusKnotGroupAbelianizationEquiv` on the image of `x`. -/
@[simp] theorem torusKnotGroupAbelianizationEquiv_of_x {p q : ℕ} (hcop : Nat.Coprime p q) :
    torusKnotGroupAbelianizationEquiv hcop (Group.Abelianization.of (TorusKnotGroup.x p q)) =
      Multiplicative.ofAdd (q : ℤ) := by
  simp [torusKnotGroupAbelianizationEquiv, mkMulEquiv, torusKnotGroupToInt]
/-- Action of `torusKnotGroupAbelianizationEquiv` on the image of `y`. -/
@[simp] theorem torusKnotGroupAbelianizationEquiv_of_y {p q : ℕ} (hcop : Nat.Coprime p q) :
    torusKnotGroupAbelianizationEquiv hcop (Group.Abelianization.of (TorusKnotGroup.y p q)) =
      Multiplicative.ofAdd (p : ℤ) := by
  simp [torusKnotGroupAbelianizationEquiv, mkMulEquiv, torusKnotGroupToInt]
local instance instNormalZPowersTorusKnot (p q : ℕ) :
    (Subgroup.zpowers (TorusKnotGroup.x p q ^ p)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (TorusKnotGroup.x_pow_mem_center p q))
/-- Group structure on the two cyclic factors of the free product `ℤ/p * ℤ/q`. -/
local instance instGroupTorusKnotQuotFactor (p q : ℕ) (i : Fin 2) :
    Group (if i = 0 then Multiplicative (ZMod p) else Multiplicative (ZMod q)) := by
  split_ifs <;> infer_instance
private abbrev ZModPair (p q : ℕ) (i : Fin 2) : Type :=
  if i = 0 then Multiplicative (ZMod p) else Multiplicative (ZMod q)
private def zmodPowHom {H : Type*} [Group H] {n : ℕ} (hn : n ≠ 0) (g : H) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* H where
  toFun m := g ^ (Multiplicative.toAdd m).val
  map_one' := by have : NeZero n := ⟨hn⟩; simp
  map_mul' a b := by
    have : NeZero n := ⟨hn⟩; simp only [toAdd_mul, ZMod.val_add]; rw [← pow_add]
    conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd a).val +
      (Multiplicative.toAdd b).val) n, pow_add, pow_mul, hg, one_pow, one_mul]
private lemma zmodPowHom_ofAdd_one {H : Type*} [Group H] {n : ℕ} (hn : 2 ≤ n) (g : H)
    (hg : g ^ n = 1) : zmodPowHom (by omega : n ≠ 0) g hg (Multiplicative.ofAdd (1 : ZMod n)) =
      g := by have : NeZero n := ⟨by omega⟩; simp [zmodPowHom, ZMod.val_one'' (by omega : n ≠ 1)]
private lemma zmodPowHom_ext {H : Type*} [Group H] {n : ℕ} (hn : 2 ≤ n)
    {f₁ f₂ : Multiplicative (ZMod n) →* H}
    (h : f₁ (Multiplicative.ofAdd (1 : ZMod n)) = f₂ (Multiplicative.ofAdd (1 : ZMod n))) :
    f₁ = f₂ := MonoidHom.ext fun m => by
  have : NeZero n := ⟨by omega⟩
  rw [show m = Multiplicative.ofAdd (1 : ZMod n) ^ (Multiplicative.toAdd m).val from
    Multiplicative.toAdd.injective (by simp), map_pow, map_pow, h]
private lemma zmod_mul_pow_eq_one {n : ℕ} (x : Multiplicative (ZMod n)) : x ^ n = 1 :=
  Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
/-- Quotienting `TorusKnotGroup p q` by `⟨x^p⟩` yields `(ℤ/pℤ) * (ℤ/qℤ)`. -/
def torusKnotGroupQuotCenterEquiv {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (TorusKnotGroup p q ⧸ Subgroup.zpowers (TorusKnotGroup.x p q ^ p)) ≃*
      CoprodI (fun i : Fin 2 =>
        if i = 0 then Multiplicative (ZMod p) else Multiplicative (ZMod q)) := by
  let a0 : ZModPair p q 0 := Multiplicative.ofAdd (1 : ZMod p)
  let b0 : ZModPair p q 1 := Multiplicative.ofAdd (1 : ZMod q)
  let a := CoprodI.of (M := ZModPair p q) (i := 0) a0
  let b := CoprodI.of (M := ZModPair p q) (i := 1) b0; have ha : a ^ p = 1 := by
    rw [show a ^ p = CoprodI.of (M := ZModPair p q) (i := 0) (a0 ^ p) from (map_pow _ _ _).symm,
      show a0 ^ p = 1 from zmod_mul_pow_eq_one _, map_one]
  have hb : b ^ q = 1 := by
    rw [show b ^ q = CoprodI.of (M := ZModPair p q) (i := 1) (b0 ^ q) from (map_pow _ _ _).symm,
      show b0 ^ q = 1 from zmod_mul_pow_eq_one _, map_one]
  let φ₀ := TorusKnotGroup.lift a b (ha.trans hb.symm)
  let φ := QuotientGroup.lift (Subgroup.zpowers (TorusKnotGroup.x p q ^ p)) φ₀
    (Subgroup.zpowers_le.mpr (by rw [MonoidHom.mem_ker, map_pow]; simpa [φ₀] using ha))
  let qmk := QuotientGroup.mk' (Subgroup.zpowers (TorusKnotGroup.x p q ^ p))
  have hxp : qmk (TorusKnotGroup.x p q) ^ p = 1 := (QuotientGroup.eq_one_iff _).mpr (by simp)
  have hyq : qmk (TorusKnotGroup.y p q) ^ q = 1 := by
    rw [← map_pow, ← TorusKnotGroup.x_pow_eq_y_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  let ψ : CoprodI (ZModPair p q) →*
      (TorusKnotGroup p q ⧸ Subgroup.zpowers (TorusKnotGroup.x p q ^ p)) :=
    CoprodI.lift fun | ⟨0, _⟩ => zmodPowHom (by omega) (qmk (TorusKnotGroup.x p q)) hxp
                     | ⟨1, _⟩ => zmodPowHom (by omega) (qmk (TorusKnotGroup.y p q)) hyq
  refine mkMulEquiv φ ψ (QuotientGroup.monoidHom_ext _ (TorusKnotGroup.hom_ext
      (by change ψ (φ₀ _) = _; rw [TorusKnotGroup.lift_x]; exact zmodPowHom_ofAdd_one hp _ hxp)
      (by change ψ (φ₀ _) = _; rw [TorusKnotGroup.lift_y]; exact zmodPowHom_ofAdd_one hq _ hyq)))
    (CoprodI.ext_hom _ _ fun i => by
      fin_cases i
      · exact zmodPowHom_ext hp (by
          change φ (zmodPowHom (by omega) _ hxp (Multiplicative.ofAdd (1 : ZMod p))) = a
          rw [zmodPowHom_ofAdd_one hp]; exact TorusKnotGroup.lift_x a b _)
      · exact zmodPowHom_ext hq (by
          change φ (zmodPowHom (by omega) _ hyq (Multiplicative.ofAdd (1 : ZMod q))) = b
          rw [zmodPowHom_ofAdd_one hq]; exact TorusKnotGroup.lift_y a b _))
private lemma word_equiv_neWord_prod {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [DecidableEq ι] [∀ i, DecidableEq (G i)] {i j : ι} (w : CoprodI.NeWord G i j) :
    CoprodI.Word.equiv w.prod = w.toWord :=
  CoprodI.Word.equiv.symm.injective (by simp [CoprodI.Word.equiv, CoprodI.NeWord.prod])
private lemma equivPair_head_neWord {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [DecidableEq ι] [∀ i, DecidableEq (G i)] {i j : ι} (w : CoprodI.NeWord G i j) :
    (CoprodI.Word.equivPair i w.toWord).head = w.head := by
  rw [CoprodI.Word.equivPair_head]; have h1 : w.toWord.toList.head? = some ⟨i, w.head⟩ :=
    w.toList_head?
  rcases hcons : w.toWord.toList with _ | ⟨x, t⟩; · exact (w.toList_ne_nil hcons).elim
  · rw [hcons, List.head?_cons, Option.some.injEq] at h1; subst h1; simp
private lemma neWord_head_ne_one {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (w : CoprodI.NeWord G i j) : w.head ≠ 1 :=
  w.toWord.ne_one _ (List.mem_of_head? w.toList_head?)
private lemma neWord_inv_length {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (w : CoprodI.NeWord G i j) : w.inv.toList.length = w.toList.length := by
  induction w with
  | singleton _ _ => rfl
  | append v₁ _ v₂ ih₁ ih₂ =>
    change (v₂.inv.toList ++ v₁.inv.toList).length = (v₁.toList ++ v₂.toList).length
    rw [List.length_append, List.length_append, ih₁, ih₂, add_comm]
/-- Every free product of at least two nontrivial groups has trivial center. -/
theorem center_coprodI_eq_bot {ι : Type*} [Nontrivial ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Nontrivial (G i)] : Subgroup.center (CoprodI G) = ⊥ := by
  classical
  rw [Subgroup.eq_bot_iff_forall]; intro g hg; by_contra hg1
  obtain ⟨i, j, w, hw⟩ := CoprodI.NeWord.of_word (CoprodI.Word.equiv g) fun h =>
    hg1 (CoprodI.Word.equiv.injective (by simpa [CoprodI.Word.equiv] using h))
  have hgw : g = w.prod := CoprodI.Word.equiv.injective (by rw [word_equiv_neWord_prod, hw])
  by_cases hij : i = j
  · subst hij; obtain ⟨k, hki⟩ := exists_ne i; obtain ⟨a, ha⟩ := exists_ne (1 : G k)
    let wL := CoprodI.NeWord.append (CoprodI.NeWord.singleton a ha) hki w
    let wR := CoprodI.NeWord.append w hki.symm (CoprodI.NeWord.singleton a ha)
    have hword : wL.toWord = wR.toWord := by
      rw [← word_equiv_neWord_prod wL, ← word_equiv_neWord_prod wR]
      simpa [wL, wR, CoprodI.NeWord.append_prod, CoprodI.NeWord.prod_singleton, hgw] using
        congrArg CoprodI.Word.equiv (Subgroup.mem_center_iff.mp hg (CoprodI.of a))
    have hhead : wL.toList.head? = wR.toList.head? := congrArg (fun u => u.toList.head?) hword
    rw [CoprodI.NeWord.toList_head?, CoprodI.NeWord.toList_head?] at hhead
    exact hki (congrArg Sigma.fst (Option.some.inj hhead))
  · let a : G i := w.head⁻¹; have ha : a ≠ 1 := inv_ne_one.mpr (neWord_head_ne_one w)
    have hcomm := Subgroup.mem_center_iff.mp hg (CoprodI.of a); rw [hgw] at hcomm
    let wR := CoprodI.NeWord.append w (Ne.symm hij) (CoprodI.NeWord.singleton a ha)
    have hLsmul : CoprodI.Word.equiv (CoprodI.of a * w.prod) = CoprodI.of a • w.toWord :=
      CoprodI.Word.equiv.symm.injective
        (by simp [CoprodI.Word.equiv, CoprodI.Word.prod_smul, CoprodI.NeWord.prod])
    have hLtail : CoprodI.of a • w.toWord = (CoprodI.Word.equivPair i w.toWord).tail := by
      rw [CoprodI.Word.of_smul_def, equivPair_head_neWord, inv_mul_cancel]
      exact (CoprodI.Word.rcons_eq_smul _).trans (by simp)
    have hlen_tail : (CoprodI.Word.equivPair i w.toWord).tail.toList.length ≤
        w.toWord.toList.length := by
      conv_rhs => rw [((CoprodI.Word.equivPair i).symm_apply_apply w.toWord).symm]
      simp only [CoprodI.Word.equivPair_symm, CoprodI.Word.rcons]; split_ifs <;> simp
    have hword_eq : (CoprodI.Word.equivPair i w.toWord).tail = wR.toWord := by
      rw [← hLtail, ← hLsmul, hcomm, show w.prod * CoprodI.of a = wR.prod from by
          simp [wR, CoprodI.NeWord.append_prod, CoprodI.NeWord.prod_singleton],
        word_equiv_neWord_prod]
    have hlen_R : wR.toWord.toList.length = w.toWord.toList.length + 1 := by
      change (w.toList ++ [(⟨i, a⟩ : Σ k, G k)]).length = w.toList.length + 1; simp
    have := congrArg (fun u => u.toList.length) hword_eq; omega
/-- For `2 ≤ p, q`, the center of `TorusKnotGroup p q` is the cyclic subgroup `⟨x^p⟩`. -/
theorem center_torusKnotGroup_eq_zpowers {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Subgroup.center (TorusKnotGroup p q) = Subgroup.zpowers (TorusKnotGroup.x p q ^ p) :=
  le_antisymm (fun g hg => by
    let e := torusKnotGroupQuotCenterEquiv hp hq
    have : Fact (1 < p) := ⟨by omega⟩; have : Fact (1 < q) := ⟨by omega⟩
    have : ∀ i : Fin 2, Nontrivial (ZModPair p q i) := fun i => by
      dsimp [ZModPair]; split_ifs <;> infer_instance
    have hcent : e (QuotientGroup.mk g) ∈ Subgroup.center (CoprodI (ZModPair p q)) :=
      Subgroup.mem_center_iff.mpr fun y => by
        obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (e.symm y)
        rw [show y = e (QuotientGroup.mk h) from by rw [hh, e.apply_symm_apply], ← map_mul,
          ← map_mul]; congr 1; change QuotientGroup.mk (h * g) = QuotientGroup.mk (g * h)
        rw [Subgroup.mem_center_iff.mp hg h]
    rw [center_coprodI_eq_bot, Subgroup.mem_bot] at hcent
    exact (QuotientGroup.eq_one_iff g).mp (e.injective (by simpa using hcent)))
    (Subgroup.zpowers_le.mpr (TorusKnotGroup.x_pow_mem_center p q))
/-- For `2 ≤ p, q`, the center of `TorusKnotGroup p q` is isomorphic to `Multiplicative ℤ`. -/
noncomputable def centerTorusKnotGroupEquivInt {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Subgroup.center (TorusKnotGroup p q) ≃* Multiplicative ℤ :=
  let φ : Multiplicative ℤ →* Subgroup.zpowers (TorusKnotGroup.x p q ^ p) :=
    (zpowersHom _ (TorusKnotGroup.x p q ^ p)).codRestrict _ fun k => ⟨Multiplicative.toAdd k, rfl⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab => Multiplicative.toAdd.injective ?_,
      fun ⟨_, k, hk⟩ => ⟨Multiplicative.ofAdd k, Subtype.ext hk⟩⟩
    have h : Multiplicative.toAdd (torusKnotGroupToInt p q ((TorusKnotGroup.x p q ^ p) ^
        Multiplicative.toAdd a)) = Multiplicative.toAdd (torusKnotGroupToInt p q
        ((TorusKnotGroup.x p q ^ p) ^ Multiplicative.toAdd b)) :=
      congrArg (fun u : Subgroup.zpowers (TorusKnotGroup.x p q ^ p) =>
        Multiplicative.toAdd (torusKnotGroupToInt p q u.1)) hab
    simp only [map_zpow, map_pow, torusKnotGroupToInt, TorusKnotGroup.lift_x, toAdd_zpow, toAdd_pow,
      toAdd_ofAdd, smul_eq_mul, nsmul_eq_mul] at h
    exact mul_right_cancel₀ (by positivity : ((p : ℤ) * q) ≠ 0) h
  (MulEquiv.subgroupCongr (center_torusKnotGroup_eq_zpowers hp hq)).trans
    (MulEquiv.ofBijective φ hbij).symm
/-- Projective special linear group $\mathrm{PSL}_2(\mathbb{R})$. -/
abbrev PSL2R : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℝ ⧸ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℝ)
private abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
private noncomputable def sl2Rot (θ : ℝ) : SL2R :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ],
    by rw [Matrix.det_fin_two_of]; linarith [Real.cos_sq_add_sin_sq θ]⟩
private lemma sl2Rot_mul (θ₁ θ₂ : ℝ) : sl2Rot θ₁ * sl2Rot θ₂ = sl2Rot (θ₁ + θ₂) := by
  ext i j; change ((sl2Rot θ₁ : Mat2) * (sl2Rot θ₂ : Mat2)) i j = _; fin_cases i <;> fin_cases j <;>
    simp [sl2Rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
private lemma sl2Rot_pow (θ : ℝ) (n : ℕ) : sl2Rot θ ^ n = sl2Rot (n * θ) := by
  induction n with
  | zero => rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Rot]
  | succ k ih => rw [pow_succ, ih, sl2Rot_mul]; congr 1; push_cast; ring
private lemma sl2Rot_pi_div_pow {n : ℕ} (hn : 2 ≤ n) : sl2Rot (Real.pi / n) ^ n = -1 := by
  rw [sl2Rot_pow, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Rot]
private noncomputable def sl2DiagTwo : SL2R :=
  ⟨!![2, 0; 0, (1 / 2 : ℝ)], by rw [Matrix.det_fin_two_of]; norm_num⟩
private lemma center_sl2_eq_one_or_neg_one (Z : SL2R) (hZ : Z ∈ Subgroup.center SL2R) :
    Z = 1 ∨ Z = -1 := by
  obtain ⟨r, hr, hsc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
  rcases (by simpa using hr : r = 1 ∨ r = -1) with rfl | rfl <;>
    [left; right] <;> (ext i j; rw [← hsc]; fin_cases i <;> fin_cases j <;> simp)
/-- Non-abelian representation of `TorusKnotGroup p q` into `PSL2R`. -/
noncomputable def torusKnotGroupToPSL2R {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    TorusKnotGroup p q →* PSL2R :=
  let qmk := QuotientGroup.mk' (Subgroup.center SL2R)
  let A := sl2Rot (Real.pi / p); let B := sl2DiagTwo * sl2Rot (Real.pi / q) * sl2DiagTwo⁻¹
  have hBq : B ^ q = -1 := by
    rw [show B ^ q = sl2DiagTwo * sl2Rot (Real.pi / q) ^ q * sl2DiagTwo⁻¹ by simp [B, conj_pow],
      sl2Rot_pi_div_pow hq]; ext i j; simp
  TorusKnotGroup.lift (qmk A) (qmk B) (by rw [← map_pow, ← map_pow, sl2Rot_pi_div_pow hp, hBq])
/-- For `2 ≤ p, q`, `Subgroup.center (TorusKnotGroup p q) ≤ (torusKnotGroupToPSL2R hp hq).ker`. -/
theorem torusKnotGroupToPSL2R_center_le_ker {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Subgroup.center (TorusKnotGroup p q) ≤ (torusKnotGroupToPSL2R hp hq).ker := by
  rw [center_torusKnotGroup_eq_zpowers hp hq, Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow,
    torusKnotGroupToPSL2R, TorusKnotGroup.lift_x, ← map_pow, sl2Rot_pi_div_pow hp]
  exact (QuotientGroup.eq_one_iff _).mpr (Matrix.SpecialLinearGroup.mem_center_iff.mpr
    ⟨-1, by norm_num, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩)
/-- The image of `torusKnotGroupToPSL2R` is non-abelian for `2 ≤ p, q`. -/
theorem torusKnotGroupToPSL2R_nonabelian {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    torusKnotGroupToPSL2R hp hq (TorusKnotGroup.x p q) *
        torusKnotGroupToPSL2R hp hq (TorusKnotGroup.y p q) ≠
      torusKnotGroupToPSL2R hp hq (TorusKnotGroup.y p q) *
        torusKnotGroupToPSL2R hp hq (TorusKnotGroup.x p q) := fun hcomm => by
  let A := sl2Rot (Real.pi / p); let B := sl2DiagTwo * sl2Rot (Real.pi / q) * sl2DiagTwo⁻¹
  have hmem : (B * A)⁻¹ * (A * B) ∈ Subgroup.center SL2R :=
    QuotientGroup.eq.mp (by simpa [torusKnotGroupToPSL2R, A, B] using hcomm.symm)
  let Dinv : SL2R := ⟨!![(1 / 2 : ℝ), 0; 0, 2], by rw [Matrix.det_fin_two_of]; norm_num⟩
  have hDinv : sl2DiagTwo⁻¹ = Dinv := inv_eq_of_mul_eq_one_right (by
    ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [sl2DiagTwo, Dinv, Matrix.mul_apply, Fin.sum_univ_two])
  have hAmat : (A : Mat2) = !![Real.cos (Real.pi / p), -Real.sin (Real.pi / p);
      Real.sin (Real.pi / p), Real.cos (Real.pi / p)] := rfl
  have hBmat : (B : Mat2) = !![Real.cos (Real.pi / q), -4 * Real.sin (Real.pi / q);
      (1 / 4 : ℝ) * Real.sin (Real.pi / q), Real.cos (Real.pi / q)] := by
    rw [show B = sl2DiagTwo * sl2Rot (Real.pi / q) * Dinv by rw [← hDinv]]
    ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul]; fin_cases i <;> fin_cases j <;>
      simp [sl2DiagTwo, sl2Rot, Dinv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsc : ∀ n : ℕ, 2 ≤ n → 0 < Real.sin (Real.pi / n) ∧ 0 ≤ Real.cos (Real.pi / n) := fun n hn =>
    ⟨Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))),
     Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < n)],
         div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hn)⟩⟩
  obtain ⟨hs1, hc1⟩ := hsc p hp; obtain ⟨hs2, hc2⟩ := hsc q hq
  rcases center_sl2_eq_one_or_neg_one _ hmem with h1 | hm1
  · have h00 := congrArg (fun M : SL2R => (M : Mat2) 0 0) (inv_mul_eq_one.mp h1).symm
    simp only [Matrix.SpecialLinearGroup.coe_mul, hAmat, hBmat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    exact (mul_pos hs1 hs2).ne' (by linarith)
  · have hAB : A * B = -(B * A) := by simpa [mul_assoc] using congrArg (fun X => (B * A) * X) hm1
    have h00 := congrArg (fun M : SL2R => (M : Mat2) 0 0) hAB
    have h01 := congrArg (fun M : SL2R => (M : Mat2) 0 1) hAB
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, hAmat, hBmat,
      Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
    have : Real.cos (Real.pi / p) = 0 := (by nlinarith)
    have : Real.cos (Real.pi / q) = 0 := (by nlinarith); exact (mul_pos hs1 hs2).ne' (by nlinarith)
private lemma neWord_pow_ne_one {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (hij : i ≠ j) (w : CoprodI.NeWord G i j) {n : ℕ} (hn : 0 < n) : w.prod ^ n ≠ 1 := by
  classical
  have hex : ∀ k : ℕ, ∃ u : CoprodI.NeWord G i j, u.prod = w.prod ^ (k + 1) := fun k => by
    induction k with
    | zero => exact ⟨w, by simp⟩
    | succ k ih => obtain ⟨u, hu⟩ := ih; exact ⟨CoprodI.NeWord.append u hij.symm w, by
        rw [CoprodI.NeWord.append_prod, hu, ← pow_succ]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; obtain ⟨u, hu⟩ := hex k
  rw [← hu]; intro h1; apply u.toList_ne_nil
  have := congrArg (fun x => (CoprodI.Word.equiv x).toList) h1; rw [word_equiv_neWord_prod] at this
  change u.toList = (CoprodI.Word.equiv (1 : CoprodI G)).toList at this
  simpa [CoprodI.Word.equiv] using this
private lemma neWord_split_of_len_ge_two {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i : ι} (w : CoprodI.NeWord G i i) (hlen : 2 ≤ w.toList.length) :
    ∃ (k : ι) (_ : k ≠ i) (u : CoprodI.NeWord G k i),
      w.prod = CoprodI.of w.head * u.prod ∧ u.toList.length + 1 = w.toList.length := by
  classical
  let tailW := (CoprodI.Word.equivPair i w.toWord).tail; have hhead_eq := equivPair_head_neWord w
  have hprod : w.prod = CoprodI.of w.head * tailW.prod := by
    have h := congrArg CoprodI.Word.prod
      (CoprodI.Word.equivPair_head_smul_equivPair_tail (i := i) w.toWord)
    rw [hhead_eq, CoprodI.Word.prod_smul] at h; exact h.symm
  have hlist_w : w.toList = ⟨i, w.head⟩ :: tailW.toList := by
    have h := congrArg CoprodI.Word.toList
      ((CoprodI.Word.equivPair i).symm_apply_apply w.toWord).symm
    change w.toList = _ at h; rw [h, CoprodI.Word.equivPair_symm]; unfold CoprodI.Word.rcons
    split_ifs with h0
    · exact (neWord_head_ne_one w (hhead_eq ▸ h0)).elim
    · simp [hhead_eq, tailW]
  have htail_len : tailW.toList.length + 1 = w.toList.length := by rw [hlist_w]; simp
  obtain ⟨k, l, u, hu⟩ := CoprodI.NeWord.of_word tailW fun he => by
    simp [he, CoprodI.Word.empty] at htail_len; omega
  have hki : k ≠ i := fun hEq => by
    subst hEq; exact (CoprodI.Word.equivPair k w.toWord).fstIdx_ne (by
      change tailW.fstIdx = some k; rw [← hu]
      simp [CoprodI.Word.fstIdx, CoprodI.NeWord.toWord, u.toList_head?])
  have hli : l = i := by
    have hlw := w.toList_getLast?
    rw [hlist_w, ← congrArg CoprodI.Word.toList hu, List.getLast?_cons] at hlw
    change some (u.toList.getLast?.getD ⟨i, w.head⟩) = some ⟨i, w.last⟩ at hlw
    rw [u.toList_getLast?] at hlw; exact (by simpa using hlw : l = i ∧ _).1
  subst hli; exact ⟨k, hki, u, by simpa [CoprodI.NeWord.prod, hu] using hprod, by
    simpa [CoprodI.NeWord.toWord, ← congrArg (fun x => x.toList.length) hu] using htail_len⟩
/-- Every finite-order element of a free product `Monoid.CoprodI G` is conjugate to a factor. -/
theorem isConj_of_isOfFinOrder_coprodI {ι : Type*} [Nonempty ι] {G : ι → Type*}
    [∀ i, Group (G i)] {g : CoprodI G} (hg : IsOfFinOrder g) :
    ∃ (i : ι) (x : G i), IsConj (CoprodI.of x) g := by
  classical
  suffices ∀ n : ℕ, ∀ g : CoprodI G, (CoprodI.Word.equiv g).toList.length ≤ n → IsOfFinOrder g →
      ∃ (i : ι) (x : G i), IsConj (CoprodI.of x) g from this _ g le_rfl hg
  intro n; induction n with
  | zero => intro g hlen _; obtain ⟨i⟩ := ‹Nonempty ι›
            have hg1 : g = 1 := CoprodI.Word.equiv.injective
              (CoprodI.Word.ext (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)))
            exact ⟨i, 1, by simp [hg1]⟩
  | succ n ih =>
    intro g hlen hg; by_cases hg1 : g = 1
    · obtain ⟨i⟩ := ‹Nonempty ι›; exact ⟨i, 1, by simp [hg1]⟩
    obtain ⟨i, j, w, hw⟩ := CoprodI.NeWord.of_word (CoprodI.Word.equiv g) fun h =>
      hg1 (CoprodI.Word.equiv.injective (by simpa [CoprodI.Word.equiv] using h))
    have hgw : g = w.prod := CoprodI.Word.equiv.injective (by rw [word_equiv_neWord_prod, hw])
    by_cases h1 : w.toList.length ≤ 1
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp
        (le_antisymm h1 (List.length_pos_of_ne_nil w.toList_ne_nil))
      have hh := w.toList_head?; rw [ha, List.head?_cons, Option.some.injEq] at hh
      exact ⟨i, w.head, by
        rw [show g = CoprodI.of w.head from CoprodI.Word.equiv.injective <| by
          rw [hgw, word_equiv_neWord_prod]
          have hs := word_equiv_neWord_prod (CoprodI.NeWord.singleton w.head (neWord_head_ne_one w))
          rw [CoprodI.NeWord.prod_singleton] at hs; rw [hs]
          exact CoprodI.Word.ext (by change w.toList = _; rw [ha, hh]; rfl)]⟩
    · by_cases hij : i = j
      · subst hij; obtain ⟨k, _, u, hu_prod, hu_len⟩ := neWord_split_of_len_ge_two w (by omega)
        let g' : CoprodI G := u.prod * CoprodI.of w.head
        have hconj : IsConj g' g := isConj_iff.mpr ⟨CoprodI.of w.head, by
          change CoprodI.of w.head * (u.prod * CoprodI.of w.head) * (CoprodI.of w.head)⁻¹ = g
          rw [hgw, hu_prod]; group⟩
        have hlen' : (CoprodI.Word.equiv g').toList.length ≤ n := by
          have hwlen : w.toList.length ≤ n + 1 := by
            change w.toWord.toList.length ≤ _; rw [hw]; exact hlen
          have hinv_eq : CoprodI.Word.equiv g'⁻¹ = CoprodI.of w.head⁻¹ • u.inv.toWord :=
            CoprodI.Word.equiv.symm.injective (by
              rw [CoprodI.Word.equiv.symm_apply_apply]
              change g'⁻¹ = (CoprodI.of w.head⁻¹ • u.inv.toWord).prod
              rw [CoprodI.Word.prod_smul, show g'⁻¹ = (CoprodI.of w.head)⁻¹ * u.prod⁻¹ from
                _root_.mul_inv_rev _ _, ← map_inv, ← CoprodI.NeWord.inv_prod]; rfl)
          have hlen_inv : (CoprodI.Word.equiv g').toList.length =
              (CoprodI.Word.equiv g'⁻¹).toList.length := by
            by_cases h0 : g' = 1; · simp [h0]
            obtain ⟨_, _, v, hv⟩ := CoprodI.NeWord.of_word (CoprodI.Word.equiv g') fun h =>
              h0 (CoprodI.Word.equiv.injective (by simpa [CoprodI.Word.equiv] using h))
            have hgv : g' = v.prod :=
              CoprodI.Word.equiv.injective (by rw [word_equiv_neWord_prod, hv])
            rw [← hv, show CoprodI.Word.equiv g'⁻¹ = v.inv.toWord from by
              rw [hgv, ← CoprodI.NeWord.inv_prod, word_equiv_neWord_prod]]
            exact (neWord_inv_length v).symm
          have hsmul_le : (CoprodI.of w.head⁻¹ • u.inv.toWord).toList.length ≤
              u.inv.toList.length := by
            have htail_lt : (CoprodI.Word.equivPair i u.inv.toWord).tail.toList.length + 1 =
                u.inv.toList.length := by
              have hrl := congrArg (fun x => x.toList.length)
                ((CoprodI.Word.equivPair i).symm_apply_apply u.inv.toWord).symm
              change u.inv.toList.length = _ at hrl; rw [hrl, CoprodI.Word.equivPair_symm]
              unfold CoprodI.Word.rcons; split_ifs with h0
              · exact (neWord_head_ne_one u.inv (equivPair_head_neWord u.inv ▸ h0)).elim
              · simp
            rw [CoprodI.Word.of_smul_def]; unfold CoprodI.Word.rcons; split_ifs <;> simp <;> omega
          rw [hlen_inv, hinv_eq]; have := neWord_inv_length u; omega
        have hg' : IsOfFinOrder g' := by
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj.symm
          obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
          exact isOfFinOrder_iff_pow_eq_one.mpr
            ⟨m, hmpos, by rw [← hc, conj_pow, hm, mul_one, mul_inv_cancel]⟩
        obtain ⟨l, x, hx⟩ := ih g' hlen' hg'; exact ⟨l, x, hx.trans hconj⟩
      · obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
        exact (neWord_pow_ne_one hij w hmpos (hgw ▸ hm)).elim
private def coprodIAbEquiv (p q : ℕ) :
    Group.Abelianization (CoprodI (ZModPair p q)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod q) :=
  let φ : CoprodI (ZModPair p q) →* Multiplicative (ZMod p) × Multiplicative (ZMod q) :=
    CoprodI.lift fun | ⟨0, _⟩ => MonoidHom.inl _ _ | ⟨1, _⟩ => MonoidHom.inr _ _
  let i0 := Group.Abelianization.of.comp (CoprodI.of (M := ZModPair p q) (i := 0))
  let i1 := Group.Abelianization.of.comp (CoprodI.of (M := ZModPair p q) (i := 1))
  mkMulEquiv (Group.Abelianization.lift φ) (i0.coprod i1)
    (Group.Abelianization.lift.symm.injective (CoprodI.ext_hom _ _ fun i => by
      fin_cases i <;> refine MonoidHom.ext fun x => ?_ <;>
        [change (i0.coprod i1) (φ (CoprodI.of (M := ZModPair p q) (i := 0) x)) = _;
         change (i0.coprod i1) (φ (CoprodI.of (M := ZModPair p q) (i := 1) x)) = _] <;>
        rw [CoprodI.lift_of]
      · change i0 x * i1 1 = _; rw [map_one, mul_one]; rfl
      · change i0 1 * i1 x = _; rw [map_one, one_mul]; rfl))
    (MonoidHom.ext fun ⟨x, y⟩ => by
      change (Group.Abelianization.lift φ) (i0 x * i1 y) = (x, y); rw [map_mul]
      change φ (CoprodI.of (M := ZModPair p q) (i := 0) (x : ZModPair p q 0)) *
        φ (CoprodI.of (M := ZModPair p q) (i := 1) (y : ZModPair p q 1)) = (x, y)
      rw [CoprodI.lift_of, CoprodI.lift_of]
      change (x, (1 : Multiplicative (ZMod q))) * ((1 : Multiplicative (ZMod p)), y) = (x, y); simp)
/-- Classification: for `2 ≤ p, q, p', q'`, `TorusKnotGroup p q ≃* TorusKnotGroup p' q'` iff
`{p, q} = {p', q'}`. -/
theorem torusKnotGroup_iso_iff_pair_eq {p q p' q' : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hp' : 2 ≤ p') (hq' : 2 ≤ q') :
    Nonempty (TorusKnotGroup p q ≃* TorusKnotGroup p' q') ↔ ({p, q} : Finset ℕ) = {p', q'} := by
  constructor
  · rintro ⟨e⟩
    have hmap : Subgroup.map e.toMonoidHom (Subgroup.zpowers (TorusKnotGroup.x p q ^ p)) =
        Subgroup.zpowers (TorusKnotGroup.x p' q' ^ p') := by
      rw [← center_torusKnotGroup_eq_zpowers hp hq, ← center_torusKnotGroup_eq_zpowers hp' hq']
      ext y; refine ⟨fun ⟨g, hg, hy⟩ => Subgroup.mem_center_iff.mpr fun h => ?_, fun hy =>
        ⟨e.symm y, Subgroup.mem_center_iff.mpr fun g => e.injective (by
          simp only [map_mul, e.apply_symm_apply]; exact Subgroup.mem_center_iff.mp hy (e g)),
          e.apply_symm_apply y⟩⟩
      obtain ⟨k, rfl⟩ := e.surjective h; rw [← hy]
      change e k * e g = e g * e k; rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg k]
    let eC := (torusKnotGroupQuotCenterEquiv hp hq).symm.trans
      ((QuotientGroup.congr _ _ e hmap).trans (torusKnotGroupQuotCenterEquiv hp' hq'))
    let eAb := mkMulEquiv (Group.Abelianization.map eC.toMonoidHom)
      (Group.Abelianization.map eC.symm.toMonoidHom)
      (Group.Abelianization.lift.symm.injective (MonoidHom.ext fun _ => by simp))
      (Group.Abelianization.lift.symm.injective (MonoidHom.ext fun _ => by simp))
    have hcard_ab : p * q = p' * q' := by
      have : NeZero p := ⟨by omega⟩; have : NeZero q := ⟨by omega⟩
      have : NeZero p' := ⟨by omega⟩; have : NeZero q' := ⟨by omega⟩
      simpa [Nat.card_prod, ZMod.card] using Nat.card_congr
        ((coprodIAbEquiv p q).symm.trans (eAb.trans (coprodIAbEquiv p' q'))).toEquiv
    have hmax_le : ∀ {a b : ℕ} (_ : 2 ≤ a) (_ : 2 ≤ b) (g : CoprodI (ZModPair a b)),
        IsOfFinOrder g → orderOf g ≤ max a b := fun {a b} ha hb g hg => by
      obtain ⟨i, x, hx⟩ := isConj_of_isOfFinOrder_coprodI hg
      have hord : orderOf g = orderOf (CoprodI.of (M := ZModPair a b) x) := by
        rcases isConj_iff.mp hx with ⟨c, hc⟩; rw [← hc]
        exact orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective _
      rw [hord, orderOf_injective (CoprodI.of (M := ZModPair a b) (i := i))
        (CoprodI.of_injective i)]; fin_cases i
      · exact (Nat.le_of_dvd (by omega)
          (orderOf_dvd_iff_pow_eq_one.mpr (zmod_mul_pow_eq_one (n := a) x))).trans (le_max_left _ _)
      · exact (Nat.le_of_dvd (by omega) (orderOf_dvd_iff_pow_eq_one.mpr
          (zmod_mul_pow_eq_one (n := b) x))).trans (le_max_right _ _)
    have hord_one : ∀ {n : ℕ} (_ : 2 ≤ n), orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n :=
      fun {n} hn => by
        have : NeZero n := ⟨by omega⟩
        exact (orderOf_eq_iff (by omega)).mpr ⟨Multiplicative.toAdd.injective (by simp),
          fun m hmlt hmpos hpow => Nat.not_dvd_of_pos_of_lt hmpos hmlt <| by
            simpa [nsmul_eq_mul, ZMod.natCast_eq_zero_iff] using congrArg Multiplicative.toAdd hpow⟩
    have hex_ord : ∀ {a b : ℕ} (_ : 2 ≤ a) (_ : 2 ≤ b),
        ∃ g : CoprodI (ZModPair a b), IsOfFinOrder g ∧ orderOf g = max a b := fun {a b} ha hb => by
      rcases le_total a b with h | h
      · have hox : orderOf (CoprodI.of (M := ZModPair a b) (i := 1) (Multiplicative.ofAdd
            (1 : ZMod b) : ZModPair a b 1)) = b :=
          (orderOf_injective _ (CoprodI.of_injective 1) _).trans (hord_one hb)
        exact ⟨_, orderOf_pos_iff.mp (by omega), hox.trans (max_eq_right h).symm⟩
      · have hox : orderOf (CoprodI.of (M := ZModPair a b) (i := 0) (Multiplicative.ofAdd
            (1 : ZMod a) : ZModPair a b 0)) = a :=
          (orderOf_injective _ (CoprodI.of_injective 0) _).trans (hord_one ha)
        exact ⟨_, orderOf_pos_iff.mp (by omega), hox.trans (max_eq_left h).symm⟩
    have hmax_le_map : ∀ {a b c d : ℕ} (_ : 2 ≤ a) (_ : 2 ≤ b) (_ : 2 ≤ c) (_ : 2 ≤ d)
        (_ : CoprodI (ZModPair a b) ≃* CoprodI (ZModPair c d)), max a b ≤ max c d :=
      fun ha hb hc hd f => by
        obtain ⟨g, hg, hord⟩ := hex_ord ha hb
        obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
        exact hord ▸ orderOf_injective f.toMonoidHom f.injective g ▸ hmax_le hc hd (f g)
          (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hmpos, by rw [← map_pow, hm, map_one]⟩)
    have hmax_eq : max p q = max p' q' :=
      le_antisymm (hmax_le_map hp hq hp' hq' eC) (hmax_le_map hp' hq' hp hq eC.symm)
    have hmin_eq : min p q = min p' q' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < max p' q')
      (by have h1 := min_mul_max p q; have h2 := min_mul_max p' q'; rw [hmax_eq] at h1; linarith)
    have hpair_mm : ∀ a b : ℕ, ({a, b} : Finset ℕ) = {min a b, max a b} := fun a b => by
      rcases le_total a b with h | h <;> simp [h, Finset.pair_comm]
    rw [hpair_mm p q, hpair_mm p' q', hmin_eq, hmax_eq]
  · intro hpair
    rcases (by have h := Finset.ext_iff.mp hpair; have := h p; have := h q; have := h p'
               have := h q'; simp at *; grind : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p')) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨MulEquiv.refl _⟩
    · exact ⟨torusKnotGroupSymm _ _⟩
end TorusKnotGroupStructure
/-! ### 3. Closed-Form Alexander Polynomial and Genus Formula -/
section TorusKnotAlexanderPolynomial
/-- Closed-form monic Alexander polynomial $\Delta_{p,q}(X) \in \mathbb{Z}[X]$ of $T(p, q)$. -/
noncomputable def torusKnotAlexanderPoly (p q : ℕ) : ℤ[X] :=
  1 + (X - 1) * ∑ j : Fin q, X ^ ((p * j.1) % q) * ∑ m : Fin ((p * j.1) / q), X ^ (q * m.1)
/-- Defining formula for `torusKnotAlexanderPoly`. -/
theorem torusKnotAlexanderPoly_def (p q : ℕ) : torusKnotAlexanderPoly p q =
    1 + (X - 1) * ∑ j : Fin q, X ^ ((p * j.1) % q) * ∑ m : Fin ((p * j.1) / q), X ^ (q * m.1) := by
  rw [torusKnotAlexanderPoly]
private lemma geom_sum_X_pow (a n : ℕ) :
    (X ^ a - 1 : ℤ[X]) * ∑ m : Fin n, X ^ (a * m.1) = X ^ (a * n) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_succ, pow_add]; rw [ih]; ring
private lemma sum_X_pow_mod_eq {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    (∑ j : Fin q, (X : ℤ[X]) ^ ((p * j.1) % q)) = ∑ k : Fin q, (X : ℤ[X]) ^ k.1 := by
  let f : Fin q → Fin q := fun j => ⟨(p * j.1) % q, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := fun j₁ j₂ h => Fin.ext <| by
    have h' : j₁.1 ≡ j₂.1 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop.symm (congrArg Fin.val h)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at h'
  exact Fintype.sum_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj))
    _ _ fun _ => rfl
/-- Exact rational identity $(X^p - 1)(X^q - 1)\Delta_{p,q}(X) = (X^{pq} - 1)(X - 1)$. -/
theorem torusKnotAlexanderPoly_mul_eq {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    (X ^ p - 1) * (X ^ q - 1) * torusKnotAlexanderPoly p q = (X ^ (p * q) - 1) * (X - 1) := by
  have hq_mul : (X ^ q - 1) * torusKnotAlexanderPoly p q =
      (X - 1) * ∑ j : Fin q, X ^ (p * j.1) := by
    let S : ℤ[X] := ∑ j : Fin q, X ^ ((p * j.1) % q) * ∑ m : Fin ((p * j.1) / q), X ^ (q * m.1)
    rw [torusKnotAlexanderPoly_def]; change (X ^ q - 1 : ℤ[X]) * (1 + (X - 1) * S) = _
    have hsum : (X ^ q - 1 : ℤ[X]) * S =
        (∑ j : Fin q, (X : ℤ[X]) ^ (p * j.1)) - ∑ k : Fin q, X ^ k.1 := by
      rw [Finset.mul_sum, ← sum_X_pow_mod_eq hq hcop, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, geom_sum_X_pow, mul_sub, mul_one, ← pow_add, Nat.mod_add_div]
    linear_combination (X - 1) * hsum - (by simpa using geom_sum_X_pow 1 q : (X - 1 : ℤ[X]) * _ = _)
  rw [mul_assoc, hq_mul, mul_left_comm, geom_sum_X_pow, mul_comm]
private lemma X_pow_sub_one_monic {n : ℕ} (hn : 1 ≤ n) : (X ^ n - 1 : ℤ[X]).Monic :=
  monic_X_pow_sub_C 1 (by omega)
private lemma X_pow_sub_one_natDegree (n : ℕ) : (X ^ n - 1 : ℤ[X]).natDegree = n := by
  simpa using natDegree_X_pow_sub_C (n := n) (a := (1 : ℤ))
/-- Symmetry $\Delta_{p,q} = \Delta_{q,p}$ for coprime $p, q \ge 1$. -/
theorem torusKnotAlexanderPoly_comm {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : torusKnotAlexanderPoly p q = torusKnotAlexanderPoly q p := by
  apply mul_left_cancel₀
    (mul_ne_zero (X_pow_sub_one_monic hp).ne_zero (X_pow_sub_one_monic hq).ne_zero)
  rw [torusKnotAlexanderPoly_mul_eq hq hcop, mul_comm (X ^ p - 1),
    torusKnotAlexanderPoly_mul_eq hp hcop.symm, Nat.mul_comm]
/-- For coprime $p, q \ge 1$, `torusKnotAlexanderPoly p q` is monic. -/
theorem torusKnotAlexanderPoly_monic {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : (torusKnotAlexanderPoly p q).Monic := by
  have hM2 : ((X ^ (p * q) - 1 : ℤ[X]) * (X - 1)).Monic :=
    (X_pow_sub_one_monic (by nlinarith)).mul (by simpa using X_pow_sub_one_monic (n := 1) le_rfl)
  rw [← torusKnotAlexanderPoly_mul_eq hq hcop] at hM2
  exact ((X_pow_sub_one_monic hp).mul (X_pow_sub_one_monic hq)).of_mul_monic_left hM2
/-- For coprime $p, q \ge 1$, $\deg(\Delta_{p,q}) = (p - 1)(q - 1)$. -/
theorem torusKnotAlexanderPoly_natDegree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : (torusKnotAlexanderPoly p q).natDegree = (p - 1) * (q - 1) := by
  have hMp := X_pow_sub_one_monic hp; have hMq := X_pow_sub_one_monic hq
  have hdeg := congrArg natDegree (torusKnotAlexanderPoly_mul_eq hq hcop)
  rw [natDegree_mul (mul_ne_zero hMp.ne_zero hMq.ne_zero)
      (torusKnotAlexanderPoly_monic hp hq hcop).ne_zero, natDegree_mul hMp.ne_zero hMq.ne_zero,
    natDegree_mul (X_pow_sub_one_monic (by nlinarith : 1 ≤ p * q)).ne_zero
      (by simpa using X_pow_sub_one_monic (n := 1) le_rfl : (X - 1 : ℤ[X]).Monic).ne_zero,
    X_pow_sub_one_natDegree p, X_pow_sub_one_natDegree q, X_pow_sub_one_natDegree (p * q),
    show (X - 1 : ℤ[X]).natDegree = 1 from by simpa using X_pow_sub_one_natDegree 1] at hdeg
  have hsub : (p - 1) * (q - 1) + p + q = p * q + 1 := (by zify [hp, hq]; ring); omega
/-- $\Delta_{p,q}(1) = 1$ for all $p, q \in \mathbb{N}$. -/
@[simp] theorem torusKnotAlexanderPoly_eval_one (p q : ℕ) :
    (torusKnotAlexanderPoly p q).eval 1 = 1 := by simp [torusKnotAlexanderPoly_def]
/-- For coprime $p, q \ge 1$, $\Delta_{p,q}(0) = 1$. -/
theorem torusKnotAlexanderPoly_eval_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : (torusKnotAlexanderPoly p q).eval 0 = 1 := by
  simpa [show p ≠ 0 by omega, show q ≠ 0 by omega, show p * q ≠ 0 by nlinarith] using
    congrArg (Polynomial.eval 0) (torusKnotAlexanderPoly_mul_eq hq hcop)
/-- Palindromic symmetry $\Delta_{p,q}^{\mathrm{rev}} = \Delta_{p,q}$ for coprime $p, q \ge 1$. -/
theorem torusKnotAlexanderPoly_reverse {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    (torusKnotAlexanderPoly p q).reverse = torusKnotAlexanderPoly p q := by
  have hrev := congrArg reverse (torusKnotAlexanderPoly_mul_eq hq hcop)
  have hrev_sub : ∀ n : ℕ, (X ^ n - 1 : ℤ[X]).reverse = -(X ^ n - 1) := fun n => by
    have h := reverse_X_pow_sub_C (R := ℤ) n 1; simp only [map_one, one_mul] at h; rw [h]; ring
  rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_mul_of_domain, hrev_sub p, hrev_sub q,
    hrev_sub (p * q), show (X - 1 : ℤ[X]).reverse = -(X - 1) from by simpa using hrev_sub 1] at hrev
  apply mul_left_cancel₀
    (mul_ne_zero (X_pow_sub_one_monic hp).ne_zero (X_pow_sub_one_monic hq).ne_zero)
  rw [torusKnotAlexanderPoly_mul_eq hq hcop]; linear_combination hrev
/-- For coprime $p$ and $q$, $(p - 1)(q - 1)$ is even. -/
theorem even_pred_mul_pred_of_coprime {p q : ℕ} (hcop : Nat.Coprime p q) :
    Even ((p - 1) * (q - 1)) := by
  by_cases hp : Even p
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp fun hq => by
      have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp hp) (even_iff_two_dvd.mp hq)
      rw [hcop.gcd_eq_one] at h2; omega
    exact Even.mul_left ⟨k, by omega⟩ _
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hp; exact Even.mul_right ⟨k, by omega⟩ _
/-- Conway-normalized symmetric Laurent Alexander polynomial $T^{-(p-1)(q-1)/2} \Delta_{p,q}(T)$. -/
noncomputable def torusKnotSymmetricAlexanderPoly (p q : ℕ) : ℤ[T;T⁻¹] :=
  T (-(((p - 1) * (q - 1) / 2 : ℕ) : ℤ)) * (torusKnotAlexanderPoly p q).toLaurent
/-- Defining formula for `torusKnotSymmetricAlexanderPoly`. -/
theorem torusKnotSymmetricAlexanderPoly_def (p q : ℕ) : torusKnotSymmetricAlexanderPoly p q =
    T (-(((p - 1) * (q - 1) / 2 : ℕ) : ℤ)) * (torusKnotAlexanderPoly p q).toLaurent := by
  rw [torusKnotSymmetricAlexanderPoly]
/-- Inversion symmetry $\widetilde{\Delta}_{p,q}(T^{-1}) = \widetilde{\Delta}_{p,q}(T)$. -/
theorem invert_torusKnotSymmetricAlexanderPoly {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : LaurentPolynomial.invert (torusKnotSymmetricAlexanderPoly p q) =
      torusKnotSymmetricAlexanderPoly p q := by
  let P := torusKnotAlexanderPoly p q; let d := (p - 1) * (q - 1); let g := d / 2
  have hdeg : P.natDegree = d := torusKnotAlexanderPoly_natDegree hp hq hcop
  have hg2 : 2 * g = d := by obtain ⟨k, hk⟩ := even_pred_mul_pred_of_coprime hcop; omega
  have hP : P.toLaurent = ∑ k : Fin (d + 1), LaurentPolynomial.C (P.coeff k.1) * T (k.1 : ℤ) := by
    have hs := congrArg Polynomial.toLaurent P.as_sum_range_C_mul_X_pow
    rw [hdeg, map_sum, ← Fin.sum_univ_eq_sum_range] at hs
    exact hs.trans (Finset.sum_congr rfl fun k _ => by simp only [Polynomial.toLaurent_C_mul_X_pow])
  rw [torusKnotSymmetricAlexanderPoly_def, map_mul, LaurentPolynomial.invert_T, neg_neg, hP,
    map_sum, Finset.mul_sum, Finset.mul_sum, ← Fintype.sum_equiv (Fin.revPerm (n := d + 1)) _ _
      (fun _ => rfl)]; refine Finset.sum_congr rfl fun k _ => ?_
  have hrev : P.coeff (d - k.1) = P.coeff k.1 := by
    have := congrArg (fun f : ℤ[X] => f.coeff k.1) (torusKnotAlexanderPoly_reverse hp hq hcop)
    rwa [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le (by omega)] at this
  simp only [Fin.revPerm_apply, Fin.val_rev, Nat.add_sub_add_right, map_mul,
    LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, hrev]
  rw [← mul_assoc, mul_comm (T (g : ℤ)), mul_assoc, ← T_add, ← mul_assoc,
    mul_comm (T (-(g : ℤ))), mul_assoc, ← T_add]; congr 2; omega
/-- For the trefoil $T(2, 3)$, $\Delta_{2,3}(X) = X^2 - X + 1$. -/
theorem torusKnotAlexanderPoly_two_three : torusKnotAlexanderPoly 2 3 = X ^ 2 - X + 1 := by
  rw [torusKnotAlexanderPoly_def, Fin.sum_univ_three]; simp; ring
/-- For the trefoil $T(2, 3)$, $\widetilde{\Delta}_{2,3}(T) = T - 1 + T^{-1}$. -/
theorem torusKnotSymmetricAlexanderPoly_two_three : torusKnotSymmetricAlexanderPoly 2 3 =
    T 1 - 1 + T (-1) := by
  rw [torusKnotSymmetricAlexanderPoly_def, torusKnotAlexanderPoly_two_three]
  simp only [map_add, map_sub, map_one, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X,
    mul_add, mul_sub, mul_one, ← T_add]; norm_num
end TorusKnotAlexanderPolynomial
/-! ### 4. Canonical Torus-Knot Seifert Matrix, Brieskorn–Litherland Formulas, and Infinite Rank -/
section BrieskornLitherlandSignature
open Real (sin cos)
open Complex (I)
/-- Upper-triangular $m \times m$ integer matrix with `1`s on and above the diagonal. -/
def upperTriOnes (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if i ≤ j then 1 else 0
/-- Entry formula for `upperTriOnes`. -/
@[simp] theorem upperTriOnes_apply (m : ℕ) (i j : Fin m) : upperTriOnes m i j =
    if i ≤ j then 1 else 0 := by rw [upperTriOnes]; rfl
/-- Product-indexed Sakamoto / Pham–Brieskorn Seifert matrix $-(U_{p-1} \otimes U_{q-1})$. -/
def torusKnotSeifertMatrixProd (p q : ℕ) : Matrix (Fin (p - 1) × Fin (q - 1))
    (Fin (p - 1) × Fin (q - 1)) ℤ := -(upperTriOnes (p - 1) ⊗ₖ upperTriOnes (q - 1))
/-- Canonical Sakamoto / Pham–Brieskorn Seifert matrix of $T(p, q)$ on `Fin ((p-1)*(q-1))`. -/
def torusKnotSeifertMatrix (p q : ℕ) : Matrix (Fin ((p - 1) * (q - 1)))
    (Fin ((p - 1) * (q - 1))) ℤ :=
  (torusKnotSeifertMatrixProd p q).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
/-- Defining formula for `torusKnotSeifertMatrix`. -/
theorem torusKnotSeifertMatrix_def (p q : ℕ) : torusKnotSeifertMatrix p q =
    (torusKnotSeifertMatrixProd p q).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [torusKnotSeifertMatrix]
private noncomputable def unitRoot (m : ℕ) (k : Fin m) : ℂ :=
  Complex.exp (2 * Real.pi * ((k.1 : ℝ) / m : ℝ) * I)
private noncomputable def torusRoot (m : ℕ) (a : Fin (m - 1)) : ℂ :=
  Complex.exp (2 * Real.pi * (((a.1 + 1 : ℕ) : ℝ) / m : ℝ) * I)
private lemma one_sub_exp_two_pi_I (θ : ℝ) : 1 - Complex.exp (2 * Real.pi * (θ : ℂ) * I) =
    -2 * I * Complex.exp (Real.pi * (θ : ℂ) * I) * sin (Real.pi * θ) := by
  rw [show (1 : ℂ) = Complex.exp (Real.pi * θ * I) * Complex.exp (-(Real.pi * θ) * I) by
      rw [← Complex.exp_add]; simp,
    show Complex.exp (2 * Real.pi * θ * I) = Complex.exp (Real.pi * θ * I) *
      Complex.exp (Real.pi * θ * I) by rw [← Complex.exp_add]; congr 1; ring,
    ← mul_sub, show (Real.pi : ℂ) * (θ : ℂ) = ((Real.pi * θ : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
private lemma exp_two_pi_I_ne_one_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Complex.exp (2 * Real.pi * (θ : ℂ) * I) ≠ 1 := fun h => by
  have hsub : 1 - Complex.exp (2 * Real.pi * (θ : ℂ) * I) = 0 := by rw [h, sub_self]
  rw [one_sub_exp_two_pi_I] at hsub
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr hsin.ne')) hsub
private lemma unitRoot_pow_eq_one {m : ℕ} (hm : 1 ≤ m) (k : Fin m) : unitRoot m k ^ m = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [unitRoot, ← Complex.exp_nat_mul, show (m : ℂ) * (2 * Real.pi * ((k.1 : ℝ) / m : ℝ) * I) =
    (k.1 : ℂ) * (2 * Real.pi * I) by push_cast; field_simp,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
private lemma unitRoot_injective {m : ℕ} (hm : 1 ≤ m) : Function.Injective (unitRoot m) := by
  intro a b hab; by_contra hne; wlog hlt : a.1 < b.1 generalizing a b
  · exact this hab.symm (Ne.symm hne) (by omega)
  have hdiv : Complex.exp (2 * Real.pi * ((((b.1 - a.1 : ℕ) : ℝ) / m : ℝ) : ℂ) * I) = 1 := by
    rw [show Complex.exp (2 * Real.pi * ((((b.1 - a.1 : ℕ) : ℝ) / m : ℝ) : ℂ) * I) =
        unitRoot m b * (unitRoot m a)⁻¹ by
      simp only [unitRoot, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; rw [Nat.cast_sub hlt.le]; push_cast; ring,
      hab, mul_inv_cancel₀ (show unitRoot m b ≠ 0 from Complex.exp_ne_zero _)]
  exact exp_two_pi_I_ne_one_of_Ioo
    (div_pos (by exact_mod_cast (by omega : 0 < b.1 - a.1)) (by positivity))
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show b.1 - a.1 < m by omega))) hdiv
private lemma torusRoot_pow_eq_one {m : ℕ} (hm : 1 ≤ m) (a : Fin (m - 1)) :
    torusRoot m a ^ m = 1 := unitRoot_pow_eq_one hm ⟨a.1 + 1, by omega⟩
private lemma torusRoot_ne_one {m : ℕ} (hm : 2 ≤ m) (a : Fin (m - 1)) : torusRoot m a ≠ 1 :=
  exp_two_pi_I_ne_one_of_Ioo (by positivity)
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show a.1 + 1 < m by omega)))
private lemma torusRoot_injective {m : ℕ} (hm : 2 ≤ m) : Function.Injective (torusRoot m) :=
  fun a b hab => Fin.ext (by
    have h := congrArg Fin.val (unitRoot_injective (by omega : 1 ≤ m) (a₁ := ⟨a.1 + 1, by omega⟩)
      (a₂ := ⟨b.1 + 1, by omega⟩) (by simpa [unitRoot, torusRoot] using hab))
    simp at h; omega)
private lemma star_torusRoot (m : ℕ) (a : Fin (m - 1)) :
    star (torusRoot m a) = (torusRoot m a)⁻¹ := by
  rw [torusRoot, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp [map_ofNat]
private lemma sin_pi_torusFrac_pos {m : ℕ} (hm : 2 ≤ m) (a : Fin (m - 1)) :
    0 < sin (Real.pi * (((a.1 + 1 : ℕ) : ℝ) / m)) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    have : ((a.1 + 1 : ℕ) : ℝ) / m < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast (show a.1 + 1 < m by omega))
    nlinarith [Real.pi_pos])
private noncomputable def torusKnotVandermonde (m : ℕ) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ :=
  (Matrix.vandermonde (torusRoot m))ᵀ
private lemma det_torusKnotVandermonde_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    (torusKnotVandermonde m).det ≠ 0 := by
  rw [torusKnotVandermonde, Matrix.det_transpose, ne_eq, Matrix.det_vandermonde_eq_zero_iff]
  rintro ⟨i, j, hij, hne⟩; exact hne (torusRoot_injective hm hij)
private lemma det_torusKnotVandermonde_kron_ne_zero {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (torusKnotVandermonde p ⊗ₖ torusKnotVandermonde q).det ≠ 0 := by
  rw [Matrix.det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (det_torusKnotVandermonde_ne_zero hp))
    (pow_ne_zero _ (det_torusKnotVandermonde_ne_zero hq))
private lemma sum_range_pred_of_pow_eq_one {m : ℕ} (hm : 1 ≤ m) {w : ℂ}
    (hw1 : w ≠ 1) (hwm : w ^ m = 1) : ∑ j ∈ Finset.range (m - 1), w ^ j = -w⁻¹ := by
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, zero_pow (by omega)] at hwm; norm_num at hwm
  apply mul_left_cancel₀ (sub_ne_zero.mpr hw1)
  have hpm : w ^ (m - 1) = w⁻¹ := mul_left_cancel₀ hw0 <| by
    rw [← pow_succ', Nat.sub_add_cancel hm, hwm, mul_inv_cancel₀ hw0]
  have h1 : (w - 1) * (-w⁻¹) = w⁻¹ - 1 := by field_simp; ring
  linear_combination geom_sum_mul w (m - 1) + hpm - h1
private lemma vandermonde_conjTranspose_mul_upperTriOnes_mul {m : ℕ} (hm : 2 ≤ m) :
    (torusKnotVandermonde m)ᴴ * (upperTriOnes (m - 1)).map ((↑) : ℤ → ℂ) *
        torusKnotVandermonde m = Matrix.diagonal (fun a => (m : ℂ) / (1 - torusRoot m a)) := by
  ext a b; set za := torusRoot m a; set zb := torusRoot m b
  have hzb1 : 1 - zb ≠ 0 := sub_ne_zero.mpr (torusRoot_ne_one hm b).symm
  have hza0 : za ≠ 0 := Complex.exp_ne_zero _; have hzb0 : zb ≠ 0 := Complex.exp_ne_zero _
  have hzbm : zb ^ (m - 1) = zb⁻¹ := mul_left_cancel₀ hzb0 <| by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), torusRoot_pow_eq_one (by omega),
      mul_inv_cancel₀ hzb0]
  apply mul_left_cancel₀ hzb1; have hinner : ∀ j : Fin (m - 1), (1 - zb) * ∑ k : Fin (m - 1),
      (if j ≤ k then (1 : ℂ) else 0) * zb ^ k.1 = zb ^ j.1 - zb⁻¹ := fun j => by
    have hsum : ∑ k : Fin (m - 1), (if j ≤ k then (1 : ℂ) else 0) * zb ^ k.1 =
        zb ^ j.1 * ∑ d ∈ Finset.range (m - 1 - j.1), zb ^ d := by
      simp only [Fin.le_iff_val_le_val]
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (if j.1 ≤ k then (1 : ℂ) else 0) *
          zb ^ k),
        show ∑ k ∈ Finset.range (m - 1), (if j.1 ≤ k then (1 : ℂ) else 0) * zb ^ k =
            ∑ k ∈ Finset.Ico j.1 (m - 1), zb ^ k by
          simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext k; simp [Finset.mem_Ico]; omega) fun _ _ => rfl,
        Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun d _ => by rw [pow_add]
    have hexp : zb ^ j.1 * zb ^ (m - 1 - j.1) = zb⁻¹ := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : j.1 ≤ m - 1), hzbm]
    rw [hsum]; linear_combination -zb ^ j.1 * geom_sum_mul zb (m - 1 - j.1) - hexp
  have hlhs : ((torusKnotVandermonde m)ᴴ * (upperTriOnes (m - 1)).map ((↑) : ℤ → ℂ) *
      torusKnotVandermonde m) a b = ∑ j : Fin (m - 1), za⁻¹ ^ j.1 *
        ∑ k : Fin (m - 1), (if j ≤ k then (1 : ℂ) else 0) * zb ^ k.1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, torusKnotVandermonde,
      Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.map_apply, upperTriOnes_apply]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_pow, star_torusRoot]; split_ifs <;> simp [za, zb]
  rw [hlhs, Finset.mul_sum, show ∑ j : Fin (m - 1), (1 - zb) * (za⁻¹ ^ j.1 *
      ∑ k : Fin (m - 1), (if j ≤ k then (1 : ℂ) else 0) * zb ^ k.1) =
      (∑ j ∈ Finset.range (m - 1), (za⁻¹ * zb) ^ j) - zb⁻¹ * ∑ j ∈ Finset.range (m - 1), za⁻¹ ^ j by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, hinner j, mul_sub, ← mul_pow]; ring,
    show ∑ j ∈ Finset.range (m - 1), za⁻¹ ^ j = -za from by
      simpa using sum_range_pred_of_pow_eq_one (m := m) (by omega)
        (inv_ne_one.mpr (torusRoot_ne_one hm a))
        (by rw [inv_pow, torusRoot_pow_eq_one (by omega), inv_one])]; by_cases hab : a = b
  · subst hab; have hzbza : zb = za := rfl
    rw [Matrix.diagonal_apply_eq, hzbza, mul_div_cancel₀ _ (hzbza ▸ hzb1), inv_mul_cancel₀ hza0]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_neg,
      sub_neg_eq_add, inv_mul_cancel₀ hza0]; rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
  · simp only [Matrix.diagonal_apply_ne _ hab, mul_zero]
    rw [sum_range_pred_of_pow_eq_one (by omega) (fun h => hab (torusRoot_injective hm <| by
        simpa [mul_assoc, hza0] using (congrArg (fun z => za * z) h).symm))
      (by rw [mul_pow, inv_pow, torusRoot_pow_eq_one (by omega), torusRoot_pow_eq_one (by omega)]
          simp), mul_inv, inv_inv]; ring
private lemma det_upperTriOnes (n : ℕ) : (upperTriOnes n).det = 1 := by
  rw [Matrix.BlockTriangular.det_eq_prod_diag (b := id)
    (fun i j hji => by simp [upperTriOnes_apply, show ¬i ≤ j from not_le.mpr hji])
    Function.injective_id]; simp [upperTriOnes_apply]
private lemma torusKnot_vandermonde_diag {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    let W := torusKnotVandermonde p ⊗ₖ torusKnotVandermonde q
    Wᴴ * (torusKnotSeifertMatrixProd p q).map ((↑) : ℤ → ℂ) * W =
      Matrix.diagonal (fun ab : Fin (p - 1) × Fin (q - 1) =>
        -((p : ℂ) * q) / ((1 - torusRoot p ab.1) * (1 - torusRoot q ab.2))) := by
  intro W; rw [show (torusKnotSeifertMatrixProd p q).map ((↑) : ℤ → ℂ) =
      -((upperTriOnes (p - 1)).map ((↑) : ℤ → ℂ) ⊗ₖ (upperTriOnes (q - 1)).map ((↑) : ℤ → ℂ)) by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [torusKnotSeifertMatrixProd, Matrix.kroneckerMap_apply],
    Matrix.mul_neg, Matrix.neg_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    vandermonde_conjTranspose_mul_upperTriOnes_mul hp,
    vandermonde_conjTranspose_mul_upperTriOnes_mul hq, Matrix.diagonal_kronecker_diagonal]
  ext x y; by_cases h : x = y
  · subst h; simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq, div_mul_div_comm, neg_div]
  · simp [Matrix.diagonal_apply_ne _ h]
private lemma torusKnot_vandermonde_diag_transpose {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    let W := torusKnotVandermonde p ⊗ₖ torusKnotVandermonde q
    Wᴴ * ((torusKnotSeifertMatrixProd p q).map ((↑) : ℤ → ℂ))ᵀ * W =
      Matrix.diagonal (fun ab : Fin (p - 1) × Fin (q - 1) =>
        -((p : ℂ) * q) / ((1 - (torusRoot p ab.1)⁻¹) * (1 - (torusRoot q ab.2)⁻¹))) := by
  intro W; let Vc := (torusKnotSeifertMatrixProd p q).map ((↑) : ℤ → ℂ)
  rw [show Vcᵀ = Vcᴴ by ext i j; simp [Vc],
    show Wᴴ * Vcᴴ * W = (Wᴴ * Vc * W)ᴴ by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc],
    torusKnot_vandermonde_diag hp hq, Matrix.diagonal_conjTranspose]
  congr 1; ext ⟨a, b⟩; simp [star_div₀, star_torusRoot]
private lemma X_pow_sub_one_eq_prod_of_roots {ι : Type*} [Fintype ι] {n : ℕ} (hn : 1 ≤ n)
    (f : ι → ℂ) (hcard : Fintype.card ι = n) (hinj : Function.Injective f)
    (hpow : ∀ i, f i ^ n = 1) : (X ^ n - 1 : ℂ[X]) = ∏ i : ι, (X - Polynomial.C (f i)) := by
  let Q : ℂ[X] := ∏ i : ι, (X - Polynomial.C (f i))
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hQd : Q.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simpa using hcard
  obtain ⟨R, hR⟩ : Q ∣ (X ^ n - 1 : ℂ[X]) := Finset.prod_dvd_of_coprime
    (fun a _ b _ hab => isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hab (hinj h))))
    (fun k _ => by simp [dvd_iff_isRoot, hpow])
  have hRm : R.Monic := hQm.of_mul_monic_left (hR ▸ monic_X_pow_sub_C (1 : ℂ) (by omega))
  have hRd : R.natDegree = 0 := by
    have := congrArg natDegree hR
    rw [natDegree_mul hQm.ne_zero hRm.ne_zero, hQd, show (X ^ n - 1 : ℂ[X]).natDegree = n by
      simpa using natDegree_X_pow_sub_C (a := (1 : ℂ))] at this; omega
  rw [hR, eq_C_of_natDegree_eq_zero hRd, show R.coeff 0 = 1 by
    simpa [leadingCoeff, hRd] using hRm.leadingCoeff, map_one, mul_one]
private lemma det_torusKnotSeifertMatrixProd {p q : ℕ} (hcop : Nat.Coprime p q) :
    (torusKnotSeifertMatrixProd p q).det = 1 := by
  rw [torusKnotSeifertMatrixProd, Matrix.det_neg, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, (even_pred_mul_pred_of_coprime hcop).neg_one_pow, one_mul,
    Matrix.det_kronecker, det_upperTriOnes, det_upperTriOnes]; simp
/-- The Seifert-matrix Alexander polynomial of `torusKnotSeifertMatrix p q` equals the
Conway-normalized symmetric Alexander polynomial `torusKnotSymmetricAlexanderPoly p q`. -/
theorem alexander_torusKnotSeifertMatrix {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    TauCeti.KnotTheory.alexander (torusKnotSeifertMatrix p q) =
      torusKnotSymmetricAlexanderPoly p q := by
  rw [torusKnotSeifertMatrix_def, Matrix.alexander_submatrix_equiv_self,
    TauCeti.KnotTheory.alexander_def, torusKnotSymmetricAlexanderPoly_def,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  congr 1; let V := torusKnotSeifertMatrixProd p q
  let P : ℤ[X] := ((X : ℤ[X]) • V.map Polynomial.C - (V.map Polynomial.C)ᵀ).det
  have hdetL : (TauCeti.KnotTheory.alexanderMatrix V).det = P.toLaurent := by
    change _ = (Polynomial.toLaurentAlg (R := ℤ)).toRingHom _; rw [RingHom.map_det]; congr 1
    ext i j; simp [TauCeti.KnotTheory.alexanderMatrix_apply, Polynomial.toLaurent_X]
  rw [hdetL]; congr 1; apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  let Q : ℂ[X] := ∏ ab : Fin (p - 1) × Fin (q - 1),
    (X - Polynomial.C (torusRoot p ab.1 * torusRoot q ab.2))
  have hPQ : P.map (Int.castRingHom ℂ) = Q := Polynomial.funext fun z => by
    let Vc := V.map ((↑) : ℤ → ℂ); let W := torusKnotVandermonde p ⊗ₖ torusKnotVandermonde q
    have hW_ne := det_torusKnotVandermonde_kron_ne_zero hp hq
    have hdiagV := torusKnot_vandermonde_diag hp hq
    have hdiagZ : Wᴴ * (z • Vc - Vcᵀ) * W = Matrix.diagonal (fun ab : Fin (p - 1) × Fin (q - 1) =>
        (-((p : ℂ) * q) / ((1 - torusRoot p ab.1) * (1 - torusRoot q ab.2))) *
          (z - torusRoot p ab.1 * torusRoot q ab.2)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hdiagV,
        torusKnot_vandermonde_diag_transpose hp hq, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      congr 1; ext ⟨a, b⟩; have : torusRoot p a ≠ 0 := Complex.exp_ne_zero _
      have : torusRoot q b ≠ 0 := Complex.exp_ne_zero _; simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (1 - (torusRoot p a)⁻¹) * (1 - (torusRoot q b)⁻¹) = (1 - torusRoot p a) *
        (1 - torusRoot q b) / (torusRoot p a * torusRoot q b) by field_simp; ring,
        div_div_eq_mul_div]; ring
    have hdetV : Vc.det = 1 := by
      change ((Int.castRingHom ℂ).mapMatrix V).det = 1
      rw [← RingHom.map_det, det_torusKnotSeifertMatrixProd hcop, map_one]
    have hevP : (P.map (Int.castRingHom ℂ)).eval z = (z • Vc - Vcᵀ).det := by
      rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]; congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.transpose_apply, smul_eq_mul, map_sub, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, Vc]; rfl
    have hd1 := congrArg Matrix.det hdiagV; have hd2 := congrArg Matrix.det hdiagZ
    rw [Matrix.det_mul, Matrix.det_mul, hdetV, mul_one, Matrix.det_diagonal] at hd1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_mul_distrib, ← hd1] at hd2
    rw [hevP, show Q.eval z = ∏ ab : Fin (p - 1) × Fin (q - 1),
        (z - torusRoot p ab.1 * torusRoot q ab.2) by simp [Q, Polynomial.eval_prod]]
    apply mul_left_cancel₀ (mul_ne_zero
      (show Wᴴ.det ≠ 0 by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hW_ne) hW_ne)
    linear_combination hd2
  rw [hPQ]; have hbez : (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
    have h := Nat.gcd_eq_gcd_ab p q; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  have hprod_inj : Function.Injective (fun ij : Fin p × Fin q =>
      unitRoot p ij.1 * unitRoot q ij.2) := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
    dsimp only at h; have huq : unitRoot p i₁ ^ q = unitRoot p i₂ ^ q := by
      simpa [mul_pow, unitRoot_pow_eq_one (by omega : 1 ≤ q)] using congrArg (· ^ q) h
    have hrec : ∀ i : Fin p, unitRoot p i = (unitRoot p i ^ q) ^ Nat.gcdB p q := fun i => by
      conv_lhs => rw [← zpow_one (unitRoot p i), ← hbez,
        zpow_add₀ (show unitRoot p i ≠ 0 from Complex.exp_ne_zero _),
        _root_.zpow_mul, _root_.zpow_mul, zpow_natCast, zpow_natCast,
        unitRoot_pow_eq_one (by omega), _root_.one_zpow, one_mul]
    have hu : unitRoot p i₁ = unitRoot p i₂ := by rw [hrec i₁, hrec i₂, huq]
    exact Prod.ext (unitRoot_injective (by omega) hu) (unitRoot_injective (by omega)
      (mul_left_cancel₀ (Complex.exp_ne_zero _) (hu ▸ h)))
  have splitF : ∀ {n : ℕ} (hn : 1 ≤ n) (h : Fin n → ℂ[X]), ∏ k : Fin n, h k = h ⟨0, by omega⟩ *
      ∏ a : Fin (n - 1), h ⟨a.1 + 1, by omega⟩ := fun {n} hn h => by
    rw [← Fintype.prod_equiv (finCongr (Nat.sub_add_cancel hn)) _ _ (fun _ => rfl),
      Fin.prod_univ_succ]; rfl
  have hunit0 : ∀ {n : ℕ} (hn : 1 ≤ n), unitRoot n ⟨0, by omega⟩ = 1 := fun _ => by simp [unitRoot]
  have hXn : ∀ {n : ℕ} (_ : 2 ≤ n),
      (X ^ n - 1 : ℂ[X]) = (X - 1) * ∏ a : Fin (n - 1), (X - Polynomial.C (torusRoot n a)) :=
    fun hn => by
      rw [X_pow_sub_one_eq_prod_of_roots (by omega) (unitRoot _) (by simp)
        (unitRoot_injective (by omega)) (unitRoot_pow_eq_one (by omega)), splitF (by omega),
        hunit0 (by omega), map_one]; rfl
  have hXpq : (X ^ (p * q) - 1 : ℂ[X]) = (X - 1) *
      (∏ b : Fin (q - 1), (X - Polynomial.C (torusRoot q b))) *
      (∏ a : Fin (p - 1), (X - Polynomial.C (torusRoot p a))) * Q := by
    have h1 : ∀ {n : ℕ} (a : Fin (n - 1)), unitRoot n ⟨a.1 + 1, by omega⟩ = torusRoot n a :=
      fun _ => rfl
    rw [X_pow_sub_one_eq_prod_of_roots (by nlinarith) _ (by simp) hprod_inj (fun ⟨i, j⟩ => by
          rw [mul_pow, pow_mul, unitRoot_pow_eq_one (by omega), one_pow, mul_comm p q, pow_mul,
            unitRoot_pow_eq_one (by omega), one_pow, mul_one]),
      Fintype.prod_prod_type, splitF (by omega : 1 ≤ p)]
    simp_rw [splitF (by omega : 1 ≤ q), hunit0 (by omega : 1 ≤ p), hunit0 (by omega : 1 ≤ q),
      h1, one_mul, mul_one, map_one, Finset.prod_mul_distrib]
    rw [show Q = ∏ a : Fin (p - 1), ∏ b : Fin (q - 1),
      (X - Polynomial.C (torusRoot p a * torusRoot q b)) from Fintype.prod_prod_type _]; ring
  have hmulA : ((X ^ p - 1 : ℂ[X]) * (X ^ q - 1)) *
      (torusKnotAlexanderPoly p q).map (Int.castRingHom ℂ) = (X ^ (p * q) - 1) * (X - 1) := by
    simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow] using
      congrArg (Polynomial.map (Int.castRingHom ℂ)) (torusKnotAlexanderPoly_mul_eq (by omega) hcop)
  exact mul_left_cancel₀ (mul_ne_zero (monic_X_pow_sub_C (1 : ℂ) (n := p) (by omega)).ne_zero
    (monic_X_pow_sub_C (1 : ℂ) (n := q) (by omega)).ne_zero)
    (by simpa only [map_one] using (show ((X ^ p - 1 : ℂ[X]) * (X ^ q - 1)) * Q =
      (X ^ (p * q) - 1) * (X - 1) by rw [hXn hp, hXn hq, hXpq]; ring).trans hmulA.symm)
/-- `torusKnotSeifertMatrix p q` is a knot Seifert matrix for coprime $p, q \ge 2$. -/
theorem isKnotSeifertMatrix_torusKnotSeifertMatrix {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) : (torusKnotSeifertMatrix p q - (torusKnotSeifertMatrix p q)ᵀ).det =
      1 := by
  rw [← TauCeti.KnotTheory.eval₂_one_alexander, alexander_torusKnotSeifertMatrix hp hq hcop,
    torusKnotSymmetricAlexanderPoly_def, map_mul, LaurentPolynomial.eval₂_T, _root_.one_zpow,
    Units.val_one, one_mul, LaurentPolynomial.eval₂_toLaurent]
  exact torusKnotAlexanderPoly_eval_one p q
/-- Algebraic Seifert genus of $T(p, q)$: half the minimum $S$-equivalent matrix size. -/
noncomputable def torusKnotGenus (p q : ℕ) : ℕ := sInf {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ,
  TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
    ⟨(p - 1) * (q - 1), torusKnotSeifertMatrix p q⟩ ⟨m, W⟩} / 2
/-- Defining formula for `torusKnotGenus`. -/
theorem torusKnotGenus_def (p q : ℕ) : torusKnotGenus p q = sInf {m : ℕ | ∃ W : Matrix (Fin m)
    (Fin m) ℤ, TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
      ⟨(p - 1) * (q - 1), torusKnotSeifertMatrix p q⟩ ⟨m, W⟩} / 2 := by rw [torusKnotGenus]
/-- Genus formula for coprime $(p, q)$ torus knots: $g(T(p, q)) = (p - 1)(q - 1) / 2$. -/
theorem torusKnot_genus_eq_half_mul {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : torusKnotGenus p q = (p - 1) * (q - 1) / 2 := by
  rw [torusKnotGenus_def]; set S : Set ℕ := {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ,
    TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
      ⟨(p - 1) * (q - 1), torusKnotSeifertMatrix p q⟩ ⟨m, W⟩}
  have hmem : (p - 1) * (q - 1) ∈ S :=
    ⟨torusKnotSeifertMatrix p q, TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.refl _⟩
  suffices hge : (p - 1) * (q - 1) ≤ sInf S by rw [le_antisymm (Nat.sInf_le hmem) hge]
  refine le_csInf ⟨_, hmem⟩ fun m ⟨W, hW⟩ ↦ ?_; by_cases h1 : p = 1 ∨ q = 1
  · rcases h1 with rfl | rfl <;> simp
  · push Not at h1; set g : ℕ := (p - 1) * (q - 1) / 2
    obtain ⟨k, hk⟩ := even_pred_mul_pred_of_coprime hcop
    let P : Matrix (Fin m) (Fin m) ℤ[X] :=
      Matrix.of fun i j ↦ Polynomial.X * Polynomial.C (W i j) - Polynomial.C (W j i)
    have hdet : (TauCeti.KnotTheory.alexanderMatrix W).det = Polynomial.toLaurent P.det := by
      rw [← Polynomial.toLaurentAlg_apply, AlgHom.map_det (Polynomial.toLaurentAlg (R := ℤ))]
      congr 1; ext i j; simp [P, TauCeti.KnotTheory.alexanderMatrix_apply]
    have halex : torusKnotSymmetricAlexanderPoly p q = T (-((m / 2 : ℕ) : ℤ)) *
        Polynomial.toLaurent P.det := by
      have h := hW.alexander_eq; dsimp only at h
      rwa [alexander_torusKnotSeifertMatrix (by omega) (by omega) hcop,
        TauCeti.KnotTheory.alexander_def, Fintype.card_fin, hdet] at h
    have hc := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff (-(g : ℤ)))
      (torusKnotSymmetricAlexanderPoly_def p q ▸ halex)
    rw [LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_T_mul] at hc
    have hL : (Polynomial.toLaurent (torusKnotAlexanderPoly p q)).coeff (-(g : ℤ) - -(g : ℤ)) =
        1 := by
      rw [sub_self, ← Nat.cast_zero, ← LaurentPolynomial.coeff_trunc,
        Polynomial.trunc_toLaurent, Polynomial.coeff_zero_eq_eval_zero]
      exact torusKnotAlexanderPoly_eval_zero (by omega) (by omega) hcop
    rw [hL] at hc; by_contra hlt; refine one_ne_zero (hc.trans ?_)
    rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨n, hn⟩; change (n : ℤ) = _ at hn; omega
/-- Twice the genus of $T(p, q)$ equals $(p - 1)(q - 1)$ for coprime $p, q \ge 1$. -/
theorem two_mul_torusKnotGenus {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    2 * torusKnotGenus p q = (p - 1) * (q - 1) := by
  rw [torusKnot_genus_eq_half_mul hp hq hcop]; obtain ⟨k, hk⟩ := even_pred_mul_pred_of_coprime hcop
  omega
/-- Twice the genus of $T(p, q)$ equals $\deg(\Delta_{p,q})$ for coprime $p, q \ge 1$. -/
theorem two_mul_torusKnotGenus_eq_natDegree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : 2 * torusKnotGenus p q = (torusKnotAlexanderPoly p q).natDegree :=
  (two_mul_torusKnotGenus hp hq hcop).trans (torusKnotAlexanderPoly_natDegree hp hq hcop).symm
/-- Brieskorn–Litherland eigenvalue of $T(p, q)$ at $\omega = e^{2\pi i x}$. -/
noncomputable def brieskornEigenvalue (p q : ℕ) (a : Fin (p - 1)) (b : Fin (q - 1)) (x : ℝ) : ℝ :=
  (p * q : ℝ) * (sin (Real.pi * x) /
    (sin (Real.pi * (((a.1 + 1 : ℕ) : ℝ) / p)) * sin (Real.pi * (((b.1 + 1 : ℕ) : ℝ) / q)))) *
    sin (Real.pi * (x - ((a.1 + 1 : ℕ) : ℝ) / p - ((b.1 + 1 : ℕ) : ℝ) / q))
private noncomputable abbrev bFrac (p q : ℕ) (ab : Fin (p - 1) × Fin (q - 1)) : ℝ :=
  (ab.1.1 + 1 : ℝ) / p + (ab.2.1 + 1 : ℝ) / q
private lemma tristramLevineForm_torusKnotProd_diag {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (x : ℝ) :
    let W := torusKnotVandermonde p ⊗ₖ torusKnotVandermonde q
    Wᴴ * TauCeti.KnotTheory.tristramLevineForm
        ((torusKnotSeifertMatrixProd p q).map ((↑) : ℤ → ℝ)) (Circle.exp (2 * Real.pi * x)) * W =
      (Matrix.diagonal (fun ab : Fin (p - 1) × Fin (q - 1) =>
        brieskornEigenvalue p q ab.1 ab.2 x)).map ((↑) : ℝ → ℂ) := by
  intro W; let z : ℂ := Circle.exp (2 * Real.pi * x)
  let Vc := (torusKnotSeifertMatrixProd p q).map ((↑) : ℤ → ℂ)
  rw [show TauCeti.KnotTheory.tristramLevineForm
        ((torusKnotSeifertMatrixProd p q).map ((↑) : ℤ → ℝ)) z = (1 - z) • Vc + (1 - star z) • Vcᵀ
      by ext i j; simp [TauCeti.KnotTheory.tristramLevineForm_apply, Vc],
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, torusKnot_vandermonde_diag hp hq, torusKnot_vandermonde_diag_transpose hp hq,
    ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_map (by simp)]; congr 1; ext ⟨a, b⟩
  let α : ℝ := ((a.1 + 1 : ℕ) : ℝ) / p; let β : ℝ := ((b.1 + 1 : ℕ) : ℝ) / q
  let r : ℝ := (p * q : ℝ) * (sin (Real.pi * x) / (sin (Real.pi * α) * sin (Real.pi * β)))
  let u : ℂ := (1 - z) * (-((p : ℂ) * q) / ((1 - torusRoot p a) * (1 - torusRoot q b)))
  have h1 := Complex.ofReal_ne_zero.mpr (sin_pi_torusFrac_pos hp a).ne'
  have h2 := Complex.ofReal_ne_zero.mpr (sin_pi_torusFrac_pos hq b).ne'
  have hu : u = -(I / 2) * (r : ℂ) * Complex.exp (((Real.pi * (x - α - β) : ℝ) : ℂ) * I) := by
    dsimp only [u]; rw [show z = Complex.exp (2 * Real.pi * (x : ℂ) * I) by
        simp only [z, Circle.coe_exp]; push_cast; rfl,
      show torusRoot p a = Complex.exp (2 * Real.pi * (α : ℂ) * I) from rfl,
      show torusRoot q b = Complex.exp (2 * Real.pi * (β : ℂ) * I) from rfl,
      one_sub_exp_two_pi_I x, one_sub_exp_two_pi_I α, one_sub_exp_two_pi_I β,
      show Complex.exp (((Real.pi * (x - α - β) : ℝ) : ℂ) * I) =
        Complex.exp (Real.pi * (x : ℂ) * I) / (Complex.exp (Real.pi * (α : ℂ) * I) *
          Complex.exp (Real.pi * (β : ℂ) * I)) by
        rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; push_cast; ring]
    simp only [r, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    have := Complex.exp_ne_zero (Real.pi * (α : ℂ) * I)
    have := Complex.exp_ne_zero (Real.pi * (β : ℂ) * I); have := Complex.I_ne_zero
    field_simp [h1, h2]; ring_nf; rw [Complex.I_sq]; ring
  simp only [Pi.smul_apply, smul_eq_mul, brieskornEigenvalue]; change u + (1 - star z) * _ = _
  rw [show (1 - star z) * (-((p : ℂ) * q) / ((1 - (torusRoot p a)⁻¹) * (1 - (torusRoot q b)⁻¹))) =
      star u by simp [u, star_div₀, star_torusRoot],
    Complex.star_def, Complex.add_conj, hu, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_im]; simp only [r, α, β]; push_cast; ring
/-- Diagonalized Tristram–Levine signature sum for `torusKnotSeifertMatrix p q`. -/
theorem tristramLevineSignature_torusKnotSeifertMatrix_eq_sum {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (x : ℝ) : TauCeti.KnotTheory.tristramLevineSignature
        ((torusKnotSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp (2 * Real.pi * x)) =
      ∑ ab : Fin (p - 1) × Fin (q - 1), if 0 < brieskornEigenvalue p q ab.1 ab.2 x then (1 : ℤ)
        else if brieskornEigenvalue p q ab.1 ab.2 x < 0 then -1 else 0 := by
  rw [show (torusKnotSeifertMatrix p q).map ((↑) : ℤ → ℝ) =
      ((torusKnotSeifertMatrixProd p q).map ((↑) : ℤ → ℝ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm by ext i j; rfl,
    TauCeti.KnotTheory.tristramLevineSignature_submatrix_equiv_self,
    TauCeti.KnotTheory.tristramLevineSignature_def]
  exact Matrix.IsHermitian.signature_eq_of_congr_diagonal (isUnit_iff_ne_zero.mpr <| by
      rw [Matrix.det_conjTranspose]
      exact star_ne_zero.mpr (det_torusKnotVandermonde_kron_ne_zero hp hq))
    (TauCeti.KnotTheory.isHermitian_tristramLevineForm _ _) (by
      simpa [Matrix.conjTranspose_conjTranspose] using
        tristramLevineForm_torusKnotProd_diag hp hq x)
private lemma brieskornSign_eq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ab : Fin (p - 1) × Fin (q - 1)) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (if 0 < brieskornEigenvalue p q ab.1 ab.2 x then (1 : ℤ)
      else if brieskornEigenvalue p q ab.1 ab.2 x < 0 then -1 else 0) =
      if bFrac p q ab < x ∨ 1 + x < bFrac p q ab then 1
      else if x < bFrac p q ab ∧ bFrac p q ab < 1 + x then -1 else 0 := by
  let α : ℝ := ((ab.1.1 + 1 : ℕ) : ℝ) / p; let β : ℝ := ((ab.2.1 + 1 : ℕ) : ℝ) / q
  have hα0 : 0 < α := (by positivity); have hβ0 : 0 < β := (by positivity)
  have hα1 : α < 1 := (div_lt_one (by positivity)).mpr (by norm_cast; omega)
  have hβ1 : β < 1 := (div_lt_one (by positivity)).mpr (by norm_cast; omega)
  have hsin_pos : ∀ {t : ℝ}, 0 < t → t < 1 → 0 < sin (Real.pi * t) := fun h0 h1 =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  have hfac : 0 < (p * q : ℝ) * (sin (Real.pi * x) / (sin (Real.pi * α) * sin (Real.pi * β))) := by
    have := hsin_pos hx0 hx1; have := sin_pi_torusFrac_pos hp ab.1
    have := sin_pi_torusFrac_pos hq ab.2; positivity
  rw [show bFrac p q ab = α + β by simp [bFrac, α, β]]; by_cases h1 : α + β < x ∨ 1 + x < α + β
  · have hs : 0 < sin (Real.pi * (x - α - β)) := h1.elim
      (fun _ => hsin_pos (by linarith) (by linarith)) (fun _ => by
        rw [show Real.pi * (x - α - β) = Real.pi * (x - α - β + 2) - 2 * Real.pi by ring,
          Real.sin_sub_two_pi]; exact hsin_pos (by linarith) (by linarith))
    simp [show 0 < brieskornEigenvalue p q ab.1 ab.2 x from mul_pos hfac hs, h1]
  · by_cases h2 : x < α + β ∧ α + β < 1 + x
    · have hn : brieskornEigenvalue p q ab.1 ab.2 x < 0 := mul_neg_of_pos_of_neg hfac <| by
        have := hsin_pos (by linarith : 0 < α + β - x) (by linarith)
        rw [show Real.pi * (x - α - β) = -(Real.pi * (α + β - x)) by ring, Real.sin_neg]; linarith
      simp [not_lt.mpr hn.le, hn, h1, h2]
    · have hz : sin (Real.pi * (x - α - β)) = 0 := by
        push Not at h1 h2; rcases lt_or_eq_of_le h1.1 with hlt | heq
        · rw [show Real.pi * (x - α - β) = -Real.pi by
            rw [show x - α - β = -1 by linarith [le_antisymm h1.2 (h2 hlt)]]; ring]; simp
        · rw [show x - α - β = 0 by linarith]; simp
      simp [show brieskornEigenvalue p q ab.1 ab.2 x = 0 by
        simp only [brieskornEigenvalue, α, β, hz, mul_zero], h1, h2]
/-- Brieskorn–Litherland signature formula for $T(p, q)$ at $\omega = e^{2\pi i x}$, $0 < x < 1$. -/
theorem tristramLevineSignature_torusKnotSeifertMatrix {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    TauCeti.KnotTheory.tristramLevineSignature
        ((torusKnotSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp (2 * Real.pi * x)) =
      (((Finset.univ.filter fun ab : Fin (p - 1) × Fin (q - 1) =>
          (ab.1.1 + 1 : ℝ) / p + (ab.2.1 + 1 : ℝ) / q < x ∨
            1 + x < (ab.1.1 + 1 : ℝ) / p + (ab.2.1 + 1 : ℝ) / q).card : ℤ) -
        ((Finset.univ.filter fun ab : Fin (p - 1) × Fin (q - 1) =>
          x < (ab.1.1 + 1 : ℝ) / p + (ab.2.1 + 1 : ℝ) / q ∧
            (ab.1.1 + 1 : ℝ) / p + (ab.2.1 + 1 : ℝ) / q < 1 + x).card : ℤ)) := by
  rw [tristramLevineSignature_torusKnotSeifertMatrix_eq_sum hp hq x]
  simp_rw [show ∀ ab : Fin (p - 1) × Fin (q - 1),
      (if 0 < brieskornEigenvalue p q ab.1 ab.2 x then (1 : ℤ)
        else if brieskornEigenvalue p q ab.1 ab.2 x < 0 then -1 else 0) =
      (if bFrac p q ab < x ∨ 1 + x < bFrac p q ab then (1 : ℤ) else 0) -
      (if x < bFrac p q ab ∧ bFrac p q ab < 1 + x then (1 : ℤ) else 0) from fun ab => by
    rw [brieskornSign_eq hp hq ab hx0 hx1]; grind, Finset.sum_sub_distrib, Finset.sum_boole]
private lemma tristramLevineLeftLim_torusKnot {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    TauCeti.KnotTheory.tristramLevineLeftLim
        ((torusKnotSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp (2 * Real.pi * x)) =
      ∑ ab : Fin (p - 1) × Fin (q - 1),
        if bFrac p q ab < x ∨ 1 + x ≤ bFrac p q ab then (1 : ℤ) else -1 := by
  rw [TauCeti.KnotTheory.tristramLevineLeftLim_def]
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ t : ℝ in 𝓝[<] 0, -δ < t / (2 * Real.pi) ∧ t / (2 * Real.pi) < 0 := fun {δ} hδ => by
    filter_upwards [Ioo_mem_nhdsLT (show -(2 * Real.pi * δ) < 0 by nlinarith [hpi])] with t ht
    exact ⟨(lt_div_iff₀ hpi).mpr (by linarith [ht.1]), div_neg_of_neg_of_pos ht.2 hpi⟩
  have hev_ab : ∀ ab : Fin (p - 1) × Fin (q - 1), ∀ᶠ t : ℝ in 𝓝[<] 0,
      (if 0 < brieskornEigenvalue p q ab.1 ab.2 (x + t / (2 * Real.pi)) then (1 : ℤ)
        else if brieskornEigenvalue p q ab.1 ab.2 (x + t / (2 * Real.pi)) < 0 then -1 else 0) =
      (if bFrac p q ab < x ∨ 1 + x ≤ bFrac p q ab then (1 : ℤ) else -1) := fun ab => by
    set s := bFrac p q ab; by_cases h1 : s < x
    · filter_upwards [hdiv hx0, hdiv (sub_pos.mpr h1)] with t ht1 ht2
      rw [brieskornSign_eq hp hq ab (by linarith) (by linarith)]; grind
    · by_cases h2 : 1 + x ≤ s
      · filter_upwards [hdiv hx0] with t ht1
        rw [brieskornSign_eq hp hq ab (by linarith) (by linarith)]; grind
      · filter_upwards [hdiv hx0, hdiv (show 0 < 1 + x - s by linarith)] with t ht1 ht2
        rw [brieskornSign_eq hp hq ab (by linarith) (by linarith)]; grind
  filter_upwards [Filter.eventually_all.mpr hev_ab] with t ht
  rw [show Circle.exp (2 * Real.pi * x) * Circle.exp t =
        Circle.exp (2 * Real.pi * (x + t / (2 * Real.pi))) by
      rw [← Circle.exp_add]; congr 1; field_simp,
    tristramLevineSignature_torusKnotSeifertMatrix_eq_sum hp hq]
  exact (Finset.sum_congr rfl fun ab _ => ht ab).symm
private lemma brieskorn_frac_unique {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {ab₁ ab₂ : Fin (p - 1) × Fin (q - 1)} {k : ℤ} (h : bFrac p q ab₁ - bFrac p q ab₂ = k) :
    ab₁ = ab₂ := by
  have hZ : ((q : ℤ) * ((ab₁.1.1 : ℤ) - ab₂.1.1) + (p : ℤ) * ((ab₁.2.1 : ℤ) - ab₂.2.1)) =
      k * (p * q) := by
    have hp0 : (p : ℝ) ≠ 0 := (by positivity); have hq0 : (q : ℝ) ≠ 0 := (by positivity)
    exact_mod_cast (show ((q : ℝ) * ((ab₁.1.1 : ℝ) - ab₂.1.1) +
        (p : ℝ) * ((ab₁.2.1 : ℝ) - ab₂.2.1)) = k * (p * q) by
      have := congrArg (fun r => r * ((p : ℝ) * q)) h; dsimp only [bFrac] at this
      field_simp at this; linarith)
  have hcopZ := Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop)
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ ((ab₁.1.1 : ℤ) - ab₂.1.1) :=
    hcopZ.dvd_of_dvd_mul_left ⟨k * q - ((ab₁.2.1 : ℤ) - ab₂.2.1), by linarith⟩
  obtain ⟨n, hn⟩ : (q : ℤ) ∣ ((ab₁.2.1 : ℤ) - ab₂.2.1) :=
    hcopZ.symm.dvd_of_dvd_mul_left ⟨k * p - ((ab₁.1.1 : ℤ) - ab₂.1.1), by linarith⟩
  have hm0 : m = 0 := by nlinarith [show -((p : ℤ) - 1) < (p : ℤ) * m by omega,
    show (p : ℤ) * m < p by omega]
  have hn0 : n = 0 := by nlinarith [show -((q : ℤ) - 1) < (q : ℤ) * n by omega,
    show (q : ℤ) * n < q by omega]
  rw [hm0, mul_zero] at hm; rw [hn0, mul_zero] at hn
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
/-- **Brieskorn–Litherland Jump Formula** for coprime $p, q \ge 2$ and $0 < x < 1$. -/
theorem tristramLevineJump_torusKnotSeifertMatrix {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    TauCeti.KnotTheory.tristramLevineJump
        ((torusKnotSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp (2 * Real.pi * x)) =
      if ∃ a : Fin (p - 1), ∃ b : Fin (q - 1),
          (a.1 + 1 : ℝ) / p + (b.1 + 1 : ℝ) / q = x then 2
      else if ∃ a : Fin (p - 1), ∃ b : Fin (q - 1),
          (a.1 + 1 : ℝ) / p + (b.1 + 1 : ℝ) / q = 1 + x then -2 else 0 := by
  rw [TauCeti.KnotTheory.tristramLevineJump_def, ← TauCeti.KnotTheory.tristramLevineLeftLim_inv,
    show (Circle.exp (2 * Real.pi * x))⁻¹ = Circle.exp (2 * Real.pi * (1 - x)) by
      apply Subtype.ext; simp only [Circle.coe_inv_eq_conj, Circle.coe_exp, ← Complex.exp_conj]
      rw [show ((2 * Real.pi * (1 - x) : ℝ) : ℂ) * I =
          (-(2 * Real.pi * x : ℂ) * I) + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; simp [map_ofNat],
    tristramLevineLeftLim_torusKnot hp hq (by linarith) (by linarith),
    tristramLevineLeftLim_torusKnot hp hq hx0 hx1]
  let rev := Equiv.prodCongr (Fin.revPerm (n := p - 1)) (Fin.revPerm (n := q - 1))
  have hrev_s : ∀ ab, bFrac p q (rev ab) = 2 - bFrac p q ab := fun ⟨a, b⟩ => by
    have : (p : ℝ) ≠ 0 := (by positivity); have : (q : ℝ) ≠ 0 := (by positivity)
    simp only [bFrac, rev, Equiv.prodCongr_apply, Prod.map_apply, Fin.revPerm_apply, Fin.val_rev]
    rw [Nat.cast_sub (by omega : a.1 + 1 ≤ p - 1), Nat.cast_sub (by omega : b.1 + 1 ≤ q - 1),
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast; field_simp; ring
  rw [← Fintype.sum_equiv rev _ _ (fun _ => rfl), ← Finset.sum_sub_distrib]
  simp_rw [show ∀ ab, (if bFrac p q (rev ab) < 1 - x ∨ 1 + (1 - x) ≤ bFrac p q (rev ab)
        then (1 : ℤ) else -1) - (if bFrac p q ab < x ∨ 1 + x ≤ bFrac p q ab then (1 : ℤ) else -1) =
      if bFrac p q ab = x then 2 else if bFrac p q ab = 1 + x then -2 else 0 from
    fun ab => by rw [hrev_s ab]; grind]
  have huniq : ∀ {ab₁ ab₂} {k : ℤ}, ab₁ ≠ ab₂ → bFrac p q ab₁ - bFrac p q ab₂ ≠ k :=
    fun hne h => hne (brieskorn_frac_unique hp hq hcop h)
  have hsingle : ∀ ab₀ (_ : bFrac p q ab₀ = x ∨ bFrac p q ab₀ = 1 + x),
      (∑ ab : Fin (p - 1) × Fin (q - 1),
        if bFrac p q ab = x then (2 : ℤ) else if bFrac p q ab = 1 + x then -2 else 0) =
      if bFrac p q ab₀ = x then 2 else -2 := fun ab₀ h0 =>
    (Finset.sum_eq_single ab₀ (fun ab _ hne => by
      have hn : bFrac p q ab ≠ x ∧ bFrac p q ab ≠ 1 + x := h0.elim
        (fun h0 => ⟨fun h => huniq hne (k := 0) (by push_cast; linarith),
          fun h => huniq hne (k := 1) (by push_cast; linarith)⟩)
        (fun h0 => ⟨fun h => huniq hne (k := -1) (by push_cast; linarith),
          fun h => huniq hne (k := 0) (by push_cast; linarith)⟩)
      simp [hn.1, hn.2]) (by simp)).trans
      (by rcases h0 with h0 | h0 <;> simp [h0, show 1 + x ≠ x by linarith])
  split_ifs with h1 h2
  · obtain ⟨a₀, b₀, h0⟩ := h1; simpa [bFrac, h0] using hsingle (a₀, b₀) (Or.inl h0)
  · obtain ⟨a₀, b₀, h0⟩ := h2
    simpa [bFrac, h0, show 1 + x ≠ x by linarith] using hsingle (a₀, b₀) (Or.inr h0)
  · exact Finset.sum_eq_zero fun ab _ => by
      simp [show bFrac p q ab ≠ x from fun h => h1 ⟨ab.1, ab.2, h⟩,
        show bFrac p q ab ≠ 1 + x from fun h => h2 ⟨ab.1, ab.2, h⟩]
/-- Algebraic concordance class of $T(p, q)$ in `AlgebraicConcordanceGroup`. -/
def torusKnotConcordanceClass (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    AlgebraicConcordanceGroup := mk (KnotSeifertMatrix.ofMatrix (torusKnotSeifertMatrix p q)
  (isKnotSeifertMatrix_torusKnotSeifertMatrix hp hq hcop))
/-- Jump homomorphism at $e^{\pi i / p}$ sends $[T(2, q)]$ to $-2$ if $q = p$ and $0$ otherwise. -/
theorem tristramLevineJumpHom_torusKnotConcordanceClass_two_prime {p q : ℕ} (hp : p.Prime)
    (hpo : Odd p) (hq : q.Prime) (hqo : Odd q) : tristramLevineJumpHom (Circle.exp (Real.pi / p))
      (torusKnotConcordanceClass 2 q le_rfl hq.two_le (Nat.coprime_two_left.mpr hqo)) =
      if q = p then -2 else 0 := by
  have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hpo; have := hp.two_le; omega
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [torusKnotConcordanceClass, tristramLevineJumpHom_apply, KnotSeifertMatrix.ofMatrix_val,
    show Circle.exp (Real.pi / p) = Circle.exp (2 * Real.pi * (1 / (2 * (p : ℝ)))) by
      congr 1; field_simp,
    tristramLevineJump_torusKnotSeifertMatrix le_rfl hq.two_le (Nat.coprime_two_left.mpr hqo)
      (by positivity) (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < 2 * p))]
  have hno1 : ¬∃ a : Fin (2 - 1), ∃ b : Fin (q - 1),
      (a.1 + 1 : ℝ) / ((2 : ℕ) : ℝ) + (b.1 + 1 : ℝ) / q = 1 / (2 * (p : ℝ)) := fun ⟨a, b, hab⟩ => by
    have : (1 : ℝ) / (2 * p) < 1 / 2 := div_lt_div_of_pos_left one_pos (by positivity)
      (by linarith [show (3 : ℝ) ≤ p by exact_mod_cast hp3])
    have : (0 : ℝ) ≤ (b.1 + 1 : ℝ) / q := (by positivity)
    rw [show a.1 = 0 by omega] at hab; norm_num at hab
    linarith [show (p : ℝ)⁻¹ * (1 / 2) = 1 / (2 * (p : ℝ)) by ring]
  have hiff : (∃ a : Fin (2 - 1), ∃ b : Fin (q - 1),
      (a.1 + 1 : ℝ) / ((2 : ℕ) : ℝ) + (b.1 + 1 : ℝ) / q = 1 + 1 / (2 * (p : ℝ))) ↔ q = p := by
    refine ⟨fun ⟨a, b, hab⟩ => ?_, fun hqp => by
      subst hqp; obtain ⟨k, hk⟩ := hqo; have := hq.two_le; refine ⟨⟨0, by omega⟩, ⟨k, by omega⟩, ?_⟩
      have : (q : ℝ) = 2 * k + 1 := (by exact_mod_cast hk); norm_num; field_simp; linarith⟩
    rw [show a.1 = 0 by omega] at hab; norm_num at hab
    have hN : 2 * p * (b.1 + 1) = q * (p + 1) := by
      have : (p : ℝ) ≠ 0 := (by positivity)
      exact_mod_cast (show (2 * p * (b.1 + 1) : ℝ) = q * (p + 1) by
        have := congrArg (fun r : ℝ => r * (2 * p * q)) hab; field_simp at this; linarith)
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      ((show p.Coprime (p + 1) by simp).dvd_of_dvd_mul_right ⟨2 * (b.1 + 1), by linarith⟩)).symm
  simp only [hno1, ↓reduceIte, hiff]
/-- The $(2, p)$ torus knots (odd primes $p$) are $\mathbb{Z}$-linearly independent. -/
theorem linearIndependent_torusKnotConcordanceClass_two_prime : LinearIndependent ℤ
    (fun p : {p : ℕ // p.Prime ∧ Odd p} => torusKnotConcordanceClass 2 p.1 le_rfl p.2.1.two_le
      (Nat.coprime_two_left.mpr p.2.2)) := by
  rw [linearIndependent_iff']; intro s g hsum p hp
  have h := congrArg (tristramLevineJumpHom (Circle.exp (Real.pi / p.1))) hsum
  simp only [map_sum, map_zsmul, map_zero, smul_eq_mul] at h; rw [Finset.sum_eq_single p] at h
  · rw [tristramLevineJumpHom_torusKnotConcordanceClass_two_prime p.2.1 p.2.2 p.2.1 p.2.2] at h
    simp only [↓reduceIte] at h; omega
  · intro q _ hqp
    rw [tristramLevineJumpHom_torusKnotConcordanceClass_two_prime p.2.1 p.2.2 q.2.1 q.2.2,
      ite_eq_right_iff.mpr (fun heq => (hqp (Subtype.ext heq)).elim), mul_zero]
  · exact fun hnot => (hnot hp).elim
end BrieskornLitherlandSignature
end PaperLib.KnotTheory.ConcordanceTorusVassiliev
