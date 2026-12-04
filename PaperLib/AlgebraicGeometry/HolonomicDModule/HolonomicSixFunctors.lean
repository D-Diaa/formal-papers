module
public import PaperLib.AlgebraicGeometry.HolonomicDModule.DiffOpFiltered
public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.ParametricHolonomic
public import PaperLib.RingTheory.WeylAlgebra.Hypergeometric
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
public import TauCeti.Algebra.Homology.Ext.LeftDerived
import PaperLib.RingTheory.WeylAlgebra.GlobalDimension
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
/-! # Regular Holonomic `D`-Modules, Bounded Derived Categories, Kashiwara Equivalence, and Duality
-/
@[expose] public section
open scoped Polynomial
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace WeylAlgebra
/-! ### 1. Fuchsian Regularity, Regular Holonomicity, and Irregular Exponential Witness -/
section RegularAndIrregular
/-- Fuchsian along `{x_i = 0}`: every element is killed by a monic polynomial in `θ_i`. -/
def IsFuchsianAlong (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module (WeylAlgebra R σ) M]
    (i : σ) : Prop := ∀ m : M, ∃ p : R[X], p.Monic ∧ Polynomial.aeval (eulerOp R i) p • m = 0
@[simp, grind =] theorem isFuchsianAlong_iff {R σ M : Type*} [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R σ) M] {i : σ} : IsFuchsianAlong R σ M i ↔ ∀ m : M, ∃ p : R[X], p.Monic ∧
    Polynomial.aeval (eulerOp R i) p • m = 0 := Iff.rfl
/-- `M` has *coordinate regular singularities* if it is Fuchsian along every `{x_i = 0}`. -/
def IsCoordinateRegularSingular (R σ M : Type*) [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R σ) M] : Prop := ∀ i : σ, IsFuchsianAlong R σ M i
@[simp, grind =] theorem isCoordinateRegularSingular_iff {R σ M : Type*} [CommRing R]
    [AddCommGroup M] [Module (WeylAlgebra R σ) M] :
    IsCoordinateRegularSingular R σ M ↔ ∀ i : σ, IsFuchsianAlong R σ M i := Iff.rfl
/-- `M` is *coordinate regular holonomic* if it is holonomic and coordinate regular singular. -/
def IsRegularHolonomic (K σ M : Type*) [Field K] [Fintype σ] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] : Prop :=
  IsHolonomic K σ M ∧ IsCoordinateRegularSingular K σ M
@[simp, grind =] theorem isRegularHolonomic_iff {K σ M : Type*} [Field K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M] :
    IsRegularHolonomic K σ M ↔ IsHolonomic K σ M ∧ IsCoordinateRegularSingular K σ M := Iff.rfl
theorem aeval_eulerOp_comp_add_mul {R σ : Type*} [CommRing R] {i : σ} {w : WeylAlgebra R σ} {c : R}
    (hw : (eulerOp R i + algebraMap R (WeylAlgebra R σ) c) * w = w * eulerOp R i) (p : R[X]) :
    Polynomial.aeval (eulerOp R i) (p.comp (Polynomial.X + Polynomial.C c)) * w = w *
    Polynomial.aeval (eulerOp R i) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, map_add, add_mul, hp, hq, map_add, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, map_mul, Polynomial.aeval_C, map_pow, map_add, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_monomial, mul_assoc]
    have hpow : (eulerOp R i + algebraMap R _ c) ^ n * w = w * eulerOp R i ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, hw, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    rw [hpow, ← mul_assoc, Algebra.commutes a w, mul_assoc]
theorem aeval_eulerOp_comp_sub_one_mul_X {R σ : Type*} [CommRing R] (i : σ) (p : R[X]) :
    Polynomial.aeval (eulerOp R i) (p.comp (Polynomial.X - 1)) * X R i = X R i * Polynomial.aeval
    (eulerOp R i) p := by
  have h1 := eulerOp_mul_X_pow (k := R) i 1; rw [pow_one, Nat.cast_one] at h1
  simpa [sub_eq_add_neg] using aeval_eulerOp_comp_add_mul (i := i) (w := X R i) (c := -1)
    (by rw [map_neg, map_one, ← sub_eq_add_neg, sub_mul, one_mul, h1, mul_add, mul_one,
      add_sub_cancel_right]) p
theorem aeval_eulerOp_comp_add_one_mul_D {R σ : Type*} [CommRing R] (i : σ) (p : R[X]) :
    Polynomial.aeval (eulerOp R i) (p.comp (Polynomial.X + 1)) * D R i = D R i * Polynomial.aeval
    (eulerOp R i) p := by
  have h1 := eulerOp_mul_D_pow (R := R) i 1; rw [pow_one, Nat.cast_one] at h1
  simpa using aeval_eulerOp_comp_add_mul (i := i) (w := D R i) (c := 1)
    (by rw [map_one, add_mul, one_mul, h1, mul_sub, mul_one, sub_add_cancel]) p
theorem commute_aeval_eulerOp_of_commute {R σ : Type*} [CommRing R] {i : σ} {w : WeylAlgebra R σ}
    (hw : Commute (eulerOp R i) w) (p : R[X]) : Commute (Polynomial.aeval (eulerOp R i) p) w := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n c => rw [Polynomial.aeval_monomial]; exact
      (Algebra.commute_algebraMap_left c w).mul_left (hw.pow_left n)
theorem fuchsian_add_mem {R σ M : Type*} [CommRing R] [AddCommGroup M] [Module (WeylAlgebra R σ) M]
    {i : σ} {m₁ m₂ : M} (h₁ : ∃ p : R[X], p.Monic ∧ Polynomial.aeval (eulerOp R i) p • m₁ = 0)
    (h₂ : ∃ p : R[X], p.Monic ∧ Polynomial.aeval (eulerOp R i) p • m₂ = 0) : ∃ p : R[X], p.Monic ∧
    Polynomial.aeval (eulerOp R i) p • (m₁ + m₂) = 0 := by
  rcases h₁ with ⟨p, hp, hm₁⟩; rcases h₂ with ⟨q, hq, hm₂⟩
  refine ⟨p * q, hp.mul hq, by
    rw [map_mul, smul_add, mul_smul _ _ m₂, hm₂, smul_zero, add_zero,
      ((Commute.all p q).map (Polynomial.aeval (eulerOp R i))).eq, mul_smul, hm₁, smul_zero]⟩
/-- Left `WeylAlgebra R σ`-submodule of elements killed by a monic polynomial in `eulerOp R i`. -/
def fuchsianWeylSubmodule (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module (WeylAlgebra R σ) M]
    (i : σ) : Submodule (WeylAlgebra R σ) M where
  carrier := { m : M | ∃ p : R[X], p.Monic ∧ Polynomial.aeval (eulerOp R i) p • m = 0 }
  zero_mem' := ⟨1, Polynomial.monic_one, smul_zero _⟩
  add_mem' := fuchsian_add_mem
  smul_mem' w := by
    rcases subsingleton_or_nontrivial R with hsub | _
    · intro m _; have h0 : (1 : WeylAlgebra R σ) = 0 := by
        rw [← map_one (algebraMap R (WeylAlgebra R σ)), Subsingleton.elim (1 : R) 0, map_zero]
      exact ⟨1, Polynomial.monic_one, by rw [map_one, h0, zero_smul]⟩
    · induction w using WeylAlgebra.induction_on with
      | halg r => rintro m ⟨p, hp, hm⟩; exact ⟨p, hp, by
          rw [← mul_smul, ← Algebra.commutes r, mul_smul, hm, smul_zero]⟩
      | hX j =>
        rintro m ⟨p, hp, hm⟩; by_cases hij : i = j
        · subst hij; exact ⟨p.comp (Polynomial.X - Polynomial.C 1),
            hp.comp (Polynomial.monic_X_sub_C 1)
              (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero), by
            rw [map_one, ← mul_smul, aeval_eulerOp_comp_sub_one_mul_X, mul_smul, hm, smul_zero]⟩
        · exact ⟨p, hp, by rw [← mul_smul,
            (commute_aeval_eulerOp_of_commute (commute_eulerOp_X_of_ne hij) p).eq,
            mul_smul, hm, smul_zero]⟩
      | hD j =>
        rintro m ⟨p, hp, hm⟩; by_cases hij : i = j
        · subst hij; exact ⟨p.comp (Polynomial.X + Polynomial.C 1),
            hp.comp (Polynomial.monic_X_add_C 1)
              (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero), by
            rw [map_one, ← mul_smul, aeval_eulerOp_comp_add_one_mul_D, mul_smul, hm, smul_zero]⟩
        · exact ⟨p, hp, by rw [← mul_smul,
            (commute_aeval_eulerOp_of_commute (commute_eulerOp_D_of_ne hij) p).eq,
            mul_smul, hm, smul_zero]⟩
      | hadd _ _ ih₁ ih₂ => intro m hm; rw [add_smul]; exact fuchsian_add_mem (ih₁ hm) (ih₂ hm)
      | hmul _ _ ih₁ ih₂ => intro m hm; rw [mul_smul]; exact ih₁ (ih₂ hm)
section FuchsianLemmas
variable {R σ M N : Type*} [CommRing R] [AddCommGroup M] [Module (WeylAlgebra R σ) M]
  [AddCommGroup N] [Module (WeylAlgebra R σ) N] {i : σ}
@[simp] theorem mem_fuchsianWeylSubmodule_iff {m : M} : m ∈ fuchsianWeylSubmodule R σ M i ↔
    ∃ p : R[X], p.Monic ∧ Polynomial.aeval (eulerOp R i) p • m = 0 := Iff.rfl
theorem mem_fuchsianWeylSubmodule_of_eulerOp_smul [Module R M]
    [IsScalarTower R (WeylAlgebra R σ) M] {m : M} {c : R} (hm : eulerOp R i • m = c • m) :
    m ∈ fuchsianWeylSubmodule R σ M i :=
  mem_fuchsianWeylSubmodule_iff.mpr ⟨Polynomial.X - Polynomial.C c, Polynomial.monic_X_sub_C c, by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_smul, hm,
      IsScalarTower.algebraMap_smul, sub_self]⟩
theorem isFuchsianAlong_of_span_eq_top {S : Set M} (hS : Submodule.span (WeylAlgebra R σ) S = ⊤)
    (hmem : ∀ m ∈ S, m ∈ fuchsianWeylSubmodule R σ M i) : IsFuchsianAlong R σ M i := fun _ ↦
  mem_fuchsianWeylSubmodule_iff.mp
    ((top_unique (hS ▸ Submodule.span_le.mpr hmem) : fuchsianWeylSubmodule R σ M i = ⊤) ▸
      Submodule.mem_top)
theorem IsFuchsianAlong.of_surjective (hM : IsFuchsianAlong R σ M i) (f : M →ₗ[WeylAlgebra R σ] N)
    (hf : Function.Surjective f) : IsFuchsianAlong R σ N i := fun n ↦ by
  obtain ⟨m, rfl⟩ := hf n; obtain ⟨p, hp, hm⟩ := hM m
  exact ⟨p, hp, by rw [← f.map_smul, hm, map_zero]⟩
theorem IsFuchsianAlong.of_injective (hN : IsFuchsianAlong R σ N i) (f : M →ₗ[WeylAlgebra R σ] N)
    (hf : Function.Injective f) : IsFuchsianAlong R σ M i := fun m ↦ by
  obtain ⟨p, hp, hfm⟩ := hN (f m); exact ⟨p, hp, hf (by rw [f.map_smul, hfm, map_zero])⟩
end FuchsianLemmas
/-- `MvPolynomial σ R` has coordinate regular singularities over every commutative ring `R`. -/
theorem isCoordinateRegularSingular_mvPolynomial (R σ : Type*) [CommRing R] :
    IsCoordinateRegularSingular R σ (MvPolynomial σ R) := fun i ↦ by
  have hgen : ∀ f : MvPolynomial σ R, ofMvPolynomialX R σ f • (1 : MvPolynomial σ R) = f := by
    intro f; induction f using MvPolynomial.induction_on with
    | C c => rw [ofMvPolynomialX_C, algebraMap_smul_mvPolynomial, Algebra.smul_def, mul_one,
        MvPolynomial.algebraMap_eq]
    | add p q hp hq => rw [map_add, add_smul, hp, hq]
    | mul_X p j ih => rw [mul_comm p (MvPolynomial.X j), map_mul, ofMvPolynomialX_X, mul_smul, ih,
        X_smul_mvPolynomial_eq]
  refine isFuchsianAlong_of_span_eq_top (S := {(1 : MvPolynomial σ R)}) (eq_top_iff.mpr fun f _ ↦
    hgen f ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ?_
  rintro _ rfl; refine mem_fuchsianWeylSubmodule_of_eulerOp_smul (R := R) (c := 0) ?_
  rw [zero_smul, eulerOp_smul_mvPolynomial, show (1 : MvPolynomial σ R) = MvPolynomial.C 1 from
    (map_one MvPolynomial.C).symm, MvPolynomial.pderiv_C, mul_zero]
/-- `MvPolynomial σ K` is coordinate regular holonomic over every field `K`. -/
theorem isRegularHolonomic_mvPolynomial (K σ : Type*) [Field K] [Fintype σ] :
    IsRegularHolonomic K σ (MvPolynomial σ K) :=
  ⟨isHolonomic_mvPolynomial K σ, isCoordinateRegularSingular_mvPolynomial K σ⟩
/-- Element `X_{i_0}^m` in `Submonoid.powers (MvPolynomial.X i₀)`. -/
noncomputable abbrev xPowSubmonoidElem (R σ : Type*) [CommRing R] (i₀ : σ) (m : ℕ) :
    Submonoid.powers (MvPolynomial.X i₀ : MvPolynomial σ R) :=
  ⟨(MvPolynomial.X i₀ : MvPolynomial σ R) ^ m, m, rfl⟩
/-- Every Kummer twisted module `TwistedLoc K σ s (MvPolynomial.X i₀)` is regular holonomic. -/
theorem isRegularHolonomic_twistedLoc_X (K σ : Type*) [Field K] [Fintype σ] (s : K) (i₀ : σ) :
    IsRegularHolonomic K σ (TwistedLoc K σ s (MvPolynomial.X i₀)) := by
  refine ⟨isHolonomic_twistedLoc K σ s (MvPolynomial.X i₀), fun i u ↦ ?_⟩
  let xi₀ : MvPolynomial σ K := MvPolynomial.X i₀
  obtain ⟨⟨g, y⟩, huy⟩ := IsLocalization.mk'_surjective (Submonoid.powers xi₀) u.val
  rcases y.2 with ⟨k, hk⟩; let sk := xPowSubmonoidElem K σ i₀ k
  have hy_eq : y = sk := Subtype.ext hk.symm; subst hy_eq
  let sk1 := xPowSubmonoidElem K σ i₀ (k + 1)
  let s1 : Submonoid.powers xi₀ := ⟨xi₀, Submonoid.mem_powers xi₀⟩
  have hu_eq : u = (ofMvPolynomialX K σ g) •
      (⟨IsLocalization.mk' (Localization.Away xi₀) 1 sk⟩ : TwistedLoc K σ s xi₀) :=
    TwistedLoc.ext <| by
      rw [val_ofMvPolynomialX_smul_twistedLoc, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
      exact huy.symm
  suffices hbase : (⟨IsLocalization.mk' (Localization.Away xi₀) 1 sk⟩ : TwistedLoc K σ s xi₀) ∈
      fuchsianWeylSubmodule K σ (TwistedLoc K σ s xi₀) i from
    mem_fuchsianWeylSubmodule_iff.mp (hu_eq ▸ (fuchsianWeylSubmodule K σ _ i).smul_mem _ hbase)
  have hpd1 : MvPolynomial.pderiv i (1 : MvPolynomial σ K) = 0 := by
    rw [show (1 : MvPolynomial σ K) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm,
      MvPolynomial.pderiv_C]
  by_cases hij : i = i₀
  · subst hij; refine mem_fuchsianWeylSubmodule_of_eulerOp_smul (R := K) (c := s - (k : K)) ?_
    ext; rw [eulerOp_def, mul_smul, val_X_smul_twistedLoc, val_D_smul_twistedLoc,
      locPderiv_mk'_pow K xi₀ i 1 k, hpd1, mul_zero, zero_sub, one_mul,
      MvPolynomial.pderiv_X_self, logDeriv_def, MvPolynomial.pderiv_X_self,
      TwistedLoc.val_smul, mul_add]
    have hterm1 : algebraMap (MvPolynomial σ K) (Localization.Away xi₀) xi₀ *
        IsLocalization.mk' (Localization.Away xi₀) (-(k • 1)) sk1 =
        -(k : K) • IsLocalization.mk' (Localization.Away xi₀) 1 sk := by
      apply (IsLocalization.map_units (Localization.Away xi₀) sk1).mul_right_inj.mp
      change algebraMap _ _ (xi₀ ^ (k + 1)) * _ = algebraMap _ _ (xi₀ ^ (k + 1)) * _
      rw [← mul_assoc, mul_comm (algebraMap _ _ (xi₀ ^ (k + 1))) (algebraMap _ _ xi₀), mul_assoc,
        IsLocalization.mk'_spec' _ _ sk1, pow_succ', map_mul, mul_smul_comm, mul_assoc,
        IsLocalization.mk'_spec' _ _ sk, map_neg, map_nsmul, map_one, Algebra.smul_def,
        map_neg, map_natCast, nsmul_eq_mul, mul_one]; ring
    rw [hterm1, mul_smul_comm, ← mul_assoc, IsLocalization.mk'_spec' _ _ s1, map_one, one_mul,
      sub_eq_add_neg, add_smul, add_comm]
  · refine mem_fuchsianWeylSubmodule_of_eulerOp_smul (R := K) (c := 0) ?_
    ext; rw [zero_smul, eulerOp_def, mul_smul, val_X_smul_twistedLoc, val_D_smul_twistedLoc,
      locPderiv_mk'_pow K xi₀ i 1 k, hpd1, mul_zero, MvPolynomial.pderiv_X_of_ne (Ne.symm hij),
      mul_zero, smul_zero, sub_zero, IsLocalization.mk'_zero, logDeriv_def,
      MvPolynomial.pderiv_X_of_ne (Ne.symm hij), IsLocalization.mk'_zero, zero_mul, smul_zero,
      add_zero, mul_zero]; rfl
/-- Constructive irregular holonomic `D`-module `K[x, x_{i_0}^{-1}] e^{1/x_{i_0}}`. -/
@[ext] structure IrregularExpLoc (R σ : Type*) [CommRing R] (i₀ : σ) where
  /-- Underlying localized rational function in `Localization.Away (X i₀)`. -/
  val : Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R)
namespace IrregularExpLoc
variable {R σ : Type*} [CommRing R] {i₀ : σ}
/-- Underlying equivalence with `Localization.Away (X i₀)`. -/
def valEquiv : IrregularExpLoc R σ i₀ ≃ Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R) :=
  ⟨val, IrregularExpLoc.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
noncomputable instance : AddCommGroup (IrregularExpLoc R σ i₀) := valEquiv.addCommGroup
noncomputable instance : Module R (IrregularExpLoc R σ i₀) := valEquiv.addEquiv.module R
@[simp, grind =] theorem val_zero : (0 : IrregularExpLoc R σ i₀).val = 0 := rfl
@[simp, grind =] theorem val_add (u v : IrregularExpLoc R σ i₀) : (u + v).val = u.val + v.val := rfl
@[simp, grind =] theorem val_smul (r : R) (u : IrregularExpLoc R σ i₀) :
    (r • u).val = r • u.val := rfl
@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → IrregularExpLoc R σ i₀) :
    (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val := by
  classical induction s using Finset.cons_induction <;> simp [*]
variable (R σ i₀) in
/-- `R`-linear equivalence with `Localization.Away (X i₀)`. -/
noncomputable def valLinearEquiv :
    IrregularExpLoc R σ i₀ ≃ₗ[R] Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R) :=
  { toFun := val, invFun := IrregularExpLoc.mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end IrregularExpLoc
/-- Connection operator for `e^{1/x_{i_0}}`: `∂_{i_0} - x_{i_0}^{-2}` along `i₀` and `∂_i` else. -/
noncomputable def irregularExpConn (R σ : Type*) [CommRing R] [DecidableEq σ] (i₀ i : σ) :
    Module.End R (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R)) :=
  let xi₀ : MvPolynomial σ R := MvPolynomial.X i₀
  if i = i₀ then (locPderiv R xi₀ i).toLinearMap -
      LinearMap.mulLeft R (IsLocalization.mk' _ 1 (xPowSubmonoidElem R σ i₀ 2))
  else (locPderiv R xi₀ i).toLinearMap
theorem isWeylPair_irregularExpConn (R σ : Type*) [CommRing R] [DecidableEq σ] (i₀ : σ) : IsWeylPair
    (fun i : σ ↦ LinearMap.mulLeft R (algebraMap (MvPolynomial σ R) (Localization.Away
    (MvPolynomial.X i₀ : MvPolynomial σ R)) (MvPolynomial.X i))) (irregularExpConn R σ i₀) := by
  let xi₀ : MvPolynomial σ R := MvPolynomial.X i₀
  have hbase := isWeylPair_localizationAway R (f := xi₀)
  let invX2 := IsLocalization.mk' (Localization.Away xi₀) 1 (xPowSubmonoidElem R σ i₀ 2)
  have hcomm_ne : ∀ {j : σ}, j ≠ i₀ → irregularExpConn R σ i₀ i₀ * irregularExpConn R σ i₀ j =
      irregularExpConn R σ i₀ j * irregularExpConn R σ i₀ i₀ := fun {j} hj ↦ by
    ext u; have hcommD := LinearMap.congr_fun (hbase.2.1 i₀ j) u
    have hpd1 : MvPolynomial.pderiv j (1 : MvPolynomial σ R) = 0 := by
      rw [show (1 : MvPolynomial σ R) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm,
        MvPolynomial.pderiv_C]
    have hd0 : locPderiv R xi₀ j invX2 = 0 := by
      rw [locPderiv_mk'_pow R xi₀ j 1 2, hpd1, mul_zero, MvPolynomial.pderiv_X_of_ne (Ne.symm hj),
        mul_zero, smul_zero, sub_zero, IsLocalization.mk'_zero]
    change irregularExpConn R σ i₀ i₀ (irregularExpConn R σ i₀ j u) =
      irregularExpConn R σ i₀ j (irregularExpConn R σ i₀ i₀ u)
    simp only [irregularExpConn, hj, ↓reduceIte, LinearMap.sub_apply, LinearMap.mulLeft_apply]
    change locPderiv R xi₀ i₀ (locPderiv R xi₀ j u) - invX2 * locPderiv R xi₀ j u =
      locPderiv R xi₀ j (locPderiv R xi₀ i₀ u - invX2 * u)
    rw [map_sub, Derivation.leibniz, hd0, smul_zero, add_zero, smul_eq_mul]; exact congrArg
      (· - invX2 * locPderiv R xi₀ j u) hcommD
  refine ⟨hbase.1, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi; subst hj; rfl
    · subst hi; exact hcomm_ne hj
    · subst hj; exact (hcomm_ne hi).symm
    · simp only [irregularExpConn, hi, hj, ↓reduceIte]; exact hbase.2.1 i j
  · ext u; have hneq := LinearMap.congr_fun (hbase.2.2.1 hij) u; by_cases hi : i = i₀
    · subst hi; simp only [irregularExpConn, ↓reduceIte, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.mulLeft_apply] at hneq ⊢; rw [hneq]; ring
    · simp only [irregularExpConn, hi, ↓reduceIte]; exact hneq
  · ext u; by_cases hi : i = i₀
    · subst hi; have hdiag : locPderiv R xi₀ i
          (algebraMap (MvPolynomial σ R) (Localization.Away xi₀) (MvPolynomial.X i) * u) =
          algebraMap (MvPolynomial σ R) (Localization.Away xi₀) (MvPolynomial.X i) *
            locPderiv R xi₀ i u + u := by rw [Derivation.leibniz, locPderiv_algebraMap,
          MvPolynomial.pderiv_X_self, map_one, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
      change irregularExpConn R σ i i (algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i) * u) =
        algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i) * irregularExpConn R σ i i u + u
      simp only [irregularExpConn, ↓reduceIte, LinearMap.sub_apply, LinearMap.mulLeft_apply]
      change locPderiv R xi₀ i (algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i) * u) -
        invX2 * (algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i) * u) =
        algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i) * (locPderiv R xi₀ i u - invX2 * u) + u
      rw [hdiag]; ring
    · simp only [irregularExpConn, hi, ↓reduceIte]; exact LinearMap.congr_fun (hbase.2.2.2 i) u
/-- Canonical `R`-algebra action of `WeylAlgebra R σ` on `IrregularExpLoc R σ i₀`. -/
noncomputable def toIrregularExpLocEndAlgHom (R σ : Type*) [CommRing R] [DecidableEq σ] (i₀ : σ) :
    WeylAlgebra R σ →ₐ[R] Module.End R (IrregularExpLoc R σ i₀) :=
  ((IrregularExpLoc.valLinearEquiv R σ i₀).conjAlgEquiv R).symm.toAlgHom.comp <| lift R
    ⟨(fun i ↦ LinearMap.mulLeft R (algebraMap (MvPolynomial σ R)
      (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R)) (MvPolynomial.X i)),
      irregularExpConn R σ i₀), isWeylPair_irregularExpConn R σ i₀⟩
noncomputable instance instModuleWeylAlgebraIrregularExpLoc (R σ : Type*) [CommRing R]
    [DecidableEq σ] (i₀ : σ) : Module (WeylAlgebra R σ) (IrregularExpLoc R σ i₀) :=
  Module.compHom _ (toIrregularExpLocEndAlgHom R σ i₀).toRingHom
instance instIsScalarTowerIrregularExpLoc (R σ : Type*) [CommRing R] [DecidableEq σ] (i₀ : σ) :
    IsScalarTower R (WeylAlgebra R σ) (IrregularExpLoc R σ i₀) :=
  IsScalarTower.of_algebraMap_smul fun r u ↦ by
    change (toIrregularExpLocEndAlgHom R σ i₀ (algebraMap R _ r)) u = r • u; rw [AlgHom.commutes]
    rfl
@[simp, grind =] theorem val_X_smul_irregularExpLoc {R σ : Type*} [CommRing R] [DecidableEq σ]
    (i₀ i : σ) (u : IrregularExpLoc R σ i₀) : (X R i • u).val = algebraMap (MvPolynomial σ R)
    (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R)) (MvPolynomial.X i) * u.val := by
  change ((toIrregularExpLocEndAlgHom R σ i₀ (X R i)) u).val = _
  simp only [toIrregularExpLocEndAlgHom, AlgHom.comp_apply, lift_X, LinearEquiv.symm_conjAlgEquiv]
  rfl
@[simp, grind =] theorem val_D_smul_irregularExpLoc {R σ : Type*} [CommRing R] [DecidableEq σ]
    (i₀ i : σ) (u : IrregularExpLoc R σ i₀) :
    (D R i • u).val = irregularExpConn R σ i₀ i u.val := by
  change ((toIrregularExpLocEndAlgHom R σ i₀ (D R i)) u).val = _
  simp only [toIrregularExpLocEndAlgHom, AlgHom.comp_apply, lift_D, LinearEquiv.symm_conjAlgEquiv]
  rfl
private lemma mk'_xPow_cancel {R σ : Type*} [CommRing R] (i₀ : σ) (g : MvPolynomial σ R) (m d : ℕ) :
    IsLocalization.mk' (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R))
    (MvPolynomial.X i₀ ^ d * g) (xPowSubmonoidElem R σ i₀ (m + d)) = IsLocalization.mk'
    (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R)) g (xPowSubmonoidElem R σ i₀ m) := by
  let smd := xPowSubmonoidElem R σ i₀ (m + d); let sm := xPowSubmonoidElem R σ i₀ m
  apply (IsLocalization.map_units _ smd).mul_right_inj.mp
  change algebraMap _ _ (MvPolynomial.X i₀ ^ (m + d)) * _ =
    algebraMap _ _ (MvPolynomial.X i₀ ^ (m + d)) * _
  rw [IsLocalization.mk'_spec' _ _ smd, map_mul, pow_add, map_mul,
    mul_comm (algebraMap _ _ (MvPolynomial.X i₀ ^ m)), mul_assoc, IsLocalization.mk'_spec' _ _ sm]
private lemma irregularExpConn_self_mk' {R σ : Type*} [CommRing R] [DecidableEq σ] (i₀ : σ)
    (g : MvPolynomial σ R) (m : ℕ) : irregularExpConn R σ i₀ i₀ (IsLocalization.mk'
    (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R)) g (xPowSubmonoidElem R σ i₀ m)) =
    IsLocalization.mk' (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R))
    (MvPolynomial.X i₀ ^ 2 * MvPolynomial.pderiv i₀ g - m • (MvPolynomial.X i₀ * g) - g)
    (xPowSubmonoidElem R σ i₀ (m + 2)) := by
  let xi₀ : MvPolynomial σ R := MvPolynomial.X i₀
  let sm2 := xPowSubmonoidElem R σ i₀ (m + 2); let sm1 := xPowSubmonoidElem R σ i₀ (m + 1)
  let sm := xPowSubmonoidElem R σ i₀ m; let s2 := xPowSubmonoidElem R σ i₀ 2
  simp only [irregularExpConn, ↓reduceIte, LinearMap.sub_apply, LinearMap.mulLeft_apply]
  change locPderiv R xi₀ i₀ (IsLocalization.mk' _ g sm) - IsLocalization.mk' _ 1 s2 *
    IsLocalization.mk' _ g sm = _
  rw [locPderiv_mk'_pow R xi₀ i₀ g m, MvPolynomial.pderiv_X_self, mul_one]
  apply (IsLocalization.map_units (Localization.Away xi₀) sm2).mul_right_inj.mp
  change algebraMap _ _ (xi₀ ^ (m + 2)) * _ = algebraMap _ _ (xi₀ ^ (m + 2)) * _
  rw [IsLocalization.mk'_spec' _ _ sm2, mul_sub]
  have hA : algebraMap (MvPolynomial σ R) (Localization.Away xi₀) (xi₀ ^ (m + 2)) *
      IsLocalization.mk' _ (xi₀ * MvPolynomial.pderiv i₀ g - m • g) sm1 =
      algebraMap _ _ (xi₀ ^ 2 * MvPolynomial.pderiv i₀ g - m • (xi₀ * g)) := by
    rw [show m + 2 = 1 + (m + 1) by omega, pow_add, pow_one, map_mul, mul_assoc,
      IsLocalization.mk'_spec' _ _ sm1, ← map_mul, mul_sub, ← mul_assoc, ← pow_two, mul_smul_comm]
  have hB : algebraMap (MvPolynomial σ R) (Localization.Away xi₀) (xi₀ ^ (m + 2)) *
      (IsLocalization.mk' _ 1 s2 * IsLocalization.mk' _ g sm) = algebraMap _ _ g := by
    rw [show m + 2 = 2 + m by omega, pow_add, map_mul]
    calc (algebraMap _ _ (xi₀ ^ 2) * algebraMap _ _ (xi₀ ^ m)) *
          (IsLocalization.mk' _ 1 s2 * IsLocalization.mk' _ g sm)
        = (algebraMap _ _ (xi₀ ^ 2) * IsLocalization.mk' _ 1 s2) *
          (algebraMap _ _ (xi₀ ^ m) * IsLocalization.mk' _ g sm) := by ring
      _ = algebraMap _ _ g := by
          rw [IsLocalization.mk'_spec' _ _ s2, IsLocalization.mk'_spec' _ _ sm, map_one, one_mul]
  rw [hA, hB, ← map_sub]
private noncomputable def irregPoleMap (K σ : Type*) [CommRing K] (i₀ : σ) (k : ℕ) :
    MvPolynomial σ K →ₗ[K] IrregularExpLoc K σ i₀ :=
  (IrregularExpLoc.valLinearEquiv K σ i₀).symm.toLinearMap.comp <|
    (LinearMap.mulRight K (IsLocalization.mk' _ 1 (xPowSubmonoidElem K σ i₀ (2 * k)))).comp
      (IsScalarTower.toAlgHom K (MvPolynomial σ K) _).toLinearMap
private lemma irregPoleMap_apply {K σ : Type*} [CommRing K] (i₀ : σ) (k : ℕ) (g : MvPolynomial σ K)
    : irregPoleMap K σ i₀ k g = ⟨IsLocalization.mk'
    (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ K)) g (xPowSubmonoidElem K σ i₀ (2 * k))⟩
    := by
  let L := Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ K)
  ext; change algebraMap (MvPolynomial σ K) L g *
    IsLocalization.mk' L 1 (xPowSubmonoidElem K σ i₀ (2 * k)) = _
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
private noncomputable def irregPoleFiltration (K σ : Type*) [CommRing K] (i₀ : σ) (k : ℕ) :
    Submodule K (IrregularExpLoc K σ i₀) := (MvPolynomial.restrictTotalDegree σ K (3 * k)).map
    (irregPoleMap K σ i₀ k)
private lemma choose_three_mul_le_pow (k n : ℕ) : (3 * k + n).choose n ≤ 3 ^ n * (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : (3 * k + n + 1).choose (n + 1) * (n + 1) =
        (3 * k + n + 1) * (3 * k + n).choose n := by
      simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq (3 * k + n) n).symm
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos n)
    calc (3 * k + n + 1).choose (n + 1) * (n + 1)
        = (3 * k + n + 1) * (3 * k + n).choose n := hrec
      _ ≤ (3 * (k + 1) * (n + 1)) * (3 ^ n * (k + 1) ^ n) := Nat.mul_le_mul (by nlinarith) ih
      _ = (3 ^ (n + 1) * (k + 1) ^ (n + 1)) * (n + 1) := by rw [pow_succ, pow_succ]; ring
/-- `IrregularExpLoc K σ i₀` is holonomic over `WeylAlgebra K σ`. -/
theorem isHolonomic_irregularExpLoc (K σ : Type*) [Field K] [Fintype σ] [DecidableEq σ] (i₀ : σ) :
    IsHolonomic K σ (IrregularExpLoc K σ i₀) := by
  let xi₀ : MvPolynomial σ K := MvPolynomial.X i₀
  have hXdeg : ∀ j : σ, (MvPolynomial.X j : MvPolynomial σ K).totalDegree ≤ 1 := fun j ↦
    (MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : K)).trans (by simp)
  have hbern : IsBernsteinFiltration K σ (irregPoleFiltration K σ i₀) := by
    have hstep : ∀ k : ℕ, irregPoleFiltration K σ i₀ k ≤ irregPoleFiltration K σ i₀ (k + 1) := by
      rintro k _ ⟨g, hg, rfl⟩
      have hg' : g.totalDegree ≤ 3 * k := (MvPolynomial.mem_restrictTotalDegree σ _ g).mp hg
      refine ⟨xi₀ ^ 2 * g, (MvPolynomial.mem_restrictTotalDegree σ _ _).mpr ?_, ?_⟩
      · exact (MvPolynomial.totalDegree_mul _ _).trans <|
          (add_le_add ((MvPolynomial.totalDegree_pow xi₀ 2).trans
            (Nat.mul_le_mul_left 2 (hXdeg i₀))) hg').trans (by omega)
      · rw [irregPoleMap_apply, irregPoleMap_apply]
        exact IrregularExpLoc.ext (mk'_xPow_cancel i₀ g (2 * k) 2)
    refine IsBernsteinFiltration.of_generators (monotone_nat_of_le_succ hstep) (fun j k u hu ↦ ?_)
      (fun j k u hu ↦ ?_)
    · rcases hu with ⟨g, hg, rfl⟩
      have hg' : g.totalDegree ≤ 3 * k := (MvPolynomial.mem_restrictTotalDegree σ _ g).mp hg
      refine ⟨xi₀ ^ 2 * (MvPolynomial.X j * g), (MvPolynomial.mem_restrictTotalDegree σ _ _).mpr ?_,
        ?_⟩
      · have hXg := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hXdeg j) hg')
        exact (MvPolynomial.totalDegree_mul _ _).trans <|
          (add_le_add ((MvPolynomial.totalDegree_pow xi₀ 2).trans
            (Nat.mul_le_mul_left 2 (hXdeg i₀))) hXg).trans (by omega)
      · rw [irregPoleMap_apply, irregPoleMap_apply]; ext
        rw [val_X_smul_irregularExpLoc, IsLocalization.mul_mk'_eq_mk'_of_mul]
        exact mk'_xPow_cancel i₀ (MvPolynomial.X j * g) (2 * k) 2
    · rcases hu with ⟨g, hg, rfl⟩
      have hg' : g.totalDegree ≤ 3 * k := (MvPolynomial.mem_restrictTotalDegree σ _ g).mp hg
      have hpg : (MvPolynomial.pderiv j g).totalDegree ≤ 3 * k :=
        (MvPolynomial.totalDegree_pderiv_le j g).trans (tsub_le_self.trans hg')
      by_cases hj : j = i₀
      · subst hj; refine ⟨xi₀ ^ 2 * MvPolynomial.pderiv j g - (2 * k) • (xi₀ * g) - g,
          (MvPolynomial.mem_restrictTotalDegree σ _ _).mpr ?_, ?_⟩
        · have h1 : (xi₀ ^ 2 * MvPolynomial.pderiv j g).totalDegree ≤ 3 * (k + 1) :=
            (MvPolynomial.totalDegree_mul _ _).trans <|
              (add_le_add ((MvPolynomial.totalDegree_pow xi₀ 2).trans
                (Nat.mul_le_mul_left 2 (hXdeg j))) hpg).trans (by omega)
          have h2 : (-((2 * k) • (xi₀ * g))).totalDegree ≤ 3 * (k + 1) := by
            rw [MvPolynomial.totalDegree_neg]
            exact (MvPolynomial.totalDegree_smul_le (2 * k) _).trans <|
              (MvPolynomial.totalDegree_mul _ _).trans
                ((add_le_add (hXdeg j) hg').trans (by omega))
          have h3 : (-g).totalDegree ≤ 3 * (k + 1) := by rw [MvPolynomial.totalDegree_neg]; omega
          simpa [sub_eq_add_neg] using (MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)
        · rw [irregPoleMap_apply, irregPoleMap_apply]; ext
          rw [val_D_smul_irregularExpLoc, irregularExpConn_self_mk']; rfl
      · refine ⟨xi₀ * (xi₀ * MvPolynomial.pderiv j g),
          (MvPolynomial.mem_restrictTotalDegree σ _ _).mpr ?_, ?_⟩
        · have h1 := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hXdeg i₀) hpg)
          exact (MvPolynomial.totalDegree_mul _ _).trans
            ((add_le_add (hXdeg i₀) h1).trans (by omega))
        · rw [irregPoleMap_apply, irregPoleMap_apply]; ext; rw [val_D_smul_irregularExpLoc]
          change _ = irregularExpConn K σ i₀ j (IsLocalization.mk' _ g (xPowSubmonoidElem K σ i₀ (2
            * k)))
          simp only [irregularExpConn, hj, ↓reduceIte]
          change _ = locPderiv K xi₀ j (IsLocalization.mk' _ g (xPowSubmonoidElem K σ i₀ (2 * k)))
          rw [locPderiv_mk'_pow K xi₀ j g (2 * k), MvPolynomial.pderiv_X_of_ne (Ne.symm hj),
            mul_zero, smul_zero, sub_zero]
          have h1 := mk'_xPow_cancel i₀ (xi₀ * MvPolynomial.pderiv j g) (2 * k + 1) 1
          rw [pow_one] at h1; exact h1
  rw [isHolonomic_iff]; refine ⟨irregPoleFiltration K σ i₀,
    (isHolonomicFiltration_iff K σ (irregPoleFiltration K σ i₀)).mpr
      ⟨hbern, eq_top_iff.mpr fun u _ ↦ ?_, fun k ↦ Module.Finite.map _ _,
        3 ^ Fintype.card σ, 0, fun k _ ↦ ?_⟩⟩
  · obtain ⟨⟨g, y⟩, huy⟩ := IsLocalization.mk'_surjective (Submonoid.powers xi₀) u.val
    rcases y.2 with ⟨m, hm⟩; let k := max m g.totalDegree
    have hmk : m ≤ 2 * k := le_trans (le_max_left _ _) (Nat.le_mul_of_pos_left k two_pos)
    refine Submodule.mem_iSup_of_mem k ⟨xi₀ ^ (2 * k - m) * g, (MvPolynomial.mem_restrictTotalDegree
      σ _ _).mpr ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_mul _ _).trans <|
        (add_le_add ((MvPolynomial.totalDegree_pow xi₀ _).trans
          (Nat.mul_le_mul_left (2 * k - m) (hXdeg i₀)))
            (le_max_right m g.totalDegree)).trans (by omega)
    · rw [irregPoleMap_apply]; ext; have h1 := mk'_xPow_cancel i₀ g m (2 * k - m)
      have hsub : xPowSubmonoidElem K σ i₀ (m + (2 * k - m)) =
          xPowSubmonoidElem K σ i₀ (2 * k) := Subtype.ext (by rw [Nat.add_sub_of_le hmk])
      rw [hsub] at h1; rw [h1, ← huy]
      apply (IsLocalization.map_units (Localization.Away xi₀) y).mul_right_inj.mp
      have hs1 := IsLocalization.mk'_spec' (Localization.Away xi₀) g (xPowSubmonoidElem K σ i₀ m)
      have hs2 := IsLocalization.mk'_spec' (Localization.Away xi₀) g y
      change algebraMap _ _ (y : MvPolynomial σ K) * _ = _; rw [hs2, ← hm]; exact hs1
  · have hle := LinearMap.finrank_range_le
      ((irregPoleMap K σ i₀ k).comp (MvPolynomial.restrictTotalDegree σ K (3 * k)).subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype] at hle
    exact hle.trans (TauCeti.finrank_restrictTotalDegree σ K (3 * k) ▸ choose_three_mul_le_pow k
      (Fintype.card σ))
private noncomputable def irregEulerNum {R σ : Type*} [CommRing R] (i₀ : σ) : ℕ → MvPolynomial σ R
  | 0 => 1
  | d + 1 => MvPolynomial.X i₀ ^ 2 * MvPolynomial.pderiv i₀ (irregEulerNum i₀ d) -
      d • (MvPolynomial.X i₀ * irregEulerNum i₀ d) - irregEulerNum i₀ d
private lemma constantCoeff_irregEulerNum {R σ : Type*} [CommRing R] (i₀ : σ) (d : ℕ) :
    MvPolynomial.constantCoeff (irregEulerNum (R := R) i₀ d) = (-1 : R) ^ d := by
  induction d with | zero => simp [irregEulerNum] | succ d ih => simp [irregEulerNum, pow_succ, ih]
private lemma eulerOp_pow_smul_irregularExpLoc_one {R σ : Type*} [CommRing R] [DecidableEq σ]
    (i₀ : σ) (d : ℕ) : (eulerOp R i₀ ^ d) • (⟨1⟩ : IrregularExpLoc R σ i₀) = ⟨IsLocalization.mk'
    (Localization.Away (MvPolynomial.X i₀ : MvPolynomial σ R)) (irregEulerNum i₀ d)
    (xPowSubmonoidElem R σ i₀ d)⟩ := by
  let xi₀ : MvPolynomial σ R := MvPolynomial.X i₀; induction d with
  | zero =>
    ext; rw [pow_zero, one_smul, irregEulerNum]; let s0 := xPowSubmonoidElem R σ i₀ 0
    apply (IsLocalization.map_units (Localization.Away xi₀) s0).mul_right_inj.mp
    change algebraMap _ _ (s0 : MvPolynomial σ R) * 1 = algebraMap _ _ (s0 : MvPolynomial σ R) * _
    rw [IsLocalization.mk'_spec' _ 1 s0, show (s0 : MvPolynomial σ R) = 1 from pow_zero xi₀,
      map_one, mul_one]
  | succ d ih =>
    rw [pow_succ', mul_smul, ih]; ext
    rw [eulerOp_def, mul_smul, val_X_smul_irregularExpLoc, val_D_smul_irregularExpLoc,
      irregularExpConn_self_mk', IsLocalization.mul_mk'_eq_mk'_of_mul]
    have h1 := mk'_xPow_cancel (R := R) (σ := σ) i₀ (irregEulerNum i₀ (d + 1)) (d + 1) 1
    rw [pow_one] at h1; exact h1
/-- `IrregularExpLoc K σ i₀` is *not* Fuchsian along `{x_{i_0} = 0}` over any field `K`. -/
theorem not_isFuchsianAlong_irregularExpLoc (K σ : Type*) [Field K] [DecidableEq σ] (i₀ : σ) :
    ¬ IsFuchsianAlong K σ (IrregularExpLoc K σ i₀) i₀ := by
  rintro hF; obtain ⟨p, hp, hann⟩ := hF ⟨1⟩
  let d := p.natDegree; let xi₀ : MvPolynomial σ K := MvPolynomial.X i₀
  let sd := xPowSubmonoidElem K σ i₀ d; rw [Polynomial.aeval_eq_sum_range, Finset.sum_smul] at hann
  have hval := congrArg IrregularExpLoc.val hann
  rw [IrregularExpLoc.val_zero, IrregularExpLoc.val_sum] at hval
  have hsum : ∑ k ∈ Finset.range (d + 1),
      ((p.coeff k • eulerOp K i₀ ^ k) • (⟨1⟩ : IrregularExpLoc K σ i₀)).val =
      IsLocalization.mk' (Localization.Away xi₀)
        (∑ k ∈ Finset.range (d + 1), p.coeff k • (xi₀ ^ (d - k) * irregEulerNum i₀ k)) sd := by
    apply (IsLocalization.map_units (Localization.Away xi₀) sd).mul_right_inj.mp
    change algebraMap _ _ (xi₀ ^ d) * _ = algebraMap _ _ (xi₀ ^ d) * _
    rw [IsLocalization.mk'_spec' _ _ sd, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; have hdk : k + (d - k) = d := by omega
    rw [smul_assoc, IrregularExpLoc.val_smul, eulerOp_pow_smul_irregularExpLoc_one, mul_smul_comm,
      ← mk'_xPow_cancel i₀ (irregEulerNum i₀ k) k (d - k),
      show xPowSubmonoidElem K σ i₀ (k + (d - k)) = sd from
        Subtype.ext (by change xi₀ ^ (k + (d - k)) = xi₀ ^ d; rw [hdk]),
      IsLocalization.mk'_spec' _ _ sd, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (Localization.Away xi₀)]
    simp only [map_mul]; ring
  rw [hsum] at hval
  have hpoly : ∑ k ∈ Finset.range (d + 1),
      p.coeff k • (xi₀ ^ (d - k) * irregEulerNum i₀ k) = 0 := by
    apply IsLocalization.injective (Localization.Away xi₀)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero i₀)))
    have hspec := IsLocalization.mk'_spec' (Localization.Away xi₀)
      (∑ k ∈ Finset.range (d + 1), p.coeff k • (xi₀ ^ (d - k) * irregEulerNum i₀ k)) sd
    change algebraMap _ _ (xi₀ ^ d) * _ = _ at hspec
    rw [hval, mul_zero] at hspec; rw [map_zero]; exact hspec.symm
  have hcc := congrArg MvPolynomial.constantCoeff hpoly
  rw [map_zero, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      have hpos : d - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
      simp [xi₀, zero_pow hpos],
    zero_add, Nat.sub_self, pow_zero, one_mul, show p.coeff d = 1 from hp.leadingCoeff,
    one_smul, constantCoeff_irregEulerNum] at hcc
  exact pow_ne_zero d (neg_ne_zero.mpr one_ne_zero) hcc
/-- `IrregularExpLoc K σ i₀` is holonomic yet not coordinate regular holonomic. -/
theorem not_isRegularHolonomic_irregularExpLoc (K σ : Type*) [Field K] [Fintype σ] [DecidableEq σ]
    (i₀ : σ) : ¬ IsRegularHolonomic K σ (IrregularExpLoc K σ i₀) :=
  fun h ↦ not_isFuchsianAlong_irregularExpLoc K σ i₀ (h.2 i₀)
end RegularAndIrregular

/-! ### 2. Bounded Holonomic and Regular Holonomic Derived Categories -/
section BoundedDerived
universe w u
/-- Carrier wrapper equipping `N : ModuleCat (WeylAlgebra K σ)` with compatible `K`-module data. -/
@[ext] structure WeylModCarrier (K σ : Type u) [CommRing K]
    (N : ModuleCat.{u} (WeylAlgebra K σ)) where
  /-- Underlying element of `N`. -/ val : N
namespace WeylModCarrier
variable {K σ : Type u} [CommRing K] {N : ModuleCat.{u} (WeylAlgebra K σ)}
/-- Underlying bijection `WeylModCarrier K σ N ≃ N`. -/
def valEquiv : WeylModCarrier K σ N ≃ N := ⟨val, WeylModCarrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance : AddCommGroup (WeylModCarrier K σ N) := valEquiv.addCommGroup
instance : Module (WeylAlgebra K σ) (WeylModCarrier K σ N) :=
  valEquiv.addEquiv.module (WeylAlgebra K σ)
instance : Module K (WeylModCarrier K σ N) :=
  Module.compHom (WeylModCarrier K σ N) (algebraMap K (WeylAlgebra K σ))
instance : IsScalarTower K (WeylAlgebra K σ) (WeylModCarrier K σ N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
variable (K σ) in
/-- Linear equivalence `WeylModCarrier K σ (ModuleCat.of _ M) ≃ₗ M`. -/
def ofEquiv (M : Type u) [AddCommGroup M] [Module (WeylAlgebra K σ) M] :
    WeylModCarrier K σ (ModuleCat.of (WeylAlgebra K σ) M) ≃ₗ[WeylAlgebra K σ] M :=
  { toFun := fun x ↦ x.val, invFun := fun m ↦ ⟨m⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Functorial linear map on `WeylModCarrier` induced by a `ModuleCat` morphism. -/
def mapHom {N₁ N₂ : ModuleCat.{u} (WeylAlgebra K σ)} (f : N₁ ⟶ N₂) :
    WeylModCarrier K σ N₁ →ₗ[WeylAlgebra K σ] WeylModCarrier K σ N₂ :=
  { toFun := fun x ↦ ⟨f.hom x.val⟩, map_add' := fun _ _ ↦ WeylModCarrier.ext (f.hom.map_add _ _),
    map_smul' := fun w x ↦ WeylModCarrier.ext (f.hom.map_smul w x.val) }
end WeylModCarrier
section ModuleObjProps
variable (K σ : Type u) [Field K] [Fintype σ]
/-- Object property on `ModuleCat (WeylAlgebra K σ)` selecting holonomic left `D`-modules. -/
def isHolonomicModuleObj : ObjectProperty (ModuleCat.{u} (WeylAlgebra K σ)) :=
  fun N ↦ IsHolonomic K σ (WeylModCarrier K σ N)
/-- Object property on `ModuleCat (WeylAlgebra K σ)` selecting regular holonomic `D`-modules. -/
def isRegularHolonomicModuleObj : ObjectProperty (ModuleCat.{u} (WeylAlgebra K σ)) :=
  fun N ↦ isHolonomicModuleObj K σ N ∧ IsCoordinateRegularSingular K σ N
instance instIsClosedUnderIsomorphismsHolonomicModuleObj :
    (isHolonomicModuleObj K σ).IsClosedUnderIsomorphisms where
  of_iso e hX := hX.of_injective (ι := WeylModCarrier.mapHom e.inv) fun y₁ y₂ hy ↦
    WeylModCarrier.ext <| (ConcreteCategory.congr_hom e.inv_hom_id y₁.val).symm.trans <|
      (congrArg e.hom.hom (congrArg WeylModCarrier.val hy)).trans
        (ConcreteCategory.congr_hom e.inv_hom_id y₂.val)
instance instIsClosedUnderIsomorphismsRegularHolonomicModuleObj :
    (isRegularHolonomicModuleObj K σ).IsClosedUnderIsomorphisms where
  of_iso e hX := ⟨(isHolonomicModuleObj K σ).prop_of_iso e hX.1, fun i ↦ (hX.2 i).of_surjective
    e.hom.hom (fun y ↦ ⟨e.inv.hom y, ConcreteCategory.congr_hom e.inv_hom_id y⟩)⟩
variable {K σ} {M : Type u}
@[simp] theorem isHolonomicModuleObj_of_iff [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] :
    isHolonomicModuleObj K σ (ModuleCat.of (WeylAlgebra K σ) M) ↔ IsHolonomic K σ M :=
  ⟨fun h ↦ h.of_injective (WeylModCarrier.ofEquiv K σ M).symm.injective,
    fun h ↦ h.of_injective (WeylModCarrier.ofEquiv K σ M).injective⟩
@[simp] theorem isRegularHolonomicModuleObj_of_iff [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] :
    isRegularHolonomicModuleObj K σ (ModuleCat.of (WeylAlgebra K σ) M) ↔ IsRegularHolonomic K σ M :=
  by rw [isRegularHolonomicModuleObj, isHolonomicModuleObj_of_iff, isRegularHolonomic_iff]
theorem isRegularHolonomicModuleObj_of_isZero {N : ModuleCat.{u} (WeylAlgebra K σ)}
    (hN : IsZero N) : isRegularHolonomicModuleObj K σ N := by
  have _ : Subsingleton N := ⟨fun x y ↦ by simpa using ConcreteCategory.congr_hom (hN.eq_of_tgt
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (WeylAlgebra K σ) N x))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (WeylAlgebra K σ) N y))) 1⟩
  have _ : Subsingleton (WeylModCarrier K σ N) :=
    ⟨fun x y ↦ WeylModCarrier.ext (Subsingleton.elim x.val y.val)⟩
  exact ⟨(isHolonomic_mvPolynomial K σ).of_injective
    (ι := (0 : WeylModCarrier K σ N →ₗ[WeylAlgebra K σ] MvPolynomial σ K))
    (fun x y _ ↦ Subsingleton.elim x y), fun _ _ ↦ ⟨1, Polynomial.monic_one, Subsingleton.elim _ _⟩⟩
theorem isHolonomicModuleObj_of_isZero {N : ModuleCat.{u} (WeylAlgebra K σ)} (hN : IsZero N) :
    isHolonomicModuleObj K σ N := (isRegularHolonomicModuleObj_of_isZero hN).1
/-- Exact middle-term closure of `isHolonomicModuleObj` in characteristic zero. -/
theorem isHolonomicModuleObj_of_exact [CharZero K]
    {S : ShortComplex (ModuleCat.{u} (WeylAlgebra K σ))} (hS : S.Exact)
    (h₁ : isHolonomicModuleObj K σ S.X₁) (h₃ : isHolonomicModuleObj K σ S.X₃) :
    isHolonomicModuleObj K σ S.X₂ := by
  let f' := WeylModCarrier.mapHom S.f; let g' := WeylModCarrier.mapHom S.g
  have hker_orig := S.moduleCat_exact_iff_range_eq_ker.mp hS
  have hker : LinearMap.ker g' = LinearMap.range f' := by
    ext x; refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hx' : x.val ∈ LinearMap.ker S.g.hom := congrArg WeylModCarrier.val hx
      rw [← hker_orig] at hx'; rcases hx' with ⟨y, hy⟩; exact ⟨⟨y⟩, WeylModCarrier.ext hy⟩
    · subst hy; have hy' : S.f.hom y.val ∈ LinearMap.ker S.g.hom := hker_orig ▸ ⟨y.val, rfl⟩
      exact WeylModCarrier.ext hy'
  have hquot : IsHolonomic K σ (WeylModCarrier K σ S.X₂ ⧸ LinearMap.range f') := hker ▸
    h₃.of_injective (ι := (LinearMap.ker g').liftQ g' le_rfl)
      (LinearMap.ker_eq_bot.mp ((LinearMap.ker g').ker_liftQ_eq_bot' g' rfl))
  exact (isHolonomic_iff_of_shortExact (ι := (LinearMap.range f').subtype)
    (π := (LinearMap.range f').mkQ) (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype]))).mpr
    ⟨h₁.of_surjective f'.surjective_rangeRestrict, hquot⟩
end ModuleObjProps
section DerivedDefs
variable (K σ : Type u) [Field K] [Fintype σ]
  [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra K σ))]
/-- Object property on `DerivedCategory.Bounded` selecting holonomic cohomology. -/
def isHolonomicDerivedObj : ObjectProperty (DerivedCategory.Bounded (ModuleCat.{u}
    (WeylAlgebra K σ))) := fun X ↦ ∀ n : ℤ, isHolonomicModuleObj K σ
      ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Bounded.ι.obj X))
/-- The bounded holonomic derived category `D^b_h(D_{𝔸^σ_K})`. -/
abbrev BoundedHolonomicDerived := (isHolonomicDerivedObj K σ).FullSubcategory
/-- Object property on `DerivedCategory.Bounded` selecting regular holonomic cohomology. -/
def isRegularHolonomicDerivedObj : ObjectProperty (DerivedCategory.Bounded (ModuleCat.{u}
    (WeylAlgebra K σ))) := fun X ↦ ∀ n : ℤ, isRegularHolonomicModuleObj K σ
      ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Bounded.ι.obj X))
/-- The bounded regular holonomic derived category `D^b_{rh}(D_{𝔸^σ_K})`. -/
abbrev BoundedRegularHolonomicDerived := (isRegularHolonomicDerivedObj K σ).FullSubcategory
/-- Inclusion functor `D^b_{rh}(D_{𝔸^σ_K}) ⥤ D^b_h(D_{𝔸^σ_K})`. -/
noncomputable def regularToHolonomicDerivedFunctor : BoundedRegularHolonomicDerived K σ ⥤
    BoundedHolonomicDerived K σ := ObjectProperty.ιOfLE fun _ hX n ↦ (hX n).1
instance instIsClosedUnderIsomorphismsHolonomicDerivedObj :
    (isHolonomicDerivedObj K σ).IsClosedUnderIsomorphisms where
  of_iso e hX n := (isHolonomicModuleObj K σ).prop_of_iso
    ((DerivedCategory.Bounded.ι ⋙ DerivedCategory.homologyFunctor _ n).mapIso e) (hX n)
end DerivedDefs
section DerivedClosure
variable {K σ M : Type u} [Field K] [Fintype σ]
  [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra K σ))]
/-- Every coordinate regular holonomic module placed in degree `d` belongs to `D^b_{rh}(D_X)`. -/
theorem isRegularHolonomicDerivedObj_singleFunctor [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (hM : IsRegularHolonomic K σ M) (d : ℤ) : isRegularHolonomicDerivedObj K σ
    ((TauCeti.DerivedCategory.Bounded.singleFunctor _ d).obj (ModuleCat.of (WeylAlgebra K σ) M)) :=
    fun n ↦ by
  let A := ModuleCat.{u} (WeylAlgebra K σ); let N : A := ModuleCat.of (WeylAlgebra K σ) M
  change isRegularHolonomicModuleObj K σ ((DerivedCategory.homologyFunctor A n).obj
    ((DerivedCategory.singleFunctor A d).obj N))
  by_cases hnd : n = d
  · subst hnd; exact (isRegularHolonomicModuleObj K σ).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso A n).symm.app N)
      (isRegularHolonomicModuleObj_of_iff.mpr hM)
  · exact isRegularHolonomicModuleObj_of_isZero ((HomologicalComplex.isZero_single_obj_homology
      (ComplexShape.up ℤ) d N n hnd).of_iso ((DerivedCategory.homologyFunctorFactors A n).app _))
/-- Every holonomic module placed in degree `d` belongs to `D^b_h(D_X)`. -/
theorem isHolonomicDerivedObj_singleFunctor [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M)
    (d : ℤ) : isHolonomicDerivedObj K σ
    ((TauCeti.DerivedCategory.Bounded.singleFunctor _ d).obj (ModuleCat.of (WeylAlgebra K σ) M)) :=
    fun n ↦ by
  let A := ModuleCat.{u} (WeylAlgebra K σ); let N : A := ModuleCat.of (WeylAlgebra K σ) M
  change isHolonomicModuleObj K σ ((DerivedCategory.homologyFunctor A n).obj
    ((DerivedCategory.singleFunctor A d).obj N))
  by_cases hnd : n = d
  · subst hnd; exact (isHolonomicModuleObj K σ).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso A n).symm.app N)
      (isHolonomicModuleObj_of_iff.mpr hM)
  · exact isHolonomicModuleObj_of_isZero ((HomologicalComplex.isZero_single_obj_homology
      (ComplexShape.up ℤ) d N n hnd).of_iso ((DerivedCategory.homologyFunctorFactors A n).app _))
/-- Shift closure of `isHolonomicDerivedObj` in `D^b(D_X)`. -/
theorem isHolonomicDerivedObj_shift {X : DerivedCategory.Bounded (ModuleCat.{u} (WeylAlgebra K σ))}
    (hX : isHolonomicDerivedObj K σ X) (m : ℤ) : isHolonomicDerivedObj K σ (X⟦m⟧) := fun n ↦ by
  let A := ModuleCat.{u} (WeylAlgebra K σ)
  exact (isHolonomicModuleObj K σ).prop_of_iso (((DerivedCategory.homologyFunctor A n).mapIso
    ((DerivedCategory.Bounded.ι.commShiftIso m).app X) ≪≫
    ((DerivedCategory.homologyFunctor A 0).shiftIso m n (n + m) (by lia)).app
      (DerivedCategory.Bounded.ι.obj X)).symm) (hX (n + m))
/-- Distinguished-triangle closure (middle term `obj₂`) for `isHolonomicDerivedObj`. -/
theorem isHolonomicDerivedObj_of_distTriang_obj₂ [CharZero K]
    {T : Triangle (DerivedCategory.Bounded (ModuleCat.{u} (WeylAlgebra K σ)))}
    (hT : T ∈ distTriang _) (h₁ : isHolonomicDerivedObj K σ T.obj₁)
    (h₃ : isHolonomicDerivedObj K σ T.obj₃) : isHolonomicDerivedObj K σ T.obj₂ := fun n ↦
  isHolonomicModuleObj_of_exact
    (DerivedCategory.HomologySequence.exact₂ _ (DerivedCategory.Bounded.ι.map_distinguished T hT) n)
    (h₁ n) (h₃ n)
/-- Distinguished-triangle closure (cone term `obj₃`) for `isHolonomicDerivedObj`. -/
theorem isHolonomicDerivedObj_of_distTriang_obj₃ [CharZero K]
    {T : Triangle (DerivedCategory.Bounded (ModuleCat.{u} (WeylAlgebra K σ)))}
    (hT : T ∈ distTriang _) (h₁ : isHolonomicDerivedObj K σ T.obj₁)
    (h₂ : isHolonomicDerivedObj K σ T.obj₂) : isHolonomicDerivedObj K σ T.obj₃ :=
  isHolonomicDerivedObj_of_distTriang_obj₂ (rot_of_distTriang _ hT) h₂
    (isHolonomicDerivedObj_shift h₁ 1)
/-- Distinguished-triangle closure (first term `obj₁`) for `isHolonomicDerivedObj`. -/
theorem isHolonomicDerivedObj_of_distTriang_obj₁ [CharZero K]
    {T : Triangle (DerivedCategory.Bounded (ModuleCat.{u} (WeylAlgebra K σ)))}
    (hT : T ∈ distTriang _) (h₂ : isHolonomicDerivedObj K σ T.obj₂)
    (h₃ : isHolonomicDerivedObj K σ T.obj₃) : isHolonomicDerivedObj K σ T.obj₁ :=
  isHolonomicDerivedObj_of_distTriang_obj₂ (inv_rot_of_distTriang _ hT)
    (isHolonomicDerivedObj_shift h₃ (-1)) h₂
end DerivedClosure
end BoundedDerived

/-! ### 3. Constructive Kashiwara Equivalence for Closed Coordinate Hyperplanes -/
section KashiwaraEquivalence
theorem weyl_smul_comm_scalar {R σ N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Module (WeylAlgebra R σ) N] [IsScalarTower R (WeylAlgebra R σ) N] (w : WeylAlgebra R σ) (r : R)
    (n : N) : w • (r • n) = r • (w • n) := by
  rw [← IsScalarTower.algebraMap_smul (WeylAlgebra R σ) r n, ← IsScalarTower.algebraMap_smul
    (WeylAlgebra R σ) r (w • n), ← mul_smul, ← mul_smul, Algebra.commutes]
/-- Canonical `R`-algebra embedding `WeylAlgebra R α →ₐ[R] WeylAlgebra R (α ⊕ Unit)`. -/
def inlAlgHom (R α : Type*) [CommRing R] : WeylAlgebra R α →ₐ[R] WeylAlgebra R (α ⊕ Unit) := lift R
    ⟨(fun i ↦ X R (Sum.inl i), fun i ↦ D R (Sum.inl i)),
    ⟨fun _ _ ↦ X_mul_X _ _, fun _ _ ↦ D_mul_D _ _,
      fun _ _ hij ↦ D_mul_X_of_ne (fun h ↦ hij (Sum.inl.inj h)),
      fun i ↦ D_mul_X_self (Sum.inl i)⟩⟩
@[simp, grind =] theorem inlAlgHom_X (R α : Type*) [CommRing R] (i : α) : inlAlgHom R α (X R i) = X
    R (Sum.inl i) := lift_X _ i
@[simp, grind =] theorem inlAlgHom_D (R α : Type*) [CommRing R] (i : α) : inlAlgHom R α (D R i) = D
    R (Sum.inl i) := lift_D _ i
/-- `M` is *supported on `{t = 0}`* if every element is killed by a power of `t`. -/
def IsSupportedOnHyperplane (R α M : Type*) [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] : Prop := ∀ m : M, ∃ k : ℕ,
    (X R (Sum.inr () : α ⊕ Unit) ^ k) • m = 0
@[simp, grind =] theorem isSupportedOnHyperplane_iff {R α M : Type*} [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] : IsSupportedOnHyperplane R α M ↔ ∀ m : M, ∃ k : ℕ,
    (X R (Sum.inr () : α ⊕ Unit) ^ k) • m = 0 := Iff.rfl
/-- Conormal zero-section space `i^! M = { m ∈ M | t • m = 0 }` as a `WeylAlgebra R α`-module. -/
@[ext] structure HyperplaneZeroSection (R α M : Type*) [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] where
  /-- Underlying element of `M`. -/ val : M
  /-- Proof that `t • val = 0`. -/ property : X R (Sum.inr () : α ⊕ Unit) • val = 0
namespace HyperplaneZeroSection
variable {R α M : Type*} [CommRing R] [AddCommGroup M] [Module (WeylAlgebra R (α ⊕ Unit)) M]
instance : Zero (HyperplaneZeroSection R α M) := ⟨⟨0, smul_zero _⟩⟩
instance : Add (HyperplaneZeroSection R α M) := ⟨fun u v ↦ ⟨u.val + v.val, by
  rw [smul_add, u.property, v.property, add_zero]⟩⟩
instance : Neg (HyperplaneZeroSection R α M) :=
  ⟨fun u ↦ ⟨-u.val, by rw [smul_neg, u.property, neg_zero]⟩⟩
instance : Sub (HyperplaneZeroSection R α M) := ⟨fun u v ↦ ⟨u.val - v.val, by
  rw [smul_sub, u.property, v.property, sub_zero]⟩⟩
instance : SMul ℕ (HyperplaneZeroSection R α M) :=
  ⟨fun n u ↦ ⟨n • u.val, by rw [smul_comm, u.property, smul_zero]⟩⟩
instance : SMul ℤ (HyperplaneZeroSection R α M) :=
  ⟨fun n u ↦ ⟨n • u.val, by rw [smul_comm, u.property, smul_zero]⟩⟩
theorem commute_inlAlgHom_X_inr (w : WeylAlgebra R α) : Commute (inlAlgHom R α w)
    (X R (Sum.inr () : α ⊕ Unit)) := by
  induction w using WeylAlgebra.induction_on with
  | halg r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
  | hX i => rw [inlAlgHom_X]; exact X_mul_X _ _
  | hD i => rw [inlAlgHom_D]; exact D_mul_X_of_ne (by simp)
  | hadd _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂
  | hmul _ _ ih₁ ih₂ => rw [map_mul]; exact ih₁.mul_left ih₂
instance : SMul (WeylAlgebra R α) (HyperplaneZeroSection R α M) := ⟨fun w u ↦ ⟨inlAlgHom R α w •
  u.val, by rw [← mul_smul, ← (commute_inlAlgHom_X_inr w).eq, mul_smul, u.property, smul_zero]⟩⟩
@[simp, grind =] theorem val_weylSMul (w : WeylAlgebra R α) (u : HyperplaneZeroSection R α M) :
    (w • u).val = inlAlgHom R α w • u.val := rfl
instance : AddCommGroup (HyperplaneZeroSection R α M) := Function.Injective.addCommGroup val
    (fun _ _ h ↦ HyperplaneZeroSection.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module (WeylAlgebra R α) (HyperplaneZeroSection R α M) where
  one_smul _ := HyperplaneZeroSection.ext (by rw [val_weylSMul, map_one, one_smul])
  mul_smul _ _ _ := HyperplaneZeroSection.ext (by rw [val_weylSMul, map_mul, mul_smul]; rfl)
  smul_zero _ := HyperplaneZeroSection.ext (smul_zero _)
  smul_add _ _ _ := HyperplaneZeroSection.ext (smul_add _ _ _)
  add_smul _ _ _ := HyperplaneZeroSection.ext (by rw [val_weylSMul, map_add, add_smul]; rfl)
  zero_smul _ := HyperplaneZeroSection.ext (by rw [val_weylSMul, map_zero, zero_smul]; rfl)
instance : Module R (HyperplaneZeroSection R α M) :=
  Module.compHom _ (algebraMap R (WeylAlgebra R α))
instance : IsScalarTower R (WeylAlgebra R α) (HyperplaneZeroSection R α M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
end HyperplaneZeroSection
/-- Kashiwara direct-image `D`-module `i_+ N = R[∂_t] ⊗_R N` along `{t = 0} ↪ 𝔸^{α ⊕ 1}`. -/
@[ext] structure KashiwaraPushforward (R α N : Type*) [CommRing R] [AddCommGroup N] where
  /-- Underlying finitely supported normal-jet coefficients in `ℕ →₀ N`. -/ val : ℕ →₀ N
namespace KashiwaraPushforward
section AddGroup
variable {R α N : Type*} [CommRing R] [AddCommGroup N]
/-- Underlying bijection with `ℕ →₀ N`. -/
def valEquiv : KashiwaraPushforward R α N ≃ (ℕ →₀ N) := ⟨val, KashiwaraPushforward.mk, fun _ ↦ rfl,
    fun _ ↦ rfl⟩
noncomputable instance : AddCommGroup (KashiwaraPushforward R α N) := valEquiv.addCommGroup
noncomputable instance [Module R N] : Module R (KashiwaraPushforward R α N) :=
    valEquiv.addEquiv.module R
@[simp] theorem val_zero : (0 : KashiwaraPushforward R α N).val = 0 := rfl
@[simp] theorem val_add (u v : KashiwaraPushforward R α N) : (u + v).val = u.val + v.val := rfl
@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → KashiwaraPushforward R α N) :
    (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val := by
  classical induction s using Finset.cons_induction <;> simp [*]
theorem finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ N) (m : ℕ) : (∑ a ∈ s, f a) m = ∑
    a ∈ s, f a m := by
  classical induction s using Finset.cons_induction <;> simp [*]
theorem eq_sum_single (u : KashiwaraPushforward R α N) : u = ∑ k ∈ u.val.support, ⟨Finsupp.single k
    (u.val k)⟩ := by
  apply KashiwaraPushforward.ext; ext m; rw [val_sum, finsupp_sum_apply]
  by_cases hm : m ∈ u.val.support <;> simp [hm, Finsupp.single_apply, Finsupp.notMem_support_iff.mp]
variable (R α N) in
/-- `R`-linear equivalence with `ℕ →₀ N`. -/
noncomputable def valLinearEquiv [Module R N] : KashiwaraPushforward R α N ≃ₗ[R] (ℕ →₀ N) :=
  { toFun := val, invFun := KashiwaraPushforward.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end AddGroup
section WeylAction
variable (R α N : Type*) [CommRing R] [AddCommGroup N] [Module R N] [Module (WeylAlgebra R α) N]
  [IsScalarTower R (WeylAlgebra R α) N]
/-- Coordinate endomorphisms defining the `WeylAlgebra R (α ⊕ Unit)` action on `ℕ →₀ N`. -/
noncomputable def pushX : (α ⊕ Unit) → Module.End R (ℕ →₀ N)
  | Sum.inl i => Finsupp.mapRange.linearMap
      { toFun := fun n ↦ X R i • n, map_add' := smul_add _,
        map_smul' := fun r n ↦ weyl_smul_comm_scalar (X R i) r n }
  | Sum.inr () => Finsupp.lsum R fun k ↦
      match k with | 0 => 0 | k + 1 => -(k + 1 : R) • Finsupp.lsingle k
/-- Differential endomorphisms defining the `WeylAlgebra R (α ⊕ Unit)` action on `ℕ →₀ N`. -/
noncomputable def pushD : (α ⊕ Unit) → Module.End R (ℕ →₀ N)
  | Sum.inl i => Finsupp.mapRange.linearMap
      { toFun := fun n ↦ D R i • n, map_add' := smul_add _,
        map_smul' := fun r n ↦ weyl_smul_comm_scalar (D R i) r n }
  | Sum.inr () => Finsupp.lsum R fun k ↦ Finsupp.lsingle (k + 1)
theorem isWeylPair_push : IsWeylPair (pushX R α N) (pushD R α N) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · apply Finsupp.lhom_ext; intro k n
    change pushX R α N i (pushX R α N j (Finsupp.single k n)) = pushX R α N j (pushX R α N i
      (Finsupp.single k n))
    rcases i with i | ⟨⟨⟩⟩ <;> rcases j with j | ⟨⟨⟩⟩
    · simp [pushX, ← mul_smul, X_mul_X]
    · rcases k with _ | k <;> simp [pushX, Finsupp.smul_single, weyl_smul_comm_scalar]
    · rcases k with _ | k <;> simp [pushX, Finsupp.smul_single, weyl_smul_comm_scalar]
    · rcases k with _ | _ | k <;> simp [pushX]
  · apply Finsupp.lhom_ext; intro k n
    change pushD R α N i (pushD R α N j (Finsupp.single k n)) = pushD R α N j (pushD R α N i
      (Finsupp.single k n))
    rcases i with i | ⟨⟨⟩⟩ <;> rcases j with j | ⟨⟨⟩⟩ <;> simp [pushD, ← mul_smul, D_mul_D]
  · apply Finsupp.lhom_ext; intro k n
    change pushD R α N i (pushX R α N j (Finsupp.single k n)) = pushX R α N j (pushD R α N i
      (Finsupp.single k n))
    rcases i with i | ⟨⟨⟩⟩ <;> rcases j with j | ⟨⟨⟩⟩
    · simp [pushD, pushX, ← mul_smul, D_mul_X_of_ne (fun h ↦ hij (congrArg Sum.inl h))]
    · rcases k with _ | k <;> simp [pushD, pushX, Finsupp.smul_single, weyl_smul_comm_scalar]
    · simp [pushD, pushX]
    · exact False.elim (hij rfl)
  · apply Finsupp.lhom_ext; intro k n
    change pushD R α N i (pushX R α N i (Finsupp.single k n)) = pushX R α N i (pushD R α N i
      (Finsupp.single k n)) + Finsupp.single k n
    rcases i with i | ⟨⟨⟩⟩
    · simp only [pushD, pushX, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        LinearMap.coe_mk, AddHom.coe_mk, ← Finsupp.single_add]; congr 1
      rw [← mul_smul, ← mul_smul, D_mul_X_self, add_smul, one_smul]
    · rcases k with _ | k; · simp [pushD, pushX]
      · simp only [pushD, pushX, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply,
          map_smul, Finsupp.smul_single, ← Finsupp.single_add]; congr 1
        have h : -((k : R) + 1) = -(((k + 1 : ℕ) : R) + 1) + 1 := by push_cast; ring
        rw [h, add_smul, one_smul]
/-- Canonical `R`-algebra action of `WeylAlgebra R (α ⊕ Unit)` on `KashiwaraPushforward R α N`. -/
noncomputable def toEndAlgHom : WeylAlgebra R (α ⊕ Unit) →ₐ[R] Module.End R
    (KashiwaraPushforward R α N) := ((valLinearEquiv R α N).conjAlgEquiv R).symm.toAlgHom.comp <|
    lift R ⟨(pushX R α N, pushD R α N), isWeylPair_push R α N⟩
noncomputable instance instModuleWeylAlgebra : Module (WeylAlgebra R (α ⊕ Unit))
    (KashiwaraPushforward R α N) := Module.compHom _ (toEndAlgHom R α N).toRingHom
instance instIsScalarTower :
    IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) (KashiwaraPushforward R α N) :=
  IsScalarTower.of_algebraMap_smul fun r u ↦ by
    change (toEndAlgHom R α N (algebraMap R _ r)) u = r • u; rw [AlgHom.commutes]; rfl
theorem val_X_smul (j : α ⊕ Unit) (u : KashiwaraPushforward R α N) :
    (X R j • u).val = pushX R α N j u.val := by
  change ((toEndAlgHom R α N (X R j)) u).val = _; simp only [toEndAlgHom, AlgHom.comp_apply,
    lift_X, LinearEquiv.symm_conjAlgEquiv]; rfl
theorem val_D_smul (j : α ⊕ Unit) (u : KashiwaraPushforward R α N) :
    (D R j • u).val = pushD R α N j u.val := by
  change ((toEndAlgHom R α N (D R j)) u).val = _; simp only [toEndAlgHom, AlgHom.comp_apply,
    lift_D, LinearEquiv.symm_conjAlgEquiv]; rfl
theorem val_X_inr_smul_single_zero (n : N) :
    (X R (Sum.inr () : α ⊕ Unit) • (⟨Finsupp.single 0 n⟩ : KashiwaraPushforward R α N)).val = 0 :=
  by rw [val_X_smul]; simp [pushX]
@[simp] theorem X_inr_smul_single_zero (n : N) :
    X R (Sum.inr () : α ⊕ Unit) • (⟨Finsupp.single 0 n⟩ : KashiwaraPushforward R α N) = 0 :=
  KashiwaraPushforward.ext (val_X_inr_smul_single_zero R α N n)
theorem val_X_inr_smul_single_succ (k : ℕ) (n : N) : (X R (Sum.inr () : α ⊕ Unit) •
    (⟨Finsupp.single (k + 1) n⟩ : KashiwaraPushforward R α N)).val = Finsupp.single k
    (-(k + 1 : R) • n) := by rw [val_X_smul]; simp [pushX, Finsupp.smul_single]
@[simp] theorem X_inr_smul_single_succ (k : ℕ) (n : N) : X R (Sum.inr () : α ⊕ Unit) •
    (⟨Finsupp.single (k + 1) n⟩ : KashiwaraPushforward R α N) = ⟨Finsupp.single k
      (-(k + 1 : R) • n)⟩ := KashiwaraPushforward.ext (val_X_inr_smul_single_succ R α N k n)
@[simp] theorem D_inr_smul_single (k : ℕ) (n : N) :
    D R (Sum.inr () : α ⊕ Unit) • (⟨Finsupp.single k n⟩ : KashiwaraPushforward R α N) =
    ⟨Finsupp.single (k + 1) n⟩ := KashiwaraPushforward.ext (by rw [val_D_smul]; simp [pushD])
theorem inlAlgHom_smul_single (w : WeylAlgebra R α) (k : ℕ) (n : N) :
    inlAlgHom R α w • (⟨Finsupp.single k n⟩ : KashiwaraPushforward R α N) =
    ⟨Finsupp.single k (w • n)⟩ := by
  induction w using WeylAlgebra.induction_on generalizing n with
  | halg r => apply KashiwaraPushforward.ext; rw [AlgHom.commutes,
      IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]; exact Finsupp.smul_single r k n
  | hX i => apply KashiwaraPushforward.ext; rw [inlAlgHom_X, val_X_smul]; simp [pushX]
  | hD i => apply KashiwaraPushforward.ext; rw [inlAlgHom_D, val_D_smul]; simp [pushD]
  | hadd _ _ ih₁ ih₂ => rw [map_add, add_smul, add_smul, ih₁ n, ih₂ n]; exact
      KashiwaraPushforward.ext (Finsupp.single_add _ _ _).symm
  | hmul w₁ w₂ ih₁ ih₂ => rw [map_mul, mul_smul, ih₂ n, ih₁ (w₂ • n), mul_smul]
theorem val_inlAlgHom_smul_single (w : WeylAlgebra R α) (k : ℕ) (n : N) :
    (inlAlgHom R α w • (⟨Finsupp.single k n⟩ : KashiwaraPushforward R α N)).val = Finsupp.single k
    (w • n) := congrArg val (inlAlgHom_smul_single R α N w k n)
end WeylAction
end KashiwaraPushforward
/-- `KashiwaraPushforward R α N` is supported on `{t = 0}` over every commutative ring `R`. -/
theorem isSupportedOnHyperplane_pushforward (R α N : Type*) [CommRing R] [AddCommGroup N]
    [Module R N] [Module (WeylAlgebra R α) N] [IsScalarTower R (WeylAlgebra R α) N] :
    IsSupportedOnHyperplane R α (KashiwaraPushforward R α N) := fun u ↦ by
  have hsingle : ∀ (k : ℕ) (n : N), (X R (Sum.inr () : α ⊕ Unit) ^ (k + 1)) •
      (⟨Finsupp.single k n⟩ : KashiwaraPushforward R α N) = 0 := fun k ↦ by
    induction k with
    | zero => intro n; rw [zero_add, pow_one, KashiwaraPushforward.X_inr_smul_single_zero]
    | succ k ih => intro n; rw [pow_succ, mul_smul, KashiwaraPushforward.X_inr_smul_single_succ, ih]
  let B := u.val.support.sup id + 1; refine ⟨B, ?_⟩
  rw [KashiwaraPushforward.eq_sum_single u, Finset.smul_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hle : k + 1 ≤ B := Nat.add_le_add_right (Finset.le_sup (f := id) hk) 1
  rw [show B = (B - (k + 1)) + (k + 1) by omega, pow_add, mul_smul, hsingle, smul_zero]
/-- **Kashiwara unit isomorphism**: in characteristic zero, `N ≃ₗ[WeylAlgebra K α] i^!(i_+ N)`. -/
noncomputable def kashiwaraUnitLinearEquiv (K α N : Type*) [Field K] [CharZero K] [AddCommGroup N]
    [Module K N] [Module (WeylAlgebra K α) N] [IsScalarTower K (WeylAlgebra K α) N] : N
    ≃ₗ[WeylAlgebra K α] HyperplaneZeroSection K α (KashiwaraPushforward K α N) where
  toFun n := ⟨⟨Finsupp.single 0 n⟩, KashiwaraPushforward.X_inr_smul_single_zero K α N n⟩
  invFun u := u.val.val 0; left_inv n := by simp
  right_inv u := by
    apply HyperplaneZeroSection.ext; apply KashiwaraPushforward.ext
    have hprop := congrArg KashiwaraPushforward.val u.property
    have hzero_succ : ∀ k : ℕ, u.val.val (k + 1) = 0 := fun k ↦ by
      have h1 : (X K (Sum.inr () : α ⊕ Unit) • u.val).val k =
          (-(k + 1 : K)) • u.val.val (k + 1) := by
        conv_lhs => rw [KashiwaraPushforward.eq_sum_single u.val]
        rw [Finset.smul_sum, KashiwaraPushforward.val_sum, KashiwaraPushforward.finsupp_sum_apply]
        have hterm : ∀ j : ℕ, (X K (Sum.inr () : α ⊕ Unit) •
            (⟨Finsupp.single j (u.val.val j)⟩ : KashiwaraPushforward K α N)).val k =
            if j = k + 1 then (-(k + 1 : K)) • u.val.val (k + 1) else 0 := by
          rintro (_ | j); · simp
          · rw [KashiwaraPushforward.val_X_inr_smul_single_succ, Finsupp.single_apply]
            split_ifs with h1' h2' <;> first | subst h1'; rfl | rfl | omega
        simp_rw [hterm]
        by_cases hmem : k + 1 ∈ u.val.val.support <;> simp [hmem, Finsupp.notMem_support_iff.mp]
      rw [hprop] at h1; exact (smul_eq_zero.mp h1.symm).resolve_left (neg_ne_zero.mpr
        (by exact_mod_cast Nat.succ_ne_zero k))
    ext (_ | m); · change (Finsupp.single 0 (u.val.val 0)) 0 = u.val.val 0; simp
    · change (Finsupp.single 0 (u.val.val 0)) (m + 1) = u.val.val (m + 1); simp [hzero_succ m]
  map_add' _ _ := HyperplaneZeroSection.ext (KashiwaraPushforward.ext (Finsupp.single_add _ _ _))
  map_smul' w n := HyperplaneZeroSection.ext <| KashiwaraPushforward.ext <| by rw [RingHom.id_apply,
    HyperplaneZeroSection.val_weylSMul, KashiwaraPushforward.val_inlAlgHom_smul_single]
section CounitHelpers
variable {R α M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module (WeylAlgebra R (α ⊕ Unit)) M] [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M]
theorem X_inr_smul_D_inr_pow {m : M} (hm : X R (Sum.inr () : α ⊕ Unit) • m = 0) :
    ∀ k : ℕ, X R (Sum.inr () : α ⊕ Unit) • ((D R (Sum.inr () : α ⊕ Unit) ^ k) • m) =
      match k with | 0 => 0 | k + 1 => -(k + 1 : R) • ((D R (Sum.inr () : α ⊕ Unit) ^ k) • m)
  | 0 => by rw [pow_zero, one_smul, hm]
  | k + 1 => by
    let t : WeylAlgebra R (α ⊕ Unit) := X R (Sum.inr ())
    let dt : WeylAlgebra R (α ⊕ Unit) := D R (Sum.inr ())
    have hcomm : t * dt = dt * t - 1 := by
      have h := D_mul_X_sub_X_mul_D_self (R := R) (Sum.inr () : α ⊕ Unit)
      calc t * dt = dt * t - (dt * t - t * dt) := by abel
        _ = dt * t - 1 := by rw [h]
    change t • ((dt ^ (k + 1)) • m) = -(k + 1 : R) • ((dt ^ k) • m)
    rw [pow_succ', ← mul_smul, ← mul_assoc, hcomm, sub_mul, one_mul, mul_assoc, sub_smul, mul_smul,
      mul_smul, X_inr_smul_D_inr_pow hm k]; rcases k with _ | k
    · rw [smul_zero, zero_sub, pow_zero, one_smul, Nat.cast_zero, zero_add, neg_one_smul]
    · rw [weyl_smul_comm_scalar dt, ← mul_smul dt, ← pow_succ',
        show -(((k + 1 : ℕ) : R) + 1) = -(k + 1 : R) - 1 by push_cast; ring, sub_smul, one_smul]
theorem X_inr_pow_smul_D_inr_pow {m : M} (hm : X R (Sum.inr () : α ⊕ Unit) • m = 0) (r k : ℕ) :
    (X R (Sum.inr () : α ⊕ Unit) ^ r) • ((D R (Sum.inr () : α ⊕ Unit) ^ k) • m) =
      if r = k then ((-1 : R) ^ r * (r.factorial : R)) • m
      else if r < k then ((-1 : R) ^ r * (Nat.descFactorial k r : R)) •
        ((D R (Sum.inr () : α ⊕ Unit) ^ (k - r)) • m) else 0 := by
  induction r generalizing k with
  | zero =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk.symm, Nat.pos_of_ne_zero hk]
  | succ r ih =>
    rw [pow_succ, mul_smul, X_inr_smul_D_inr_pow hm k]; rcases k with _ | k
    · simp [smul_zero]
    · rw [weyl_smul_comm_scalar, ih k]; split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
      · cases h1; simp only [smul_smul, Nat.factorial_succ]; congr 1; push_cast; ring
      · simp only [Nat.succ_sub_succ_eq_sub, smul_smul]
        congr 1; rw [Nat.succ_descFactorial_succ k r]; push_cast; ring
      · simp
end CounitHelpers
/-- Additive counit homomorphism `i_+(i^! M) →+ M` sending `m₀ ⊗ ∂_t^k δ ↦ ∂_t^k • m₀`. -/
noncomputable def counitAddHom (R α M : Type*) [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] :
    KashiwaraPushforward R α (HyperplaneZeroSection R α M) →+ M where
  toFun x := x.val.sum fun k m₀ ↦ (D R (Sum.inr () : α ⊕ Unit) ^ k) • m₀.val
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)
@[simp] theorem counitAddHom_single {R α M : Type*} [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] (k : ℕ) (m₀ : HyperplaneZeroSection R α M) :
    counitAddHom R α M ⟨Finsupp.single k m₀⟩ = (D R (Sum.inr () : α ⊕ Unit) ^ k) • m₀.val := by
  change (Finsupp.single k m₀).sum (fun n (u : HyperplaneZeroSection R α M) ↦
    (D R (Sum.inr () : α ⊕ Unit) ^ n) • u.val) = _; exact Finsupp.sum_single_index (smul_zero _)
/-- Canonical counit `WeylAlgebra R (α ⊕ Unit)`-linear map `i_+(i^! M) →ₗ M`. -/
noncomputable def kashiwaraCounitLinearMap (R α M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module (WeylAlgebra R (α ⊕ Unit)) M]
    [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M] : KashiwaraPushforward R α
    (HyperplaneZeroSection R α M) →ₗ[WeylAlgebra R (α ⊕ Unit)] M where
  toFun := counitAddHom R α M; map_add' := (counitAddHom R α M).map_add
  map_smul' w := by
    rw [RingHom.id_apply]; let g := counitAddHom R α M; change ∀ u, g (w • u) = w • g u
    induction w using WeylAlgebra.induction_on with
    | halg r =>
      intro u; rw [KashiwaraPushforward.eq_sum_single u, Finset.smul_sum, map_sum g, map_sum g,
        Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← (inlAlgHom R α).commutes r, KashiwaraPushforward.inlAlgHom_smul_single,
        counitAddHom_single, counitAddHom_single, HyperplaneZeroSection.val_weylSMul,
        AlgHom.commutes, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
        weyl_smul_comm_scalar]
    | hX j =>
      intro u; rw [KashiwaraPushforward.eq_sum_single u, Finset.smul_sum, map_sum g, map_sum g,
        Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rcases j with i | ⟨⟨⟩⟩
      · rw [← inlAlgHom_X, KashiwaraPushforward.inlAlgHom_smul_single, counitAddHom_single,
          counitAddHom_single, HyperplaneZeroSection.val_weylSMul, inlAlgHom_X, ← mul_smul,
          ← mul_smul, ((commute_D_X_of_ne (k := R) (i := (Sum.inr () : α ⊕ Unit))
            (j := Sum.inl i) (by simp)).pow_left k).eq]
      · rcases k with _ | k
        · rw [KashiwaraPushforward.X_inr_smul_single_zero, map_zero g, counitAddHom_single,
            pow_zero, one_smul, (u.val 0).property]
        · rw [KashiwaraPushforward.X_inr_smul_single_succ, counitAddHom_single, counitAddHom_single,
            X_inr_smul_D_inr_pow (u.val (k + 1)).property (k + 1)]
          change (D R (Sum.inr () : α ⊕ Unit) ^ k) • (algebraMap R (WeylAlgebra R α) (-(k + 1 : R))
            • u.val (k + 1)).val = _; rw [HyperplaneZeroSection.val_weylSMul, AlgHom.commutes,
            IsScalarTower.algebraMap_smul, weyl_smul_comm_scalar]
    | hD j =>
      intro u; rw [KashiwaraPushforward.eq_sum_single u, Finset.smul_sum, map_sum g, map_sum g,
        Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rcases j with i | ⟨⟨⟩⟩
      · rw [← inlAlgHom_D, KashiwaraPushforward.inlAlgHom_smul_single, counitAddHom_single,
          counitAddHom_single, HyperplaneZeroSection.val_weylSMul, inlAlgHom_D, ← mul_smul,
          ← mul_smul, ((commute_D (k := R) (Sum.inr () : α ⊕ Unit) (Sum.inl i)).pow_left k).eq]
      · rw [KashiwaraPushforward.D_inr_smul_single, counitAddHom_single, counitAddHom_single,
          pow_succ', mul_smul]
    | hadd _ _ ih₁ ih₂ => intro u; rw [add_smul, map_add g, add_smul, ih₁ u, ih₂ u]
    | hmul w₁ w₂ ih₁ ih₂ => intro u; rw [mul_smul, ih₁ (w₂ • u), ih₂ u, mul_smul]
@[simp] theorem kashiwaraCounitLinearMap_single {R α M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module (WeylAlgebra R (α ⊕ Unit)) M]
    [IsScalarTower R (WeylAlgebra R (α ⊕ Unit)) M] (k : ℕ) (m₀ : HyperplaneZeroSection R α M) :
    kashiwaraCounitLinearMap R α M ⟨Finsupp.single k m₀⟩ =
      (D R (Sum.inr () : α ⊕ Unit) ^ k) • m₀.val := counitAddHom_single k m₀
/-- **Kashiwara's Equivalence (counit)** in characteristic zero: `i_+(i^! M) ≃ₗ M`. -/
noncomputable def kashiwaraCounitLinearEquiv {K α M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K (α ⊕ Unit)) M]
    [IsScalarTower K (WeylAlgebra K (α ⊕ Unit)) M] (hM : IsSupportedOnHyperplane K α M) :
    KashiwaraPushforward K α (HyperplaneZeroSection K α M) ≃ₗ[WeylAlgebra K (α ⊕ Unit)] M := by
  refine LinearEquiv.ofBijective (kashiwaraCounitLinearMap K α M) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu; by_contra hu0
    have hne : u.val.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h ↦ hu0 (KashiwaraPushforward.ext h)
    let d := u.val.support.max' hne; have hd_mem := Finset.max'_mem u.val.support hne
    have hact := congrArg ((X K (Sum.inr () : α ⊕ Unit) ^ d) • ·) hu; rw [smul_zero] at hact
    change (X K (Sum.inr () : α ⊕ Unit) ^ d) • (u.val.sum fun k m₀ ↦
      (D K (Sum.inr () : α ⊕ Unit) ^ k) • m₀.val) = 0 at hact
    rw [Finsupp.sum, Finset.smul_sum, Finset.sum_eq_single d] at hact
    · rw [X_inr_pow_smul_D_inr_pow (u.val d).property d d] at hact; simp only [↓reduceIte] at hact
      have hc : (-1 : K) ^ d * (d.factorial : K) ≠ 0 := mul_ne_zero
        (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      exact (Finsupp.mem_support_iff.mp hd_mem)
        (HyperplaneZeroSection.ext ((smul_eq_zero.mp hact).resolve_left hc))
    · intro k hk hkd; have hle : k ≤ d := Finset.le_max' u.val.support k hk
      rw [X_inr_pow_smul_D_inr_pow (u.val k).property d k]; split_ifs <;> first | rfl | omega
    · exact fun hd_not ↦ False.elim (hd_not hd_mem)
  · suffices hord : ∀ r : ℕ, ∀ m : M, (X K (Sum.inr () : α ⊕ Unit) ^ r) • m = 0 →
        m ∈ LinearMap.range (kashiwaraCounitLinearMap K α M) by
      intro m; obtain ⟨r, hr⟩ := hM m; exact hord r m hr
    intro r; induction r with
    | zero => intro m hm; rw [pow_zero, one_smul] at hm; exact hm ▸ Submodule.zero_mem _
    | succ r ih =>
      intro m hm; let u0 : HyperplaneZeroSection K α M :=
        ⟨(X K (Sum.inr () : α ⊕ Unit) ^ r) • m, by rw [← mul_smul, ← pow_succ', hm]⟩
      let c : K := ((-1 : K) ^ r * (r.factorial : K))⁻¹
      let v : KashiwaraPushforward K α (HyperplaneZeroSection K α M) := c • ⟨Finsupp.single r u0⟩
      have hv_apply : kashiwaraCounitLinearMap K α M v =
          c • ((D K (Sum.inr () : α ⊕ Unit) ^ r) • u0.val) := by
        rw [show v = algebraMap K (WeylAlgebra K (α ⊕ Unit)) c • ⟨Finsupp.single r u0⟩ from
          (IsScalarTower.algebraMap_smul _ _ _).symm, LinearMap.map_smul,
          IsScalarTower.algebraMap_smul, kashiwaraCounitLinearMap_single]
      have hdiff : (X K (Sum.inr () : α ⊕ Unit) ^ r) •
          (m - kashiwaraCounitLinearMap K α M v) = 0 := by
        rw [smul_sub, hv_apply, weyl_smul_comm_scalar _ c,
          X_inr_pow_smul_D_inr_pow u0.property r r]; simp only [↓reduceIte, smul_smul]
        have hc : (-1 : K) ^ r * (r.factorial : K) ≠ 0 := mul_ne_zero (pow_ne_zero r
          (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
        rw [inv_mul_cancel₀ hc, one_smul, sub_self]
      simpa using Submodule.add_mem _ (ih _ hdiff) ⟨v, rfl⟩
/-- Formal derivative endomorphism on `CharPTruncatedPoly p = (ZMod p)[X]/(X^p)`. -/
noncomputable def charPHyperplaneDeriv (p : ℕ) [Fact p.Prime] :
    Module.End (ZMod p) (CharPTruncatedPoly p) :=
  Submodule.mapQ ((Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}).restrictScalars (ZMod p))
    ((Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}).restrictScalars (ZMod p)) Polynomial.derivative
    (fun f hf ↦ by
      have hf' : f ∈ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p} := hf
      change Polynomial.derivative f ∈ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}
      rw [Ideal.mem_span_singleton] at hf' ⊢; rcases hf' with ⟨g, rfl⟩
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, CharP.cast_eq_zero,
        Polynomial.C_0, zero_mul, zero_mul, zero_add]; exact dvd_mul_right _ _)
/-- `WeylAlgebra (ZMod p) (Empty ⊕ Unit)` representation on `CharPTruncatedPoly p`. -/
noncomputable def charPHyperplaneEndAlgHom (p : ℕ) [Fact p.Prime] :
    WeylAlgebra (ZMod p) (Empty ⊕ Unit) →ₐ[ZMod p] Module.End (ZMod p) (CharPTruncatedPoly p) :=
  let mulX := Algebra.lmul (ZMod p) (CharPTruncatedPoly p)
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}) Polynomial.X)
  lift (ZMod p) ⟨(fun _ ↦ mulX, fun _ ↦ charPHyperplaneDeriv p),
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ by
        rcases i with i | ⟨⟨⟩⟩; · exact i.elim
        rcases j with j | ⟨⟨⟩⟩; · exact j.elim
        exact False.elim (hij rfl), fun _ ↦ LinearMap.ext fun x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self]
        have hmul : ∀ g : (ZMod p)[X], mulX (Ideal.Quotient.mk _ g) =
            Ideal.Quotient.mk _ (Polynomial.X * g) := fun g ↦ (map_mul _ Polynomial.X g).symm
        have hder : ∀ g : (ZMod p)[X], charPHyperplaneDeriv p (Ideal.Quotient.mk _ g) =
            Ideal.Quotient.mk _ (Polynomial.derivative g) := fun _ ↦ rfl
        rw [hmul, hder, hder, hmul, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
          map_add, add_comm]⟩⟩
noncomputable instance instModuleEmptySumCharPTruncatedPoly (p : ℕ) [Fact p.Prime] :
    Module (WeylAlgebra (ZMod p) (Empty ⊕ Unit)) (CharPTruncatedPoly p) :=
  Module.compHom _ (charPHyperplaneEndAlgHom p).toRingHom
instance instIsScalarTowerEmptySumCharPTruncatedPoly (p : ℕ) [Fact p.Prime] :
    IsScalarTower (ZMod p) (WeylAlgebra (ZMod p) (Empty ⊕ Unit)) (CharPTruncatedPoly p) :=
  IsScalarTower.of_algebraMap_smul fun r m ↦ by
    change (charPHyperplaneEndAlgHom p (algebraMap (ZMod p) _ r)) m = r • m
    rw [AlgHom.commutes]; rfl
/-- **Positive-characteristic counterexample to Kashiwara's Equivalence** over `ZMod p`. -/
theorem not_nonempty_kashiwaraCounit_charPTruncatedPoly (p : ℕ) [Fact p.Prime] :
    IsSupportedOnHyperplane (ZMod p) Empty (CharPTruncatedPoly p) ∧ ¬ Nonempty (KashiwaraPushforward
    (ZMod p) Empty (HyperplaneZeroSection (ZMod p) Empty (CharPTruncatedPoly p)) ≃ₗ[ WeylAlgebra
    (ZMod p) (Empty ⊕ Unit)] (CharPTruncatedPoly p)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let Ip : Ideal (ZMod p)[X] := Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ p}
  have hX1 : ∀ m : CharPTruncatedPoly p, X (ZMod p) (Sum.inr () : Empty ⊕ Unit) • m =
      Ideal.Quotient.mk Ip Polynomial.X * m := fun m ↦ by
    change charPHyperplaneEndAlgHom p (X (ZMod p) (Sum.inr ())) m = _; rw [charPHyperplaneEndAlgHom,
      lift_X]; rfl
  have hD1 : ∀ f : (ZMod p)[X], D (ZMod p) (Sum.inr () : Empty ⊕ Unit) •
      (Ideal.Quotient.mk Ip f : CharPTruncatedPoly p) =
      Ideal.Quotient.mk Ip (Polynomial.derivative f) := fun f ↦ by
    change charPHyperplaneEndAlgHom p (D (ZMod p) (Sum.inr ())) _ = _; rw [charPHyperplaneEndAlgHom,
      lift_D]; rfl
  have hX_smul : ∀ (k : ℕ) (m : CharPTruncatedPoly p), (X (ZMod p) (Sum.inr () : Empty ⊕ Unit) ^ k)
      • m = Ideal.Quotient.mk Ip (Polynomial.X ^ k) * m := fun k m ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul, map_one, one_mul]
    | succ k ih => rw [pow_succ', mul_smul, ih, hX1, pow_succ', map_mul, mul_assoc]
  refine ⟨fun m ↦ ⟨p, by rw [hX_smul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
      zero_mul]⟩, fun ⟨E⟩ ↦ ?_⟩
  let m₀_raw : CharPTruncatedPoly p := Ideal.Quotient.mk Ip (Polynomial.X ^ (p - 1))
  have hm₀_ne : m₀_raw ≠ 0 := fun h0 ↦ by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) with ⟨q, hq⟩
    have hev := congrArg (fun f : (ZMod p)[X] ↦ f.coeff (p - 1)) hq
    simp only [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul', show ¬ p ≤ p - 1 by omega,
      ↓reduceIte] at hev; exact one_ne_zero hev
  let u₀ : HyperplaneZeroSection (ZMod p) Empty (CharPTruncatedPoly p) := ⟨m₀_raw, by
    rw [hX1, ← map_mul, ← pow_succ', Nat.sub_add_cancel hp_pos,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]⟩
  let v₀ : KashiwaraPushforward (ZMod p) Empty _ := ⟨Finsupp.single 0 u₀⟩
  have hDp_push : (D (ZMod p) (Sum.inr () : Empty ⊕ Unit) ^ p) • v₀ = ⟨Finsupp.single p u₀⟩ := by
    have hiter : ∀ n : ℕ, (D (ZMod p) (Sum.inr () : Empty ⊕ Unit) ^ n) • v₀ =
        ⟨Finsupp.single n u₀⟩ := fun n ↦ by
      induction n with | zero => simp [v₀] | succ n ih => rw [pow_succ', mul_smul, ih]; simp
    exact hiter p
  have hv_ne : (D (ZMod p) (Sum.inr () : Empty ⊕ Unit) ^ p) • v₀ ≠ 0 := by
    rw [hDp_push]; intro h0
    have h0' : (Finsupp.single p u₀ p).val = 0 := congrArg (fun x ↦ (x.val p).val) h0
    rw [Finsupp.single_eq_same] at h0'; exact hm₀_ne h0'
  have hDp_trunc : ∀ y : CharPTruncatedPoly p,
      (D (ZMod p) (Sum.inr () : Empty ⊕ Unit) ^ p) • y = 0 := fun y ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hiter : ∀ n : ℕ, (D (ZMod p) (Sum.inr () : Empty ⊕ Unit) ^ n) •
        (Ideal.Quotient.mk Ip f : CharPTruncatedPoly p) =
        Ideal.Quotient.mk Ip ((Polynomial.derivative^[n]) f) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, ih, hD1, Function.iterate_succ_apply']
    rw [hiter p]; suffices hp0 : (Polynomial.derivative^[p]) f = 0 by rw [hp0, map_zero]
    ext m; rw [Polynomial.coeff_zero, Polynomial.coeff_iterate_derivative, nsmul_eq_mul,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr (Nat.dvd_factorial hp_pos le_rfl), zero_mul,
      zero_mul]
  exact hv_ne (E.injective (by rw [E.map_smul, hDp_trunc, map_zero]))
end KashiwaraEquivalence
/-! ### 4. Coordinate Pullback, de Rham Invariants, and Holonomic Dual -/
section DualityAndSixFunctors
/-- Tangential `WeylAlgebra R α`-module wrapper on `M` via `inlAlgHom R α`. -/
@[ext] structure TangentialCarrier (R α M : Type*) [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] where
  /-- Underlying element of `M`. -/ val : M
namespace TangentialCarrier
variable {R α M : Type*} [CommRing R] [AddCommGroup M] [Module (WeylAlgebra R (α ⊕ Unit)) M]
/-- Underlying bijection `TangentialCarrier R α M ≃ M`. -/
def valEquiv : TangentialCarrier R α M ≃ M := ⟨val, TangentialCarrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance : AddCommGroup (TangentialCarrier R α M) := valEquiv.addCommGroup
instance : SMul (WeylAlgebra R α) (TangentialCarrier R α M) := ⟨fun w x ↦ ⟨inlAlgHom R α w • x.val⟩⟩
@[simp] theorem val_smul (w : WeylAlgebra R α) (x : TangentialCarrier R α M) :
    (w • x).val = inlAlgHom R α w • x.val := rfl
instance : Module (WeylAlgebra R α) (TangentialCarrier R α M) where
  one_smul x := TangentialCarrier.ext (by rw [val_smul, map_one, one_smul])
  mul_smul _ _ x := TangentialCarrier.ext (by rw [val_smul, val_smul, val_smul, map_mul, mul_smul])
  smul_zero _ := TangentialCarrier.ext (smul_zero _)
  smul_add _ _ _ := TangentialCarrier.ext (smul_add _ _ _)
  add_smul _ _ x := TangentialCarrier.ext (by rw [val_smul, map_add, add_smul]; rfl)
  zero_smul x := TangentialCarrier.ext (by rw [val_smul, map_zero, zero_smul]; rfl)
end TangentialCarrier
/-- Coordinate hyperplane inverse-image submodule `t M`, stable under `WeylAlgebra R α`. -/
def hyperplaneImageSubmodule (R α M : Type*) [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] :
    Submodule (WeylAlgebra R α) (TangentialCarrier R α M) where
  carrier := { x | ∃ m : M, X R (Sum.inr () : α ⊕ Unit) • m = x.val }
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by rintro _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩; exact ⟨m₁ + m₂, by rw [smul_add, hm₁, hm₂]; rfl⟩
  smul_mem' := fun w _ ⟨m, hm⟩ ↦ ⟨inlAlgHom R α w • m, by
    rw [TangentialCarrier.val_smul, ← hm, ← mul_smul, ← mul_smul,
      (HyperplaneZeroSection.commute_inlAlgHom_X_inr w).eq]⟩
/-- Coordinate hyperplane `0`-th inverse image `L^0 i^* M = M / t M`. -/
abbrev HyperplanePullback (R α M : Type*) [CommRing R] [AddCommGroup M]
    [Module (WeylAlgebra R (α ⊕ Unit)) M] :=
  TangentialCarrier R α M ⧸ hyperplaneImageSubmodule R α M
/-- Algebraic `0`-th de Rham cohomology `H^0_{dR}(M) = { m ∈ M | ∀ i, D_i • m = 0 }`. -/
def deRhamH0Submodule (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module (WeylAlgebra R σ) M] [IsScalarTower R (WeylAlgebra R σ) M] : Submodule R M where
  carrier := { m : M | ∀ i : σ, D R i • m = 0 }
  zero_mem' _ := smul_zero _
  add_mem' hm₁ hm₂ i := by rw [smul_add, hm₁ i, hm₂ i, add_zero]
  smul_mem' r m hm i := by rw [weyl_smul_comm_scalar (D R i) r m, hm i, smul_zero]
/-- Top algebraic de Rham coinvariants `H^{|σ|}_{dR}(M) = M / ∑_i D_i M`. -/
def deRhamTopQuotient (R σ M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module (WeylAlgebra R σ) M] [IsScalarTower R (WeylAlgebra R σ) M] := M ⧸
    (⨆ i : σ, LinearMap.range
    ({ toFun := fun m : M ↦ D R i • m, map_add' := smul_add _,
       map_smul' := fun r m ↦ by rw [RingHom.id_apply]; exact weyl_smul_comm_scalar (D R i) r m } :
      M →ₗ[R] M))
/-- Over a characteristic-zero field `K`, `finrank K H^0_{dR}(K[x]) = 1`. -/
theorem finrank_deRhamH0Submodule_mvPolynomial (K σ : Type*) [Field K] [CharZero K] :
    Module.finrank K (deRhamH0Submodule K σ (MvPolynomial σ K)) = 1 := by
  classical
  have heq : deRhamH0Submodule K σ (MvPolynomial σ K) =
      LinearMap.range (Algebra.linearMap K (MvPolynomial σ K)) := by
    ext f; constructor
    · intro hf; refine ⟨MvPolynomial.constantCoeff f, ?_⟩; ext α; by_cases hα : α = 0
      · subst hα; simp [Algebra.linearMap_apply, MvPolynomial.algebraMap_eq,
          MvPolynomial.constantCoeff_eq]
      · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
          by_contra hall; push Not at hall; exact hα (Finsupp.ext hall)
        have hd0 : MvPolynomial.pderiv i f = 0 := by simpa [D_smul_mvPolynomial_eq] using hf i
        let β : σ →₀ ℕ := α - Finsupp.single i 1
        have hc : (MvPolynomial.pderiv i f).coeff β = 0 := by rw [hd0]; rfl
        have hadd : β + Finsupp.single i 1 = α := by
          ext j; simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hji
          · subst hji; have : 1 ≤ α i := Nat.pos_of_ne_zero hi; omega
          · omega
        rw [MvPolynomial.coeff_pderiv, hadd] at hc
        have hcf0 : f.coeff α = 0 :=
          (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero (β i))
        simp [Algebra.linearMap_apply, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C,
          Ne.symm hα, hcf0]
    · rintro ⟨c, rfl⟩ i; rw [D_smul_mvPolynomial_eq, Algebra.linearMap_apply,
        MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C]
  rw [heq]; exact (LinearEquiv.ofInjective (Algebra.linearMap K (MvPolynomial σ K))
    (fun _ _ h ↦ MvPolynomial.C_injective σ K h)).finrank_eq.symm.trans (Module.finrank_self K)
section HolonomicDual
universe u
/-- Canonical `HasExt.{u}` witness on `ModuleCat.{u} (WeylAlgebra R σ)` via projectives. -/
theorem hasExt_moduleCat_weyl (R σ : Type u) [CommRing R] :
    HasExt.{u} (ModuleCat.{u} (WeylAlgebra R σ)) := hasExt_of_enoughProjectives.{u} _
/-- Right-multiplication endomorphism `x ↦ x * τ(w)` of `WeylAlgebra R σ` in `ModuleCat`. -/
def rightTransposeEnd (R σ : Type u) [CommRing R] (w : WeylAlgebra R σ) : ModuleCat.of
    (WeylAlgebra R σ) (WeylAlgebra R σ) ⟶ ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ) :=
  ModuleCat.ofHom
    { toFun := fun x ↦ x * (transposeAlgEquiv R σ w).unop,
      map_add' := fun x y ↦ add_mul x y _, map_smul' := fun a x ↦ mul_assoc a x _ }
theorem rightTransposeEnd_one (R σ : Type u) [CommRing R] : rightTransposeEnd R σ 1 = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp [rightTransposeEnd])
theorem rightTransposeEnd_zero (R σ : Type u) [CommRing R] : rightTransposeEnd R σ 0 = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp [rightTransposeEnd])
theorem rightTransposeEnd_add (R σ : Type u) [CommRing R] (w₁ w₂ : WeylAlgebra R σ) :
    rightTransposeEnd R σ (w₁ + w₂) = rightTransposeEnd R σ w₁ + rightTransposeEnd R σ w₂ :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp [rightTransposeEnd, mul_add])
theorem rightTransposeEnd_mul (R σ : Type u) [CommRing R] (w₁ w₂ : WeylAlgebra R σ) :
    rightTransposeEnd R σ (w₁ * w₂) = rightTransposeEnd R σ w₂ ≫ rightTransposeEnd R σ w₁ :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change x * (transposeAlgEquiv R σ (w₁ * w₂)).unop =
      (x * (transposeAlgEquiv R σ w₂).unop) * (transposeAlgEquiv R σ w₁).unop
    rw [map_mul, MulOpposite.unop_mul, mul_assoc]
/-- Canonical `u`-small `Ext^j_{D_X}(M, D_X)` as a left `WeylAlgebra R σ`-module. -/
@[ext] structure WeylExt (R σ M : Type u) [CommRing R]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra R σ))] [AddCommGroup M] [Module (WeylAlgebra R σ) M]
    (j : ℕ) : Type u where
  /-- Underlying `Abelian.Ext` class in degree `j`. -/
  val : CategoryTheory.Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra R σ) M)
    (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) j
namespace WeylExt
variable {R σ M N : Type u} [CommRing R] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra R σ))]
  [AddCommGroup M] [Module (WeylAlgebra R σ) M] [AddCommGroup N] [Module (WeylAlgebra R σ) N]
  {j : ℕ}
/-- Underlying bijection with `Abelian.Ext`. -/
def valEquiv : WeylExt R σ M j ≃ CategoryTheory.Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra R σ) M)
    (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) j :=
  ⟨val, WeylExt.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
noncomputable instance : AddCommGroup (WeylExt R σ M j) := valEquiv.addCommGroup
@[simp] theorem val_zero : (0 : WeylExt R σ M j).val = 0 := rfl
@[simp] theorem val_add (α β : WeylExt R σ M j) : (α + β).val = α.val + β.val := rfl
noncomputable instance : SMul (WeylAlgebra R σ) (WeylExt R σ M j) := ⟨fun w α ↦ ⟨α.val.comp
    (CategoryTheory.Abelian.Ext.mk₀ (rightTransposeEnd R σ w)) (add_zero j)⟩⟩
@[simp] theorem val_weylSMul (w : WeylAlgebra R σ) (α : WeylExt R σ M j) : (w • α).val = α.val.comp
    (CategoryTheory.Abelian.Ext.mk₀ (rightTransposeEnd R σ w)) (add_zero j) := rfl
noncomputable instance : Module (WeylAlgebra R σ) (WeylExt R σ M j) where
  one_smul _ := WeylExt.ext <| by rw [val_weylSMul, rightTransposeEnd_one, Abelian.Ext.comp_mk₀_id]
  mul_smul _ _ _ := WeylExt.ext <| by rw [val_weylSMul, val_weylSMul, val_weylSMul,
    rightTransposeEnd_mul, ← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero]
  smul_zero _ := WeylExt.ext <| by rw [val_weylSMul, val_zero, Abelian.Ext.zero_comp]
  smul_add _ _ _ := WeylExt.ext <| by
    rw [val_weylSMul, val_add, Abelian.Ext.add_comp, val_add, val_weylSMul, val_weylSMul]
  add_smul _ _ _ := WeylExt.ext <| by rw [val_weylSMul, val_add, val_weylSMul, val_weylSMul,
    rightTransposeEnd_add, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
  zero_smul _ := WeylExt.ext <| by
    rw [val_weylSMul, rightTransposeEnd_zero, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero, val_zero]
noncomputable instance : Module R (WeylExt R σ M j) :=
  Module.compHom (WeylExt R σ M j) (algebraMap R (WeylAlgebra R σ))
instance : IsScalarTower R (WeylAlgebra R σ) (WeylExt R σ M j) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
variable (R σ M) in
/-- Additive equivalence `WeylExt R σ M j ≃+ Abelian.Ext ... j`. -/
noncomputable def toExtAddEquiv (j : ℕ) :
    WeylExt R σ M j ≃+ CategoryTheory.Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra R σ) M)
      (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) j := valEquiv.addEquiv
/-- Degree-congruence linear equivalence `WeylExt R σ M j₁ ≃ₗ WeylExt R σ M j₂`. -/
noncomputable def castDeg {j₁ j₂ : ℕ} (h : j₁ = j₂) :
    WeylExt R σ M j₁ ≃ₗ[WeylAlgebra R σ] WeylExt R σ M j₂ := by subst h; exact LinearEquiv.refl _ _
/-- Contravariant precomposition linear map `WeylExt R σ N j →ₗ WeylExt R σ M j`. -/
noncomputable def precompLinearMap (f : M →ₗ[WeylAlgebra R σ] N) (j : ℕ) :
    WeylExt R σ N j →ₗ[WeylAlgebra R σ] WeylExt R σ M j :=
  { toFun := fun α ↦ ⟨(Abelian.Ext.mk₀ (ModuleCat.ofHom f)).comp α.val (zero_add j)⟩
    map_add' := fun _ _ ↦ WeylExt.ext <| Abelian.Ext.comp_add _ _ _ (zero_add j)
    map_smul' := fun _ _ ↦ WeylExt.ext <| by rw [RingHom.id_apply, val_weylSMul, val_weylSMul,
      ← Abelian.Ext.comp_assoc_of_third_deg_zero] }
end WeylExt
/-- **Holonomic Dual** `𝔻(M) = Ext^{|σ|}_{D_X}(M, D_X)` as a left `WeylAlgebra R σ`-module. -/
abbrev holonomicDual (R σ M : Type u) [CommRing R] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra R σ))] [AddCommGroup M] [Module (WeylAlgebra R σ) M] :
    Type u := WeylExt R σ M (Fintype.card σ)
/-- Contravariant functoriality of `holonomicDual` on `WeylAlgebra R σ`-linear maps. -/
noncomputable def holonomicDualMap {R σ M N : Type u} [CommRing R] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra R σ))] [AddCommGroup M] [Module (WeylAlgebra R σ) M]
    [AddCommGroup N] [Module (WeylAlgebra R σ) N] (f : M →ₗ[WeylAlgebra R σ] N) :
    holonomicDual R σ N →ₗ[WeylAlgebra R σ] holonomicDual R σ M :=
  WeylExt.precompLinearMap f (Fintype.card σ)
section BernsteinDuality
/-- **Bernstein's Holonomic Duality and Purity Theorem** (J.-E. Roos, *C. R. Acad. Sci. Paris*
**274** (1972), A23–A26; J.-E. Björk, *Rings of Differential Operators* (1979), Ch. 2, Thm. 7.10;
R. Hotta, K. Takeuchi, T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*
(2008), Thm. 2.6.7). -/
theorem bernstein_holonomicDual_holonomic_and_bidual {K σ M : Type u} [Field K] [CharZero K]
    [Fintype σ] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    (∀ j : ℕ, j ≠ Fintype.card σ → Subsingleton (WeylExt K σ M j)) ∧
      (IsHolonomic K σ (holonomicDual K σ M) ∧
        Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M))) := by
  have hrt (w) : rightTransposeEnd K σ w = PaperLib.WeylAlgebra.rightTransposeEndHom K σ w :=
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  obtain ⟨hvan, hhol, hbid⟩ := PaperLib.WeylAlgebra.bernstein_duality_of_extEquiv hM
    (WeylExt.toExtAddEquiv K σ M (Fintype.card σ))
    (fun w d ↦ by change (w • d).val = _; rw [WeylExt.val_weylSMul, hrt]; rfl)
    (WeylExt.toExtAddEquiv K σ (holonomicDual K σ M) (Fintype.card σ))
    (fun w d ↦ by change (w • d).val = _; rw [WeylExt.val_weylSMul, hrt]; rfl)
  exact ⟨fun j hj ↦ (WeylExt.toExtAddEquiv K σ M j).toEquiv.subsingleton_congr.mpr (hvan j hj),
    hhol, hbid⟩
theorem subsingleton_weylExt_of_isHolonomic_of_ne {K σ M : Type u} [Field K] [CharZero K]
    [Fintype σ] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M)
    {j : ℕ} (hj : j ≠ Fintype.card σ) : Subsingleton (WeylExt K σ M j) :=
  (bernstein_holonomicDual_holonomic_and_bidual hM).1 j hj
theorem isHolonomic_holonomicDual {K σ M : Type u} [Field K] [CharZero K] [Fintype σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    IsHolonomic K σ (holonomicDual K σ M) := (bernstein_holonomicDual_holonomic_and_bidual hM).2.1
theorem nonempty_bidual_linearEquiv_of_isHolonomic {K σ M : Type u} [Field K] [CharZero K]
    [Fintype σ] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M) :
    Nonempty (M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M)) :=
  (bernstein_holonomicDual_holonomic_and_bidual hM).2.2
end BernsteinDuality
/-- Canonical `R`-algebra isomorphism `WeylAlgebra R σ ≃ₐ[R] R` when `[IsEmpty σ]`. -/
def emptyAlgEquiv (R σ : Type u) [CommRing R] [IsEmpty σ] : WeylAlgebra R σ ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (lift R ⟨(isEmptyElim, isEmptyElim),
      ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩⟩)
    (Algebra.ofId R (WeylAlgebra R σ)) (AlgHom.ext fun _ ↦ AlgHom.commutes _ _)
    (AlgHom.ext fun w ↦ by
      induction w using WeylAlgebra.induction_on with
      | halg _ => simp [AlgHom.commutes]
      | hX i | hD i => exact isEmptyElim i
      | hadd _ _ ih₁ ih₂ => simp only [map_add] at *; exact congrArg₂ _ ih₁ ih₂
      | hmul _ _ ih₁ ih₂ => simp only [map_mul] at *; exact congrArg₂ _ ih₁ ih₂)
section EmptyAndSharpness
variable (K σ M : Type u) [Field K] [Fintype σ] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
  [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
/-- Constructive `0`-dimensional (`IsEmpty σ`) isomorphism `holonomicDual K σ M ≃ₗ[K] Dual K M`. -/
noncomputable def holonomicDualEmptyLinearEquiv [IsEmpty σ] :
    holonomicDual K σ M ≃ₗ[K] Module.Dual K M := by
  have hmk₀ : ∀ g : ModuleCat.of (WeylAlgebra K σ) M ⟶ ModuleCat.of (WeylAlgebra K σ)
      (WeylAlgebra K σ), Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ g) = g := fun g ↦
    (Abelian.Ext.mk₀_bijective _ _).1 (Abelian.Ext.mk₀_addEquiv₀_apply _)
  let e0 : WeylExt K σ M 0 ≃ₗ[K] Module.Dual K M :=
    { toFun := fun α ↦ (emptyAlgEquiv K σ).toLinearMap.comp
        ((Abelian.Ext.addEquiv₀ α.val).hom.restrictScalars K)
      invFun := fun φ ↦ ⟨Abelian.Ext.mk₀ (ModuleCat.ofHom
        { toFun := fun m ↦ algebraMap K (WeylAlgebra K σ) (φ m)
          map_add' := fun _ _ ↦ by rw [map_add, map_add]
          map_smul' := fun w m ↦ by
            have hw : w = algebraMap K (WeylAlgebra K σ) (emptyAlgEquiv K σ w) :=
              ((emptyAlgEquiv K σ).symm_apply_apply w).symm
            rw [RingHom.id_apply, hw, IsScalarTower.algebraMap_smul, φ.map_smul, smul_eq_mul,
              map_mul, smul_eq_mul] })⟩
      left_inv := fun α ↦ WeylExt.ext <| (congrArg Abelian.Ext.mk₀ (ModuleCat.hom_ext
        (LinearMap.ext fun _ ↦ (emptyAlgEquiv K σ).symm_apply_apply _))).trans
          (Abelian.Ext.mk₀_addEquiv₀_apply α.val)
      right_inv := fun φ ↦ by ext m; dsimp; rw [hmk₀]; exact (emptyAlgEquiv K σ).commutes (φ m)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun c α ↦ by
        ext m; have hcomp : Abelian.Ext.addEquiv₀ ((c • α).val) =
            Abelian.Ext.addEquiv₀ α.val ≫ rightTransposeEnd K σ (algebraMap K _ c) :=
          (Abelian.Ext.mk₀_bijective _ _).1 (by rw [Abelian.Ext.mk₀_addEquiv₀_apply,
            ← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_addEquiv₀_apply,
            ← IsScalarTower.algebraMap_smul (WeylAlgebra K σ) c α, WeylExt.val_weylSMul])
        change emptyAlgEquiv K σ ((Abelian.Ext.addEquiv₀ ((c • α).val)).hom m) =
          c • emptyAlgEquiv K σ ((Abelian.Ext.addEquiv₀ α.val).hom m)
        rw [hcomp]; change emptyAlgEquiv K σ ((Abelian.Ext.addEquiv₀ α.val).hom m *
          (transposeAlgEquiv K σ (algebraMap K _ c)).unop) = _
        rw [(transposeAlgEquiv K σ).commutes c]; change emptyAlgEquiv K σ
          ((Abelian.Ext.addEquiv₀ α.val).hom m * algebraMap K _ c) = _
        rw [map_mul, (emptyAlgEquiv K σ).commutes c, smul_eq_mul, mul_comm]; rfl }
  exact ((WeylExt.castDeg (R := K) (σ := σ) (M := M)
    (Fintype.card_eq_zero (α := σ))).restrictScalars K).trans e0
/-- Constructive `0`-dimensional (`IsEmpty σ`) biduality `M ≃ₗ[WeylAlgebra K σ] 𝔻(𝔻(M))`. -/
noncomputable def bidualEmptyLinearEquiv [IsEmpty σ] [Module.Finite K M] :
    M ≃ₗ[WeylAlgebra K σ] holonomicDual K σ (holonomicDual K σ M) := by
  let eK := (Module.evalEquiv K M).trans ((holonomicDualEmptyLinearEquiv K σ M).dualMap.trans
    (holonomicDualEmptyLinearEquiv K σ (holonomicDual K σ M)).symm)
  refine { toEquiv := eK.toEquiv, map_add' := eK.map_add, map_smul' := fun w m ↦ ?_ }
  have hw : w = algebraMap K (WeylAlgebra K σ) (emptyAlgEquiv K σ w) :=
    ((emptyAlgEquiv K σ).symm_apply_apply w).symm
  rw [RingHom.id_apply, hw, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  exact eK.map_smul _ m
end EmptyAndSharpness
/-- Non-holonomic sharpness: when `[Nonempty σ]`, `holonomicDual R σ (WeylAlgebra R σ)` is zero. -/
theorem subsingleton_holonomicDual_self (R σ : Type u) [CommRing R] [Fintype σ] [Nonempty σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra R σ))] :
    Subsingleton (holonomicDual R σ (WeylAlgebra R σ)) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card σ = k + 1 := ⟨Fintype.card σ - 1, by
    have := Fintype.card_pos (α := σ); omega⟩
  have _ : CategoryTheory.Projective (ModuleCat.of (WeylAlgebra R σ) (WeylAlgebra R σ)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  exact (WeylExt.castDeg hk).toEquiv.subsingleton_congr.mpr <| (WeylExt.toExtAddEquiv R σ _
    (k + 1)).toEquiv.subsingleton_congr.mpr (CategoryTheory.Abelian.Ext.subsingleton_of_projective _
      _ k)
/-- Failure of bidual reflexivity for non-holonomic `WeylAlgebra K σ` when `[Nonempty σ]`. -/
theorem not_nonempty_bidual_linearEquiv_self (K σ : Type u) [Field K] [Fintype σ] [Nonempty σ]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] : ¬ Nonempty (WeylAlgebra K σ ≃ₗ[WeylAlgebra K σ]
    holonomicDual K σ (holonomicDual K σ (WeylAlgebra K σ))) := by
  rintro ⟨E⟩; have _ := subsingleton_holonomicDual_self K σ
  let P0 : ModuleCat.{u} (WeylAlgebra K σ) := ModuleCat.of _ (holonomicDual K σ (WeylAlgebra K σ))
  have _ : CategoryTheory.Projective P0 := { factors := fun _ _ _ ↦ ⟨0, by
    rw [Limits.zero_comp]; exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x (0 : P0), map_zero, map_zero])⟩ }
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card σ = k + 1 := ⟨Fintype.card σ - 1, by
    have := Fintype.card_pos (α := σ); omega⟩
  have _ : Subsingleton (holonomicDual K σ (holonomicDual K σ (WeylAlgebra K σ))) :=
    (WeylExt.castDeg hk).toEquiv.subsingleton_congr.mpr <| (WeylExt.toExtAddEquiv K σ _
      (k + 1)).toEquiv.subsingleton_congr.mpr
        (CategoryTheory.Abelian.Ext.subsingleton_of_projective P0 _ k)
  exact one_ne_zero (E.injective (Subsingleton.elim (E 1) (E 0)))
end HolonomicDual
end DualityAndSixFunctors
end WeylAlgebra
