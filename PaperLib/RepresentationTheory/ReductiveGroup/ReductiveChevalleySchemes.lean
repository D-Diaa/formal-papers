module

public import PaperLib.RepresentationTheory.AlgebraicGroup.Similitude
public import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
public import PaperLib.LinearAlgebra.CliffordAlgebra.Similitude
public import PaperLib.LinearAlgebra.QuadraticForm.DividedSquare
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.CliffordGroup
public import TauCeti.LinearAlgebra.CliffordAlgebra.VectorNormalizer.Basic

import Mathlib.LinearAlgebra.QuadraticForm.Basis
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Characteristic-Free `GSpin` and `Spin` Affine Group Schemes

Formalizes characteristic-free Clifford algebra base change and the affine group schemes
`GSpin(Q)` and `Spin(Q)` over arbitrary commutative rings under standard Lean axioms:

1. **Characteristic-free Clifford algebra base change and subset basis**:
   Canonical `A`-algebra equivalence `CliffordAlgebra.charFreeBaseChangeAlgEquiv`
   (`Cl(Q_A) ≃ₐ[A] A ⊗[R] Cl(Q)`) without inverting `2`, reversal compatibility
   `CliffordAlgebra.charFreeToBaseChange_reverse`, and the rank-`2 ^ n` characteristic-free basis
   `CliffordAlgebra.stdCliffordBasis` respecting the `ℤ/2ℤ`-grading and vector summand.
2. **Coordinate Hopf algebras, group schemes, and functor of points**:
   Polynomial matrix-multiplier subgroup `CliffordAlgebra.gspinMatrixSubgroup`, Hopf ideals and
   coordinate Hopf `R`-algebras `CliffordAlgebra.gspinCoordHopfAlgebra` and
   `CliffordAlgebra.spinCoordHopfAlgebra`, affine group schemes `CliffordAlgebra.gspinGroupScheme`
   and `CliffordAlgebra.spinGroupScheme`, and universal `A`-point group isomorphisms
   `CliffordAlgebra.gspinPointsMulEquiv` and `CliffordAlgebra.spinPointsMulEquiv` onto
   characteristic-free Clifford vector-normalizer subgroups.
3. **Spinor norm exactness, central scalar cocharacter, field points, and hyperbolic witness**:
   Spinor norm coordinate morphism `CliffordAlgebra.gspinNormCoordHom` (`GSpin(Q) → 𝔾_{m,R}`) with
   scheme-theoretic kernel `Spin(Q)` (`CliffordAlgebra.spinGroupSchemeIsoKernelNorm`,
   `CliffordAlgebra.isPullback_spinGroupScheme`), central scalar cocharacter
   `CliffordAlgebra.gspinScalarCoordHom` (`𝔾_{m,R} → GSpin(Q)`) composing to `λ ↦ λ²`, classical
   field-point equivalences `CliffordAlgebra.gspinFieldPointsMulEquiv` and
   `CliffordAlgebra.spinFieldPointsMulEquiv`, and the characteristic-free split hyperbolic plane
   witness `QuadraticForm.finTwoHyperbolicForm`.

## Main declarations

* `CliffordAlgebra.charFreeBaseChangeAlgEquiv`, `CliffordAlgebra.charFreeToBaseChange_reverse`,
  `CliffordAlgebra.stdCliffordBasis`.
* `CliffordAlgebra.gspinMatrixSubgroup`, `CliffordAlgebra.gspinCliffordSubgroup`,
  `CliffordAlgebra.spinCliffordSubgroup`, `CliffordAlgebra.gspinMatrixEquivClifford`,
  `CliffordAlgebra.gspinHopfIdeal`, `CliffordAlgebra.gspinCoordHopfAlgebra`,
  `CliffordAlgebra.gspinGroupScheme`, `CliffordAlgebra.gspinPointsMulEquiv`.
* `CliffordAlgebra.gspinNormCoordHom`, `CliffordAlgebra.spinHopfIdeal`,
  `CliffordAlgebra.spinCoordHopfAlgebra`, `CliffordAlgebra.spinGroupScheme`,
  `CliffordAlgebra.spinGroupSchemeIsoKernelNorm`, `CliffordAlgebra.isPullback_spinGroupScheme`,
  `CliffordAlgebra.spinPointsMulEquiv`, `CliffordAlgebra.gspinScalarCoordHom`,
  `CliffordAlgebra.gspinNormCoordHom_comp_gspinScalarCoordHom`.
* `CliffordAlgebra.gspinFieldPointsMulEquiv`, `CliffordAlgebra.spinFieldPointsMulEquiv`,
  `QuadraticForm.finTwoHyperbolicForm`,
  `QuadraticForm.nondegenerate_charFreeBaseChange_finTwoHyperbolicForm`,
  `CliffordAlgebra.nontrivial_spinPoints_finTwoHyperbolicForm`.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix Module Submodule WithConv
open scoped LaurentPolynomial Matrix TensorProduct

universe u v

namespace CliffordAlgebra

section CharFreeBaseChange

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (A : Type*) [CommRing A]
  [Algebra R A] (Q : QuadraticForm R M)

/-- Canonical $R$-algebra lift $C\ell(Q) \to C\ell(Q_A)$ via `Q.charFreeBaseChange A` (no `2⁻¹`). -/
noncomputable def charFreeOfBaseChangeAux :
    CliffordAlgebra Q →ₐ[R] CliffordAlgebra (Q.charFreeBaseChange A) :=
  CliffordAlgebra.lift Q
    ⟨(ι (Q.charFreeBaseChange A)).restrictScalars R ∘ₗ TensorProduct.mk R A M 1, fun v ↦ by
      change ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] v) * ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] v) = _
      rw [ι_sq_scalar, QuadraticForm.charFreeBaseChange_one_tmul,
        ← IsScalarTower.algebraMap_apply R A]⟩

@[simp] theorem charFreeOfBaseChangeAux_ι (m : M) :
    charFreeOfBaseChangeAux A Q (ι Q m) = ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] m) :=
  CliffordAlgebra.lift_ι_apply _ _ m

/-- Scalar-extended $A$-algebra morphism $A \otimes_R C\ell(Q) \to_A C\ell(Q_A)$. -/
noncomputable def charFreeOfBaseChange :
    A ⊗[R] CliffordAlgebra Q →ₐ[A] CliffordAlgebra (Q.charFreeBaseChange A) :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) (charFreeOfBaseChangeAux A Q)
    fun _ _ ↦ Algebra.commutes _ _

@[simp] theorem charFreeOfBaseChange_tmul (a : A) (x : CliffordAlgebra Q) :
    charFreeOfBaseChange A Q (a ⊗ₜ[R] x) = a • charFreeOfBaseChangeAux A Q x := by
  change algebraMap A _ a * charFreeOfBaseChangeAux A Q x = _; rw [← Algebra.smul_def]

private lemma tmul_algebraMap_eq_algebraMap_smul (r : R) (a : A) :
    a ⊗ₜ[R] algebraMap R (CliffordAlgebra Q) r =
      algebraMap A (A ⊗[R] CliffordAlgebra Q) (r • a) := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']; rfl

private lemma tensor_ι_mul_add_swap (m₁ m₂ : A ⊗[R] M) :
    let f := TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (ι Q)
    f m₁ * f m₂ + f m₂ * f m₁ =
      algebraMap A (A ⊗[R] CliffordAlgebra Q) (QuadraticMap.polar (Q.charFreeBaseChange A) m₁ m₂)
    := by
  intro f
  induction m₁ using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ =>
    rw [map_add, add_mul, mul_add, QuadraticMap.polar_add_left, map_add, ← hx₁, ← hx₂]; abel
  | tmul a₁ v₁ =>
    induction m₂ using TensorProduct.inductionOn with
    | add _ _ hy₁ hy₂ =>
      rw [map_add, mul_add, add_mul, QuadraticMap.polar_add_right, map_add, ← hy₁, ← hy₂]; abel
    | tmul a₂ v₂ =>
      have hι : f (a₁ ⊗ₜ[R] v₁) * f (a₂ ⊗ₜ[R] v₂) + f (a₂ ⊗ₜ[R] v₂) * f (a₁ ⊗ₜ[R] v₁) =
          (a₁ * a₂) ⊗ₜ[R] (ι Q v₁ * ι Q v₂ + ι Q v₂ * ι Q v₁) := by
        simp only [f, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, mul_comm a₂ a₁]
      rw [hι, CliffordAlgebra.ι_mul_ι_add_swap, QuadraticForm.polar_charFreeBaseChange_tmul]
      exact tmul_algebraMap_eq_algebraMap_smul A Q (QuadraticMap.polar Q v₁ v₂) (a₁ * a₂)

/-- Characteristic-free $A$-algebra morphism $C\ell(Q_A) \to_A A \otimes_R C\ell(Q)$. -/
noncomputable def charFreeToBaseChange :
    CliffordAlgebra (Q.charFreeBaseChange A) →ₐ[A] A ⊗[R] CliffordAlgebra Q :=
  CliffordAlgebra.lift (Q.charFreeBaseChange A)
    ⟨TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (ι Q), fun m ↦ by
      set f := TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (ι Q)
      induction m using TensorProduct.inductionOn with
      | tmul a v =>
        change f (a ⊗ₜ[R] v) * f (a ⊗ₜ[R] v) =
          algebraMap A (A ⊗[R] CliffordAlgebra Q) (Q.charFreeBaseChange A (a ⊗ₜ[R] v))
        simp only [f, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul]
        rw [ι_sq_scalar, QuadraticForm.charFreeBaseChange_tmul, ← sq]
        exact tmul_algebraMap_eq_algebraMap_smul A Q (Q v) (a ^ 2)
      | add m₁ m₂ hm₁ hm₂ =>
        rw [map_add, add_mul, mul_add, mul_add, QuadraticMap.map_add (Q.charFreeBaseChange A),
          map_add, map_add, hm₁, hm₂]
        have hswap := tensor_ι_mul_add_swap A Q m₁ m₂; dsimp only at hswap; rw [← hswap]; abel⟩

@[simp] theorem charFreeToBaseChange_ι_tmul (a : A) (v : M) :
    charFreeToBaseChange A Q (ι (Q.charFreeBaseChange A) (a ⊗ₜ[R] v)) = a ⊗ₜ[R] ι Q v :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- Characteristic-free algebra equivalence $C\ell(Q_A) \simeq_A A \otimes_R C\ell(Q)$ valid over
any commutative ring $R$ without inverting $2$. -/
noncomputable def charFreeBaseChangeAlgEquiv :
    CliffordAlgebra (Q.charFreeBaseChange A) ≃ₐ[A] A ⊗[R] CliffordAlgebra Q :=
  AlgEquiv.ofAlgHom (charFreeToBaseChange A Q) (charFreeOfBaseChange A Q)
    (Algebra.TensorProduct.ext (by ext) (CliffordAlgebra.hom_ext (LinearMap.ext fun _ ↦ by simp)))
    (CliffordAlgebra.hom_ext (LinearMap.restrictScalars_injective R
      (TensorProduct.ext' fun a v ↦ by
        change (charFreeOfBaseChange A Q) ((charFreeToBaseChange A Q)
          (ι (Q.charFreeBaseChange A) (a ⊗ₜ[R] v))) = ι (Q.charFreeBaseChange A) (a ⊗ₜ[R] v)
        rw [charFreeToBaseChange_ι_tmul, charFreeOfBaseChange_tmul, charFreeOfBaseChangeAux_ι,
          ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one])))

@[simp] theorem charFreeBaseChangeAlgEquiv_apply (x : CliffordAlgebra (Q.charFreeBaseChange A)) :
    charFreeBaseChangeAlgEquiv A Q x = charFreeToBaseChange A Q x := by
  simp [charFreeBaseChangeAlgEquiv]

@[simp] theorem charFreeBaseChangeAlgEquiv_symm_apply (x : A ⊗[R] CliffordAlgebra Q) :
    (charFreeBaseChangeAlgEquiv A Q).symm x = charFreeOfBaseChange A Q x := by
  simp [charFreeBaseChangeAlgEquiv]

/-- `charFreeToBaseChange` intertwines `CliffordAlgebra.reverse` with `id ⊗ reverse`. -/
theorem charFreeToBaseChange_reverse (x : CliffordAlgebra (Q.charFreeBaseChange A)) :
    charFreeToBaseChange A Q (reverse x) =
      TensorProduct.map LinearMap.id (reverse (Q := Q)) (charFreeToBaseChange A Q x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a =>
    rw [reverse.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.map_tmul, LinearMap.id_apply, reverse.map_one]
  | ι m =>
    rw [reverse_ι]
    induction m using TensorProduct.inductionOn with
    | tmul a v =>
      rw [charFreeToBaseChange_ι_tmul, TensorProduct.map_tmul, LinearMap.id_apply, reverse_ι]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
  | mul x₁ x₂ hx₁ hx₂ =>
    rw [reverse.map_mul, map_mul, map_mul, hx₁, hx₂]; clear hx₁ hx₂
    set y₁ := charFreeToBaseChange A Q x₁; set y₂ := charFreeToBaseChange A Q x₂
    induction y₁ using TensorProduct.inductionOn with
    | add _ _ hu₁ hu₂ => simp only [add_mul, mul_add, map_add, hu₁, hu₂]
    | tmul a₁ c₁ =>
      induction y₂ using TensorProduct.inductionOn with
      | add _ _ hv₁ hv₂ => simp only [mul_add, add_mul, map_add, hv₁, hv₂]
      | tmul a₂ c₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.id_apply,
          LinearMap.id_apply, LinearMap.id_apply, reverse.map_mul, mul_comm a₂ a₁]
  | add _ _ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]

end CharFreeBaseChange

section GSpinScheme

variable {R : Type u} [CommRing R] {n : ℕ} (Q : QuadraticForm R (Fin n → R))

private noncomputable def stdFinBilin : LinearMap.BilinForm R (Fin n → R) :=
  QuadraticMap.toBilin (-Q) (Pi.basisFun R (Fin n))

private lemma stdFinBilin_toQuadraticMap : (stdFinBilin Q).toQuadraticMap = 0 - Q := by
  rw [stdFinBilin, QuadraticMap.toQuadraticMap_toBilin, zero_sub]

/-- Bijection between `Finset (Fin n)` and `Fin (2 ^ n)`. -/
@[expose] noncomputable def finsetCardEquiv (n : ℕ) : Finset (Fin n) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Characteristic-free `R`-basis of `CliffordAlgebra Q` indexed by `Fin (2 ^ n)` over any `R`. -/
noncomputable def stdCliffordBasis : Module.Basis (Fin (2 ^ n)) R (CliffordAlgebra Q) :=
  (charFreeBasis Q (Pi.basisFun R (Fin n)) (stdFinBilin_toQuadraticMap Q)).reindex
    (finsetCardEquiv n)

@[simp] theorem stdCliffordBasis_empty : stdCliffordBasis Q (finsetCardEquiv n ∅) = 1 := by
  simp [stdCliffordBasis]

@[simp] theorem stdCliffordBasis_singleton (i : Fin n) :
    stdCliffordBasis Q (finsetCardEquiv n {i}) = ι Q (Pi.single i 1) := by
  simp [stdCliffordBasis]

private lemma stdCliffordBasis_mem_evenOdd (s : Finset (Fin n)) :
    stdCliffordBasis Q (finsetCardEquiv n s) ∈ evenOdd Q (s.card : ZMod 2) := by
  simp only [stdCliffordBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    charFreeBasis_apply]
  exact changeForm_mem_evenOdd (changeForm.neg_proof (stdFinBilin_toQuadraticMap Q))
    (Module.Basis.exteriorAlgebra_mem_evenOdd_card _ s)

private theorem mem_even_iff_stdCliffordBasis_repr {A : Type*} [CommRing A] [Algebra R A]
    (x : A ⊗[R] CliffordAlgebra Q) :
    (charFreeBaseChangeAlgEquiv A Q).symm x ∈ even (Q.charFreeBaseChange A) ↔
      ∀ s : Finset (Fin n), Odd s.card →
        ((stdCliffordBasis Q).baseChange A).repr x (finsetCardEquiv n s) = 0 := by
  classical
  let b := stdCliffordBasis Q; let bA := b.baseChange A
  have hx : x = ∑ s : Finset (Fin n),
      bA.repr x (finsetCardEquiv n s) • (1 ⊗ₜ[R] b (finsetCardEquiv n s)) := by
    conv_lhs => rw [← bA.sum_repr x, ← (finsetCardEquiv n).sum_comp]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [bA, b, Module.Basis.baseChange_apply]
  have hmem_s (s : Finset (Fin n)) :
      (charFreeBaseChangeAlgEquiv A Q).symm (1 ⊗ₜ[R] b (finsetCardEquiv n s)) ∈
        evenOdd (Q.charFreeBaseChange A) (s.card : ZMod 2) := by
    rw [charFreeBaseChangeAlgEquiv_symm_apply, charFreeOfBaseChange_tmul, one_smul]
    have hs := stdCliffordBasis_mem_evenOdd Q s
    generalize b (finsetCardEquiv n s) = y at hs
    induction y, hs using CliffordAlgebra.evenOdd_induction with
    | range_ι_pow v hv =>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (s.card : ZMod 2) with h | h
      · rw [h] at hv ⊢; obtain ⟨r, rfl⟩ := exists_algebraMap_of_mem_range_ι_pow_zero hv
        rw [AlgHom.commutes]; exact SetLike.algebraMap_mem_graded _ _
      · rw [h] at hv ⊢; obtain ⟨m, rfl⟩ := exists_ι_of_mem_range_ι_pow_one hv
        rw [charFreeOfBaseChangeAux_ι]; exact ι_mem_evenOdd_one _ _
    | add _ _ _ _ ihu ihv => rw [map_add]; exact Submodule.add_mem _ ihu ihv
    | ι_mul_ι_mul _ _ _ _ ih =>
      rw [map_mul, map_mul, charFreeOfBaseChangeAux_ι, charFreeOfBaseChangeAux_ι]
      simpa using SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero _ _ _) ih
  let term (s : Finset (Fin n)) :=
      bA.repr x (finsetCardEquiv n s) •
        (charFreeBaseChangeAlgEquiv A Q).symm (1 ⊗ₜ[R] b (finsetCardEquiv n s))
  have hsum : (charFreeBaseChangeAlgEquiv A Q).symm x =
      ∑ p : ZMod 2, ∑ s : Finset (Fin n) with (s.card : ZMod 2) = p, term s := by
    have h1 : (charFreeBaseChangeAlgEquiv A Q).symm x = ∑ s : Finset (Fin n), term s := by
      conv_lhs => rw [hx]
      rw [map_sum]; exact Finset.sum_congr rfl fun s _ ↦ map_smul _ _ _
    rw [h1, Finset.sum_fiberwise]
  have hproj (p : ZMod 2) : (∑ s : Finset (Fin n) with (s.card : ZMod 2) = p, term s) ∈
      evenOdd (Q.charFreeBaseChange A) p :=
    Submodule.sum_mem _ fun s hs ↦ by
      rw [← (Finset.mem_filter.mp hs).2]; exact Submodule.smul_mem _ _ (hmem_s s)
  constructor
  · intro hev s hsodd
    have h0 : (charFreeBaseChangeAlgEquiv A Q).symm x ∈ evenOdd (Q.charFreeBaseChange A) 0 := by
      rw [← even_toSubmodule]; exact hev
    have hsum01 : (charFreeBaseChangeAlgEquiv A Q).symm x =
        (∑ t with (t.card : ZMod 2) = 0, term t) + (∑ t with (t.card : ZMod 2) = 1, term t) := by
      rw [hsum, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide)]
    have hsub0 : (∑ t with (t.card : ZMod 2) = 1, term t) ∈ evenOdd (Q.charFreeBaseChange A) 0 := by
      rw [show (∑ t with (t.card : ZMod 2) = 1, term t) =
        (charFreeBaseChangeAlgEquiv A Q).symm x - (∑ t with (t.card : ZMod 2) = 0, term t)
        by rw [hsum01]; abel]
      exact Submodule.sub_mem _ h0 (hproj 0)
    have hval1 : (∑ t with (t.card : ZMod 2) = 1, term t) = 0 :=
      (DirectSum.decompose_of_mem_same (evenOdd (Q.charFreeBaseChange A)) (hproj 1)).symm.trans
        (DirectSum.decompose_of_mem_ne (evenOdd (Q.charFreeBaseChange A)) hsub0 (by decide))
    have hlin : (∑ t : Finset (Fin n) with (t.card : ZMod 2) = 1,
        bA.repr x (finsetCardEquiv n t) • bA (finsetCardEquiv n t)) = 0 := by
      have hz := congrArg (charFreeBaseChangeAlgEquiv A Q) hval1
      rw [map_zero, map_sum] at hz; rw [← hz]
      exact Finset.sum_congr rfl fun t _ ↦ by
        dsimp only [term]; rw [map_smul, AlgEquiv.apply_symm_apply, b.baseChange_apply A]
    have hs1 : (s.card : ZMod 2) = 1 := by
      have hm := Nat.odd_iff.mp hsodd; rw [← ZMod.val_natCast (n := 2) s.card] at hm
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (s.card : ZMod 2) with hz | ho
      · exfalso; rw [hz, ZMod.val_zero] at hm; omega
      · exact ho
    have hcoeff := congrArg (fun z ↦ bA.repr z (finsetCardEquiv n s)) hlin
    rw [map_zero, map_sum, Finset.sum_apply'] at hcoeff
    rw [Finset.sum_eq_single s] at hcoeff
    · rw [Finsupp.zero_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff
      exact hcoeff
    · intro t _ hts
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      exact mul_eq_zero_of_right _
        (ite_eq_right_iff.mpr fun h ↦ absurd ((finsetCardEquiv n).injective h) hts)
    · intro hsnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1⟩) hsnot
  · intro hodd
    rw [← Subalgebra.mem_toSubmodule, even_toSubmodule, hsum, Finset.sum_eq_single 0]
    · exact hproj 0
    · intro p _ hp0
      rcases (by decide : ∀ q : ZMod 2, q = 0 ∨ q = 1) p with rfl | rfl
      · exact absurd rfl hp0
      · refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hc := congrArg ZMod.val (Finset.mem_filter.mp hs).2
        rw [ZMod.val_natCast, ZMod.val_one] at hc
        dsimp only [term]; rw [hodd s (Nat.odd_iff.mpr hc), zero_smul]
    · intro h0; exact absurd (Finset.mem_univ 0) h0

private theorem mem_range_iota_iff_stdCliffordBasis_repr {A : Type*} [CommRing A] [Algebra R A]
    (x : A ⊗[R] CliffordAlgebra Q) :
    (charFreeBaseChangeAlgEquiv A Q).symm x ∈ LinearMap.range (ι (Q.charFreeBaseChange A)) ↔
      ∀ s : Finset (Fin n), s.card ≠ 1 →
        ((stdCliffordBasis Q).baseChange A).repr x (finsetCardEquiv n s) = 0 := by
  classical
  let bA := (stdCliffordBasis Q).baseChange A
  constructor
  · rintro ⟨m, hm⟩ s hs
    have hspan : ∀ m : A ⊗[R] (Fin n → R), ∃ f : Fin n → A,
        charFreeBaseChangeAlgEquiv A Q (ι (Q.charFreeBaseChange A) m) =
          ∑ i : Fin n, f i • bA (finsetCardEquiv n {i}) := by
      intro m; induction m using TensorProduct.inductionOn with
      | add _ _ ih₁ ih₂ =>
        obtain ⟨f₁, hf₁⟩ := ih₁; obtain ⟨f₂, hf₂⟩ := ih₂
        refine ⟨f₁ + f₂, by
          rw [map_add, map_add, hf₁, hf₂, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (add_smul (f₁ i) (f₂ i) _).symm⟩
      | tmul a v =>
        refine ⟨fun i ↦ a * algebraMap R A (v i), ?_⟩
        have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [charFreeBaseChangeAlgEquiv_apply, charFreeToBaseChange_ι_tmul]
        conv_lhs => rw [hv]
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
          mul_comm (algebraMap R A (v i)) a]
        simp only [bA, Module.Basis.baseChange_apply, stdCliffordBasis_singleton, Algebra.smul_def]
        change _ = ((a * algebraMap R A (v i)) ⊗ₜ[R] 1) * (1 ⊗ₜ[R] ι Q (Pi.single i 1))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    obtain ⟨f, hf⟩ := hspan m
    rw [hm, AlgEquiv.apply_symm_apply] at hf
    rw [hf, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦
      absurd ((finsetCardEquiv n).injective h)
        (fun heq ↦ hs (by rw [← heq, Finset.card_singleton])))
  · intro hnonone
    refine ⟨∑ i : Fin n, bA.repr x (finsetCardEquiv n {i}) ⊗ₜ[R] Pi.single i (1 : R), ?_⟩
    apply (charFreeBaseChangeAlgEquiv A Q).injective
    rw [AlgEquiv.apply_symm_apply, map_sum, map_sum]
    conv_rhs => rw [← bA.sum_repr x, ← (finsetCardEquiv n).sum_comp]
    have hnot : (∑ s : Finset (Fin n) with ¬ s.card = 1,
        bA.repr x (finsetCardEquiv n s) • bA (finsetCardEquiv n s)) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [hnonone s (Finset.mem_filter.mp hs).2, zero_smul]
    have hfilter : (∑ s : Finset (Fin n), bA.repr x (finsetCardEquiv n s) •
        bA (finsetCardEquiv n s)) =
        ∑ s : Finset (Fin n) with s.card = 1,
          bA.repr x (finsetCardEquiv n s) • bA (finsetCardEquiv n s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s : Finset (Fin n) ↦ s.card = 1), hnot, add_zero]
    rw [hfilter]; symm
    refine Finset.sum_bij (s := Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 1))
      (t := Finset.univ)
      (fun s hs ↦ (Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2).choose)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ hch ↦ by
        rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hs₁).2).choose_spec,
          (Finset.card_eq_one.mp (Finset.mem_filter.mp hs₂).2).choose_spec, hch])
      (fun i _ ↦ ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩,
        Finset.singleton_injective
          (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm⟩)
      (fun s hs ↦ ?_)
    have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2).choose_spec
    set i := (Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2).choose
    rw [charFreeBaseChangeAlgEquiv_apply, charFreeToBaseChange_ι_tmul, h1,
      Module.Basis.baseChange_apply, stdCliffordBasis_singleton, Algebra.smul_def]
    change ((bA.repr x (finsetCardEquiv n {i})) ⊗ₜ[R] 1) * (1 ⊗ₜ[R] ι Q (Pi.single i 1)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The basis index `e₀` corresponding to `∅`, where `stdCliffordBasis Q e₀ = 1`. -/
noncomputable def stdCliffordOneIndex (n : ℕ) : Fin (2 ^ n) := finsetCardEquiv n ∅

private lemma baseChange_stdCliffordOneIndex {A : Type*} [CommRing A] [Algebra R A] :
    (stdCliffordBasis Q).baseChange A (stdCliffordOneIndex n) = 1 := by
  rw [Module.Basis.baseChange_apply, stdCliffordOneIndex, stdCliffordBasis_empty]; rfl

/-- Matrix of left multiplication by `stdCliffordBasis Q k` in `stdCliffordBasis Q`. -/
noncomputable def stdCliffordMulMatrix (k : Fin (2 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  LinearMap.toMatrix (stdCliffordBasis Q) (stdCliffordBasis Q)
    (LinearMap.mulLeft R (stdCliffordBasis Q k))

/-- Matrix of `CliffordAlgebra.reverse` in `stdCliffordBasis Q`. -/
noncomputable def stdCliffordRevMatrix : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  LinearMap.toMatrix (stdCliffordBasis Q) (stdCliffordBasis Q) (reverse (Q := Q))

/-- Matrix of left multiplication by `x : A ⊗[R] CliffordAlgebra Q` in the base-changed basis. -/
noncomputable def tensorLmulMatrix {A : Type*} [CommRing A] [Algebra R A]
    (x : A ⊗[R] CliffordAlgebra Q) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) A :=
  LinearMap.toMatrixAlgEquiv ((stdCliffordBasis Q).baseChange A)
    (Algebra.lmul A (A ⊗[R] CliffordAlgebra Q) x)

private lemma tensorLmulMatrix_one {A : Type*} [CommRing A] [Algebra R A] :
    tensorLmulMatrix Q (1 : A ⊗[R] CliffordAlgebra Q) = 1 := by
  rw [tensorLmulMatrix, map_one, map_one]

private lemma tensorLmulMatrix_mul {A : Type*} [CommRing A] [Algebra R A]
    (x y : A ⊗[R] CliffordAlgebra Q) :
    tensorLmulMatrix Q (x * y) = tensorLmulMatrix Q x * tensorLmulMatrix Q y := by
  rw [tensorLmulMatrix, map_mul, map_mul]; rfl

private lemma baseChange_repr_one_tmul_sum {A : Type*} [CommRing A] [Algebra R A]
    (c : Fin (2 ^ n) → R) (i : Fin (2 ^ n)) :
    ((stdCliffordBasis Q).baseChange A).repr
      ((1 : A) ⊗ₜ[R] ∑ p, c p • stdCliffordBasis Q p) i = algebraMap R A (c i) := by
  let b := stdCliffordBasis Q; let bA := b.baseChange A
  rw [TensorProduct.tmul_sum, map_sum, Finset.sum_apply']
  have hterm (p : Fin (2 ^ n)) :
      bA.repr ((1 : A) ⊗ₜ[R] (c p • b p)) i = algebraMap R A (c p) * (bA.repr (bA p)) i := by
    have ht : (1 : A) ⊗ₜ[R] (c p • b p) = algebraMap R A (c p) • bA p := by
      rw [TensorProduct.tmul_smul, ← b.baseChange_apply A p]
      change c p • bA p = _; rw [algebraMap_smul]
    rw [ht, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [hterm, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  · intro p _ hpi
    rw [hterm, Module.Basis.repr_self, Finsupp.single_apply]
    exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ absurd h hpi)
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma tensorLmulMatrix_eq_sum {A : Type*} [CommRing A] [Algebra R A]
    (x : A ⊗[R] CliffordAlgebra Q) :
    tensorLmulMatrix Q x =
      ∑ k, ((stdCliffordBasis Q).baseChange A).repr x k •
        (stdCliffordMulMatrix Q k).map (algebraMap R A) := by
  let b := stdCliffordBasis Q; let bA := b.baseChange A
  ext i j
  rw [tensorLmulMatrix, LinearMap.toMatrixAlgEquiv_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  change (bA.repr (x * bA j)) i = _
  conv_lhs => rw [← bA.sum_repr x]
  rw [Finset.sum_mul, map_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (bA.repr x k • bA k) * bA j = bA.repr x k • ((1 : A) ⊗ₜ[R] (b k * b j)) := by
    rw [b.baseChange_apply A k, b.baseChange_apply A j, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [hmul, map_smul, Finsupp.smul_apply, smul_eq_mul]; congr 1
  have hb : b k * b j = ∑ p, stdCliffordMulMatrix Q k p j • b p := by
    rw [← b.sum_repr (b k * b j)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      congr 1; exact (LinearMap.toMatrix_apply b b (LinearMap.mulLeft R (b k)) p j).symm
  rw [hb]; exact baseChange_repr_one_tmul_sum Q (fun p ↦ stdCliffordMulMatrix Q k p j) i

private lemma tensorLmulMatrix_col_one {A : Type*} [CommRing A] [Algebra R A]
    (x : A ⊗[R] CliffordAlgebra Q) (i : Fin (2 ^ n)) :
    tensorLmulMatrix Q x i (stdCliffordOneIndex n) =
      ((stdCliffordBasis Q).baseChange A).repr x i := by
  rw [tensorLmulMatrix, LinearMap.toMatrixAlgEquiv_apply]
  change ((stdCliffordBasis Q).baseChange A).repr
    (x * (stdCliffordBasis Q).baseChange A (stdCliffordOneIndex n)) i = _
  rw [baseChange_stdCliffordOneIndex, mul_one]

private lemma tensorLmulMatrix_injective {A : Type*} [CommRing A] [Algebra R A] :
    Function.Injective (tensorLmulMatrix Q (A := A)) := by
  intro x y hxy; apply ((stdCliffordBasis Q).baseChange A).repr.injective; ext i
  have h := congrFun (congrFun hxy i) (stdCliffordOneIndex n)
  rwa [tensorLmulMatrix_col_one, tensorLmulMatrix_col_one] at h

private lemma inv_eq_tensorLmulMatrix_of_eq {A : Type*} [CommRing A] [Algebra R A]
    (M : GL (Fin (2 ^ n)) A) (x : A ⊗[R] CliffordAlgebra Q)
    (hM : (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) A) = tensorLmulMatrix Q x) :
    let y := ∑ i, ((M⁻¹ : GL (Fin (2 ^ n)) A) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) A)
      i (stdCliffordOneIndex n) • ((stdCliffordBasis Q).baseChange A i)
    ((M⁻¹ : GL (Fin (2 ^ n)) A) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) A) =
      tensorLmulMatrix Q y ∧ x * y = 1 ∧ y * x = 1 := by
  intro y
  let bA := (stdCliffordBasis Q).baseChange A; let toLin := Matrix.toLinAlgEquiv bA
  have hcomm (z : A ⊗[R] CliffordAlgebra Q) :
      toLin M * LinearMap.mulRight A z = LinearMap.mulRight A z * toLin M := by
    apply LinearMap.ext; intro w
    have hM' : toLin M = Algebra.lmul A (A ⊗[R] CliffordAlgebra Q) x := by
      apply (LinearMap.toMatrixAlgEquiv bA).injective; simpa [toLin, tensorLmulMatrix] using hM
    simp [hM', mul_assoc]
  have hcomm_inv (z : A ⊗[R] CliffordAlgebra Q) :
      toLin (M⁻¹ : GL (Fin (2 ^ n)) A) * LinearMap.mulRight A z =
        LinearMap.mulRight A z * toLin (M⁻¹ : GL (Fin (2 ^ n)) A) := by
    have h1 : toLin M * toLin (M⁻¹ : GL (Fin (2 ^ n)) A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 : toLin (M⁻¹ : GL (Fin (2 ^ n)) A) * toLin M = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc toLin (M⁻¹ : GL (Fin (2 ^ n)) A) * LinearMap.mulRight A z
        = toLin (M⁻¹ : GL (Fin (2 ^ n)) A) * LinearMap.mulRight A z *
            (toLin M * toLin (M⁻¹ : GL (Fin (2 ^ n)) A)) := by rw [h1, mul_one]
      _ = toLin (M⁻¹ : GL (Fin (2 ^ n)) A) * (LinearMap.mulRight A z * toLin M) *
            toLin (M⁻¹ : GL (Fin (2 ^ n)) A) := by simp only [mul_assoc]
      _ = (toLin (M⁻¹ : GL (Fin (2 ^ n)) A) * toLin M) *
            (LinearMap.mulRight A z * toLin (M⁻¹ : GL (Fin (2 ^ n)) A)) := by
          rw [← hcomm z]; simp only [mul_assoc]
      _ = LinearMap.mulRight A z * toLin (M⁻¹ : GL (Fin (2 ^ n)) A) := by rw [h2, one_mul]
  have hy_one : toLin (M⁻¹ : GL (Fin (2 ^ n)) A) 1 = y := by
    have hcoe : (⇑(Finsupp.single (stdCliffordOneIndex n) (1 : A)) : Fin (2 ^ n) → A) =
        Pi.single (stdCliffordOneIndex n) 1 := by
      ext k; simp only [Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [← baseChange_stdCliffordOneIndex Q, Matrix.toLinAlgEquiv_apply, bA.repr_self, hcoe,
      mulVec_single]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [bA, Matrix.col_apply]
  have hMinv : ((M⁻¹ : GL (Fin (2 ^ n)) A) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) A) =
      tensorLmulMatrix Q y := by
    apply toLin.injective; apply LinearMap.ext; intro w
    have hw := LinearMap.congr_fun (hcomm_inv w) 1
    simp only [mul_apply_eq_comp, LinearMap.mulRight_apply, one_mul, hy_one] at hw
    rw [hw, tensorLmulMatrix, Matrix.toLinAlgEquiv_toMatrixAlgEquiv]; rfl
  refine ⟨hMinv, ?_, ?_⟩
  · exact tensorLmulMatrix_injective Q (by
      rw [tensorLmulMatrix_mul, ← hM, ← hMinv, Units.mul_inv, tensorLmulMatrix_one])
  · exact tensorLmulMatrix_injective Q (by
      rw [tensorLmulMatrix_mul, ← hM, ← hMinv, Units.inv_mul, tensorLmulMatrix_one])

private lemma reverse_mul_inv_eq_algebraMap {S C : Type*} [CommRing S] [Ring C] [Algebra S C]
    (r : C →ₗ[S] C) (hr_one : r 1 = 1) (hr_mul : ∀ a b, r (a * b) = r b * r a)
    (x : Cˣ) (u : Sˣ) (hr : r x.1 * x.1 = algebraMap S C u.1) :
    r (x⁻¹ : Cˣ).1 * (x⁻¹ : Cˣ).1 = algebraMap S C (u⁻¹ : Sˣ).1 := by
  have h1 : algebraMap S C u.1 * (r (x⁻¹ : Cˣ).1 * (x⁻¹ : Cˣ).1) = 1 := calc
    algebraMap S C u.1 * (r (x⁻¹ : Cˣ).1 * (x⁻¹ : Cˣ).1)
        = r (x⁻¹ : Cˣ).1 * ((r x.1 * x.1) * (x⁻¹ : Cˣ).1) := by
          rw [← mul_assoc, Algebra.commutes, mul_assoc, hr]
    _ = (r (x⁻¹ : Cˣ).1 * r x.1) * (x.1 * (x⁻¹ : Cˣ).1) := by simp only [mul_assoc]
    _ = 1 := by rw [← hr_mul, Units.mul_inv, hr_one, one_mul]
  calc r (x⁻¹ : Cˣ).1 * (x⁻¹ : Cˣ).1
      = algebraMap S C (u⁻¹ : Sˣ).1 * (algebraMap S C u.1 * (r (x⁻¹ : Cˣ).1 * (x⁻¹ : Cˣ).1)) := by
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
          one_mul]
    _ = algebraMap S C (u⁻¹ : Sˣ).1 := by rw [h1, mul_one]

private lemma inv_even_of_even {A : Type*} [CommRing A] [Algebra R A]
    (x : (CliffordAlgebra (Q.charFreeBaseChange A))ˣ)
    (hx : (x : CliffordAlgebra (Q.charFreeBaseChange A)) ∈ even (Q.charFreeBaseChange A)) :
    ((x⁻¹ : (CliffordAlgebra (Q.charFreeBaseChange A))ˣ) :
        CliffordAlgebra (Q.charFreeBaseChange A)) ∈ even (Q.charFreeBaseChange A) :=
  TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_isLeftRegular (evenOdd _) hx
    x.isUnit.isRegular.left (by
      change x.1 * (x⁻¹ : (CliffordAlgebra (Q.charFreeBaseChange A))ˣ).1 ∈ evenOdd _ (0 + 0)
      rw [Units.mul_inv, add_zero]; exact SetLike.GradedOne.one_mem)

/-- Polynomial `GSpin(Q)(A)` subgroup of `GL (Fin (2 ^ n)) A × Aˣ` over any commutative `R`-algebra
`A` (characteristic-free). -/
noncomputable def gspinMatrixSubgroup (A : Type*) [CommRing A] [Algebra R A] :
    Subgroup (GL (Fin (2 ^ n)) A × Aˣ) where
  carrier := { p | ∃ x : (CliffordAlgebra (Q.charFreeBaseChange A))ˣ,
    (p.1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) A) =
      tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q x) ∧
    (x : CliffordAlgebra (Q.charFreeBaseChange A)) ∈ even (Q.charFreeBaseChange A) ∧
    x ∈ vectorNormalizer (Q.charFreeBaseChange A) ∧
    reverse (Q := Q.charFreeBaseChange A) (x : CliffordAlgebra _) * (x : CliffordAlgebra _) =
      algebraMap A _ (p.2 : A) }
  one_mem' := ⟨1, by rw [Prod.fst_one, Units.val_one, Units.val_one, map_one,
      tensorLmulMatrix_one], (even _).one_mem, (vectorNormalizer _).one_mem, by simp⟩
  mul_mem' := by
    rintro ⟨M₁, u₁⟩ ⟨M₂, u₂⟩ ⟨x₁, hM₁, he₁, hn₁, hr₁⟩ ⟨x₂, hM₂, he₂, hn₂, hr₂⟩
    dsimp only at hM₁ hM₂ hr₁ hr₂
    refine ⟨x₁ * x₂, ?_, (even _).mul_mem he₁ he₂, (vectorNormalizer _).mul_mem hn₁ hn₂, ?_⟩
    · rw [Prod.fst_mul, Units.val_mul, Units.val_mul, map_mul, tensorLmulMatrix_mul, hM₁, hM₂]
    · rw [Prod.snd_mul, Units.val_mul, reverse.map_mul]
      calc reverse x₂.1 * reverse x₁.1 * (x₁.1 * x₂.1)
          = reverse x₂.1 * (reverse x₁.1 * x₁.1) * x₂.1 := by simp only [mul_assoc]
        _ = algebraMap A _ u₁.1 * (reverse x₂.1 * x₂.1) := by
          rw [hr₁, ← Algebra.commutes u₁.1 (reverse x₂.1), mul_assoc]
        _ = algebraMap A _ (u₁ * u₂ : Aˣ).1 := by rw [hr₂, ← map_mul, Units.val_mul]
  inv_mem' := by
    rintro ⟨M, u⟩ ⟨x, hM, he, hn, hr⟩
    dsimp only at hM hr
    refine ⟨x⁻¹, ?_, inv_even_of_even Q x he, (vectorNormalizer _).inv_mem hn, ?_⟩
    · have hinv := inv_eq_tensorLmulMatrix_of_eq Q M (charFreeBaseChangeAlgEquiv A Q x) hM
      set y := ∑ i, ((M⁻¹ : GL (Fin (2 ^ n)) A) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) A)
        i (stdCliffordOneIndex n) • ((stdCliffordBasis Q).baseChange A i)
      have hy : y =
          charFreeBaseChangeAlgEquiv A Q (x⁻¹ : (CliffordAlgebra (Q.charFreeBaseChange A))ˣ) := by
        apply (charFreeBaseChangeAlgEquiv A Q).symm.injective; rw [AlgEquiv.symm_apply_apply]
        have hxy : x.1 * ((charFreeBaseChangeAlgEquiv A Q).symm y) = 1 := by
          rw [← (charFreeBaseChangeAlgEquiv A Q).symm_apply_apply x.1, ← map_mul, hinv.2.1, map_one]
        exact (Units.inv_eq_of_mul_eq_one_right hxy).symm
      rw [Prod.fst_inv, ← hy]; exact hinv.1
    · rw [Prod.snd_inv]
      exact reverse_mul_inv_eq_algebraMap (reverse (Q := Q.charFreeBaseChange A))
        reverse.map_one (fun a b ↦ reverse.map_mul a b) x u hr

private lemma algebraMap_charFreeBaseChange_injective (A : Type*) [CommRing A] [Algebra R A] :
    Function.Injective (algebraMap A (CliffordAlgebra (Q.charFreeBaseChange A))) := by
  intro a₁ a₂ h
  have heval (a : A) : ((stdCliffordBasis Q).baseChange A).repr
      (charFreeBaseChangeAlgEquiv A Q (algebraMap A _ a)) (stdCliffordOneIndex n) = a := by
    rw [charFreeBaseChangeAlgEquiv_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      ← baseChange_stdCliffordOneIndex Q, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_eq_same]
  have h1 := congrArg (fun z ↦ ((stdCliffordBasis Q).baseChange A).repr
    (charFreeBaseChangeAlgEquiv A Q z) (stdCliffordOneIndex n)) h
  rwa [heval, heval] at h1

private lemma tensorRev_repr {A : Type*} [CommRing A] [Algebra R A]
    (x : A ⊗[R] CliffordAlgebra Q) (k : Fin (2 ^ n)) :
    ((stdCliffordBasis Q).baseChange A).repr
        (TensorProduct.map LinearMap.id (reverse (Q := Q)) x) k =
      ((stdCliffordRevMatrix Q).map (algebraMap R A) *ᵥ
        fun j ↦ ((stdCliffordBasis Q).baseChange A).repr x j) k := by
  let b := stdCliffordBasis Q; let bA := b.baseChange A
  have hlin : TensorProduct.map (LinearMap.id : A →ₗ[R] A) (reverse (Q := Q)) =
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A)
        (reverse (Q := Q))).restrictScalars R := TensorProduct.ext' fun _ _ ↦ rfl
  conv_lhs => rw [← bA.sum_repr x, hlin]
  simp only [LinearMap.coe_restrictScalars, map_sum, map_smul, Finset.sum_apply',
    Finsupp.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (algebraMap R A _)]; congr 1
  have hrev : reverse (b j) = ∑ p, stdCliffordRevMatrix Q p j • b p := by
    rw [← b.sum_repr (reverse (b j))]
    exact Finset.sum_congr rfl fun p _ ↦ by
      congr 1; exact (LinearMap.toMatrix_apply b b (reverse (Q := Q)) p j).symm
  rw [b.baseChange_apply A j, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, hrev]
  exact baseChange_repr_one_tmul_sum Q (fun p ↦ stdCliffordRevMatrix Q p j) k

/-- Characteristic-free `GSpin` normalizer subgroup of
`(CliffordAlgebra (Q.charFreeBaseChange A))ˣ`: even Clifford units normalizing `ι(A^n)` in both
directions with `reverse x * x ∈ Aˣ · 1`. -/
def gspinCliffordSubgroup (A : Type*) [CommRing A] [Algebra R A] :
    Subgroup (CliffordAlgebra (Q.charFreeBaseChange A))ˣ where
  carrier := { x | (x : CliffordAlgebra (Q.charFreeBaseChange A)) ∈ even (Q.charFreeBaseChange A) ∧
    x ∈ vectorNormalizer (Q.charFreeBaseChange A) ∧
    ∃ u : Aˣ, reverse (Q := Q.charFreeBaseChange A) (x : CliffordAlgebra _) *
      (x : CliffordAlgebra _) = algebraMap A _ (u : A) }
  one_mem' := ⟨(even _).one_mem, (vectorNormalizer _).one_mem, 1, by simp⟩
  mul_mem' := by
    rintro x₁ x₂ ⟨he₁, hn₁, u₁, hr₁⟩ ⟨he₂, hn₂, u₂, hr₂⟩
    refine ⟨(even _).mul_mem he₁ he₂, (vectorNormalizer _).mul_mem hn₁ hn₂, u₁ * u₂, ?_⟩
    rw [Units.val_mul, reverse.map_mul]
    calc reverse x₂.1 * reverse x₁.1 * (x₁.1 * x₂.1)
        = reverse x₂.1 * (reverse x₁.1 * x₁.1) * x₂.1 := by simp only [mul_assoc]
      _ = algebraMap A _ u₁.1 * (reverse x₂.1 * x₂.1) := by
        rw [hr₁, ← Algebra.commutes u₁.1 (reverse x₂.1), mul_assoc]
      _ = algebraMap A _ (u₁ * u₂ : Aˣ).1 := by rw [hr₂, ← map_mul, Units.val_mul]
  inv_mem' := by
    rintro x ⟨he, hn, u, hr⟩
    exact ⟨inv_even_of_even Q x he, (vectorNormalizer _).inv_mem hn, u⁻¹,
      reverse_mul_inv_eq_algebraMap (reverse (Q := Q.charFreeBaseChange A))
        reverse.map_one (fun a b ↦ reverse.map_mul a b) x u hr⟩

/-- Characteristic-free `Spin` normalizer subgroup (`reverse x * x = 1`). -/
def spinCliffordSubgroup (A : Type*) [CommRing A] [Algebra R A] :
    Subgroup (CliffordAlgebra (Q.charFreeBaseChange A))ˣ where
  carrier := { x | (x : CliffordAlgebra (Q.charFreeBaseChange A)) ∈ even (Q.charFreeBaseChange A) ∧
    x ∈ vectorNormalizer (Q.charFreeBaseChange A) ∧
    reverse (Q := Q.charFreeBaseChange A) (x : CliffordAlgebra _) * (x : CliffordAlgebra _) = 1 }
  one_mem' := ⟨(even _).one_mem, (vectorNormalizer _).one_mem, by simp⟩
  mul_mem' := by
    rintro x₁ x₂ ⟨he₁, hn₁, hr₁⟩ ⟨he₂, hn₂, hr₂⟩
    refine ⟨(even _).mul_mem he₁ he₂, (vectorNormalizer _).mul_mem hn₁ hn₂, ?_⟩
    calc reverse (x₁ * x₂ : _ˣ).1 * (x₁ * x₂ : _ˣ).1
        = reverse x₂.1 * (reverse x₁.1 * x₁.1) * x₂.1 := by
          rw [Units.val_mul, reverse.map_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hr₁, mul_one, hr₂]
  inv_mem' := by
    rintro x ⟨he, hn, hr⟩
    refine ⟨inv_even_of_even Q x he, (vectorNormalizer _).inv_mem hn, ?_⟩
    simpa using reverse_mul_inv_eq_algebraMap (reverse (Q := Q.charFreeBaseChange A))
      reverse.map_one (fun a b ↦ reverse.map_mul a b) x 1 (by simpa using hr)

/-- Canonical isomorphism between `gspinMatrixSubgroup Q A` and `gspinCliffordSubgroup Q A`. -/
noncomputable def gspinMatrixEquivClifford (A : Type*) [CommRing A] [Algebra R A] :
    gspinMatrixSubgroup Q A ≃* gspinCliffordSubgroup Q A := by
  let toMat (x : (CliffordAlgebra (Q.charFreeBaseChange A))ˣ) : GL (Fin (2 ^ n)) A :=
    Units.map (LinearMap.toMatrixAlgEquiv ((stdCliffordBasis Q).baseChange A)).toMonoidHom
      (Units.map (Algebra.lmul A (A ⊗[R] CliffordAlgebra Q)).toMonoidHom
        (Units.map (charFreeBaseChangeAlgEquiv A Q).toAlgHom.toMonoidHom x))
  refine
    { toFun := fun p ↦ ⟨Classical.choose p.2,
        let hp := Classical.choose_spec p.2; ⟨hp.2.1, hp.2.2.1, p.1.2, hp.2.2.2⟩⟩
      invFun := fun x ↦ ⟨(toMat x.1, Classical.choose x.2.2.2),
        ⟨x.1, rfl, x.2.1, x.2.2.1, Classical.choose_spec x.2.2.2⟩⟩
      left_inv := fun p ↦ ?_
      right_inv := fun x ↦ ?_
      map_mul' := fun p₁ p₂ ↦ ?_ }
  · obtain ⟨hxM, he, hn, hxr⟩ := Classical.choose_spec p.2
    have hy : Classical.choose p.2 ∈ gspinCliffordSubgroup Q A := ⟨he, hn, p.1.2, hxr⟩
    refine Subtype.ext (Prod.ext (Units.ext hxM.symm) (Units.ext ?_))
    exact algebraMap_charFreeBaseChange_injective Q A
      ((Classical.choose_spec hy.2.2).symm.trans hxr)
  · apply Subtype.ext; apply Units.ext
    set p : gspinMatrixSubgroup Q A := ⟨(toMat x.1, Classical.choose x.2.2.2),
      ⟨x.1, rfl, x.2.1, x.2.2.1, Classical.choose_spec x.2.2.2⟩⟩
    exact (charFreeBaseChangeAlgEquiv A Q).injective (tensorLmulMatrix_injective Q
      (Classical.choose_spec p.2).1.symm)
  · apply Subtype.ext; apply Units.ext
    set x₁ := Classical.choose p₁.2; set x₂ := Classical.choose p₂.2
    set x₁₂ := Classical.choose (p₁ * p₂).2
    have h1 : (p₁.1.1 : Matrix _ _ A) = tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q x₁) :=
      (Classical.choose_spec p₁.2).1
    have h2 : (p₂.1.1 : Matrix _ _ A) = tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q x₂) :=
      (Classical.choose_spec p₂.2).1
    have h12 : ((p₁ * p₂).1.1 : Matrix _ _ A) =
        tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q x₁₂) :=
      (Classical.choose_spec (p₁ * p₂).2).1
    apply (charFreeBaseChangeAlgEquiv A Q).injective; apply tensorLmulMatrix_injective Q
    change tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q x₁₂) =
      tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q (x₁ * x₂ : _ˣ))
    rw [← h12, Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, h1, h2, ← tensorLmulMatrix_mul,
      ← map_mul]; rfl

/-- Universal polynomial relation set in `ambientCoordHopfAlgebra R (2 ^ n)` cutting out
`gspinMatrixSubgroup Q`. -/
noncomputable def gspinRelationSet :
    Set (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) :=
  let X := PaperLib.ConstantForm.ambientGenericMatrix R (2 ^ n)
  let Xinv := X⁻¹
  let T := PaperLib.ConstantForm.ambientMultiplierT R (2 ^ n)
  let e₀ := stdCliffordOneIndex n
  let M (k : Fin (2 ^ n)) := (stdCliffordMulMatrix Q k).map (algebraMap R _)
  let Rmat := (stdCliffordRevMatrix Q).map (algebraMap R _)
  (Set.range fun ij : Fin (2 ^ n) × Fin (2 ^ n) ↦
    X ij.1 ij.2 - (∑ k, X k e₀ • M k) ij.1 ij.2) ∪
  { f | ∃ s : Finset (Fin n), Odd s.card ∧ f = X (finsetCardEquiv n s) e₀ } ∪
  { f | ∃ (r : Fin n) (s : Finset (Fin n)), s.card ≠ 1 ∧
      f = (X * M (finsetCardEquiv n {r}) * Xinv) (finsetCardEquiv n s) e₀ } ∪
  { f | ∃ (r : Fin n) (s : Finset (Fin n)), s.card ≠ 1 ∧
      f = (Xinv * M (finsetCardEquiv n {r}) * X) (finsetCardEquiv n s) e₀ } ∪
  Set.range fun i : Fin (2 ^ n) ↦
    ((∑ k, (Rmat *ᵥ fun j ↦ X j e₀) k • M k) * X) i e₀ - if i = e₀ then T else 0

private lemma map_sum_smul_mulMatrix {A : Type*} [CommRing A] [Algebra R A]
    (ψ : PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n) →ₐ[R] A)
    (v : Fin (2 ^ n) → PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n))
    (w : Fin (2 ^ n) → A) (hw : ∀ k, ψ (v k) = w k) :
    (∑ k, v k • (stdCliffordMulMatrix Q k).map (algebraMap R _)).map ψ =
      ∑ k, w k • (stdCliffordMulMatrix Q k).map (algebraMap R A) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    AlgHom.commutes, hw]

private theorem mem_gspinMatrixSubgroup_iff_span_le_ker {A : Type*} [CommRing A] [Algebra R A]
    (ψ : WithConv (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n) →ₐ[R] A)) :
    PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ ∈ gspinMatrixSubgroup Q A ↔
      Ideal.span (gspinRelationSet Q) ≤ RingHom.ker ψ.ofConv.toRingHom := by
  let p := PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ
  let bA := (stdCliffordBasis Q).baseChange A; let e₀ := stdCliffordOneIndex n
  let X := PaperLib.ConstantForm.ambientGenericMatrix R (2 ^ n)
  let Mmat (k : Fin (2 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n))
      (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) :=
    (stdCliffordMulMatrix Q k).map (algebraMap R _)
  let Rmat : Matrix (Fin (2 ^ n)) (Fin (2 ^ n))
      (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) :=
    (stdCliffordRevMatrix Q).map (algebraMap R _)
  have hXmap : X.map ψ.ofConv = (p.1 : Matrix _ _ A) :=
    (PaperLib.ConstantForm.coe_fst_ambientPointsMulEquiv_apply R (2 ^ n) ψ).symm
  have hXinv_map : X⁻¹.map ψ.ofConv = ((p.1⁻¹ : GL (Fin (2 ^ n)) A) : Matrix _ _ A) := by
    have hmul : X.map ψ.ofConv * X⁻¹.map ψ.ofConv = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _
        (PaperLib.ConstantForm.isUnit_det_ambientGenericMatrix R (2 ^ n)), Matrix.map_one _
        (map_zero _) (map_one _)]
    rw [hXmap] at hmul; exact Matrix.inv_eq_right_inv hmul ▸ (Matrix.coe_units_inv p.1).symm
  have hTmap : ψ.ofConv (PaperLib.ConstantForm.ambientMultiplierT R (2 ^ n)) = (p.2 : A) :=
    (PaperLib.ConstantForm.coe_snd_ambientPointsMulEquiv_apply R (2 ^ n) ψ).symm
  have hMmap (k : Fin (2 ^ n)) : (Mmat k).map ψ.ofConv =
      (stdCliffordMulMatrix Q k).map (algebraMap R A) := by
    ext i j; simp only [Mmat, Matrix.map_apply, AlgHom.commutes]
  have hRmap : Rmat.map ψ.ofConv = (stdCliffordRevMatrix Q).map (algebraMap R A) := by
    ext i j; simp only [Rmat, Matrix.map_apply, AlgHom.commutes]
  rw [Ideal.span_le]
  let x₀ : A ⊗[R] CliffordAlgebra Q := ∑ k, (p.1 : Matrix _ _ A) k e₀ • bA k
  have hx₀_repr (k : Fin (2 ^ n)) : bA.repr x₀ k = (p.1 : Matrix _ _ A) k e₀ := by
    rw [map_sum, Finset.sum_apply', Finset.sum_eq_single k]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro j _ hjk
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ absurd h hjk)
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hL_x₀ : tensorLmulMatrix Q x₀ =
      ∑ k, (p.1 : Matrix _ _ A) k e₀ • (stdCliffordMulMatrix Q k).map (algebraMap R A) := by
    rw [tensorLmulMatrix_eq_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hx₀_repr]
  have hIota (r : Fin n) : (stdCliffordMulMatrix Q (finsetCardEquiv n {r})).map (algebraMap R A) =
      tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q
        (ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1))) := by
    have h1 : charFreeBaseChangeAlgEquiv A Q (ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1)) =
        bA (finsetCardEquiv n {r}) := by
      rw [charFreeBaseChangeAlgEquiv_apply, charFreeToBaseChange_ι_tmul,
        Module.Basis.baseChange_apply, stdCliffordBasis_singleton]
    rw [h1, tensorLmulMatrix_eq_sum, bA.repr_self, Finset.sum_eq_single (finsetCardEquiv n {r})]
    · rw [Finsupp.single_eq_same, one_smul]
    · intro k _ hkr
      rw [Finsupp.single_apply]
      have hne : finsetCardEquiv n {r} ≠ k := Ne.symm hkr
      simp only [hne, ite_false, zero_smul]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  have hXcol (k : Fin (2 ^ n)) : ψ.ofConv (X k e₀) = (p.1 : Matrix _ _ A) k e₀ := by
    rw [← Matrix.map_apply (M := X) (f := ψ.ofConv), hXmap]
  have hRcol (k : Fin (2 ^ n)) : ψ.ofConv ((Rmat *ᵥ fun j ↦ X j e₀) k) =
      ((stdCliffordRevMatrix Q).map (algebraMap R A) *ᵥ fun j ↦ (p.1 : Matrix _ _ A) j e₀) k := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.map_apply (M := Rmat) (f := ψ.ofConv), hRmap, hXcol]
  have hrev_eval (x : (CliffordAlgebra (Q.charFreeBaseChange A))ˣ)
      (hM : (p.1 : Matrix _ _ A) = tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q x))
      (hx_eq : charFreeBaseChangeAlgEquiv A Q x = x₀) (i : Fin (2 ^ n)) :
      ψ.ofConv (((∑ k, (Rmat *ᵥ fun j ↦ X j e₀) k • Mmat k) * X) i e₀) =
        bA.repr (charFreeBaseChangeAlgEquiv A Q (reverse x.1 * x.1)) i := by
    have hrev_mat : ∑ k, ((stdCliffordRevMatrix Q).map (algebraMap R A) *ᵥ
          fun j ↦ (p.1 : Matrix _ _ A) j e₀) k • (stdCliffordMulMatrix Q k).map (algebraMap R A) =
        tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q (reverse x.1)) := by
      rw [charFreeBaseChangeAlgEquiv_apply, charFreeToBaseChange_reverse,
        ← charFreeBaseChangeAlgEquiv_apply, hx_eq, tensorLmulMatrix_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tensorRev_repr]; congr 2; ext j; exact (hx₀_repr j).symm
    rw [← Matrix.map_apply (M := (∑ k, (Rmat *ᵥ fun j ↦ X j e₀) k • Mmat k) * X) (f := ψ.ofConv),
      Matrix.map_mul, map_sum_smul_mulMatrix Q ψ.ofConv _ _ hRcol, hXmap, hrev_mat, hM,
      ← tensorLmulMatrix_mul, ← map_mul, tensorLmulMatrix_col_one]
  constructor
  · rintro ⟨x, hM, he, hn, hr⟩ f hf
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hx_eq : charFreeBaseChangeAlgEquiv A Q x = x₀ := by
      apply bA.repr.injective; ext k; rw [hx₀_repr, hM, tensorLmulMatrix_col_one]
    have hMinv : ((p.1⁻¹ : GL (Fin (2 ^ n)) A) : Matrix _ _ A) =
        tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q (x⁻¹ : _ˣ)) := by
      have hmul : (p.1 : Matrix _ _ A) *
          tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q (x⁻¹ : _ˣ)) = 1 := by
        rw [hM, ← tensorLmulMatrix_mul, ← map_mul, Units.mul_inv, map_one, tensorLmulMatrix_one]
      rw [Matrix.coe_units_inv, Matrix.inv_eq_right_inv hmul]
    rcases hf with (((⟨⟨i, j⟩, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨r, s, hs, rfl⟩) | ⟨r, s, hs, rfl⟩) |
      ⟨i, rfl⟩
    · rw [map_sub, sub_eq_zero, ← Matrix.map_apply (M := X) (f := ψ.ofConv), hXmap,
        ← Matrix.map_apply (M := ∑ k, X k e₀ • Mmat k) (f := ψ.ofConv),
        map_sum_smul_mulMatrix Q ψ.ofConv _ _ hXcol]
      exact congrFun (congrFun (hM.trans (hx_eq ▸ hL_x₀)) i) j
    · rw [← Matrix.map_apply (M := X) (f := ψ.ofConv), hXmap, ← hx₀_repr, ← hx_eq]
      exact (mem_even_iff_stdCliffordBasis_repr Q _).mp
        (by rw [AlgEquiv.symm_apply_apply]; exact he) s hs
    · have hconj : (X * Mmat (finsetCardEquiv n {r}) * X⁻¹).map ψ.ofConv =
          tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q
            (x.1 * ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1) * (x⁻¹ : _ˣ).1)) := by
        rw [Matrix.map_mul, Matrix.map_mul, hXmap, hMmap, hXinv_map, hM, hIota, hMinv,
          ← tensorLmulMatrix_mul, ← tensorLmulMatrix_mul, ← map_mul, ← map_mul]
      rw [← Matrix.map_apply (M := X * Mmat (finsetCardEquiv n {r}) * X⁻¹) (f := ψ.ofConv),
        hconj, tensorLmulMatrix_col_one]
      have hmv : x.1 * ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1) * (x⁻¹ : _ˣ).1 ∈
          LinearMap.range (ι (Q.charFreeBaseChange A)) := by
        have hix : involute (Q := Q.charFreeBaseChange A) x.1 = x.1 :=
          involute_eq_of_mem_even (by rw [← even_toSubmodule]; exact he)
        rw [← hix]; exact ((mem_vectorNormalizer_iff _ x).mp hn).1 _
      exact (mem_range_iota_iff_stdCliffordBasis_repr Q _).mp
        (by rw [AlgEquiv.symm_apply_apply]; exact hmv) s hs
    · have hconj : (X⁻¹ * Mmat (finsetCardEquiv n {r}) * X).map ψ.ofConv =
          tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv A Q
            ((x⁻¹ : _ˣ).1 * ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1) * x.1)) := by
        rw [Matrix.map_mul, Matrix.map_mul, hXinv_map, hMmap, hXmap, hMinv, hIota, hM,
          ← tensorLmulMatrix_mul, ← tensorLmulMatrix_mul, ← map_mul, ← map_mul]
      rw [← Matrix.map_apply (M := X⁻¹ * Mmat (finsetCardEquiv n {r}) * X) (f := ψ.ofConv),
        hconj, tensorLmulMatrix_col_one]
      have hmv : (x⁻¹ : _ˣ).1 * ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1) * x.1 ∈
          LinearMap.range (ι (Q.charFreeBaseChange A)) := by
        have hix : involute (Q := Q.charFreeBaseChange A) (x⁻¹ : _ˣ).1 = (x⁻¹ : _ˣ).1 :=
          involute_eq_of_mem_even (by rw [← even_toSubmodule]; exact inv_even_of_even Q x he)
        rw [← hix]; exact ((mem_vectorNormalizer_iff _ x).mp hn).2 _
      exact (mem_range_iota_iff_stdCliffordBasis_repr Q _).mp
        (by rw [AlgEquiv.symm_apply_apply]; exact hmv) s hs
    · rw [map_sub, sub_eq_zero, hrev_eval x hM hx_eq i, hr, charFreeBaseChangeAlgEquiv_apply,
        AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← baseChange_stdCliffordOneIndex Q,
        map_smul, bA.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
      by_cases hi : i = e₀
      · subst hi; simp only [e₀, ite_true]; exact hTmap.symm
      · simp only [e₀] at hi; simp only [hi, Ne.symm hi, ite_false, map_zero]
  · intro hker
    have hM_eq : (p.1 : Matrix _ _ A) = tensorLmulMatrix Q x₀ := by
      rw [hL_x₀]; ext i j
      have h0 := RingHom.mem_ker.mp (hker (Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero] at h0
      rw [← Matrix.map_apply (M := X) (f := ψ.ofConv), hXmap,
        ← Matrix.map_apply (M := ∑ k, X k e₀ • Mmat k) (f := ψ.ofConv),
        map_sum_smul_mulMatrix Q ψ.ofConv _ _ hXcol] at h0
      exact h0
    obtain ⟨hMinv, hxy, hyx⟩ := inv_eq_tensorLmulMatrix_of_eq Q p.1 x₀ hM_eq
    set y₀ := ∑ i, ((p.1⁻¹ : GL (Fin (2 ^ n)) A) : Matrix _ _ A) i e₀ • bA i
    let x : (CliffordAlgebra (Q.charFreeBaseChange A))ˣ :=
      { val := (charFreeBaseChangeAlgEquiv A Q).symm x₀
        inv := (charFreeBaseChangeAlgEquiv A Q).symm y₀
        val_inv := by rw [← map_mul, hxy, map_one]
        inv_val := by rw [← map_mul, hyx, map_one] }
    have hx_val : charFreeBaseChangeAlgEquiv A Q x = x₀ := AlgEquiv.apply_symm_apply _ _
    have hx_inv : charFreeBaseChangeAlgEquiv A Q (x⁻¹ : _ˣ) = y₀ := AlgEquiv.apply_symm_apply _ _
    have he : x.1 ∈ even (Q.charFreeBaseChange A) := by
      refine (mem_even_iff_stdCliffordBasis_repr Q x₀).mpr fun s hs ↦ ?_
      have h0 := RingHom.mem_ker.mp (hker (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩)))))
      rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← Matrix.map_apply (M := X) (f := ψ.ofConv), hXmap, ← hx₀_repr] at h0
    have hn : x ∈ vectorNormalizer (Q.charFreeBaseChange A) := by
      have hinv_x : involute x.1 = x.1 :=
        involute_eq_of_mem_even (by rw [← even_toSubmodule]; exact he)
      have hinv_xi : involute (x⁻¹ : _ˣ).1 = (x⁻¹ : _ˣ).1 :=
        involute_eq_of_mem_even (by rw [← even_toSubmodule]; exact inv_even_of_even Q x he)
      have hconj_b (r : Fin n) :
          x.1 * ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1) * (x⁻¹ : _ˣ).1 ∈
            LinearMap.range (ι (Q.charFreeBaseChange A)) ∧
          (x⁻¹ : _ˣ).1 * ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1) * x.1 ∈
            LinearMap.range (ι (Q.charFreeBaseChange A)) := by
        constructor
        · rw [← (charFreeBaseChangeAlgEquiv A Q).symm_apply_apply (x.1 * _ * _),
            mem_range_iota_iff_stdCliffordBasis_repr]
          intro s hs
          have h0 := RingHom.mem_ker.mp (hker (Or.inl (Or.inl (Or.inr ⟨r, s, hs, rfl⟩))))
          rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            ← Matrix.map_apply (M := X * Mmat (finsetCardEquiv n {r}) * X⁻¹) (f := ψ.ofConv),
            Matrix.map_mul, Matrix.map_mul, hXmap, hMmap, hXinv_map, hM_eq, hIota, hMinv, ← hx_val,
            ← hx_inv, ← tensorLmulMatrix_mul, ← tensorLmulMatrix_mul, ← map_mul, ← map_mul,
            tensorLmulMatrix_col_one] at h0
        · rw [← (charFreeBaseChangeAlgEquiv A Q).symm_apply_apply ((x⁻¹ : _ˣ).1 * _ * _),
            mem_range_iota_iff_stdCliffordBasis_repr]
          intro s hs
          have h0 := RingHom.mem_ker.mp (hker (Or.inl (Or.inr ⟨r, s, hs, rfl⟩)))
          rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            ← Matrix.map_apply (M := X⁻¹ * Mmat (finsetCardEquiv n {r}) * X) (f := ψ.ofConv),
            Matrix.map_mul, Matrix.map_mul, hXinv_map, hMmap, hXmap, hMinv, hIota, hM_eq, ← hx_inv,
            ← hx_val, ← tensorLmulMatrix_mul, ← tensorLmulMatrix_mul, ← map_mul, ← map_mul,
            tensorLmulMatrix_col_one] at h0
      have hspan_m (c₁ c₂ : CliffordAlgebra (Q.charFreeBaseChange A))
          (hc : ∀ r : Fin n, c₁ * ι (Q.charFreeBaseChange A) (1 ⊗ₜ[R] Pi.single r 1) * c₂ ∈
            LinearMap.range (ι (Q.charFreeBaseChange A))) (m : A ⊗[R] (Fin n → R)) :
          c₁ * ι (Q.charFreeBaseChange A) m * c₂ ∈ LinearMap.range (ι (Q.charFreeBaseChange A))
          := by
        induction m using TensorProduct.inductionOn with
        | add _ _ ih₁ ih₂ => rw [map_add, mul_add, add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | tmul a v =>
          have hv : a ⊗ₜ[R] v = ∑ r : Fin n, (a * algebraMap R A (v r)) •
              ((1 : A) ⊗ₜ[R] Pi.single r (1 : R)) := by
            have hv0 : v = ∑ r : Fin n, v r • Pi.single r (1 : R) := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hv0, TensorProduct.tmul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
                mul_comm (algebraMap R A (v r)) a, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hv, map_sum, Finset.mul_sum, Finset.sum_mul]
          refine Submodule.sum_mem _ fun r _ ↦ ?_
          rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          exact Submodule.smul_mem _ _ (hc r)
      exact (mem_vectorNormalizer_iff _ x).mpr
        ⟨fun m ↦ by rw [hinv_x]; exact hspan_m _ _ (fun r ↦ (hconj_b r).1) m,
         fun m ↦ by rw [hinv_xi]; exact hspan_m _ _ (fun r ↦ (hconj_b r).2) m⟩
    have hr : reverse x.1 * x.1 = algebraMap A _ (p.2 : A) := by
      apply (charFreeBaseChangeAlgEquiv A Q).injective; apply bA.repr.injective; ext i
      have h0 := RingHom.mem_ker.mp (hker (Or.inr ⟨i, rfl⟩))
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, sub_eq_zero,
        hrev_eval x (hx_val.symm ▸ hM_eq) hx_val i] at h0
      rw [h0, charFreeBaseChangeAlgEquiv_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        ← baseChange_stdCliffordOneIndex Q, map_smul, bA.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.single_apply]
      by_cases hi : i = e₀
      · subst hi; simp only [e₀, ite_true]; exact hTmap
      · simp only [e₀] at hi; simp only [hi, Ne.symm hi, ite_false, map_zero]
    exact ⟨x, hx_val.symm ▸ hM_eq, he, hn, hr⟩

/-- Hopf ideal in `ambientCoordHopfAlgebra R (2 ^ n)` cutting out `GSpin(Q)` over any `R`. -/
noncomputable def gspinHopfIdeal :
    TauCeti.HopfIdeal R (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) :=
  TauCeti.HopfIdeal.ofIdealOfPointsSubgroup (Ideal.span (gspinRelationSet Q))
    (fun A ↦ (gspinMatrixSubgroup Q A).comap
      (PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) (A := A)).toMonoidHom)
    (fun A ψ ↦ by
      change PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ ∈ gspinMatrixSubgroup Q A ↔ _
      exact mem_gspinMatrixSubgroup_iff_span_le_ker Q ψ)

private lemma gspinHopfIdeal_toIdeal :
    (gspinHopfIdeal Q).toIdeal = Ideal.span (gspinRelationSet Q) :=
  TauCeti.HopfIdeal.ofIdealOfPointsSubgroup_toIdeal _ _ _

/-- Coordinate Hopf `R`-algebra $\mathcal{O}(\mathrm{GSpin}(Q))$ over any commutative ring `R`. -/
noncomputable abbrev gspinCoordHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.quotient (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n))
    (gspinHopfIdeal Q)

/-- Characteristic-free **general spin affine group scheme** $\mathrm{GSpin}(Q) \to
\mathrm{Spec}(R)$. -/
noncomputable abbrev gspinGroupScheme : Grp (Over (Spec (CommRingCat.of R))) :=
  TauCeti.CommHopfAlgCat.quotientSpec (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n))
    (gspinHopfIdeal Q)

/-- Universal functor-of-points group isomorphism
$\mathrm{Hom}_{R\text{-}\mathrm{Alg}}(\mathcal{O}(\mathrm{GSpin}(Q)), A) \simeq^*
\mathrm{GSpin}^{\mathrm{norm}}(Q_A)$ over every commutative `R`-algebra `A`. -/
noncomputable def gspinPointsMulEquiv {A : Type v} [CommRing A] [Algebra R A] :
    WithConv (gspinCoordHopfAlgebra Q →ₐ[R] A) ≃* gspinCliffordSubgroup Q A :=
  ((TauCeti.CommHopfAlgCat.quotientPointsSubgroupIso
      (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) (gspinHopfIdeal Q)
      (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    { toFun := fun g ↦ ⟨PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) g.1,
        (mem_gspinMatrixSubgroup_iff_span_le_ker Q g.1).mpr fun x hx ↦
          RingHom.mem_ker.mpr ((TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp
            g.2 x (TauCeti.HopfIdeal.mem_toIdeal.mp ((gspinHopfIdeal_toIdeal Q).symm ▸ hx)))⟩
      invFun := fun p ↦ ⟨(PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n)).symm p.1,
        (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun _ hx ↦
          RingHom.mem_ker.mp (((mem_gspinMatrixSubgroup_iff_span_le_ker Q _).mp
            (((PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n)).apply_symm_apply p.1).symm ▸
              p.2)) ((gspinHopfIdeal_toIdeal Q) ▸ TauCeti.HopfIdeal.mem_toIdeal.mpr hx))⟩
      left_inv := fun g ↦ Subtype.ext
        ((PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n)).symm_apply_apply g.1)
      right_inv := fun p ↦ Subtype.ext
        ((PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n)).apply_symm_apply p.1)
      map_mul' := fun g h ↦ Subtype.ext (map_mul _ g.1 h.1) }).trans
    (gspinMatrixEquivClifford Q A)

/-- Spinor norm coordinate Hopf morphism $\nu_Q^* : R[T, T^{-1}] \to \mathcal{O}(\mathrm{GSpin}(Q))$
representing $\nu_Q : \mathrm{GSpin}(Q) \to \mathbb{G}_{m,R}$. -/
noncomputable def gspinNormCoordHom :
    _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ gspinCoordHopfAlgebra Q :=
  _root_.CommHopfAlgCat.ofHom (TauCeti.Bialgebra.TensorProduct.includeRight (R := R)
    (H₁ := TauCeti.GeneralLinear.coordinateHopfAlgebra R (2 ^ n)) (H₂ := R[T;T⁻¹])) ≫
    _root_.CommHopfAlgCat.mkQuotient
      (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) (gspinHopfIdeal Q)

private lemma gspinNormCoordHom_hom_apply (f : R[T;T⁻¹]) :
    (gspinNormCoordHom Q).hom f =
      (_root_.CommHopfAlgCat.mkQuotient
        (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) (gspinHopfIdeal Q)).hom
        ((1 : TauCeti.GeneralLinear.coordinateHopfAlgebra R (2 ^ n)) ⊗ₜ[R] f) := by
  change ((_root_.CommHopfAlgCat.mkQuotient _ (gspinHopfIdeal Q)).hom.comp
    (TauCeti.Bialgebra.TensorProduct.includeRight (R := R))) f = _
  rw [BialgHom.comp_apply, TauCeti.Bialgebra.TensorProduct.includeRight_apply]

/-- Kernel Hopf ideal $I_{\mathrm{Spin}}(Q) = \ker_{\mathrm{Hopf}}(\nu_Q^*)$ cutting out
`Spin(Q)` inside `GSpin(Q)`. -/
noncomputable abbrev spinHopfIdeal : TauCeti.HopfIdeal R (gspinCoordHopfAlgebra Q) :=
  TauCeti.CommHopfAlgCat.kernelHopfIdeal (gspinNormCoordHom Q)

/-- Coordinate Hopf `R`-algebra $\mathcal{O}(\mathrm{Spin}(Q))$ over any commutative ring `R`. -/
noncomputable abbrev spinCoordHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.quotient (gspinCoordHopfAlgebra Q) (spinHopfIdeal Q)

/-- Characteristic-free **spin affine group scheme** $\mathrm{Spin}(Q) \to \mathrm{Spec}(R)$. -/
noncomputable abbrev spinGroupScheme : Grp (Over (Spec (CommRingCat.of R))) :=
  TauCeti.CommHopfAlgCat.quotientSpec (gspinCoordHopfAlgebra Q) (spinHopfIdeal Q)

/-- Scheme-theoretic identification of `spinGroupScheme Q` with the kernel of `gspinNormCoordHom`.
-/
noncomputable def spinGroupSchemeIsoKernelNorm :
    spinGroupScheme Q ≅ TauCeti.CommHopfAlgCat.kernelSpec (gspinNormCoordHom Q) :=
  Iso.refl _

/-- Cartesian pullback square exhibiting `spinGroupScheme Q` as the scheme-theoretic fiber of
$\nu_Q : \mathrm{GSpin}(Q) \to \mathbb{G}_{m,R}$ over the identity section. -/
theorem isPullback_spinGroupScheme :
    IsPullback (TauCeti.CommHopfAlgCat.kernelSpecι (gspinNormCoordHom Q))
      (0 : spinGroupScheme Q ⟶ Grp.trivial (Over (Spec (CommRingCat.of R))))
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (gspinNormCoordHom Q).op)
      (0 : Grp.trivial (Over (Spec (CommRingCat.of R))) ⟶
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
          (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹]))) :=
  TauCeti.CommHopfAlgCat.isPullback_kernelSpec (gspinNormCoordHom Q)

private theorem mem_spinQuotientPointsSubgroup_iff {A : Type v} [CommRing A] [Algebra R A]
    (g : WithConv (gspinCoordHopfAlgebra Q →ₐ[R] A)) :
    g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup (gspinCoordHopfAlgebra Q)
        (spinHopfIdeal Q) (CommAlgCat.of R A) ↔
      reverse (Q := Q.charFreeBaseChange A) ((gspinPointsMulEquiv Q g).1 : CliffordAlgebra _) *
        ((gspinPointsMulEquiv Q g).1 : CliffordAlgebra _) = 1 := by
  rw [← TauCeti.CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff]
  let ψ : WithConv (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n) →ₐ[R] A) :=
    toConv (g.ofConv.comp
      ((_root_.CommHopfAlgCat.mkQuotient _ (gspinHopfIdeal Q)).hom :
        PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n) →ₐ[R] gspinCoordHopfAlgebra Q))
  have hψ_mem : PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ ∈
      gspinMatrixSubgroup Q A :=
    (mem_gspinMatrixSubgroup_iff_span_le_ker Q ψ).mpr fun x hx ↦ by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, WithConv.ofConv_toConv,
        AlgHom.comp_apply, BialgHom.coe_toAlgHom,
        (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr
          (TauCeti.HopfIdeal.mem_toIdeal.mp ((gspinHopfIdeal_toIdeal Q).symm ▸ hx)), map_zero]
  have hq_val :
      ((TauCeti.CommHopfAlgCat.quotientPointsSubgroupIso
          (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) (gspinHopfIdeal Q)
          (CommAlgCat.of R A)).groupIsoToMulEquiv g).1 = ψ := by
    have h1 := congrArg Subtype.val (TauCeti.CommHopfAlgCat.quotientPointsSubgroupIso_hom_apply
      (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) (gspinHopfIdeal Q)
      (CommAlgCat.of R A) g)
    dsimp only at h1
    exact h1.trans (TauCeti.CommHopfAlgCat.quotientPointsHom_apply
      (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) (gspinHopfIdeal Q)
      (CommAlgCat.of R A) g)
  have hpt_eq :
      ((PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n)
        ((TauCeti.CommHopfAlgCat.quotientPointsSubgroupIso
          (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n)) (gspinHopfIdeal Q)
          (CommAlgCat.of R A)).groupIsoToMulEquiv g).1) : GL (Fin (2 ^ n)) A × Aˣ) =
      PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ :=
    congrArg (PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n)) hq_val
  have hg_eq : (gspinPointsMulEquiv Q g).1 = (gspinMatrixEquivClifford Q A ⟨_, hψ_mem⟩).1 := by
    rw [gspinPointsMulEquiv, MulEquiv.trans_apply]
    exact congrArg (fun p ↦ (gspinMatrixEquivClifford Q A p).1) (Subtype.ext hpt_eq)
  have hx_spec :
      reverse (Q := Q.charFreeBaseChange A) ((gspinMatrixEquivClifford Q A ⟨_, hψ_mem⟩).1 :
          CliffordAlgebra _) *
        ((gspinMatrixEquivClifford Q A ⟨_, hψ_mem⟩).1 : CliffordAlgebra _) =
      algebraMap A _ ((PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ).2 : A) :=
    (Classical.choose_spec hψ_mem).2.2.2
  rw [hg_eq, hx_spec,
    ← map_one (algebraMap A (CliffordAlgebra (Q.charFreeBaseChange A))),
    (algebraMap_charFreeBaseChange_injective Q A).eq_iff]
  have hu : ((PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ).2 : A) =
      (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)
        (toConv (g.ofConv.comp ((gspinNormCoordHom Q).hom :
          R[T;T⁻¹] →ₐ[R] gspinCoordHopfAlgebra Q))) : A) := by
    rw [PaperLib.ConstantForm.coe_snd_ambientPointsMulEquiv_apply,
      TauCeti.MultiplicativeGroup.pointsMulEquiv_apply, TauCeti.laurentEvalEquiv_symm_apply,
      WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.comp_apply]
    congr 1
    rw [PaperLib.ConstantForm.ambientMultiplierT_def, Algebra.TensorProduct.includeRight_apply]
    exact (gspinNormCoordHom_hom_apply Q (LaurentPolynomial.T 1)).symm
  rw [hu]
  constructor
  · intro h1
    have h1' : toConv (g.ofConv.comp ((gspinNormCoordHom Q).hom :
        R[T;T⁻¹] →ₐ[R] gspinCoordHopfAlgebra Q)) = 1 := h1
    rw [h1', map_one, Units.val_one]
  · intro h1
    apply (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).injective
    apply Units.ext
    rw [map_one, Units.val_one]
    exact h1

/-- Universal functor-of-points group isomorphism
$\mathrm{Hom}_{R\text{-}\mathrm{Alg}}(\mathcal{O}(\mathrm{Spin}(Q)), A) \simeq^*
\mathrm{Spin}^{\mathrm{norm}}(Q_A)$ over every commutative `R`-algebra `A`. -/
noncomputable def spinPointsMulEquiv {A : Type v} [CommRing A] [Algebra R A] :
    WithConv (spinCoordHopfAlgebra Q →ₐ[R] A) ≃* spinCliffordSubgroup Q A :=
  (TauCeti.CommHopfAlgCat.quotientPointsSubgroupIso (gspinCoordHopfAlgebra Q)
      (spinHopfIdeal Q) (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    { toFun := fun g ↦ ⟨(gspinPointsMulEquiv Q g.1).1,
        (gspinPointsMulEquiv Q g.1).2.1, (gspinPointsMulEquiv Q g.1).2.2.1,
        (mem_spinQuotientPointsSubgroup_iff Q g.1).mp g.2⟩
      invFun := fun x ↦
        let gx : gspinCliffordSubgroup Q A := ⟨x.1, x.2.1, x.2.2.1, 1, by simpa using x.2.2.2⟩
        ⟨(gspinPointsMulEquiv Q).symm gx, (mem_spinQuotientPointsSubgroup_iff Q _).mpr (by
          rw [MulEquiv.apply_symm_apply]; exact x.2.2.2)⟩
      left_inv := fun g ↦ by
        dsimp only; apply Subtype.ext; apply (gspinPointsMulEquiv Q).injective
        rw [MulEquiv.apply_symm_apply]
      right_inv := fun x ↦ by
        dsimp only; apply Subtype.ext
        let gx : gspinCliffordSubgroup Q A := ⟨x.1, x.2.1, x.2.2.1, 1, by simpa using x.2.2.2⟩
        have h := congrArg Subtype.val ((gspinPointsMulEquiv Q).apply_symm_apply gx)
        exact h
      map_mul' := fun g h ↦ by
        dsimp only; apply Subtype.ext
        have hm := congrArg Subtype.val (map_mul (gspinPointsMulEquiv Q) g.1 h.1)
        exact hm }

private noncomputable def gspinScalarAmbientHom :
    PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n) →ₐc[R] R[T;T⁻¹] :=
  (Bialgebra.mulBialgHom R R[T;T⁻¹]).comp
    (Bialgebra.TensorProduct.map
      (TauCeti.GeneralLinear.weightCocharacter (R := R) (fun _ : Fin (2 ^ n) ↦ (1 : ℤ)))
      (AddMonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.mulRight (2 : ℤ))))

private lemma gspinHopfIdeal_le_ker_gspinScalarAmbientHom :
    (gspinHopfIdeal Q).toIdeal ≤
      RingHom.ker (gspinScalarAmbientHom (R := R) (n := n)).toAlgHom.toRingHom := by
  let σ := gspinScalarAmbientHom (R := R) (n := n)
  let ψ : WithConv (PaperLib.ConstantForm.ambientCoordHopfAlgebra R (2 ^ n) →ₐ[R] R[T;T⁻¹]) :=
    BialgHom.mapDomain σ (toConv (AlgHom.id R R[T;T⁻¹]))
  have hmem : PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ ∈
      gspinMatrixSubgroup Q R[T;T⁻¹] := by
    let u := TauCeti.MultiplicativeGroup.pointsMulEquiv (R := R) (toConv (AlgHom.id R R[T;T⁻¹]))
    let x : (CliffordAlgebra (Q.charFreeBaseChange R[T;T⁻¹]))ˣ :=
      Units.map (algebraMap R[T;T⁻¹] _).toMonoidHom u
    have hu1 : (u : R[T;T⁻¹]) = LaurentPolynomial.T 1 := by
      dsimp only [u]
      rw [TauCeti.MultiplicativeGroup.pointsMulEquiv_apply, TauCeti.laurentEvalEquiv_symm_apply]
      rfl
    have hpt : PaperLib.ConstantForm.ambientPointsMulEquiv R (2 ^ n) ψ =
        (TauCeti.diagGL (fun _ : Fin (2 ^ n) ↦ u), u ^ 2) := by
      let eProd := TauCeti.AffineGroup.Product.pointsMulEquiv (R := R)
        (H₁ := TauCeti.GeneralLinear.coordinateHopfAlgebra R (2 ^ n))
        (H₂ := R[T;T⁻¹]) (A := R[T;T⁻¹])
      have hc : ψ = eProd.symm
          (BialgHom.mapDomain (TauCeti.GeneralLinear.weightCocharacter (R := R)
              (fun _ ↦ (1 : ℤ))) (toConv (AlgHom.id R R[T;T⁻¹])),
            BialgHom.mapDomain (AddMonoidAlgebra.mapDomainBialgHom R
              (AddMonoidHom.mulRight (2 : ℤ))) (toConv (AlgHom.id R R[T;T⁻¹]))) := by
        apply WithConv.ofConv_injective; apply Algebra.TensorProduct.ext'; intro a b
        simp [ψ, σ, gspinScalarAmbientHom, eProd, BialgHom.mapDomain_apply,
          Algebra.TensorProduct.productMap_apply_tmul]
      rw [hc]; apply Prod.ext
      · change TauCeti.GeneralLinear.pointsMulEquiv (2 ^ n) ((eProd (eProd.symm _)).1) = _
        rw [MulEquiv.apply_symm_apply, TauCeti.GeneralLinear.mapDomain_weightCocharacter,
          TauCeti.GeneralLinear.pointsMulEquiv_weightCocharacterPoints]
        congr 1; ext i; simp [u]
      · change TauCeti.MultiplicativeGroup.pointsMulEquiv ((eProd (eProd.symm _)).2) = _
        rw [MulEquiv.apply_symm_apply]; apply Units.ext
        simp only [TauCeti.MultiplicativeGroup.pointsMulEquiv_apply,
          TauCeti.laurentEvalEquiv_symm_apply, BialgHom.mapDomain_apply, AlgHom.comp_apply,
          AlgHom.id_apply, BialgHom.coe_toAlgHom, Units.val_pow_eq_pow_val]
        have hT1 : (LaurentPolynomial.T 1 : R[T;T⁻¹]) =
            AddMonoidAlgebra.single (1 : ℤ) (1 : R) := by
          simp [LaurentPolynomial.single_eq_C_mul_T]
        have hT2 : (AddMonoidAlgebra.single (2 : ℤ) (1 : R) : R[T;T⁻¹]) =
            LaurentPolynomial.T 2 := by
          simp [LaurentPolynomial.single_eq_C_mul_T]
        rw [hT1, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.mulRight_apply,
          one_mul, hT2, hu1, show (2 : ℤ) = 1 + 1 by rfl, LaurentPolynomial.T_add, sq]
    refine ⟨x, ?_, SetLike.algebraMap_mem_graded _ _, ?_, ?_⟩
    · rw [hpt]; dsimp only [x]
      have hx_alg : charFreeBaseChangeAlgEquiv R[T;T⁻¹] Q (algebraMap R[T;T⁻¹] _ (u : R[T;T⁻¹])) =
          (u : R[T;T⁻¹]) • (1 : R[T;T⁻¹] ⊗[R] CliffordAlgebra Q) := by
        rw [charFreeBaseChangeAlgEquiv_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      change ((TauCeti.diagGL (fun _ : Fin (2 ^ n) ↦ u) : GL (Fin (2 ^ n)) R[T;T⁻¹]) :
          Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R[T;T⁻¹]) =
        tensorLmulMatrix Q (charFreeBaseChangeAlgEquiv R[T;T⁻¹] Q (algebraMap _ _ u.1))
      rw [hx_alg, tensorLmulMatrix, map_smul, map_smul, map_one, map_one, TauCeti.diagGL_coe]
      ext i j; by_cases hij : i = j <;> simp [hij]
    · exact (mem_vectorNormalizer_iff _ x).mpr
        ⟨fun m ↦ ⟨m, by
            have h1 : involute (Q := Q.charFreeBaseChange R[T;T⁻¹]) x.1 * ι _ m * (x⁻¹ : _ˣ).1 =
                ι _ m := by
              change involute (algebraMap _ _ u.1) * ι _ m * algebraMap _ _ (u⁻¹ : _ˣ).1 = _
              rw [involute.commutes, Algebra.commutes _ (ι _ m), mul_assoc, ← map_mul,
                Units.mul_inv, map_one, mul_one]
            exact h1.symm⟩,
         fun m ↦ ⟨m, by
            have h1 : involute (Q := Q.charFreeBaseChange R[T;T⁻¹]) (x⁻¹ : _ˣ).1 * ι _ m * x.1 =
                ι _ m := by
              change involute (algebraMap _ _ (u⁻¹ : _ˣ).1) * ι _ m * algebraMap _ _ u.1 = _
              rw [involute.commutes, Algebra.commutes _ (ι _ m), mul_assoc, ← map_mul,
                Units.inv_mul, map_one, mul_one]
            exact h1.symm⟩⟩
    · rw [hpt]; change reverse (algebraMap _ _ u.1) * algebraMap _ _ u.1 = algebraMap _ _ (u ^ 2).1
      rw [reverse.commutes, ← map_mul, Units.val_pow_eq_pow_val, sq]
  have hle := (mem_gspinMatrixSubgroup_iff_span_le_ker Q ψ).mp hmem
  intro z hz
  have hz' : z ∈ Ideal.span (gspinRelationSet Q) := (gspinHopfIdeal_toIdeal Q) ▸ hz
  simpa [ψ, BialgHom.mapDomain_apply] using hle hz'

/-- Central scalar unit coordinate morphism $\iota_{\mathrm{scal}}^* :
\mathcal{O}(\mathrm{GSpin}(Q)) \to R[T, T^{-1}]$ representing $\lambda \mapsto (\lambda \cdot 1,
\lambda^2)$. -/
noncomputable def gspinScalarCoordHom :
    gspinCoordHopfAlgebra Q ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹] :=
  TauCeti.CommHopfAlgCat.liftQuotient (gspinHopfIdeal Q)
    (_root_.CommHopfAlgCat.ofHom (gspinScalarAmbientHom (R := R) (n := n)))
    (gspinHopfIdeal_le_ker_gspinScalarAmbientHom Q)

/-- Composing the scalar unit cocharacter $\mathbb{G}_{m,R} \to \mathrm{GSpin}(Q)$ with the spinor
norm $\nu_Q : \mathrm{GSpin}(Q) \to \mathbb{G}_{m,R}$ yields $\lambda \mapsto \lambda^2$. -/
theorem gspinNormCoordHom_comp_gspinScalarCoordHom :
    gspinNormCoordHom Q ≫ gspinScalarCoordHom Q =
      _root_.CommHopfAlgCat.ofHom
        (AddMonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.mulRight (2 : ℤ))) := by
  rw [gspinNormCoordHom, Category.assoc, gspinScalarCoordHom,
    _root_.CommHopfAlgCat.mkQuotient_comp_liftQuotient]
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply TauCeti.laurentEvalEquiv.symm.injective
  apply Units.ext
  rw [TauCeti.laurentEvalEquiv_symm_apply, TauCeti.laurentEvalEquiv_symm_apply]
  simp [gspinScalarAmbientHom, -LaurentPolynomial.single_eq_C_mul_T]

private lemma nontrivial_baseChange_fin {K : Type v} [Field K] [Algebra R K] (hn : 1 ≤ n) :
    Nontrivial (K ⊗[R] (Fin n → R)) := by
  have hb : Module.Basis (Fin n) K (K ⊗[R] (Fin n → R)) := (Pi.basisFun R (Fin n)).baseChange K
  have hpos : 0 < Module.finrank K (K ⊗[R] (Fin n → R)) := by
    rw [Module.finrank_eq_card_basis hb, Fintype.card_fin]; omega
  exact Module.nontrivial_of_finrank_pos hpos

/-- Over a field `K` with `[Invertible (2 : K)]`, `1 ≤ n`, and nondegenerate `Q_K`, the `K`-points
of `gspinGroupScheme Q` are canonically isomorphic to `CliffordAlgebra.gspinGroup` of `Q_K`. -/
noncomputable def gspinFieldPointsMulEquiv {K : Type v} [Field K] [Algebra R K]
    [Invertible (2 : K)] (hn : 1 ≤ n) (hQ : (Q.charFreeBaseChange K).Nondegenerate) :
    WithConv (gspinCoordHopfAlgebra Q →ₐ[R] K) ≃* gspinGroup (Q.charFreeBaseChange K) := by
  have : Nontrivial (K ⊗[R] (Fin n → R)) := nontrivial_baseChange_fin (R := R) hn
  have hv : ∃ v, IsUnit (Q.charFreeBaseChange K v) := hQ.exists_isUnit
  refine (gspinPointsMulEquiv Q (A := K)).trans
    { toFun := fun x ↦ ⟨⟨x.1, (mem_lipschitzGroup_iff_involute_act_ι_mem_range_ι
          (Q.charFreeBaseChange K) hQ hv).mpr ((mem_vectorNormalizer_iff _ x.1).mp x.2.2.1).1⟩,
        x.2.1⟩
      invFun := fun s ↦ ⟨s.1.1, s.2,
        (mem_vectorNormalizer_iff _ s.1.1).mpr
          ⟨fun m ↦ lipschitzGroup.involute_act_ι_mem_range_ι s.1.2 m,
           fun m ↦ by
             simpa using lipschitzGroup.involute_act_ι_mem_range_ι
               (x := (s.1.1)⁻¹) ((lipschitzGroup _).inv_mem s.1.2) m⟩,
        cliffordNorm _ s.1,
        reverse_mul_self_eq_algebraMap_cliffordNorm (Q := Q.charFreeBaseChange K) s.1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }

/-- Over a field `K` with `[Invertible (2 : K)]`, `1 ≤ n`, and nondegenerate `Q_K`, the `K`-points
of `spinGroupScheme Q` are canonically isomorphic to `CliffordAlgebra.spinGroup` of `Q_K`. -/
noncomputable def spinFieldPointsMulEquiv {K : Type v} [Field K] [Algebra R K]
    [Invertible (2 : K)] (hn : 1 ≤ n) (hQ : (Q.charFreeBaseChange K).Nondegenerate) :
    WithConv (spinCoordHopfAlgebra Q →ₐ[R] K) ≃* spinGroup (Q.charFreeBaseChange K) := by
  have : Nontrivial (K ⊗[R] (Fin n → R)) := nontrivial_baseChange_fin (R := R) hn
  have hv : ∃ v, IsUnit (Q.charFreeBaseChange K v) := hQ.exists_isUnit
  refine (spinPointsMulEquiv Q (A := K)).trans
    { toFun := fun x ↦
        let hx_lip : x.1 ∈ lipschitzGroup (Q.charFreeBaseChange K) :=
          (mem_lipschitzGroup_iff_involute_act_ι_mem_range_ι _ hQ hv).mpr
            ((mem_vectorNormalizer_iff _ x.1).mp x.2.2.1).1
        ⟨x.1.1, (mem_spinGroup_iff_mem_even_and_cliffordNorm_eq_one ⟨x.1, hx_lip⟩).mpr
          ⟨by rw [← even_toSubmodule]; exact x.2.1, by
            apply Units.ext; apply (algebraMap_charFreeBaseChange_injective Q K)
            rw [← reverse_mul_self_eq_algebraMap_cliffordNorm ⟨x.1, hx_lip⟩, x.2.2.2,
              Units.val_one, map_one]⟩⟩
      invFun := fun s ↦
        let gs := spinToGSpin (Q.charFreeBaseChange K) s
        ⟨gs.1.1, gs.2,
          (mem_vectorNormalizer_iff _ gs.1.1).mpr
            ⟨fun m ↦ lipschitzGroup.involute_act_ι_mem_range_ι gs.1.2 m,
             fun m ↦ by
               simpa using lipschitzGroup.involute_act_ι_mem_range_ι
                 (x := (gs.1.1)⁻¹) ((lipschitzGroup _).inv_mem gs.1.2) m⟩,
          by rw [reverse_mul_self_eq_algebraMap_cliffordNorm gs.1, ← gspinNorm_apply,
               gspinNorm_spinToGSpin, Units.val_one, map_one]⟩
      left_inv := fun _ ↦ by
        dsimp only; apply Subtype.ext; apply Units.ext; exact val_spinToGSpin_apply _
      right_inv := fun s ↦ Subtype.ext (val_spinToGSpin_apply s)
      map_mul' := fun _ _ ↦ Subtype.ext rfl }

end GSpinScheme

end CliffordAlgebra

namespace QuadraticForm

/-- Split hyperbolic plane quadratic form $Q_{\mathrm{hyp}}(x_0, x_1) = x_0 x_1$ on `Fin 2 → R`
over any commutative ring `R`. -/
def finTwoHyperbolicForm (R : Type u) [CommRing R] : QuadraticForm R (Fin 2 → R) :=
  QuadraticMap.linMulLin (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (1 : Fin 2))

theorem finTwoHyperbolicForm_def (R : Type u) [CommRing R] :
    finTwoHyperbolicForm R =
      QuadraticMap.linMulLin (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (1 : Fin 2)) := by
  rfl

@[simp, grind =] theorem finTwoHyperbolicForm_apply {R : Type u} [CommRing R] (x : Fin 2 → R) :
    finTwoHyperbolicForm R x = x 0 * x 1 := by
  rfl

/-- Characteristic-free base change of `finTwoHyperbolicForm R` is nondegenerate over every
commutative `R`-algebra `A` (including characteristic `2`). -/
theorem nondegenerate_charFreeBaseChange_finTwoHyperbolicForm {R : Type u} [CommRing R]
    (A : Type v) [CommRing A] [Algebra R A] :
    ((finTwoHyperbolicForm R).charFreeBaseChange A).Nondegenerate := by
  refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot (eq_bot_iff.mpr fun v hv ↦ ?_)
  let bA := (Pi.basisFun R (Fin 2)).baseChange A
  have hv_sum : v = bA.repr v 0 • bA 0 + bA.repr v 1 • bA 1 := by
    conv_lhs => rw [← bA.sum_repr v, Fin.sum_univ_two]
  have hpol_pair (i j : Fin 2) :
      QuadraticMap.polar ((finTwoHyperbolicForm R).charFreeBaseChange A) (bA i) (bA j) =
        if i = j then 0 else 1 := by
    dsimp only [bA]
    rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, Pi.basisFun_apply,
      Pi.basisFun_apply, QuadraticForm.polar_charFreeBaseChange_tmul]
    fin_cases i <;> fin_cases j <;> simp [QuadraticMap.polar]
  have h0 : bA.repr v 0 = 0 := by
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) (bA 1)
    rw [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply, hv_sum,
      QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      hpol_pair 0 1, hpol_pair 1 1] at h
    simpa using h
  have h1 : bA.repr v 1 = 0 := by
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) (bA 0)
    rw [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply, hv_sum,
      QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      hpol_pair 0 0, hpol_pair 1 0] at h
    simpa using h
  rw [hv_sum, h0, h1, zero_smul, zero_smul, add_zero]
  exact Submodule.zero_mem ⊥

end QuadraticForm

namespace CliffordAlgebra

/-- Over any commutative `R`-algebra `A` in which `(2 : A) ≠ 0` (such as `ℤ`), the `A`-points of
`spinGroupScheme (finTwoHyperbolicForm R)` form a nontrivial group (`-1 ≠ 1`). -/
theorem nontrivial_spinPoints_finTwoHyperbolicForm {R : Type u} [CommRing R]
    (A : Type v) [CommRing A] [Algebra R A] (h2 : (2 : A) ≠ 0) :
    Nontrivial (WithConv (spinCoordHopfAlgebra (QuadraticForm.finTwoHyperbolicForm R) →ₐ[R] A)) :=
  (spinPointsMulEquiv (QuadraticForm.finTwoHyperbolicForm R) (A := A)).toEquiv.nontrivial_congr.mpr
    ⟨⟨(-1 : (CliffordAlgebra ((QuadraticForm.finTwoHyperbolicForm R).charFreeBaseChange A))ˣ),
      Subalgebra.neg_mem _ (even _).one_mem,
      (mem_vectorNormalizer_iff _ (-1)).mpr
        ⟨fun m ↦ ⟨m, by simp⟩, fun m ↦ ⟨m, by simp⟩⟩, by simp⟩,
     1, fun h ↦ by
      have hval :
          (-1 : CliffordAlgebra ((QuadraticForm.finTwoHyperbolicForm R).charFreeBaseChange A)) =
          1 := congrArg (fun s ↦ (s.1.1 : CliffordAlgebra _)) h
      have hneg1 : (-1 : A) = 1 := algebraMap_charFreeBaseChange_injective
        (QuadraticForm.finTwoHyperbolicForm R) A (by simpa using hval)
      exact h2 (by linear_combination -hneg1)⟩

end CliffordAlgebra
