module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Eulerian
public import PaperLib.Combinatorics.SymmetricFunction.QuasisymmetricFunction.Basic

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# The Algebra of Quasisymmetric Functions (`QSymAlgebra`) and Power Series Realization

This module equips the quasisymmetric space `NSym.QSym R` with its commutative $R$-algebra
structure via a canonical carrier wrapper `NSym.QSymAlgebra R`, its injective $R$-algebra embedding
into multivariate formal power series `MvPowerSeries ℕ+ R`, the bridge characterization of
`PaperLib.MvPowerSeries.IsQuasisymmetric` via extracted compositions, the canonical $R$-algebra
isomorphism onto `PaperLib.MvPowerSeries.quasisymmetricSubalgebra R`, the fundamental basis
expansion of monomials, and weight-grading compatibility.

## Main declarations

- **Carrier & linear bases**: `NSym.QSymAlgebra`, `NSym.toQSymEquiv`, `NSym.ofQSym`,
  `NSym.monomialQSymAlg`, `NSym.coeffMAlg`, `NSym.basisMAlg`, `NSym.fundamentalQSymAlg`,
  `NSym.basisFundamentalAlg`, `NSym.qsymAlgWeightSubmodule`, `NSym.nsymQSymAlgPairing`.
- **Exponent extraction & quasisymmetric power series**: `NSym.compOfExponent`,
  `NSym.stdExponent`, `NSym.monDegree`, `NSym.monDegree_eq_degree`,
  `NSym.compOfExponent_embDomain`, `NSym.isQuasisymmetric_iff_compOfExponent`,
  `NSym.isQuasisymmetric_iff_strictMono`, `NSym.qsymToMvPowerSeries`,
  `NSym.qsymToMvPowerSeries_injective`, `NSym.isQuasisymmetric_qsymToMvPowerSeries`,
  `NSym.hasBoundedDegree_qsymToMvPowerSeries`, `NSym.mem_range_qsymToMvPowerSeries_iff`.
- **Algebra structure, grading & fundamental expansion**: `NSym.QSymAlgebra.instCommSemiring`,
  `NSym.QSymAlgebra.instCommRing`, `NSym.QSymAlgebra.instAlgebra`,
  `NSym.qsymToMvPowerSeriesAlgHom`, `NSym.range_qsymToMvPowerSeriesAlgHom`,
  `NSym.qsymToMvPowerSeriesEquiv`, `NSym.counitAlgHom`, `NSym.mul_mem_qsymAlgWeightSubmodule`,
  `NSym.coeffMAlg_monomialQSymAlg_mul`, `NSym.coeffH_RBasis`,
  `NSym.monomialQSymAlg_eq_sum_coarsenings_fundamentalQSymAlg`.
-/

@[expose] public section

namespace NSym

open Finset

/-! ### 1. Carrier wrapper, linear equivalences, and bases -/

/-- Wrapper equipping the quasisymmetric space `NSym.QSym R` over a semiring `R` with its
associative commutative multiplication, algebra structure, and auxiliary operations while keeping
`NSym.QSym R` as a plain module. -/
@[ext]
structure QSymAlgebra (R : Type*) [Semiring R] where
  /-- Extracts the underlying element of `NSym.QSym R`. -/
  toQSym : QSym R

namespace QSymAlgebra

section Module

variable {R : Type*} [Semiring R]

/-- Injectivity of `NSym.QSymAlgebra.toQSym`. -/
theorem toQSym_injective : Function.Injective (toQSym : QSymAlgebra R → QSym R) :=
  fun _ _ ↦ QSymAlgebra.ext

@[simp] theorem mk_toQSym (x : QSymAlgebra R) : (⟨x.toQSym⟩ : QSymAlgebra R) = x := rfl

@[simp] theorem toQSym_mk (x : QSym R) : (⟨x⟩ : QSymAlgebra R).toQSym = x := rfl

/-- Inhabited instance on `QSymAlgebra R`. -/
noncomputable instance instInhabited : Inhabited (QSymAlgebra R) := ⟨⟨0⟩⟩

/-- Additive commutative monoid structure on `QSymAlgebra R`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (QSymAlgebra R) where
  add x y := ⟨x.toQSym + y.toQSym⟩
  zero := ⟨0⟩
  nsmul n x := ⟨n • x.toQSym⟩
  add_assoc _ _ _ := QSymAlgebra.ext (add_assoc _ _ _)
  zero_add _ := QSymAlgebra.ext (zero_add _)
  add_zero _ := QSymAlgebra.ext (add_zero _)
  nsmul_zero _ := QSymAlgebra.ext (zero_nsmul _)
  nsmul_succ _ _ := QSymAlgebra.ext (succ_nsmul _ _)
  add_comm _ _ := QSymAlgebra.ext (add_comm _ _)

/-- Module structure on `QSymAlgebra R` over `R`. -/
noncomputable instance instModule : Module R (QSymAlgebra R) where
  smul r x := ⟨r • x.toQSym⟩
  one_smul _ := QSymAlgebra.ext (one_smul R _)
  mul_smul _ _ _ := QSymAlgebra.ext (mul_smul _ _ _)
  smul_zero r := QSymAlgebra.ext (smul_zero r)
  smul_add r _ _ := QSymAlgebra.ext (smul_add r _ _)
  add_smul _ _ _ := QSymAlgebra.ext (add_smul _ _ _)
  zero_smul _ := QSymAlgebra.ext (zero_smul R _)

@[simp] theorem toQSym_zero : (0 : QSymAlgebra R).toQSym = 0 := rfl

@[simp] theorem toQSym_add (x y : QSymAlgebra R) : (x + y).toQSym = x.toQSym + y.toQSym := rfl

@[simp] theorem toQSym_nsmul (n : ℕ) (x : QSymAlgebra R) : (n • x).toQSym = n • x.toQSym := rfl

@[simp] theorem toQSym_smul (r : R) (x : QSymAlgebra R) : (r • x).toQSym = r • x.toQSym := rfl

@[simp] theorem toQSym_sum {ι : Type*} (s : Finset ι) (f : ι → QSymAlgebra R) :
    (∑ i ∈ s, f i).toQSym = ∑ i ∈ s, (f i).toQSym := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Module

section RingModule

variable {R : Type*} [Ring R]

/-- Additive commutative group structure on `QSymAlgebra R` over a ring `R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (QSymAlgebra R) where
  __ := instAddCommMonoid
  neg x := ⟨-x.toQSym⟩
  sub x y := ⟨x.toQSym - y.toQSym⟩
  zsmul z x := ⟨z • x.toQSym⟩
  zsmul_zero' _ := QSymAlgebra.ext (zero_zsmul _)
  zsmul_succ' n x := QSymAlgebra.ext
    (show ((n.succ : ℤ) • x.toQSym) = (n : ℤ) • x.toQSym + x.toQSym from by
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := QSymAlgebra.ext
    (show (Int.negSucc n • x.toQSym) = -((n.succ : ℤ) • x.toQSym) from by
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel _ := QSymAlgebra.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := QSymAlgebra.ext (sub_eq_add_neg _ _)

@[simp] theorem toQSym_neg (x : QSymAlgebra R) : (-x).toQSym = -x.toQSym := rfl

@[simp] theorem toQSym_sub (x y : QSymAlgebra R) : (x - y).toQSym = x.toQSym - y.toQSym := rfl

@[simp] theorem toQSym_zsmul (z : ℤ) (x : QSymAlgebra R) : (z • x).toQSym = z • x.toQSym := rfl

end RingModule

end QSymAlgebra

section LinearAPI

variable {R : Type*} [Semiring R]

variable (R) in
/-- Canonical `R`-linear equivalence `QSymAlgebra R ≃ₗ[R] QSym R`. -/
noncomputable def toQSymEquiv : QSymAlgebra R ≃ₗ[R] QSym R where
  toFun := QSymAlgebra.toQSym
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R) in
/-- Canonical `R`-linear equivalence `QSym R ≃ₗ[R] QSymAlgebra R`. -/
noncomputable def ofQSym : QSym R ≃ₗ[R] QSymAlgebra R := (toQSymEquiv R).symm

@[simp] theorem toQSymEquiv_apply (x : QSymAlgebra R) : toQSymEquiv R x = x.toQSym := rfl

theorem ofQSym_apply (x : QSym R) : ofQSym R x = ⟨x⟩ := rfl

@[simp] theorem toQSymEquiv_symm : (toQSymEquiv R).symm = ofQSym R := rfl

@[simp] theorem ofQSym_symm : (ofQSym R).symm = toQSymEquiv R := rfl

/-- The monomial basis element $M_\alpha \in \mathrm{QSym}(R)$ inside `QSymAlgebra R`. -/
noncomputable def monomialQSymAlg (α : List ℕ+) : QSymAlgebra R := ⟨monomialQSym α⟩

theorem monomialQSymAlg_def (α : List ℕ+) :
    (monomialQSymAlg α : QSymAlgebra R) = ⟨monomialQSym α⟩ := rfl

@[simp] theorem toQSym_monomialQSymAlg (α : List ℕ+) :
    (monomialQSymAlg α : QSymAlgebra R).toQSym = monomialQSym α := rfl

@[simp] theorem ofQSym_monomialQSym (α : List ℕ+) :
    ofQSym R (monomialQSym α) = monomialQSymAlg α := rfl

/-- Injectivity of `monomialQSymAlg` over a nontrivial semiring. -/
theorem monomialQSymAlg_injective [Nontrivial R] :
    Function.Injective (monomialQSymAlg (R := R)) := fun _ _ h ↦
  monomialQSym_injective (congrArg QSymAlgebra.toQSym h)

@[simp] theorem monomialQSymAlg_inj [Nontrivial R] {α β : List ℕ+} :
    (monomialQSymAlg α : QSymAlgebra R) = monomialQSymAlg β ↔ α = β :=
  monomialQSymAlg_injective.eq_iff

@[simp] theorem monomialQSymAlg_ne_zero [Nontrivial R] (α : List ℕ+) :
    (monomialQSymAlg α : QSymAlgebra R) ≠ 0 := fun h ↦
  monomialQSym_ne_zero α (congrArg QSymAlgebra.toQSym h)

/-- The $R$-linear coordinate functional extracting the coefficient of $M_\alpha$ in
`QSymAlgebra R`. -/
noncomputable def coeffMAlg (α : List ℕ+) : QSymAlgebra R →ₗ[R] R :=
  (coeffM α).comp (toQSymEquiv R).toLinearMap

theorem coeffMAlg_def (α : List ℕ+) (x : QSymAlgebra R) :
    coeffMAlg α x = coeffM α x.toQSym := rfl

theorem coeffMAlg_apply (α : List ℕ+) (x : QSymAlgebra R) :
    coeffMAlg α x = coeffM α x.toQSym := rfl

@[simp] theorem coeffMAlg_monomialQSymAlg (α β : List ℕ+) :
    coeffMAlg α (monomialQSymAlg β : QSymAlgebra R) = if β = α then 1 else 0 :=
  coeffM_monomialQSym α β

/-- Coefficient extensionality in `QSymAlgebra R` with respect to `coeffMAlg`. -/
theorem ext_coeffMAlg {x y : QSymAlgebra R} (h : ∀ α : List ℕ+, coeffMAlg α x = coeffMAlg α y) :
    x = y :=
  QSymAlgebra.ext (ext_coeffM h)

variable (R) in
/-- Monomial basis $\{M_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$ of `QSymAlgebra R`. -/
noncomputable def basisMAlg : Module.Basis (List ℕ+) R (QSymAlgebra R) :=
  (basisM R).map (ofQSym R)

@[simp] theorem basisMAlg_apply (α : List ℕ+) : basisMAlg R α = monomialQSymAlg α := by
  rw [basisMAlg, Module.Basis.map_apply, basisM_apply, ofQSym_monomialQSym]

@[simp] theorem basisMAlg_repr_apply (x : QSymAlgebra R) (α : List ℕ+) :
    (basisMAlg R).repr x α = coeffMAlg α x := by
  rw [basisMAlg, Module.Basis.map_repr, LinearEquiv.trans_apply, ofQSym_symm, toQSymEquiv_apply,
    basisM_repr_apply, coeffMAlg_apply]

/-- Finite monomial expansion of an element of `QSymAlgebra R`. -/
theorem eq_sum_coeffMAlg_smul_monomialQSymAlg (x : QSymAlgebra R) :
    x = ∑ α ∈ x.toQSym.support, coeffMAlg α x • monomialQSymAlg α := by
  apply QSymAlgebra.toQSym_injective
  rw [QSymAlgebra.toQSym_sum]
  conv_lhs => rw [eq_sum_coeffM_smul_monomialQSym x.toQSym]
  exact Finset.sum_congr rfl fun α _ ↦ rfl

/-- Gessel's fundamental quasisymmetric function $F_\beta \in \mathrm{QSymAlgebra}(R)$. -/
noncomputable def fundamentalQSymAlg (β : List ℕ+) : QSymAlgebra R := by
  classical
  exact ∑ γ ∈ (compsOfWeight (compWeight β)).filter (fun γ ↦ Coarsens γ β), monomialQSymAlg γ

theorem fundamentalQSymAlg_def (β : List ℕ+) [DecidablePred fun γ ↦ Coarsens γ β] :
    (fundamentalQSymAlg β : QSymAlgebra R) =
      ∑ γ ∈ (compsOfWeight (compWeight β)).filter (fun γ ↦ Coarsens γ β),
        monomialQSymAlg γ := by
  rw [fundamentalQSymAlg]; congr 1; ext γ; simp

/-- Monomial expansion of `fundamentalQSymAlg β` in terms of refinements of $\beta$. -/
theorem fundamentalQSymAlg_eq_sum_monomialQSymAlg (β : List ℕ+)
    [DecidablePred fun γ ↦ Coarsens γ β] :
    (fundamentalQSymAlg β : QSymAlgebra R) =
      ∑ γ ∈ (compsOfWeight (compWeight β)).filter (fun γ ↦ Coarsens γ β),
        monomialQSymAlg γ :=
  fundamentalQSymAlg_def β

@[simp] theorem coeffMAlg_fundamentalQSymAlg (α β : List ℕ+) [Decidable (Coarsens α β)] :
    coeffMAlg α (fundamentalQSymAlg β : QSymAlgebra R) = if Coarsens α β then 1 else 0 := by
  classical
  rw [fundamentalQSymAlg_def, map_sum]
  simp only [coeffMAlg_monomialQSymAlg]
  by_cases hc : Coarsens α β
  · rw [ite_eq_left hc, Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd (by simp [mem_compsOfWeight_iff, (compWeight_eq_of_coarsens hc).symm, hc])
        h), ite_eq_left rfl]
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    split_ifs with hEq
    · subst hEq; simp [hc] at hγ
    · rfl

@[simp] theorem fundamentalQSymAlg_nil :
    (fundamentalQSymAlg ([] : List ℕ+) : QSymAlgebra R) = monomialQSymAlg [] := by
  classical
  rw [fundamentalQSymAlg_def]
  have hsub : (compsOfWeight (compWeight ([] : List ℕ+))).filter (fun γ ↦ Coarsens γ []) =
      {[]} := by
    ext γ
    simp only [compWeight_nil, Finset.mem_filter, mem_compsOfWeight_iff, compWeight_eq_zero_iff,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, coarsens_refl (α := [])⟩⟩
  rw [hsub, Finset.sum_singleton]

variable (R) in
/-- Weight-$n$ homogeneous $R$-submodule of `QSymAlgebra R`. -/
noncomputable def qsymAlgWeightSubmodule (n : ℕ) : Submodule R (QSymAlgebra R) where
  carrier := {x : QSymAlgebra R | ∀ α : List ℕ+, compWeight α ≠ n → coeffMAlg α x = 0}
  add_mem' hx hy α hne := by rw [map_add, hx α hne, hy α hne, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' _ _ hx α hne := by rw [map_smul, hx α hne, smul_zero]

@[simp] theorem mem_qsymAlgWeightSubmodule_iff {n : ℕ} {x : QSymAlgebra R} :
    x ∈ qsymAlgWeightSubmodule R n ↔ ∀ α : List ℕ+, compWeight α ≠ n → coeffMAlg α x = 0 :=
  Iff.rfl

theorem monomialQSymAlg_mem_qsymAlgWeightSubmodule {n : ℕ} {α : List ℕ+} (h : compWeight α = n) :
    (monomialQSymAlg α : QSymAlgebra R) ∈ qsymAlgWeightSubmodule R n := fun _ hne ↦ by
  rw [coeffMAlg_monomialQSymAlg, ite_eq_right]; rintro rfl; exact hne h

theorem fundamentalQSymAlg_mem_qsymAlgWeightSubmodule {n : ℕ} {β : List ℕ+}
    (h : compWeight β = n) :
    (fundamentalQSymAlg β : QSymAlgebra R) ∈ qsymAlgWeightSubmodule R n := by
  classical
  intro α hne
  rw [coeffMAlg_fundamentalQSymAlg, ite_eq_right]
  intro hc
  exact hne ((compWeight_eq_of_coarsens hc).symm.trans h)

/-- Homogeneous weight-$n$ expansion in the monomial basis of `QSymAlgebra R`. -/
theorem eq_sum_compsOfWeight_coeffMAlg_smul_monomialQSymAlg {n : ℕ} {x : QSymAlgebra R}
    (hx : x ∈ qsymAlgWeightSubmodule R n) :
    x = ∑ α ∈ compsOfWeight n, coeffMAlg α x • monomialQSymAlg α := by
  apply ext_coeffMAlg; intro β; rw [map_sum]
  simp only [map_smul, smul_eq_mul, coeffMAlg_monomialQSymAlg, mul_ite, mul_one, mul_zero]
  by_cases hw : compWeight β = n
  · rw [Finset.sum_eq_single β (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd (mem_compsOfWeight_iff.mpr hw) h), ite_eq_left rfl]
  · rw [hx β hw]; symm; refine Finset.sum_eq_zero fun α hα ↦ ?_
    split_ifs with hEq
    · subst hEq; exact absurd (mem_compsOfWeight_iff.mp hα) hw
    · rfl

end LinearAPI

section RingLinearAPI

variable {R : Type*} [CommRing R]

@[simp] theorem toQSym_fundamentalQSymAlg (β : List ℕ+) :
    (fundamentalQSymAlg β : QSymAlgebra R).toQSym = fundamentalQSym β := by
  classical
  rw [fundamentalQSymAlg_def, QSymAlgebra.toQSym_sum, fundamentalQSym_def]
  rfl

@[simp] theorem ofQSym_fundamentalQSym (β : List ℕ+) :
    ofQSym R (fundamentalQSym β) = fundamentalQSymAlg β :=
  QSymAlgebra.toQSym_injective (toQSym_fundamentalQSymAlg β).symm

/-- Canonical pairing $\langle \cdot, \cdot \rangle : \mathrm{NSym}(R) \times
\mathrm{QSymAlgebra}(R) \to R$. -/
noncomputable def nsymQSymAlgPairing : NSym R →ₗ[R] QSymAlgebra R →ₗ[R] R :=
  LinearMap.compl₂ nsymQSymPairing (toQSymEquiv R).toLinearMap

theorem nsymQSymAlgPairing_def (f : NSym R) (x : QSymAlgebra R) :
    nsymQSymAlgPairing f x = nsymQSymPairing f x.toQSym := rfl

theorem nsymQSymAlgPairing_apply (f : NSym R) (x : QSymAlgebra R) :
    nsymQSymAlgPairing f x = nsymQSymPairing f x.toQSym := rfl

@[simp] theorem nsymQSymAlgPairing_RBasis_fundamentalQSymAlg (α β : List ℕ+) :
    nsymQSymAlgPairing (RBasis α : NSym R) (fundamentalQSymAlg β : QSymAlgebra R) =
      if α = β then 1 else 0 := by
  rw [nsymQSymAlgPairing_apply, toQSym_fundamentalQSymAlg, nsymQSymPairing_RBasis_fundamentalQSym]

/-- Coefficient of $H_\alpha$ in the ribbon Schur basis element $R_\beta$. -/
theorem coeffH_RBasis (α β : List ℕ+) [Decidable (Coarsens β α)] :
    coeffH α (RBasis β : NSym R) =
      if Coarsens β α then (-1 : R) ^ (β.length - α.length) else 0 := by
  classical
  rw [RBasis_eq_sum_coarsenings, map_sum]
  simp only [map_smul, smul_eq_mul, coeffH_HBasis, mul_ite, mul_one, mul_zero]
  by_cases hc : Coarsens β α
  · rw [ite_eq_left hc, Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd (mem_coarsenings_iff.mpr hc) h), ite_eq_left rfl]
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    split_ifs with hEq
    · subst hEq; exact absurd (mem_coarsenings_iff.mp hγ) hc
    · rfl

/-- Signed fundamental expansion of $M_\alpha$: $M_\alpha = \sum_{\beta \text{ refines } \alpha}
(-1)^{\ell(\beta) - \ell(\alpha)} F_\beta$. -/
theorem monomialQSymAlg_eq_sum_coarsenings_fundamentalQSymAlg (α : List ℕ+)
    [DecidablePred fun β ↦ Coarsens β α] :
    (monomialQSymAlg α : QSymAlgebra R) =
      ∑ β ∈ (compsOfWeight (compWeight α)).filter (fun β ↦ Coarsens β α),
        ((-1 : R) ^ (β.length - α.length)) • fundamentalQSymAlg β := by
  classical
  apply QSymAlgebra.toQSym_injective
  rw [toQSym_monomialQSymAlg, QSymAlgebra.toQSym_sum,
    monomialQSym_eq_sum_compsOfWeight_fundamentalQSym, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [QSymAlgebra.toQSym_smul, toQSym_fundamentalQSymAlg, coeffH_RBasis]
  split_ifs <;> simp

variable (R) in
/-- Gessel's fundamental $R$-module basis $\{F_\alpha\}$ of `QSymAlgebra R`. -/
noncomputable def basisFundamentalAlg : Module.Basis (List ℕ+) R (QSymAlgebra R) :=
  (basisFundamental R).map (ofQSym R)

@[simp] theorem basisFundamentalAlg_apply (α : List ℕ+) :
    basisFundamentalAlg R α = fundamentalQSymAlg α := by
  rw [basisFundamentalAlg, Module.Basis.map_apply, basisFundamental_apply, ofQSym_fundamentalQSym]

end RingLinearAPI

/-! ### 2. Exponent-to-composition map and power series realization -/

section Exponents

/-- Total degree $\sum_i d(i)$ of a finitely supported exponent vector $d : \mathbb{N}_+ \to_0
\mathbb{N}$. -/
def monDegree (d : ℕ+ →₀ ℕ) : ℕ := d.sum fun _ k ↦ k

theorem monDegree_def (d : ℕ+ →₀ ℕ) : monDegree d = d.sum fun _ k ↦ k := rfl

@[simp] theorem monDegree_zero : monDegree 0 = 0 := by simp [monDegree]

@[simp] theorem monDegree_single (i : ℕ+) (k : ℕ) : monDegree (Finsupp.single i k) = k := by
  by_cases hk : k = 0 <;> simp [monDegree, hk]

@[simp] theorem monDegree_add (d₁ d₂ : ℕ+ →₀ ℕ) :
    monDegree (d₁ + d₂) = monDegree d₁ + monDegree d₂ := by
  simp only [monDegree]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem monDegree_eq_degree (d : ℕ+ →₀ ℕ) : monDegree d = d.degree := rfl

/-- Strong composition extracted from the nonzero exponents of $d : \mathbb{N}_+ \to_0 \mathbb{N}$
in strictly increasing order of variable indices. -/
def compOfExponent (d : ℕ+ →₀ ℕ) : List ℕ+ :=
  (List.finRange d.support.card).map fun i ↦
    Nat.toPNat (d (d.support.orderEmbOfFin rfl i))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.orderEmbOfFin_mem _ rfl i)))

theorem compOfExponent_def (d : ℕ+ →₀ ℕ) :
    compOfExponent d =
      (List.finRange d.support.card).map fun i ↦
        Nat.toPNat (d (d.support.orderEmbOfFin rfl i))
          (Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp (Finset.orderEmbOfFin_mem _ rfl i))) :=
  rfl

@[simp] theorem compOfExponent_zero : compOfExponent 0 = [] := by
  simp [compOfExponent]

@[simp] theorem length_compOfExponent (d : ℕ+ →₀ ℕ) :
    (compOfExponent d).length = d.support.card := by
  simp [compOfExponent]

@[simp] theorem compOfExponent_getElem (d : ℕ+ →₀ ℕ) (i : ℕ) (hi : i < (compOfExponent d).length) :
    ((compOfExponent d)[i] : ℕ) =
      d (d.support.orderEmbOfFin rfl ⟨i, length_compOfExponent d ▸ hi⟩) := by
  simp only [compOfExponent_def, List.getElem_map, List.getElem_finRange]; rfl

@[simp] theorem compWeight_compOfExponent (d : ℕ+ →₀ ℕ) :
    compWeight (compOfExponent d) = monDegree d := by
  rw [compOfExponent, compWeight_def, List.map_map]
  have hsum : (List.map (PNat.val ∘ fun i : Fin d.support.card ↦
      Nat.toPNat (d (d.support.orderEmbOfFin rfl i))
        (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp (Finset.orderEmbOfFin_mem _ rfl i))))
      (List.finRange d.support.card)).sum =
      ∑ i : Fin d.support.card, d (d.support.orderEmbOfFin rfl i) := by
    rw [← Fin.sum_univ_def]; rfl
  rw [hsum, monDegree_def, Finsupp.sum]
  refine Finset.sum_bij (fun (i : Fin d.support.card) _ ↦ d.support.orderEmbOfFin rfl i)
    (fun i _ ↦ Finset.orderEmbOfFin_mem d.support rfl i)
    (fun _ _ _ _ h ↦ (d.support.orderEmbOfFin rfl).injective h)
    (fun x hx ↦ ?_)
    (fun _ _ ↦ rfl)
  have hrange : Set.range (d.support.orderEmbOfFin rfl) = (d.support : Set ℕ+) :=
    Finset.range_orderEmbOfFin d.support rfl
  rw [← Finset.mem_coe, ← hrange] at hx
  rcases hx with ⟨i, hi⟩
  exact ⟨i, Finset.mem_univ i, hi⟩

@[simp] theorem compOfExponent_eq_nil_iff {d : ℕ+ →₀ ℕ} : compOfExponent d = [] ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hcard : d.support.card = 0 := by
    rw [← length_compOfExponent d, h, List.length_nil]
  rwa [Finset.card_eq_zero, Finsupp.support_eq_empty] at hcard

/-- Standard packed exponent vector $\sum_{r=1}^{\ell(\alpha)} \alpha_r e_r$ representing a
composition $\alpha$. -/
noncomputable def stdExponent (α : List ℕ+) : ℕ+ →₀ ℕ :=
  ∑ i : Fin α.length, Finsupp.single (Nat.toPNat (i.1 + 1) (Nat.succ_pos i.1)) (α[i] : ℕ)

theorem stdExponent_def (α : List ℕ+) :
    stdExponent α =
      ∑ i : Fin α.length, Finsupp.single (Nat.toPNat (i.1 + 1) (Nat.succ_pos i.1)) (α[i] : ℕ) :=
  rfl

@[simp] theorem stdExponent_nil : stdExponent [] = 0 := by simp [stdExponent]

theorem stdExponent_apply (α : List ℕ+) (k : ℕ+) :
    stdExponent α k = if hk : (k : ℕ) ≤ α.length then (α[(k : ℕ) - 1]'(by
      have := k.pos; omega) : ℕ) else 0 := by
  rw [stdExponent_def, Finset.sum_apply']
  by_cases hk : (k : ℕ) ≤ α.length
  · rw [dite_eq_left hk]
    let j : Fin α.length := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
    rw [Finset.sum_eq_single j]
    · have hj : Nat.toPNat (j.1 + 1) (Nat.succ_pos j.1) = k :=
        PNat.coe_injective (by change j.1 + 1 = (k : ℕ); dsimp [j]; have := k.pos; omega)
      simp [hj, j]
    · intro i _ hne
      rw [Finsupp.single_apply, ite_eq_right]
      intro heq; apply hne; ext
      have := congrArg PNat.val heq; change i.1 + 1 = (k : ℕ) at this; dsimp [j]; omega
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right]
    intro heq; have := congrArg PNat.val heq; change i.1 + 1 = (k : ℕ) at this; omega

theorem support_stdExponent (α : List ℕ+) :
    (stdExponent α).support =
      Finset.univ.image (fun i : Fin α.length ↦ Nat.toPNat (i.1 + 1) (Nat.succ_pos i.1)) := by
  ext k
  rw [Finsupp.mem_support_iff, stdExponent_apply, Finset.mem_image]
  constructor
  · intro hk
    split_ifs at hk with hle
    · refine ⟨⟨(k : ℕ) - 1, by have := k.pos; omega⟩, Finset.mem_univ _, ?_⟩
      apply PNat.coe_injective; change (k : ℕ) - 1 + 1 = (k : ℕ); have := k.pos; omega
    · exact absurd rfl hk
  · rintro ⟨i, _, rfl⟩
    rw [dite_eq_left (by change i.1 + 1 ≤ α.length; omega)]
    exact (α[i]).ne_zero

theorem compOfExponent_orderEmb_sum (α : List ℕ+) (g : Fin α.length ↪o ℕ+) :
    compOfExponent (∑ r : Fin α.length, Finsupp.single (g r) (α[r] : ℕ)) = α := by
  let d : ℕ+ →₀ ℕ := ∑ r : Fin α.length, Finsupp.single (g r) (α[r] : ℕ)
  have hd_apply : ∀ r : Fin α.length, d (g r) = (α[r] : ℕ) := fun r ↦ by
    simp only [d, Finset.sum_apply']
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj; rw [Finsupp.single_apply, ite_eq_right]
      intro hgj; exact absurd (g.injective hgj) hj
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hsupp : d.support = Finset.univ.image g := by
    ext k
    simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_contra hnone; apply hk
      simp only [d, Finset.sum_apply']
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finsupp.single_apply, ite_eq_right]; intro hgr; exact hnone ⟨r, hgr⟩
    · rintro ⟨r, rfl⟩
      have hd_pos : 0 < d (g r) := by rw [hd_apply r]; exact (α[r]).pos
      exact Nat.ne_of_gt hd_pos
  have hcard : d.support.card = α.length := by
    rw [hsupp, Finset.card_image_of_injective _ g.injective, Finset.card_fin]
  have hemb : d.support.orderEmbOfFin hcard = g :=
    (Finset.orderEmbOfFin_unique' hcard fun r ↦ by
      rw [hsupp]; exact Finset.mem_image_of_mem g (Finset.mem_univ r)).symm
  apply List.ext_getElem (by rw [length_compOfExponent]; exact hcard)
  intro i hi1 hi2
  apply PNat.coe_injective
  have hfin : d.support.orderEmbOfFin rfl ⟨i, length_compOfExponent d ▸ hi1⟩ =
      d.support.orderEmbOfFin hcard ⟨i, hi2⟩ := by
    rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
  change ((compOfExponent d)[i] : ℕ) = (α[i] : ℕ)
  rw [compOfExponent_getElem d i hi1, hfin, hemb, hd_apply ⟨i, hi2⟩]; rfl

@[simp] theorem compOfExponent_stdExponent (α : List ℕ+) :
    compOfExponent (stdExponent α) = α := by
  let g : Fin α.length ↪o ℕ+ :=
    { toFun := fun i ↦ Nat.toPNat (i.1 + 1) (Nat.succ_pos i.1)
      inj' := fun i j h ↦ by
        ext; have := congrArg PNat.val h; change i.1 + 1 = j.1 + 1 at this; omega
      map_rel_iff' := fun {i j} ↦ ⟨fun h ↦ Nat.succ_le_succ_iff.mp h, fun h ↦ Nat.succ_le_succ h⟩ }
  exact compOfExponent_orderEmb_sum α g

@[simp] theorem monDegree_stdExponent (α : List ℕ+) :
    monDegree (stdExponent α) = compWeight α := by
  rw [← compWeight_compOfExponent (stdExponent α), compOfExponent_stdExponent]

theorem eq_sum_orderEmbOfFin (d : ℕ+ →₀ ℕ) :
    d = ∑ r : Fin (compOfExponent d).length,
      Finsupp.single (d.support.orderEmbOfFin (length_compOfExponent d).symm r)
        ((compOfExponent d)[r] : ℕ) := by
  ext x
  rw [Finset.sum_apply']
  by_cases hx : x ∈ d.support
  · have hrange : Set.range (d.support.orderEmbOfFin (length_compOfExponent d).symm) =
        (d.support : Set ℕ+) :=
      Finset.range_orderEmbOfFin d.support (length_compOfExponent d).symm
    have hx' : x ∈ Set.range (d.support.orderEmbOfFin (length_compOfExponent d).symm) := by
      rwa [hrange]
    rcases hx' with ⟨r, hr⟩
    rw [Finset.sum_eq_single r]
    · rw [← hr, Finsupp.single_eq_same]
      have hget : ((compOfExponent d)[r] : ℕ) = ((compOfExponent d)[r.1] : ℕ) := rfl
      have hfin : d.support.orderEmbOfFin rfl ⟨r.1, length_compOfExponent d ▸ r.2⟩ =
          d.support.orderEmbOfFin (length_compOfExponent d).symm r := by
        rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
      rw [hget, compOfExponent_getElem d r.1 r.2, hfin, hr]
    · intro j _ hj; rw [Finsupp.single_apply, ite_eq_right]; intro heq
      exact hj
        ((d.support.orderEmbOfFin (length_compOfExponent d).symm).injective (heq.trans hr.symm))
    · intro h; exact absurd (Finset.mem_univ r) h
  · rw [Finsupp.notMem_support_iff.mp hx]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right]; intro heq
    exact absurd (heq ▸ Finset.orderEmbOfFin_mem _ _ r) hx

@[simp] theorem compOfExponent_embDomain (φ : ℕ+ ↪o ℕ+) (d : ℕ+ →₀ ℕ) :
    compOfExponent (d.embDomain φ.toEmbedding) = compOfExponent d := by
  let g : Fin (compOfExponent d).length ↪o ℕ+ :=
    d.support.orderEmbOfFin (length_compOfExponent d).symm
  have hd : d.embDomain φ.toEmbedding =
      ∑ r : Fin (compOfExponent d).length,
        Finsupp.single ((g.trans φ) r) ((compOfExponent d)[r] : ℕ) := by
    conv_lhs => rw [eq_sum_orderEmbOfFin d]
    simp only [Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single]
    rfl
  rw [hd]
  exact compOfExponent_orderEmb_sum (compOfExponent d) (g.trans φ)

end Exponents

/-! ### 3. Power series realization and algebra structure -/

section PowerSeries

variable {R : Type*} [Semiring R]

private noncomputable def extendOrderEmb {k : ℕ} (i : Fin k ↪o ℕ+) : ℕ+ ↪o ℕ+ :=
  let maxVal : ℕ+ := match k with
    | 0 => 1
    | m + 1 => i ⟨m, by omega⟩
  let g : ℕ+ → ℕ+ := fun t ↦
    if ht : (t : ℕ) ≤ k then i ⟨(t : ℕ) - 1, by have := t.pos; omega⟩
    else ⟨(maxVal : ℕ) + ((t : ℕ) - k), by have := maxVal.pos; omega⟩
  OrderEmbedding.ofStrictMono g (fun a b hab ↦ by
    have ha_pos : 0 < (a : ℕ) := a.pos
    have hlt : (a : ℕ) < (b : ℕ) := hab
    by_cases ha : (a : ℕ) ≤ k <;> by_cases hb : (b : ℕ) ≤ k
    · rw [show g a = i ⟨(a : ℕ) - 1, by omega⟩ from dite_eq_left ha,
        show g b = i ⟨(b : ℕ) - 1, by omega⟩ from dite_eq_left hb]
      exact i.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_of_lt_of_le ha_pos ha)
      rw [show g a = i ⟨(a : ℕ) - 1, by omega⟩ from dite_eq_left ha,
        show g b = ⟨(maxVal : ℕ) + ((b : ℕ) - (m + 1)), by have := maxVal.pos; omega⟩ from
          dite_eq_right hb]
      have hle : i ⟨(a : ℕ) - 1, by omega⟩ ≤ i ⟨m, by omega⟩ :=
        i.monotone (Fin.mk_le_mk.mpr (by omega))
      have hle' : (i ⟨(a : ℕ) - 1, by omega⟩ : ℕ) ≤ (maxVal : ℕ) := by
        simpa [maxVal] using hle
      change (i ⟨(a : ℕ) - 1, by omega⟩ : ℕ) < (maxVal : ℕ) + ((b : ℕ) - (m + 1))
      omega
    · exfalso; omega
    · rw [show g a = ⟨(maxVal : ℕ) + ((a : ℕ) - k), by have := maxVal.pos; omega⟩ from
          dite_eq_right ha,
        show g b = ⟨(maxVal : ℕ) + ((b : ℕ) - k), by have := maxVal.pos; omega⟩ from
          dite_eq_right hb]
      change (maxVal : ℕ) + ((a : ℕ) - k) < (maxVal : ℕ) + ((b : ℕ) - k)
      omega)

private lemma extendOrderEmb_apply {k : ℕ} (i : Fin k ↪o ℕ+) (r : Fin k) :
    extendOrderEmb i (Nat.toPNat (r.1 + 1) (Nat.succ_pos r.1)) = i r := by
  have hr : r.1 < k := r.2
  have hle : ((Nat.toPNat (r.1 + 1) (Nat.succ_pos r.1) : ℕ+) : ℕ) ≤ k := by
    change r.1 + 1 ≤ k; omega
  have happ : extendOrderEmb i (Nat.toPNat (r.1 + 1) (Nat.succ_pos r.1)) =
      i ⟨((Nat.toPNat (r.1 + 1) (Nat.succ_pos r.1) : ℕ+) : ℕ) - 1, by omega⟩ := by
    dsimp [extendOrderEmb]
    exact dite_eq_left hle
  rw [happ]
  congr 1

/-- Bridge characterization of `PaperLib.MvPowerSeries.IsQuasisymmetric` via
`NSym.compOfExponent`: a multivariate formal power series
$f \in R\llbracket x_1, x_2, \ldots \rrbracket$ is quasisymmetric if and only if it has bounded
degree and assigns equal coefficients to all exponent vectors sharing the same extracted strong
composition. -/
theorem isQuasisymmetric_iff_compOfExponent (f : MvPowerSeries ℕ+ R) :
    PaperLib.MvPowerSeries.IsQuasisymmetric f ↔
      PaperLib.MvPowerSeries.HasBoundedDegree f ∧
        ∀ d₁ d₂ : ℕ+ →₀ ℕ, compOfExponent d₁ = compOfExponent d₂ →
          MvPowerSeries.coeff d₁ f = MvPowerSeries.coeff d₂ f := by
  rw [PaperLib.MvPowerSeries.isQuasisymmetric_def]
  refine ⟨fun ⟨hbdd, hinv⟩ ↦ ⟨hbdd, fun d₁ d₂ hd ↦ ?_⟩,
    fun ⟨hbdd, hcomp⟩ ↦ ⟨hbdd, fun φ m ↦ hcomp _ _ (compOfExponent_embDomain φ m)⟩⟩
  have hstd : ∀ d : ℕ+ →₀ ℕ,
      MvPowerSeries.coeff d f = MvPowerSeries.coeff (stdExponent (compOfExponent d)) f := by
    intro d
    let g := d.support.orderEmbOfFin (length_compOfExponent d).symm
    have hemb :
        (stdExponent (compOfExponent d)).embDomain (extendOrderEmb g).toEmbedding = d := by
      rw [stdExponent_def, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_finsetSum]
      conv_rhs => rw [eq_sum_orderEmbOfFin d]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finsupp.mapDomain_single]
      exact congrArg (Finsupp.single · ((compOfExponent d)[r] : ℕ)) (extendOrderEmb_apply g r)
    conv_lhs => rw [← hemb]
    exact hinv (extendOrderEmb g) _
  rw [hstd d₁, hstd d₂, hd]

/-- Equivalent formulation of `PaperLib.MvPowerSeries.IsQuasisymmetric` in terms of bounded degree
and arbitrary strictly increasing variable tuples $i_1 < i_2 < \dots < i_k$. -/
theorem isQuasisymmetric_iff_strictMono (f : MvPowerSeries ℕ+ R) :
    PaperLib.MvPowerSeries.IsQuasisymmetric f ↔
      PaperLib.MvPowerSeries.HasBoundedDegree f ∧
        ∀ (α : List ℕ+) (g h : Fin α.length ↪o ℕ+),
          MvPowerSeries.coeff (∑ r : Fin α.length, Finsupp.single (g r) (α[r] : ℕ)) f =
          MvPowerSeries.coeff (∑ r : Fin α.length, Finsupp.single (h r) (α[r] : ℕ)) f := by
  rw [isQuasisymmetric_iff_compOfExponent]
  refine and_congr_right fun _ ↦ ⟨fun hf α g h ↦ hf _ _ ?_, fun hf d₁ d₂ hd ↦ ?_⟩
  · rw [compOfExponent_orderEmb_sum, compOfExponent_orderEmb_sum]
  · rw [eq_sum_orderEmbOfFin d₁, eq_sum_orderEmbOfFin d₂]
    let g₁ := d₁.support.orderEmbOfFin (length_compOfExponent d₁).symm
    let g₂ := d₂.support.orderEmbOfFin (length_compOfExponent d₂).symm
    let eCast := (Fin.castOrderIso (congrArg List.length hd)).toOrderEmbedding.trans g₂
    have h1 := hf (compOfExponent d₁) g₁ eCast
    have h2 : ∑ r : Fin (compOfExponent d₁).length,
        Finsupp.single (eCast r) ((compOfExponent d₁)[r] : ℕ) =
        ∑ r : Fin (compOfExponent d₂).length,
          Finsupp.single (g₂ r) ((compOfExponent d₂)[r] : ℕ) := by
      let e : Fin (compOfExponent d₁).length ≃ Fin (compOfExponent d₂).length :=
        finCongr (congrArg List.length hd)
      refine Fintype.sum_equiv e _ _ fun r ↦ ?_
      have heq : ((compOfExponent d₁)[r] : ℕ) = ((compOfExponent d₂)[e r] : ℕ) := by
        congr 1; simp [e, List.getElem_of_eq hd]
      rw [heq]; rfl
    exact h1.trans (congrArg (fun d ↦ MvPowerSeries.coeff d f) h2)

variable (R) in
/-- The canonical $R$-linear embedding of `QSymAlgebra R` into `MvPowerSeries ℕ+ R`, sending
$M_\alpha \mapsto \sum_{i_1 < \dots < i_\ell} x_{i_1}^{\alpha_1}\cdots x_{i_\ell}^{\alpha_\ell}$.
-/
noncomputable def qsymToMvPowerSeries : QSymAlgebra R →ₗ[R] MvPowerSeries ℕ+ R where
  toFun x d := coeffMAlg (compOfExponent d) x
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp] theorem coeff_qsymToMvPowerSeries (x : QSymAlgebra R) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (qsymToMvPowerSeries R x) = coeffMAlg (compOfExponent d) x :=
  rfl

@[simp] theorem constantCoeff_qsymToMvPowerSeries (x : QSymAlgebra R) :
    MvPowerSeries.constantCoeff (qsymToMvPowerSeries R x) = coeffMAlg [] x := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_qsymToMvPowerSeries,
    compOfExponent_zero]

/-- Injectivity of `NSym.qsymToMvPowerSeries`. -/
theorem qsymToMvPowerSeries_injective :
    Function.Injective (qsymToMvPowerSeries R) := by
  intro x y hxy
  apply ext_coeffMAlg; intro α
  have h := congrArg (MvPowerSeries.coeff (stdExponent α)) hxy
  simpa only [coeff_qsymToMvPowerSeries, compOfExponent_stdExponent] using h

theorem hasBoundedDegree_qsymToMvPowerSeries (x : QSymAlgebra R) :
    PaperLib.MvPowerSeries.HasBoundedDegree (qsymToMvPowerSeries R x) := by
  rw [PaperLib.MvPowerSeries.hasBoundedDegree_def]
  refine ⟨x.toQSym.support.sup compWeight, fun d hd ↦ ?_⟩
  change MvPowerSeries.coeff d (qsymToMvPowerSeries R x) = 0
  rw [coeff_qsymToMvPowerSeries, coeffMAlg_apply, coeffM_def]
  by_contra hne
  have hmem : compOfExponent d ∈ x.toQSym.support := Finsupp.mem_support_iff.mpr hne
  have hle : compWeight (compOfExponent d) ≤ x.toQSym.support.sup compWeight :=
    Finset.le_sup hmem
  rw [compWeight_compOfExponent, monDegree_eq_degree] at hle
  omega

theorem isQuasisymmetric_qsymToMvPowerSeries (x : QSymAlgebra R) :
    PaperLib.MvPowerSeries.IsQuasisymmetric (qsymToMvPowerSeries R x) :=
  (isQuasisymmetric_iff_compOfExponent _).mpr
    ⟨hasBoundedDegree_qsymToMvPowerSeries x,
      fun d₁ d₂ hd ↦ by simp only [coeff_qsymToMvPowerSeries, hd]⟩

/-- Characterization of the image of `NSym.qsymToMvPowerSeries`: a formal power series belongs to
the image if and only if it is quasisymmetric (including bounded degree). -/
theorem mem_range_qsymToMvPowerSeries_iff {f : MvPowerSeries ℕ+ R} :
    f ∈ LinearMap.range (qsymToMvPowerSeries R) ↔ PaperLib.MvPowerSeries.IsQuasisymmetric f := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ isQuasisymmetric_qsymToMvPowerSeries x, fun hf ↦ ?_⟩
  obtain ⟨hdeg, hqs⟩ := (isQuasisymmetric_iff_compOfExponent f).mp hf
  obtain ⟨N, hN⟩ := (PaperLib.MvPowerSeries.hasBoundedDegree_def f).mp hdeg
  let S : Finset (List ℕ+) := (Finset.range (N + 1)).biUnion compsOfWeight
  refine ⟨∑ α ∈ S, MvPowerSeries.coeff (stdExponent α) f • monomialQSymAlg α, ?_⟩
  ext d
  rw [coeff_qsymToMvPowerSeries, map_sum]
  simp only [map_smul, smul_eq_mul, coeffMAlg_monomialQSymAlg, mul_ite, mul_one, mul_zero]
  by_cases hd : monDegree d ≤ N
  · have hmem : compOfExponent d ∈ S := by
      simp only [S, Finset.mem_biUnion, Finset.mem_range, mem_compsOfWeight_iff]
      exact ⟨monDegree d, Nat.lt_succ_of_le hd, compWeight_compOfExponent d⟩
    rw [Finset.sum_eq_single (compOfExponent d) (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd hmem h), ite_eq_left rfl]
    exact hqs _ _ (compOfExponent_stdExponent _)
  · have hd' : N < d.degree := by rw [← monDegree_eq_degree]; omega
    rw [show MvPowerSeries.coeff d f = 0 from hN d hd']
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    split_ifs with hEq
    · exfalso
      simp only [S, Finset.mem_biUnion, Finset.mem_range, mem_compsOfWeight_iff] at hα
      rcases hα with ⟨k, hk, hwk⟩
      have h1 : compWeight (compOfExponent d) = k := hEq.symm ▸ hwk
      rw [compWeight_compOfExponent] at h1
      omega
    · rfl

@[simp] theorem qsymToMvPowerSeries_monomialQSymAlg_nil :
    qsymToMvPowerSeries R (monomialQSymAlg []) = 1 := by
  ext d
  rw [coeff_qsymToMvPowerSeries, MvPowerSeries.coeff_one, coeffMAlg_monomialQSymAlg]
  by_cases hd : d = 0 <;> simp [hd]

end PowerSeries

section AlgebraStructure

variable {R : Type*} [CommSemiring R]

/-- Multiplicative unit $1 = M_{()}$ on `QSymAlgebra R`. -/
noncomputable instance QSymAlgebra.instOne : One (QSymAlgebra R) :=
  ⟨⟨monomialQSym []⟩⟩

/-- Multiplication on `QSymAlgebra R` pulled back from `MvPowerSeries ℕ+ R`. -/
@[no_expose] noncomputable def QSymAlgebra.mul (x y : QSymAlgebra R) : QSymAlgebra R :=
  Classical.choose ((mem_range_qsymToMvPowerSeries_iff (R := R)).mpr
    ((PaperLib.MvPowerSeries.quasisymmetricSubalgebra R).mul_mem
      (isQuasisymmetric_qsymToMvPowerSeries x)
      (isQuasisymmetric_qsymToMvPowerSeries y)))

/-- Multiplicative structure on `QSymAlgebra R`. -/
noncomputable instance QSymAlgebra.instMul : Mul (QSymAlgebra R) :=
  ⟨QSymAlgebra.mul⟩

/-- Natural-number power operation on `QSymAlgebra R`. -/
noncomputable instance QSymAlgebra.instPowNat : Pow (QSymAlgebra R) ℕ :=
  ⟨fun x n ↦ npowRec n x⟩

/-- Natural-number cast into `QSymAlgebra R`. -/
noncomputable instance QSymAlgebra.instNatCast : NatCast (QSymAlgebra R) :=
  ⟨fun n ↦ (n : R) • (1 : QSymAlgebra R)⟩

private lemma qsymToMvPowerSeries_qsymMul (x y : QSymAlgebra R) :
    qsymToMvPowerSeries R (x * y) = qsymToMvPowerSeries R x * qsymToMvPowerSeries R y :=
  Classical.choose_spec ((mem_range_qsymToMvPowerSeries_iff (R := R)).mpr
    ((PaperLib.MvPowerSeries.quasisymmetricSubalgebra R).mul_mem
      (isQuasisymmetric_qsymToMvPowerSeries x)
      (isQuasisymmetric_qsymToMvPowerSeries y)))

@[simp] theorem qsymToMvPowerSeries_one :
    qsymToMvPowerSeries R (1 : QSymAlgebra R) = 1 :=
  qsymToMvPowerSeries_monomialQSymAlg_nil

@[simp] theorem qsymToMvPowerSeries_mul (x y : QSymAlgebra R) :
    qsymToMvPowerSeries R (x * y) = qsymToMvPowerSeries R x * qsymToMvPowerSeries R y :=
  qsymToMvPowerSeries_qsymMul x y

theorem one_eq_monomialQSymAlg_nil : (1 : QSymAlgebra R) = monomialQSymAlg [] := rfl

/-- Power compatibility of `qsymToMvPowerSeries` with natural-number exponents. -/
theorem qsymToMvPowerSeries_npow :
    ∀ (n : ℕ) (x : QSymAlgebra R),
      qsymToMvPowerSeries R (x ^ n) = (qsymToMvPowerSeries R x) ^ n
  | 0, _ => by change qsymToMvPowerSeries R 1 = 1; exact qsymToMvPowerSeries_one
  | n + 1, x => by
    change qsymToMvPowerSeries R (x ^ n * x) =
      (qsymToMvPowerSeries R x) ^ n * qsymToMvPowerSeries R x
    rw [qsymToMvPowerSeries_mul, qsymToMvPowerSeries_npow n x]

/-- Commutative semiring structure on `QSymAlgebra R` pulled back along `qsymToMvPowerSeries`. -/
noncomputable instance QSymAlgebra.instCommSemiring : CommSemiring (QSymAlgebra R) :=
  qsymToMvPowerSeries_injective.commSemiring (qsymToMvPowerSeries R)
    (qsymToMvPowerSeries R).map_zero
    qsymToMvPowerSeries_one
    (qsymToMvPowerSeries R).map_add
    qsymToMvPowerSeries_mul
    (fun n x ↦ map_nsmul (qsymToMvPowerSeries R) n x)
    (fun x n ↦ qsymToMvPowerSeries_npow n x)
    (fun n ↦ by
      change qsymToMvPowerSeries R ((n : R) • (1 : QSymAlgebra R)) = (n : MvPowerSeries ℕ+ R)
      rw [map_smul, qsymToMvPowerSeries_one, Algebra.smul_def, mul_one, map_natCast])

@[simp] theorem coeffMAlg_one (α : List ℕ+) :
    coeffMAlg α (1 : QSymAlgebra R) = if α = [] then 1 else 0 := by
  change coeffMAlg α (monomialQSymAlg []) = _
  rw [coeffMAlg_monomialQSymAlg]
  by_cases h : α = [] <;> simp [h]

/-- Associative unital `R`-algebra structure on `QSymAlgebra R`. -/
noncomputable instance QSymAlgebra.instAlgebra : Algebra R (QSymAlgebra R) :=
  Algebra.ofModule'
    (fun r x ↦ qsymToMvPowerSeries_injective (by
      rw [qsymToMvPowerSeries_mul, map_smul, qsymToMvPowerSeries_one, smul_mul_assoc, one_mul]
      exact (map_smul (qsymToMvPowerSeries R) r x).symm))
    (fun r x ↦ qsymToMvPowerSeries_injective (by
      rw [qsymToMvPowerSeries_mul, map_smul, qsymToMvPowerSeries_one, mul_smul_comm, mul_one]
      exact (map_smul (qsymToMvPowerSeries R) r x).symm))

theorem algebraMap_eq_smul_one (r : R) :
    algebraMap R (QSymAlgebra R) r = r • (1 : QSymAlgebra R) :=
  Algebra.algebraMap_eq_smul_one r

@[simp] theorem coeffMAlg_algebraMap (r : R) (α : List ℕ+) :
    coeffMAlg α (algebraMap R (QSymAlgebra R) r) = if α = [] then r else 0 := by
  rw [algebraMap_eq_smul_one, map_smul, coeffMAlg_one, smul_eq_mul]
  split_ifs <;> simp

variable (R) in
/-- Injective `R`-algebra homomorphism `QSymAlgebra R →ₐ[R] MvPowerSeries ℕ+ R`. -/
noncomputable def qsymToMvPowerSeriesAlgHom :
    QSymAlgebra R →ₐ[R] MvPowerSeries ℕ+ R where
  toFun := qsymToMvPowerSeries R
  map_one' := qsymToMvPowerSeries_one
  map_mul' := qsymToMvPowerSeries_mul
  map_zero' := (qsymToMvPowerSeries R).map_zero
  map_add' := (qsymToMvPowerSeries R).map_add
  commutes' r := by
    rw [algebraMap_eq_smul_one, map_smul, qsymToMvPowerSeries_one,
      ← Algebra.algebraMap_eq_smul_one]

@[simp] theorem toLinearMap_qsymToMvPowerSeriesAlgHom :
    (qsymToMvPowerSeriesAlgHom R).toLinearMap = qsymToMvPowerSeries R := by
  ext x; rfl

@[simp] theorem qsymToMvPowerSeriesAlgHom_apply (x : QSymAlgebra R) :
    qsymToMvPowerSeriesAlgHom R x = qsymToMvPowerSeries R x := rfl

theorem qsymToMvPowerSeriesAlgHom_injective :
    Function.Injective (qsymToMvPowerSeriesAlgHom R) :=
  qsymToMvPowerSeries_injective

/-- The range of `NSym.qsymToMvPowerSeriesAlgHom` coincides with the canonical subalgebra
`PaperLib.MvPowerSeries.quasisymmetricSubalgebra R`. -/
theorem range_qsymToMvPowerSeriesAlgHom :
    (qsymToMvPowerSeriesAlgHom R).range =
      PaperLib.MvPowerSeries.quasisymmetricSubalgebra R := by
  ext f
  rw [AlgHom.mem_range, PaperLib.MvPowerSeries.mem_quasisymmetricSubalgebra_iff]
  simpa using mem_range_qsymToMvPowerSeries_iff (R := R) (f := f)

variable (R) in
/-- Canonical `R`-algebra isomorphism between `QSymAlgebra R` and the canonical subalgebra
`PaperLib.MvPowerSeries.quasisymmetricSubalgebra R` of quasisymmetric formal power series. -/
noncomputable def qsymToMvPowerSeriesEquiv :
    QSymAlgebra R ≃ₐ[R] PaperLib.MvPowerSeries.quasisymmetricSubalgebra R :=
  (AlgEquiv.ofInjective (qsymToMvPowerSeriesAlgHom R) qsymToMvPowerSeriesAlgHom_injective).trans
    (Subalgebra.equivOfEq _ _ (range_qsymToMvPowerSeriesAlgHom (R := R)))

@[simp] theorem coe_qsymToMvPowerSeriesEquiv_apply (x : QSymAlgebra R) :
    (qsymToMvPowerSeriesEquiv R x : MvPowerSeries ℕ+ R) = qsymToMvPowerSeries R x := rfl

variable (R) in
/-- Constant-term `R`-algebra homomorphism $\varepsilon : \mathrm{QSymAlgebra}(R) \to R$,
sending $x \mapsto \mathrm{coeff}_{()}(x)$. -/
noncomputable def counitAlgHom : QSymAlgebra R →ₐ[R] R where
  toRingHom := MvPowerSeries.constantCoeff.comp
    (qsymToMvPowerSeriesAlgHom R : QSymAlgebra R →+* MvPowerSeries ℕ+ R)
  commutes' r := by
    change MvPowerSeries.constantCoeff (qsymToMvPowerSeries R (algebraMap R (QSymAlgebra R) r)) =
      algebraMap R R r
    rw [algebraMap_eq_smul_one, map_smul, qsymToMvPowerSeries_one,
      MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_one, smul_eq_mul, mul_one]
    rfl

theorem counitAlgHom_apply (x : QSymAlgebra R) :
    counitAlgHom R x = coeffMAlg [] x :=
  constantCoeff_qsymToMvPowerSeries x

@[simp] theorem counitAlgHom_monomialQSymAlg (α : List ℕ+) :
    counitAlgHom R (monomialQSymAlg α : QSymAlgebra R) = if α = [] then 1 else 0 := by
  rw [counitAlgHom_apply, coeffMAlg_monomialQSymAlg]

@[simp] theorem counitAlgHom_fundamentalQSymAlg (α : List ℕ+) :
    counitAlgHom R (fundamentalQSymAlg α : QSymAlgebra R) = if α = [] then 1 else 0 := by
  classical
  by_cases h : α = []
  · subst h; simp
  · rw [counitAlgHom_apply, coeffMAlg_fundamentalQSymAlg]
    simp only [h, ite_eq_right_iff, ↓reduceIte]
    intro hc
    exact False.elim (h (by simpa using compWeight_eq_of_coarsens hc))

/-- Multiplicativity of the weight grading on `QSymAlgebra R`: if $x$ has weight $m$ and $y$ has
weight $n$, then $xy$ has weight $m + n$. -/
theorem mul_mem_qsymAlgWeightSubmodule {m n : ℕ} {x y : QSymAlgebra R}
    (hx : x ∈ qsymAlgWeightSubmodule R m) (hy : y ∈ qsymAlgWeightSubmodule R n) :
    x * y ∈ qsymAlgWeightSubmodule R (m + n) := by
  classical
  intro α hne
  have h1 : coeffMAlg α (x * y) =
      MvPowerSeries.coeff (stdExponent α) (qsymToMvPowerSeries R (x * y)) := by
    rw [coeff_qsymToMvPowerSeries, compOfExponent_stdExponent]
  rw [h1, qsymToMvPowerSeries_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hsum : compWeight (compOfExponent p.1) + compWeight (compOfExponent p.2) = compWeight α := by
    rw [compWeight_compOfExponent, compWeight_compOfExponent, ← monDegree_add, hp,
      monDegree_stdExponent]
  by_cases hm : compWeight (compOfExponent p.1) = m
  · have hn : compWeight (compOfExponent p.2) ≠ n := by omega
    rw [coeff_qsymToMvPowerSeries (R := R) y, hy (compOfExponent p.2) hn, mul_zero]
  · rw [coeff_qsymToMvPowerSeries (R := R) x, hx (compOfExponent p.1) hm, zero_mul]

/-- The unit $1 \in \mathrm{QSymAlgebra}(R)$ lies in the weight-$0$ component. -/
theorem one_mem_qsymAlgWeightSubmodule_zero :
    (1 : QSymAlgebra R) ∈ qsymAlgWeightSubmodule R 0 :=
  monomialQSymAlg_mem_qsymAlgWeightSubmodule compWeight_nil

/-- Explicit formula for multiplication of monomial basis elements in `QSymAlgebra R` via
coefficients in `stdExponent` antidiagonals. -/
theorem coeffMAlg_monomialQSymAlg_mul (α β γ : List ℕ+) :
    coeffMAlg γ (monomialQSymAlg α * monomialQSymAlg β : QSymAlgebra R) =
      ((Finset.antidiagonal (stdExponent γ)).filter (fun p ↦
        compOfExponent p.1 = α ∧ compOfExponent p.2 = β)).card := by
  classical
  have h1 : coeffMAlg γ (monomialQSymAlg α * monomialQSymAlg β : QSymAlgebra R) =
      MvPowerSeries.coeff (stdExponent γ)
        (qsymToMvPowerSeries R (monomialQSymAlg α * monomialQSymAlg β)) := by
    rw [coeff_qsymToMvPowerSeries, compOfExponent_stdExponent]
  rw [h1, qsymToMvPowerSeries_mul, MvPowerSeries.coeff_mul, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [coeff_qsymToMvPowerSeries, coeffMAlg_monomialQSymAlg, Nat.cast_one]
  by_cases h1 : compOfExponent p.1 = α <;> by_cases h2 : compOfExponent p.2 = β <;>
    simp [h1, h2, Ne.symm]

end AlgebraStructure

section CommRingInstance

variable {R : Type*} [CommRing R]

/-- Integer cast into `QSymAlgebra R`. -/
noncomputable instance QSymAlgebra.instIntCast : IntCast (QSymAlgebra R) :=
  ⟨fun z ↦ (z : R) • (1 : QSymAlgebra R)⟩

/-- Commutative ring structure on `QSymAlgebra R` over any commutative ring `R`. -/
noncomputable instance QSymAlgebra.instCommRing : CommRing (QSymAlgebra R) :=
  qsymToMvPowerSeries_injective.commRing (qsymToMvPowerSeries R)
    (qsymToMvPowerSeries R).map_zero
    qsymToMvPowerSeries_one
    (qsymToMvPowerSeries R).map_add
    qsymToMvPowerSeries_mul
    (qsymToMvPowerSeries R).map_neg
    (qsymToMvPowerSeries R).map_sub
    (fun n x ↦ map_nsmul (qsymToMvPowerSeries R) n x)
    (fun z x ↦ map_zsmul (qsymToMvPowerSeries R) z x)
    (fun x n ↦ qsymToMvPowerSeries_npow n x)
    (fun n ↦ by
      change qsymToMvPowerSeries R ((n : R) • (1 : QSymAlgebra R)) = (n : MvPowerSeries ℕ+ R)
      rw [map_smul, qsymToMvPowerSeries_one, Algebra.smul_def, mul_one, map_natCast])
    (fun z ↦ by
      change qsymToMvPowerSeries R ((z : R) • (1 : QSymAlgebra R)) = (z : MvPowerSeries ℕ+ R)
      rw [map_smul, qsymToMvPowerSeries_one, Algebra.smul_def, mul_one, map_intCast])

end CommRingInstance

end NSym
