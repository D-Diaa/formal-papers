module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Satake Isomorphism and Weyl-Symmetric Laurent Algebra on $\mathrm{GL}_n$

Satake (1963, Theorem 3) and Cartier (1979, Theorem 4.1) identify the spherical Hecke algebra of
$\mathrm{GL}_n(F_v)$ over a coefficient ring $C$ with the Weyl-invariant Laurent subalgebra
$C[X_1^{\pm 1}, \dots, X_n^{\pm 1}]^{S_n}$ (`weylSymSubalgebra`) and parameterize spherical
eigencharacters (`sphericalEigenchar`, `satakeSpectrumEquiv`) by unordered orbits in
$(C^\times)^n / S_n$ (`SatakeClass`), together with normalized minuscule Hecke elements
(`minusculeHeckeLaurent`), dominant orbit-sum bases (`orbitSumLinearEquiv`), the unitriangular
Satake isomorphism (`satakeTransform`), and local $\mathrm{GL}_2$, $\mathrm{GL}_3$ places
(`UnramifiedLocalPlace`, `gl2TemperedPlaceQ2`, `gl2TrivialPlaceQ3`, `gl3SplitPlaceQ5`).
-/

@[expose] public section

namespace RepresentationTheory.PAdicGroups.SatakeSymAlgebra

/-! ### Coordinate Weyl Action, Contragredient Involution, and Weyl-Symmetric Subalgebra -/

/-- Left coordinate permutation action of `Equiv.Perm (Fin n)` on cocharacters `Fin n → ℤ`. -/
def weylActWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun μ i := μ (σ.symm i)
  invFun μ i := μ (σ i)
  left_inv μ := funext fun i ↦ by simp
  right_inv μ := funext fun i ↦ by simp
  map_add' _ _ := rfl
/-- Coordinate formula for `weylActWeight`. -/
@[scoped simp] theorem weylActWeight_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ)
    (i : Fin n) : weylActWeight σ μ i = μ (σ.symm i) := rfl
private theorem weylActWeight_one {n : ℕ} (μ : Fin n → ℤ) :
    weylActWeight (1 : Equiv.Perm (Fin n)) μ = μ :=
  funext fun _ ↦ by simp [Equiv.Perm.one_def]
/-- Group action law `weylActWeight (σ * τ) μ = weylActWeight σ (weylActWeight τ μ)`. -/
theorem weylActWeight_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    weylActWeight (σ * τ) μ = weylActWeight σ (weylActWeight τ μ) :=
  funext fun _ ↦ by simp [Equiv.Perm.mul_def]
/-- `C`-algebra automorphism of `AddMonoidAlgebra C (Fin n → ℤ)` induced by `σ`. -/
noncomputable def weylActAlgEquiv (C : Type*) [CommRing C] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    AddMonoidAlgebra C (Fin n → ℤ) ≃ₐ[C] AddMonoidAlgebra C (Fin n → ℤ) :=
  AddMonoidAlgebra.domCongr C C (weylActWeight σ)
/-- Action of `weylActAlgEquiv` on a single Laurent monomial. -/
@[scoped simp] theorem weylActAlgEquiv_single {C : Type*} [CommRing C] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) (c : C) :
    weylActAlgEquiv C σ (AddMonoidAlgebra.single μ c) =
      AddMonoidAlgebra.single (weylActWeight σ μ) c :=
  AddMonoidAlgebra.domCongr_single (weylActWeight σ) μ c
private theorem coeff_finset_sum {C : Type*} [CommRing C] {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → AddMonoidAlgebra C (Fin n → ℤ)) (μ : Fin n → ℤ) :
    (∑ x ∈ s, g x).coeff μ = ∑ x ∈ s, (g x).coeff μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      Finset.sum_insert hat]
private theorem weylActAlgEquiv_coeff {C : Type*} [CommRing C] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra C (Fin n → ℤ)) (μ : Fin n → ℤ) :
    (weylActAlgEquiv C σ f).coeff (weylActWeight σ μ) = f.coeff μ := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => simp [AddMonoidAlgebra.coeff_add, hg, hh]
  | single ν c =>
    rw [weylActAlgEquiv_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases hν : ν = μ
    · subst hν
      simp
    · have hne : weylActWeight σ ν ≠ weylActWeight σ μ :=
        fun heq ↦ hν ((weylActWeight σ).injective heq)
      rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hν)]
/-- Identity and multiplicative functoriality of `weylActAlgEquiv`. -/
theorem weylActAlgEquiv_one_and_mul (C : Type*) [CommRing C] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (f : AddMonoidAlgebra C (Fin n → ℤ)) :
    weylActAlgEquiv C (1 : Equiv.Perm (Fin n)) f = f ∧
      weylActAlgEquiv C (σ * τ) f = weylActAlgEquiv C σ (weylActAlgEquiv C τ f) := by
  refine ⟨?_, ?_⟩
  · apply AddMonoidAlgebra.ext
    ext μ
    simpa [weylActWeight_one] using weylActAlgEquiv_coeff (C := C) (1 : Equiv.Perm (Fin n)) f μ
  · induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => simp [map_add, hg, hh]
    | single μ c => simp [weylActWeight_mul]
/-- Contragredient Laurent involution `μ ↦ -μ` (`X_i ↦ X_i⁻¹`). -/
noncomputable def contragredientAlgEquiv (C : Type*) [CommRing C] (n : ℕ) :
    AddMonoidAlgebra C (Fin n → ℤ) ≃ₐ[C] AddMonoidAlgebra C (Fin n → ℤ) :=
  AddMonoidAlgebra.domCongr C C (AddEquiv.neg (Fin n → ℤ))
private theorem contragredientAlgEquiv_single {C : Type*} [CommRing C] {n : ℕ}
    (μ : Fin n → ℤ) (c : C) :
    contragredientAlgEquiv C n (AddMonoidAlgebra.single μ c) = AddMonoidAlgebra.single (-μ) c :=
  AddMonoidAlgebra.domCongr_single (AddEquiv.neg (Fin n → ℤ)) μ c
/-- Involutivity and Weyl-equivariance of `contragredientAlgEquiv`. -/
theorem contragredientAlgEquiv_involutive_and_comm (C : Type*) [CommRing C] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f : AddMonoidAlgebra C (Fin n → ℤ)) :
    contragredientAlgEquiv C n (contragredientAlgEquiv C n f) = f ∧
      contragredientAlgEquiv C n (weylActAlgEquiv C σ f) =
        weylActAlgEquiv C σ (contragredientAlgEquiv C n f) := by
  refine ⟨?_, ?_⟩
  · induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => simp [map_add, hg, hh]
    | single μ c => simp [contragredientAlgEquiv_single]
  · induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => simp [map_add, hg, hh]
    | single μ c =>
      rw [weylActAlgEquiv_single, contragredientAlgEquiv_single,
        contragredientAlgEquiv_single, weylActAlgEquiv_single]
      congr 1
/-- Predicate stating that a Laurent element is fixed by every `σ : Equiv.Perm (Fin n)`. -/
def IsWeylInvariant {C : Type*} [CommRing C] {n : ℕ} (f : AddMonoidAlgebra C (Fin n → ℤ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), weylActAlgEquiv C σ f = f
/-- The Weyl-symmetric Laurent subalgebra $C[X_1^{\pm 1}, \dots, X_n^{\pm 1}]^{S_n}$. -/
noncomputable def weylSymSubalgebra (C : Type*) [CommRing C] (n : ℕ) :
    Subalgebra C (AddMonoidAlgebra C (Fin n → ℤ)) :=
  { carrier := { f | IsWeylInvariant f }
    mul_mem' := fun {a b} ha hb σ ↦ by rw [map_mul, ha σ, hb σ]
    one_mem' := fun σ ↦ map_one (weylActAlgEquiv C σ)
    add_mem' := fun {a b} ha hb σ ↦ by rw [map_add, ha σ, hb σ]
    zero_mem' := fun σ ↦ map_zero (weylActAlgEquiv C σ)
    algebraMap_mem' := fun r σ ↦ AlgEquiv.commutes (weylActAlgEquiv C σ) r }
/-- Closure of `weylSymSubalgebra` under `contragredientAlgEquiv`. -/
theorem contragredient_mem_weylSym {C : Type*} [CommRing C] {n : ℕ}
    {f : AddMonoidAlgebra C (Fin n → ℤ)} (hf : f ∈ weylSymSubalgebra C n) :
    contragredientAlgEquiv C n f ∈ weylSymSubalgebra C n := fun σ ↦ by
  rw [← (contragredientAlgEquiv_involutive_and_comm C σ f).2, hf σ]
/-- Characterization of `weylSymSubalgebra` by orbit constancy of Laurent coefficients. -/
theorem mem_weylSymSubalgebra_iff_coeff {C : Type*} [CommRing C] {n : ℕ}
    (f : AddMonoidAlgebra C (Fin n → ℤ)) :
    f ∈ weylSymSubalgebra C n ↔
      ∀ (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ), f.coeff (weylActWeight σ μ) = f.coeff μ := by
  refine ⟨fun hf σ μ ↦ ?_, fun hcoeff σ ↦ ?_⟩
  · have h := weylActAlgEquiv_coeff σ f μ
    rwa [hf σ] at h
  · apply AddMonoidAlgebra.ext
    ext ν
    have hμ := weylActAlgEquiv_coeff σ f (weylActWeight σ⁻¹ ν)
    have hinv : weylActWeight σ (weylActWeight σ⁻¹ ν) = ν := by
      rw [← weylActWeight_mul, mul_inv_cancel, weylActWeight_one]
    rw [hinv] at hμ
    rw [hμ, hcoeff σ⁻¹ ν]
/-- Evaluation of a Laurent exponent `μ : Fin n → ℤ` at `α : Fin n → Cˣ`, valued in `Cˣ`. -/
def torusMonomialEval {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) (μ : Fin n → ℤ) : Cˣ :=
  ∏ i : Fin n, α i ^ μ i
/-- Zero cocharacter and additive homomorphism laws for `torusMonomialEval`. -/
theorem torusMonomialEval_zero_and_add {C : Type*} [CommRing C] {n : ℕ}
    (α : Fin n → Cˣ) (μ ν : Fin n → ℤ) :
    torusMonomialEval α 0 = 1 ∧
      torusMonomialEval α (μ + ν) = torusMonomialEval α μ * torusMonomialEval α ν := by
  refine ⟨by simp [torusMonomialEval], ?_⟩
  simp only [torusMonomialEval, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add (α i) (μ i) (ν i)
private theorem torusMonomialEval_weylAct {C : Type*} [CommRing C] {n : ℕ}
    (α : Fin n → Cˣ) (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    torusMonomialEval α (weylActWeight σ μ) = torusMonomialEval (α ∘ σ) μ := by
  unfold torusMonomialEval
  have hrew : (∏ i : Fin n, α i ^ weylActWeight σ μ i) =
      ∏ i : Fin n, α (σ (σ.symm i)) ^ μ (σ.symm i) :=
    Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hrew]
  exact Equiv.prod_comp σ.symm (fun j ↦ α (σ j) ^ μ j)
/-- Unital `C`-algebra evaluation homomorphism at spectral parameters `α : Fin n → Cˣ`. -/
noncomputable def evalLaurentAt {C : Type*} [CommRing C] {n : ℕ}
    (α : Fin n → Cˣ) : AddMonoidAlgebra C (Fin n → ℤ) →ₐ[C] C :=
  AddMonoidAlgebra.lift C C (Fin n → ℤ)
    { toFun := fun m ↦ ((torusMonomialEval α (Multiplicative.toAdd m) : Cˣ) : C)
      map_one' := by simp [(torusMonomialEval_zero_and_add α 0 0).1]
      map_mul' := fun _ _ ↦ by simp [toAdd_mul, (torusMonomialEval_zero_and_add α _ _).2] }
/-- Evaluation of `evalLaurentAt` on a single Laurent monomial. -/
@[scoped simp] theorem evalLaurentAt_single {C : Type*} [CommRing C] {n : ℕ}
    (α : Fin n → Cˣ) (μ : Fin n → ℤ) (c : C) :
    evalLaurentAt α (AddMonoidAlgebra.single μ c) = c * (torusMonomialEval α μ : C) := by
  unfold evalLaurentAt
  simp [AddMonoidAlgebra.lift_apply]
/-- Weyl-orbit invariance of `evalLaurentAt` on `weylSymSubalgebra C n`. -/
theorem evalLaurentAt_perm_invariant {C : Type*} [CommRing C] {n : ℕ}
    {f : AddMonoidAlgebra C (Fin n → ℤ)} (hf : f ∈ weylSymSubalgebra C n)
    (α : Fin n → Cˣ) (σ : Equiv.Perm (Fin n)) :
    evalLaurentAt (α ∘ σ) f = evalLaurentAt α f := by
  have heq : ∀ g, evalLaurentAt α (weylActAlgEquiv C σ g) = evalLaurentAt (α ∘ σ) g := fun g ↦ by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | single μ c => simp [torusMonomialEval_weylAct]
  rw [← heq f, hf σ]
/-- Compatibility of `evalLaurentAt` with `contragredientAlgEquiv`. -/
theorem evalLaurentAt_contragredient {C : Type*} [CommRing C] {n : ℕ}
    (α : Fin n → Cˣ) (f : AddMonoidAlgebra C (Fin n → ℤ)) :
    evalLaurentAt α (contragredientAlgEquiv C n f) = evalLaurentAt α⁻¹ f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => simp [map_add, hg, hh]
  | single μ c =>
    simp only [contragredientAlgEquiv_single, evalLaurentAt_single]
    congr 2
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Pi.inv_apply, Pi.neg_apply, inv_zpow', zpow_neg]

/-! ### Elementary Symmetric Laurent Elements, Minuscule Hecke Operators, and Poincaré Duality -/

/-- `(0, 1)`-indicator cocharacter associated to `s : Finset (Fin n)`. -/
def indicatorWeight {n : ℕ} (s : Finset (Fin n)) : Fin n → ℤ := fun i ↦ if i ∈ s then 1 else 0
/-- All-ones determinant cocharacter `(1, …, 1) : Fin n → ℤ`. -/
def allOnesWeight (n : ℕ) : Fin n → ℤ := fun _ ↦ 1
/-- The $k$-th fundamental minuscule coweight $\varpi_k = (1, \dots, 1, 0, \dots, 0)$. -/
def fundCoweight (n k : ℕ) : Fin n → ℤ := fun i ↦ if (i : ℕ) < k then 1 else 0
/-- Indicator cocharacter of `Finset.univ` equals `allOnesWeight n`. -/
@[scoped simp] theorem indicatorWeight_univ (n : ℕ) :
    indicatorWeight (Finset.univ : Finset (Fin n)) = allOnesWeight n :=
  funext fun _ ↦ by simp [indicatorWeight, allOnesWeight]
private theorem weylActWeight_indicator {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    weylActWeight σ (indicatorWeight s) = indicatorWeight (s.map σ.toEmbedding) :=
  funext fun _ ↦ by simp [indicatorWeight, Finset.mem_map_equiv]
/-- The $k$-th elementary symmetric Laurent element $e_k(X_1, \dots, X_n)$. -/
noncomputable def elemSymLaurent (C : Type*) [CommRing C] (n k : ℕ) :
    AddMonoidAlgebra C (Fin n → ℤ) :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
    AddMonoidAlgebra.single (indicatorWeight s) (1 : C)
/-- Determinant Laurent monomial $X_1 \cdots X_n$. -/
noncomputable def detLaurent (C : Type*) [CommRing C] (n : ℕ) : AddMonoidAlgebra C (Fin n → ℤ) :=
  AddMonoidAlgebra.single (allOnesWeight n) (1 : C)
/-- Inverse determinant Laurent monomial $(X_1 \cdots X_n)^{-1}$. -/
noncomputable def invDetLaurent (C : Type*) [CommRing C] (n : ℕ) : AddMonoidAlgebra C (Fin n → ℤ) :=
  AddMonoidAlgebra.single (-allOnesWeight n) (1 : C)
/-- At `k = 0`, `elemSymLaurent C n 0 = 1`. -/
@[scoped simp] theorem elemSymLaurent_zero (C : Type*) [CommRing C] (n : ℕ) :
    elemSymLaurent C n 0 = 1 := by
  simp [elemSymLaurent, AddMonoidAlgebra.one_def]
  rfl
/-- At `k = n`, `elemSymLaurent C n n = detLaurent C n`. -/
theorem elemSymLaurent_self (C : Type*) [CommRing C] (n : ℕ) :
    elemSymLaurent C n n = detLaurent C n := by
  unfold elemSymLaurent detLaurent
  have hps : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hps, Finset.sum_singleton, indicatorWeight_univ]
/-- Two-sided inverse relation `detLaurent C n * invDetLaurent C n = 1`. -/
@[scoped simp] theorem detLaurent_mul_invDetLaurent (C : Type*) [CommRing C] (n : ℕ) :
    detLaurent C n * invDetLaurent C n = 1 := by
  unfold detLaurent invDetLaurent
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
/-- Every `elemSymLaurent C n k` satisfies `IsWeylInvariant`. -/
theorem isWeylInvariant_elemSymLaurent (C : Type*) [CommRing C] (n k : ℕ) :
    IsWeylInvariant (elemSymLaurent C n k) := fun σ ↦ by
  unfold elemSymLaurent
  rw [map_sum]
  refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding)
    (fun s hs ↦ by
      rw [Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hs.2⟩)
    (fun s₁ _ s₂ _ h12 ↦ Finset.ext fun x ↦ by
      simpa [Finset.mem_map_equiv] using Finset.ext_iff.mp h12 (σ x))
    (fun t ht ↦ ⟨t.map σ.symm.toEmbedding, by
      rw [Finset.mem_powersetCard] at ht ⊢
      exact ⟨Finset.subset_univ _, (Finset.card_map _).trans ht.2⟩,
      Finset.ext fun _ ↦ by simp [Finset.mem_map_equiv]⟩)
    (fun s _ ↦ by rw [weylActAlgEquiv_single, weylActWeight_indicator])
/-- Membership of `elemSymLaurent C n k` and `invDetLaurent C n` in `weylSymSubalgebra C n`. -/
theorem elemSym_and_invDet_mem_weylSym (C : Type*) [CommRing C] (n k : ℕ) :
    elemSymLaurent C n k ∈ weylSymSubalgebra C n ∧ invDetLaurent C n ∈ weylSymSubalgebra C n := by
  refine ⟨isWeylInvariant_elemSymLaurent C n k, ?_⟩
  have hinv : contragredientAlgEquiv C n (detLaurent C n) = invDetLaurent C n :=
    contragredientAlgEquiv_single (allOnesWeight n) 1
  rw [← hinv, ← elemSymLaurent_self]
  exact contragredient_mem_weylSym (isWeylInvariant_elemSymLaurent C n n)
/-- Poincaré--contragredient duality: $e_{n - k}(X) = \det(X) \, e_k(X^{-1})$ for $k \le n$. -/
theorem elemSymLaurent_poincare_duality (C : Type*) [CommRing C] {n k : ℕ} (hk : k ≤ n) :
    elemSymLaurent C n (n - k) =
      detLaurent C n * contragredientAlgEquiv C n (elemSymLaurent C n k) := by
  unfold elemSymLaurent detLaurent
  rw [map_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun s _ ↦ sᶜ)
    (fun s hs ↦ by
      rw [Finset.mem_powersetCard] at hs ⊢
      rw [Finset.card_compl, Fintype.card_fin, hs.2]
      exact ⟨Finset.subset_univ _, rfl⟩)
    (fun _ _ _ _ h12 ↦ compl_inj_iff.mp h12)
    (fun t ht ↦ ⟨tᶜ, by
      rw [Finset.mem_powersetCard] at ht ⊢
      rw [Finset.card_compl, Fintype.card_fin, ht.2]
      exact ⟨Finset.subset_univ _, by omega⟩, compl_compl t⟩)
    (fun s _ ↦ by
      rw [contragredientAlgEquiv_single, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      funext i
      by_cases hi : i ∈ s
      · simp [allOnesWeight, indicatorWeight, hi]
      · simp [allOnesWeight, indicatorWeight, hi])
/-- Evaluation of `elemSymLaurent C n k` at spectral parameters `α : Fin n → Cˣ`. -/
theorem evalLaurentAt_elemSymLaurent {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) (k : ℕ) :
    evalLaurentAt α (elemSymLaurent C n k) =
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ s, (α i : C) := by
  unfold elemSymLaurent
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [evalLaurentAt_single, one_mul]
  unfold torusMonomialEval indicatorWeight
  rw [Units.coe_prod, ← Finset.prod_subset (Finset.subset_univ s)]
  · exact Finset.prod_congr rfl fun _ hi ↦ by simp [hi]
  · exact fun _ _ his ↦ by simp [his]
/-- Evaluation of `detLaurent C n` and unit property at `α : Fin n → Cˣ`. -/
theorem evalLaurentAt_detLaurent_and_isUnit {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) :
    evalLaurentAt α (detLaurent C n) = ∏ i : Fin n, (α i : C) ∧
      IsUnit (evalLaurentAt α (detLaurent C n)) := by
  have hdet : evalLaurentAt α (detLaurent C n) = ∏ i : Fin n, (α i : C) := by
    rw [← elemSymLaurent_self, evalLaurentAt_elemSymLaurent]
    have hps : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
      simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rw [hps, Finset.sum_singleton]
  refine ⟨hdet, ?_⟩
  rw [hdet, ← Units.coe_prod]
  exact (∏ i : Fin n, α i).isUnit
/-- Normalized Satake image $\mathcal{S}_v(T_{v, k}) = q_{\mathrm{half}}^{k(n - k)} e_k$. -/
noncomputable def minusculeHeckeLaurent {C : Type*} [CommRing C] (qHalf : Cˣ) (n k : ℕ) :
    AddMonoidAlgebra C (Fin n → ℤ) :=
  ((qHalf ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ))) : Cˣ) : C) • elemSymLaurent C n k
/-- Casselman--Macdonald minuscule double-coset degree $q^{\dim N_{(k, n-k)}} = q^{k(n - k)}$. -/
def minusculeDoubleCosetDeg (q n k : ℕ) : ℕ :=
  q ^ ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card *
    (Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)).card)
/-- Pairing $\langle 2\rho, \mu \rangle = \sum_{i=0}^{n-1} (n - 1 - 2i) \mu_i$. -/
def borelHalfSumPairing (n : ℕ) (μ : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * μ i
private theorem card_fin_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k :=
  Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ))
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h12 ↦ Fin.ext h12)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hk⟩, by simp [Finset.mem_range.mp hj], rfl⟩)
  |>.trans (Finset.card_range k)
private theorem minusculeDoubleCosetDeg_eq_pow {q n k : ℕ} (hk : k ≤ n) :
    minusculeDoubleCosetDeg q n k = q ^ (k * (n - k)) := by
  unfold minusculeDoubleCosetDeg
  have hc : (Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)) =
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k)ᶜ := by
    ext j
    simp
  rw [hc, Finset.card_compl, Fintype.card_fin, card_fin_lt_eq hk]
private theorem sum_range_borel_weights (n k : ℕ) :
    (∑ j ∈ Finset.range k, ((n : ℤ) - 1 - 2 * (j : ℤ))) = (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
/-- On $\varpi_k$ ($k \le n$), the positive-root sum pairing equals $k(n - k)$. -/
theorem borelHalfSumPairing_fundCoweight (n k : ℕ) (hk : k ≤ n) :
    borelHalfSumPairing n (fundCoweight n k) = ((k * (n - k) : ℕ) : ℤ) := by
  unfold borelHalfSumPairing fundCoweight
  have hfilter :
      (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (if (i : ℕ) < k then 1 else 0)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : (i : ℕ) < k
    · simp [h]
    · simp [h]
  rw [hfilter]
  have hbij :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), ((n : ℤ) - 1 - 2 * (i : ℤ))) =
      ∑ j ∈ Finset.range k, ((n : ℤ) - 1 - 2 * (j : ℤ)) :=
    Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ))
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h12 ↦ Fin.ext h12)
      (fun j hj ↦ ⟨⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
        by simp [Finset.mem_range.mp hj], rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, sum_range_borel_weights, Nat.cast_mul, Int.ofNat_sub hk]
/-- Weyl invariance and boundary values (`k = 0` and `k = n`) of `minusculeHeckeLaurent`. -/
theorem minusculeHeckeLaurent_mem_and_endpoints {C : Type*} [CommRing C] (qHalf : Cˣ) (n k : ℕ) :
    minusculeHeckeLaurent qHalf n k ∈ weylSymSubalgebra C n ∧
      minusculeHeckeLaurent qHalf n 0 = 1 ∧ minusculeHeckeLaurent qHalf n n = detLaurent C n :=
  ⟨Subalgebra.smul_mem (weylSymSubalgebra C n) (elemSym_and_invDet_mem_weylSym C n k).1 _,
    by simp [minusculeHeckeLaurent], by simp [minusculeHeckeLaurent, elemSymLaurent_self]⟩
/-- Contragredient Poincaré duality for normalized minuscule Hecke operators ($k \le n$). -/
theorem minusculeHeckeLaurent_poincare {C : Type*} [CommRing C]
    (qHalf : Cˣ) {n k : ℕ} (hk : k ≤ n) :
    minusculeHeckeLaurent qHalf n (n - k) =
      detLaurent C n * contragredientAlgEquiv C n (minusculeHeckeLaurent qHalf n k) := by
  unfold minusculeHeckeLaurent
  have hexp : ((n - k : ℕ) : ℤ) * ((n : ℤ) - ((n - k : ℕ) : ℤ)) =
      (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
    rw [Int.ofNat_sub hk]
    ring
  rw [hexp, elemSymLaurent_poincare_duality C hk, map_smul, mul_smul_comm]
/-- Symmetry and half-modulus square relation for `minusculeDoubleCosetDeg`. -/
theorem minusculeNorm_sq_eq_doubleCosetDeg {C : Type*} [CommRing C]
    (qHalf : Cˣ) (q n k : ℕ) (hq : (qHalf : C) ^ 2 = (q : C)) (hk : k ≤ n) :
    minusculeDoubleCosetDeg q n (n - k) = minusculeDoubleCosetDeg q n k ∧
      (((qHalf ^ ((k : ℤ) * ((n : ℤ) - (k : ℤ))) : Cˣ) : C)) ^ 2 =
        (minusculeDoubleCosetDeg q n k : C) := by
  refine ⟨?_, ?_⟩
  · rw [minusculeDoubleCosetDeg_eq_pow (Nat.sub_le n k), minusculeDoubleCosetDeg_eq_pow hk,
      Nat.sub_sub_self hk, Nat.mul_comm]
  · rw [minusculeDoubleCosetDeg_eq_pow hk]
    have hexp : (k : ℤ) * ((n : ℤ) - (k : ℤ)) = ((k * (n - k) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.ofNat_sub hk]
    rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (k * (n - k)) 2,
      pow_mul, hq, Nat.cast_pow]

/-! ### Dominant Cocharacters, Orbit-Sum Basis, and Triangular Satake Isomorphism -/

/-- Dominant cocharacter condition $\mu_0 \ge \mu_1 \ge \dots \ge \mu_{n-1}$. -/
def IsDominantWeight {n : ℕ} (μ : Fin n → ℤ) : Prop := Antitone μ
/-- Every fundamental coweight `fundCoweight n k` is dominant. -/
theorem isDominantWeight_fundCoweight (n k : ℕ) : IsDominantWeight (fundCoweight n k) := by
  intro i j hij
  by_cases hj : (j : ℕ) < k
  · simp [fundCoweight, Nat.lt_of_le_of_lt hij hj, hj]
  · by_cases hi : (i : ℕ) < k
    · simp [fundCoweight, hi, hj]
    · simp [fundCoweight, hi, hj]
/-- Canonical non-increasing rearrangement of `μ : Fin n → ℤ` in its `Perm (Fin n)` orbit. -/
def dominantSort {n : ℕ} (μ : Fin n → ℤ) : Fin n → ℤ := μ ∘ Tuple.sort (OrderDual.toDual ∘ μ)
/-- `dominantSort μ` is always dominant. -/
theorem isDominantWeight_dominantSort {n : ℕ} (μ : Fin n → ℤ) :
    IsDominantWeight (dominantSort μ) :=
  fun _ _ hij ↦ Tuple.monotone_sort (OrderDual.toDual ∘ μ) hij
private theorem dominantSort_weylAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    dominantSort (weylActWeight σ μ) = dominantSort μ := by
  let f : Fin n → ℤᵒᵈ := OrderDual.toDual ∘ μ
  let τ₁ : Equiv.Perm (Fin n) := σ⁻¹ * Tuple.sort (OrderDual.toDual ∘ weylActWeight σ μ)
  have h1 : Monotone (f ∘ τ₁) := fun _ _ hij ↦
    Tuple.monotone_sort (OrderDual.toDual ∘ weylActWeight σ μ) hij
  exact funext fun i ↦ congr_fun (Tuple.unique_monotone h1 (Tuple.monotone_sort f)) i
private theorem dominantSort_eq_self {n : ℕ} {μ : Fin n → ℤ} (hμ : IsDominantWeight μ) :
    dominantSort μ = μ := by
  let f : Fin n → ℤᵒᵈ := OrderDual.toDual ∘ μ
  have h2 : Monotone (f ∘ (1 : Equiv.Perm (Fin n))) := fun _ _ hij ↦ hμ hij
  exact funext fun i ↦ congr_fun (Tuple.unique_monotone (Tuple.monotone_sort f) h2) i
/-- Two cocharacters lie in the same Weyl orbit iff their `dominantSort` representatives agree. -/
theorem exists_weylAct_eq_iff_dominantSort {n : ℕ} (μ ν : Fin n → ℤ) :
    (∃ σ : Equiv.Perm (Fin n), weylActWeight σ μ = ν) ↔ dominantSort μ = dominantSort ν := by
  refine ⟨fun ⟨σ, h⟩ ↦ h ▸ (dominantSort_weylAct σ μ).symm, fun hsort ↦ ?_⟩
  let σμ : Equiv.Perm (Fin n) := (Tuple.sort (OrderDual.toDual ∘ μ))⁻¹
  let σν : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ ν)
  have hμi : weylActWeight σμ μ = dominantSort μ := funext fun _ ↦ by
    simp [weylActWeight, dominantSort, σμ, Equiv.Perm.inv_def]
  refine ⟨σν * σμ, funext fun i ↦ ?_⟩
  rw [weylActWeight_mul, hμi, hsort]
  simp [weylActWeight, dominantSort, σν]
/-- Finite Weyl orbit `{ weylActWeight σ μ | σ ∈ S_n }` of `μ : Fin n → ℤ`. -/
def weylOrbitFinset {n : ℕ} (μ : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ weylActWeight σ μ)
/-- Membership in `weylOrbitFinset μ` iff `dominantSort ν = dominantSort μ`. -/
theorem mem_weylOrbitFinset_iff {n : ℕ} {μ ν : Fin n → ℤ} :
    ν ∈ weylOrbitFinset μ ↔ dominantSort ν = dominantSort μ := by
  rw [weylOrbitFinset, Finset.mem_image]
  exact ⟨fun ⟨σ, _, h⟩ ↦ h ▸ dominantSort_weylAct σ μ,
    fun h ↦ let ⟨σ, hσ⟩ := (exists_weylAct_eq_iff_dominantSort μ ν).mpr h.symm
      ⟨σ, Finset.mem_univ σ, hσ⟩⟩
private theorem mem_weylOrbitFinset_self {n : ℕ} (μ : Fin n → ℤ) : μ ∈ weylOrbitFinset μ :=
  mem_weylOrbitFinset_iff.mpr rfl
/-- Monomial Weyl-orbit sum $m_\mu = \sum_{\nu \in W \cdot \mu} X^\nu$. -/
noncomputable def orbitSumLaurent (C : Type*) [CommRing C] {n : ℕ} (μ : Fin n → ℤ) :
    AddMonoidAlgebra C (Fin n → ℤ) :=
  ∑ ν ∈ weylOrbitFinset μ, AddMonoidAlgebra.single ν (1 : C)
private theorem orbitSumLaurent_coeff (C : Type*) [CommRing C] {n : ℕ} (μ ν : Fin n → ℤ) :
    (orbitSumLaurent C μ).coeff ν = if ν ∈ weylOrbitFinset μ then 1 else 0 := by
  rw [orbitSumLaurent, coeff_finset_sum]
  by_cases hν : ν ∈ weylOrbitFinset μ
  · rw [Finset.sum_eq_single ν]
    · simp [AddMonoidAlgebra.coeff_single, hν]
    · exact fun _ _ hην ↦ by
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hην)]
    · exact fun hnot ↦ False.elim (hnot hν)
  · rw [Finset.sum_eq_zero]
    · simp [hν]
    · exact fun η hη ↦ by
        rw [AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (show ν ≠ η from fun h ↦ hν (h ▸ hη))]
/-- Every `orbitSumLaurent C μ` lies in `weylSymSubalgebra C n`. -/
theorem orbitSumLaurent_mem_weylSym (C : Type*) [CommRing C] {n : ℕ} (μ : Fin n → ℤ) :
    orbitSumLaurent C μ ∈ weylSymSubalgebra C n := by
  rw [mem_weylSymSubalgebra_iff_coeff]
  intro σ ν
  rw [orbitSumLaurent_coeff, orbitSumLaurent_coeff]
  simp [mem_weylOrbitFinset_iff, dominantSort_weylAct]
/-- Canonical `C`-linear equivalence
`({ μ : Fin n → ℤ // IsDominantWeight μ } →₀ C) ≃ₗ[C] weylSymSubalgebra C n`. -/
noncomputable def orbitSumLinearEquiv (C : Type*) [CommRing C] (n : ℕ) :
    ({ μ : Fin n → ℤ // IsDominantWeight μ } →₀ C) ≃ₗ[C] weylSymSubalgebra C n :=
  let φ : ({ μ : Fin n → ℤ // IsDominantWeight μ } →₀ C) →ₗ[C] weylSymSubalgebra C n :=
    Finsupp.linearCombination C fun μ ↦ ⟨orbitSumLaurent C μ.1, orbitSumLaurent_mem_weylSym C μ.1⟩
  { toLinearMap := φ
    invFun := fun f ↦ Finsupp.comapDomain Subtype.val f.1.coeff Subtype.val_injective.injOn
    left_inv := fun c ↦ by
      ext μ
      rw [Finsupp.comapDomain_apply]
      change (φ c).1.coeff μ.1 = c μ
      have hφ : (φ c).1 = c.sum (fun η r ↦ r • orbitSumLaurent C η.1) := by
        simp only [φ, Finsupp.linearCombination_apply, Finsupp.sum]
        exact map_sum (weylSymSubalgebra C n).val _ _
      rw [hφ, Finsupp.sum, coeff_finset_sum]
      by_cases hμ : μ ∈ c.support
      · rw [Finset.sum_eq_single μ]
        · simp [AddMonoidAlgebra.coeff_smul, orbitSumLaurent_coeff, mem_weylOrbitFinset_self]
        · intro η _ hημ
          have hnot : μ.1 ∉ weylOrbitFinset η.1 := by
            rw [mem_weylOrbitFinset_iff, dominantSort_eq_self μ.2, dominantSort_eq_self η.2]
            exact fun heq ↦ hημ (Subtype.ext heq.symm)
          simp [AddMonoidAlgebra.coeff_smul, orbitSumLaurent_coeff, hnot]
        · exact fun hnot ↦ False.elim (hnot hμ)
      · rw [Finsupp.notMem_support_iff.mp hμ, Finset.sum_eq_zero]
        intro η hη
        have hnot : μ.1 ∉ weylOrbitFinset η.1 := by
          rw [mem_weylOrbitFinset_iff, dominantSort_eq_self μ.2, dominantSort_eq_self η.2]
          exact fun heq ↦ hμ (Subtype.ext heq ▸ hη)
        simp [AddMonoidAlgebra.coeff_smul, orbitSumLaurent_coeff, hnot]
    right_inv := fun f ↦ by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      ext ν
      let c := Finsupp.comapDomain (α := { μ : Fin n → ℤ // IsDominantWeight μ })
        Subtype.val f.1.coeff Subtype.val_injective.injOn
      have hφ : (φ c).1 = c.sum (fun η r ↦ r • orbitSumLaurent C η.1) := by
        simp only [φ, Finsupp.linearCombination_apply, Finsupp.sum]
        exact map_sum (weylSymSubalgebra C n).val _ _
      change (φ c).1.coeff ν = f.1.coeff ν
      rw [hφ, Finsupp.sum, coeff_finset_sum]
      obtain ⟨σ, hσ⟩ := (exists_weylAct_eq_iff_dominantSort (dominantSort ν) ν).mpr
        (dominantSort_eq_self (isDominantWeight_dominantSort ν))
      have hf_sort : f.1.coeff (dominantSort ν) = f.1.coeff ν :=
        (hσ ▸ (mem_weylSymSubalgebra_iff_coeff f.1).mp f.2 σ (dominantSort ν)).symm
      by_cases hν0 : f.1.coeff ν = 0
      · rw [hν0, Finset.sum_eq_zero]
        intro μ _
        by_cases hmem : ν ∈ weylOrbitFinset μ.1
        · have hds : dominantSort ν = μ.1 := by
            rwa [mem_weylOrbitFinset_iff, dominantSort_eq_self μ.2] at hmem
          simp [c, Finsupp.comapDomain_apply, ← hds, hf_sort, hν0]
        · simp [AddMonoidAlgebra.coeff_smul, orbitSumLaurent_coeff, hmem]
      · let dν : { μ : Fin n → ℤ // IsDominantWeight μ } :=
          ⟨dominantSort ν, isDominantWeight_dominantSort ν⟩
        have hmem_supp : dν ∈ c.support := by
          rw [Finsupp.mem_support_iff]
          simpa [c, dν, Finsupp.comapDomain_apply, hf_sort] using hν0
        rw [Finset.sum_eq_single dν]
        · have horb : ν ∈ weylOrbitFinset (dominantSort ν) := by
            rw [mem_weylOrbitFinset_iff, dominantSort_eq_self (isDominantWeight_dominantSort ν)]
          simp [c, dν, Finsupp.comapDomain_apply, AddMonoidAlgebra.coeff_smul,
            orbitSumLaurent_coeff, horb, hf_sort]
        · intro η _ hη
          have hnot : ν ∉ weylOrbitFinset η.1 := by
            rw [mem_weylOrbitFinset_iff, dominantSort_eq_self η.2]
            exact fun heq ↦ hη (Subtype.ext heq.symm)
          simp [AddMonoidAlgebra.coeff_smul, orbitSumLaurent_coeff, hnot]
        · exact fun hnot ↦ False.elim (hnot hmem_supp) }
/-- Action of `orbitSumLinearEquiv` on a finitely supported combination `c`. -/
@[scoped simp] theorem orbitSumLinearEquiv_apply (C : Type*) [CommRing C] {n : ℕ}
    (c : { μ : Fin n → ℤ // IsDominantWeight μ } →₀ C) :
    (orbitSumLinearEquiv C n c).1 = c.sum (fun μ r ↦ r • orbitSumLaurent C μ.1) := by
  change (Finsupp.linearCombination C (fun μ : { η : Fin n → ℤ // IsDominantWeight η } ↦
    (⟨orbitSumLaurent C μ.1, orbitSumLaurent_mem_weylSym C μ.1⟩ : weylSymSubalgebra C n)) c).1 = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact map_sum (weylSymSubalgebra C n).val _ _
/-- Root dominance partial order $\nu \le_{\mathrm{dom}} \mu$ on `Fin n → ℤ`. -/
def DominanceLE {n : ℕ} (ν μ : Fin n → ℤ) : Prop :=
  (∑ i : Fin n, ν i = ∑ i : Fin n, μ i) ∧
    ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (· ≤ k), ν i) ≤ ∑ i ∈ Finset.univ.filter (· ≤ k), μ i
/-- Strict root dominance relation $\nu <_{\mathrm{dom}} \mu$. -/
def DominanceLT {n : ℕ} (ν μ : Fin n → ℤ) : Prop := DominanceLE ν μ ∧ ν ≠ μ
/-- Concrete strict dominance `(1, 1) <_{\mathrm{dom}} (2, 0)` on `Fin 2 → ℤ`. -/
theorem dominanceLT_balanced_pair :
    DominanceLT (![1, 1] : Fin 2 → ℤ) (![2, 0] : Fin 2 → ℤ) := by
  refine ⟨⟨by decide, fun k ↦ ?_⟩, fun h ↦ ?_⟩
  · fin_cases k
    · decide
    · decide
  · have h0 := congr_fun h 0
    norm_num at h0
private theorem dominanceLE_refl {n : ℕ} (μ : Fin n → ℤ) : DominanceLE μ μ := ⟨rfl, fun _ ↦ le_rfl⟩
private theorem dominanceLE_trans {n : ℕ} {η ν μ : Fin n → ℤ}
    (h₁ : DominanceLE η ν) (h₂ : DominanceLE ν μ) : DominanceLE η μ :=
  ⟨h₁.1.trans h₂.1, fun k ↦ (h₁.2 k).trans (h₂.2 k)⟩
private theorem dominanceLE_antisymm {n : ℕ} {ν μ : Fin n → ℤ}
    (h₁ : DominanceLE ν μ) (h₂ : DominanceLE μ ν) : ν = μ := by
  have hpart : ∀ m : ℕ, m ≤ n →
      (∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), ν i) =
        ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m), μ i := fun m hm ↦ by
    cases m with
    | zero => simp
    | succ k =>
      have hk : k < n := Nat.lt_of_succ_le hm
      have heq_set : (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k + 1)) =
          Finset.univ.filter (· ≤ (⟨k, hk⟩ : Fin n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [heq_set]
      exact le_antisymm (h₁.2 ⟨k, hk⟩) (h₂.2 ⟨k, hk⟩)
  funext k
  have hsucc := hpart (k.1 + 1) k.2
  have hprev := hpart k.1 (Nat.le_of_lt k.2)
  have hsplit : ∀ f : Fin n → ℤ,
      (∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k.1 + 1), f i) =
        (∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k.1), f i) + f k := fun f ↦ by
    have hins : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k.1 + 1) =
        insert k (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hins, Finset.sum_insert (by simp), add_comm]
  rw [hsplit ν, hsplit μ, hprev] at hsucc
  linarith
/-- Partial order properties (reflexivity, transitivity, antisymmetry) for `DominanceLE`. -/
theorem dominanceLE_partialOrder_props {n : ℕ} (η ν μ : Fin n → ℤ) :
    DominanceLE μ μ ∧ (DominanceLE η ν → DominanceLE ν μ → DominanceLE η μ) ∧
      (DominanceLE ν μ → DominanceLE μ ν → ν = μ) :=
  ⟨dominanceLE_refl μ, dominanceLE_trans, dominanceLE_antisymm⟩
private theorem dominantWeight_coord_bounds {n : ℕ} {ν μ : { η : Fin n → ℤ // IsDominantWeight η }}
    (hle : DominanceLE ν.1 μ.1) (i : Fin n) :
    (∑ j : Fin n, μ.1 j) - ((n - 1 : ℕ) : ℤ) * μ.1 ⟨0, Nat.zero_lt_of_lt i.2⟩ ≤ ν.1 i ∧
      ν.1 i ≤ μ.1 ⟨0, Nat.zero_lt_of_lt i.2⟩ := by
  let z0 : Fin n := ⟨0, Nat.zero_lt_of_lt i.2⟩
  have h0_set : Finset.univ.filter (· ≤ z0) = {z0} := by
    ext j
    simp [z0, Fin.le_def, Fin.ext_iff]
  have hν0_le : ν.1 z0 ≤ μ.1 z0 := by simpa [h0_set] using hle.2 z0
  have hz0_le : ∀ j : Fin n, z0 ≤ j := fun j ↦ Fin.le_def.mpr (Nat.zero_le j.1)
  let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos⟩
  have hlast_le : ν.1 last ≤ ν.1 i := ν.2 (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))
  have hrest_sub : (Finset.univ.erase last).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
  have hsum_split : (∑ j : Fin n, ν.1 j) = ν.1 last + ∑ j ∈ Finset.univ.erase last, ν.1 j := by
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ last)]
  have herase_upper :
      (∑ j ∈ Finset.univ.erase last, ν.1 j) ≤ ((n - 1 : ℕ) : ℤ) * μ.1 z0 :=
    (Finset.sum_le_sum fun j _ ↦ (ν.2 (hz0_le j)).trans hν0_le).trans_eq
      (by rw [Finset.sum_const, hrest_sub, nsmul_eq_mul])
  exact ⟨by linarith [hle.1, hsum_split, herase_upper, hlast_le], (ν.2 (hz0_le i)).trans hν0_le⟩
/-- Strict root dominance `DominanceLT` is well-founded on dominant cocharacters. -/
theorem wellFounded_dominanceLT (n : ℕ) :
    WellFounded (fun ν μ : { η : Fin n → ℤ // IsDominantWeight η } ↦ DominanceLT ν.1 μ.1) := by
  cases n with
  | zero =>
    exact ⟨fun μ ↦ ⟨μ, fun _ hlt ↦
      False.elim (hlt.2 (funext fun i ↦ False.elim (Nat.not_lt_zero i.1 i.2)))⟩⟩
  | succ m =>
    constructor
    classical
    intro μ
    let lo : ℤ := (∑ j : Fin (m + 1), μ.1 j) - (m : ℤ) * μ.1 0
    let box : Finset (Fin (m + 1) → ℤ) := Fintype.piFinset (fun _ ↦ Finset.Icc lo (μ.1 0))
    have hmem_box : ∀ ν : { η : Fin (m + 1) → ℤ // IsDominantWeight η },
        DominanceLE ν.1 μ.1 → ν.1 ∈ box :=
      fun ν hle ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Icc.mpr (dominantWeight_coord_bounds hle i)
    have hall : ∀ k : ℕ, ∀ η : { ν : Fin (m + 1) → ℤ // IsDominantWeight ν },
        DominanceLE η.1 μ.1 → (box.filter (fun τ ↦ DominanceLE τ η.1)).card ≤ k →
        Acc (fun a b : { ν : Fin (m + 1) → ℤ // IsDominantWeight ν } ↦ DominanceLT a.1 b.1) η := by
      intro k
      induction k with
      | zero =>
        intro η hημ hcard
        have hpos : 0 < (box.filter (fun τ ↦ DominanceLE τ η.1)).card :=
          Finset.card_pos.mpr ⟨η.1, Finset.mem_filter.mpr ⟨hmem_box η hημ, dominanceLE_refl η.1⟩⟩
        omega
      | succ k ih =>
        refine fun η hημ hcard ↦ ⟨η, fun ζ hζη ↦ ih ζ (dominanceLE_trans hζη.1 hημ) ?_⟩
        have hssub : box.filter (fun τ ↦ DominanceLE τ ζ.1) ⊂
            box.filter (fun τ ↦ DominanceLE τ η.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun τ hτ ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hτ).1, dominanceLE_trans (Finset.mem_filter.mp hτ).2 hζη.1⟩,
            fun heq ↦ ?_⟩
          have hη_in : η.1 ∈ box.filter (fun τ ↦ DominanceLE τ η.1) :=
            Finset.mem_filter.mpr ⟨hmem_box η hημ, dominanceLE_refl η.1⟩
          rw [← heq, Finset.mem_filter] at hη_in
          exact hζη.2 (dominanceLE_antisymm hζη.1 hη_in.2)
        have hlt_card := Finset.card_lt_card hssub
        omega
    exact hall (box.filter (fun τ ↦ DominanceLE τ μ.1)).card μ (dominanceLE_refl μ.1) le_rfl
/-- Satake's unitriangularity condition on a spherical Hecke algebra `H`. -/
def IsUnitriangularSatake {C : Type*} [CommRing C] {n : ℕ} {H : Type*} [Ring H] [Algebra C H]
    (b : Module.Basis { μ : Fin n → ℤ // IsDominantWeight μ } C H)
    (S : H →ₐ[C] AddMonoidAlgebra C (Fin n → ℤ)) : Prop :=
  (∀ x : H, S x ∈ weylSymSubalgebra C n) ∧
    ∀ μ : { η : Fin n → ℤ // IsDominantWeight η },
      ∃ r : { η : Fin n → ℤ // IsDominantWeight η } →₀ C,
        (∀ ν ∈ r.support, DominanceLT ν.1 μ.1) ∧
          S (b μ) = orbitSumLaurent C μ.1 + r.sum (fun ν c ↦ c • orbitSumLaurent C ν.1)
/-- Canonical habitation of `IsUnitriangularSatake` on `weylSymSubalgebra C n`. -/
theorem isUnitriangularSatake_weylSym (C : Type*) [CommRing C] (n : ℕ) :
    IsUnitriangularSatake (Module.Basis.ofRepr (orbitSumLinearEquiv C n).symm)
      (weylSymSubalgebra C n).val := by
  refine ⟨fun x ↦ x.2, fun μ ↦ ⟨0, fun ν hν ↦ by simp at hν, ?_⟩⟩
  classical
  rw [Module.Basis.coe_ofRepr, LinearEquiv.symm_symm, Subalgebra.coe_val,
    orbitSumLinearEquiv_apply, Finsupp.sum_zero_index, add_zero,
    Finsupp.sum_single_index (zero_smul C (orbitSumLaurent C μ.1)), one_smul]
private theorem exists_dominance_maximal {n : ℕ}
    {s : Finset { μ : Fin n → ℤ // IsDominantWeight μ }} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, ¬ DominanceLT m.1 x.1 := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m₀, hm₀t, hm₀max⟩ := ih ht
      by_cases hma : DominanceLT m₀.1 a.1
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx hax ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hax.2 rfl
        · exact hm₀max x hxt ⟨dominanceLE_trans hma.1 hax.1,
            fun heq ↦ hma.2 (dominanceLE_antisymm hma.1 (heq ▸ hax.1))⟩
      · refine ⟨m₀, Finset.mem_insert_of_mem hm₀t, fun x hx hmx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hma hmx
        · exact hm₀max x hxt hmx
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_singleton_self a, fun x hx hax ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact hax.2 rfl
      · exact False.elim (Finset.notMem_empty x hxt)
/-- Injectivity of the Satake homomorphism under `IsUnitriangularSatake` (Satake 1963, Thm. 3). -/
theorem satakeTransform_injective {C : Type*} [CommRing C] {n : ℕ}
    {H : Type*} [Ring H] [Algebra C H]
    (b : Module.Basis { μ : Fin n → ℤ // IsDominantWeight μ } C H)
    (S : H →ₐ[C] AddMonoidAlgebra C (Fin n → ℤ)) (hS : IsUnitriangularSatake b S) :
    Function.Injective S := by
  suffices hz : ∀ z : H, S z = 0 → z = 0 from
    fun x y hxy ↦ sub_eq_zero.mp (hz (x - y) (by rw [map_sub, hxy, sub_self]))
  intro z hz
  let c := b.repr z
  by_contra hne
  have hlin : z = c.sum (fun μ r ↦ r • b μ) := by
    have ht := b.linearCombination_repr z
    rw [Finsupp.linearCombination_apply] at ht
    exact ht.symm
  have hc_ne : c ≠ 0 := fun hc0 ↦ hne (by simp [hlin, hc0])
  obtain ⟨μm, hμm_mem, hμm_max⟩ :=
    exists_dominance_maximal (Finsupp.support_nonempty_iff.mpr hc_ne)
  have hSz : S (c.sum (fun μ r ↦ r • b μ)) = 0 := by rwa [← hlin]
  rw [Finsupp.sum, map_sum] at hSz
  have hval0 : (∑ μ ∈ c.support, S (c μ • b μ)).coeff μm.1 = 0 :=
    congr_arg (fun g ↦ g.coeff μm.1) hSz
  rw [coeff_finset_sum] at hval0
  have hterm_μm : (S (c μm • b μm)).coeff μm.1 = c μm := by
    obtain ⟨r, hr_lt, hr_eq⟩ := hS.2 μm
    rw [AlgHom.map_smul_of_tower, hr_eq, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, orbitSumLaurent_coeff]
    simp only [mem_weylOrbitFinset_self, ↓reduceIte]
    have hr0 : (r.sum (fun ν d ↦ d • orbitSumLaurent C ν.1)).coeff μm.1 = 0 := by
      rw [Finsupp.sum, coeff_finset_sum, Finset.sum_eq_zero]
      intro ν hν
      have hnot : μm.1 ∉ weylOrbitFinset ν.1 := by
        rw [mem_weylOrbitFinset_iff, dominantSort_eq_self μm.2, dominantSort_eq_self ν.2]
        exact Ne.symm (hr_lt ν hν).2
      simp [AddMonoidAlgebra.coeff_smul, orbitSumLaurent_coeff, hnot]
    rw [hr0, add_zero, smul_eq_mul, mul_one]
  rw [Finset.sum_eq_single μm] at hval0
  · rw [hterm_μm] at hval0
    exact (Finsupp.mem_support_iff.mp hμm_mem) hval0
  · intro μ hμ hne_μ
    obtain ⟨r, hr_lt, hr_eq⟩ := hS.2 μ
    rw [AlgHom.map_smul_of_tower, hr_eq, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h1 : (orbitSumLaurent C μ.1).coeff μm.1 = 0 := by
      have hnot : μm.1 ∉ weylOrbitFinset μ.1 := by
        rw [mem_weylOrbitFinset_iff, dominantSort_eq_self μm.2, dominantSort_eq_self μ.2]
        exact fun heq ↦ hne_μ (Subtype.ext heq.symm)
      simp [orbitSumLaurent_coeff, hnot]
    have h2 : (r.sum (fun ν d ↦ d • orbitSumLaurent C ν.1)).coeff μm.1 = 0 := by
      rw [Finsupp.sum, coeff_finset_sum, Finset.sum_eq_zero]
      intro ν hν
      have hnot : μm.1 ∉ weylOrbitFinset ν.1 := by
        rw [mem_weylOrbitFinset_iff, dominantSort_eq_self μm.2, dominantSort_eq_self ν.2]
        exact fun heq ↦ hμm_max μ hμ (heq ▸ hr_lt ν hν)
      simp [AddMonoidAlgebra.coeff_smul, orbitSumLaurent_coeff, hnot]
    rw [h1, h2, add_zero, smul_zero]
  · exact fun hnot ↦ False.elim (hnot hμm_mem)
/-- Surjectivity onto `weylSymSubalgebra`: `S.range = weylSymSubalgebra C n` under
`IsUnitriangularSatake` (Satake 1963, Thm. 3 and Cartier 1979, Thm. 4.1). -/
theorem satakeTransform_range_eq_weylSym {C : Type*} [CommRing C] {n : ℕ}
    {H : Type*} [Ring H] [Algebra C H]
    (b : Module.Basis { μ : Fin n → ℤ // IsDominantWeight μ } C H)
    (S : H →ₐ[C] AddMonoidAlgebra C (Fin n → ℤ)) (hS : IsUnitriangularSatake b S) :
    S.range = weylSymSubalgebra C n := by
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ hS.1 x) ?_
  have horb_mem : ∀ μ : { η : Fin n → ℤ // IsDominantWeight η },
      orbitSumLaurent C μ.1 ∈ S.range := fun μ ↦
    @WellFounded.induction _ _ (wellFounded_dominanceLT n)
      (fun η ↦ orbitSumLaurent C η.1 ∈ S.range) μ fun η ih ↦ by
      obtain ⟨r, hr_lt, hr_eq⟩ := hS.2 η
      have hsum_mem : r.sum (fun ν c ↦ c • orbitSumLaurent C ν.1) ∈ S.range := by
        rw [Finsupp.sum]
        exact Subalgebra.sum_mem S.range fun ν hν ↦
          Subalgebra.smul_mem S.range (ih ν (hr_lt ν hν)) (r ν)
      have hdiff : orbitSumLaurent C η.1 =
          S (b η) - r.sum (fun ν c ↦ c • orbitSumLaurent C ν.1) := by
        rw [hr_eq, add_sub_cancel_right]
      rw [hdiff]
      exact Subalgebra.sub_mem S.range ⟨b η, rfl⟩ hsum_mem
  intro f hf
  let g : weylSymSubalgebra C n := ⟨f, hf⟩
  let c := (orbitSumLinearEquiv C n).symm g
  have hg : (orbitSumLinearEquiv C n c).1 = f :=
    congr_arg Subtype.val ((orbitSumLinearEquiv C n).apply_symm_apply g)
  rw [orbitSumLinearEquiv_apply] at hg
  rw [← hg, Finsupp.sum]
  exact Subalgebra.sum_mem S.range fun μ _ ↦ Subalgebra.smul_mem S.range (horb_mem μ) (c μ)
/-- The canonical Satake `C`-algebra isomorphism `H ≃ₐ[C] weylSymSubalgebra C n`
(Satake 1963, Thm. 3 and Cartier 1979, Thm. 4.1). -/
noncomputable def satakeTransform {C : Type*} [CommRing C] {n : ℕ}
    {H : Type*} [Ring H] [Algebra C H]
    (b : Module.Basis { μ : Fin n → ℤ // IsDominantWeight μ } C H)
    (S : H →ₐ[C] AddMonoidAlgebra C (Fin n → ℤ)) (hS : IsUnitriangularSatake b S) :
    H ≃ₐ[C] weylSymSubalgebra C n :=
  AlgEquiv.ofBijective (S.codRestrict (weylSymSubalgebra C n) hS.1)
    ⟨fun _ _ hxy ↦ satakeTransform_injective b S hS (congr_arg Subtype.val hxy), fun y ↦ by
      have hy : y.1 ∈ S.range := (satakeTransform_range_eq_weylSym b S hS).symm ▸ y.2
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩⟩
/-- Evaluation formula for `satakeTransform` and Gelfand--Satake commutativity of `H`. -/
theorem satakeTransform_apply_and_comm {C : Type*} [CommRing C] {n : ℕ}
    {H : Type*} [Ring H] [Algebra C H]
    (b : Module.Basis { μ : Fin n → ℤ // IsDominantWeight μ } C H)
    (S : H →ₐ[C] AddMonoidAlgebra C (Fin n → ℤ)) (hS : IsUnitriangularSatake b S) (x y : H) :
    (satakeTransform b S hS x).1 = S x ∧ x * y = y * x :=
  ⟨rfl, satakeTransform_injective b S hS (by rw [map_mul, map_mul, mul_comm])⟩

/-! ### Satake Characteristic Polynomials, Weyl Orbits, and Spherical Character Bijection -/

/-- Characteristic polynomial $\prod_{i=0}^{n-1} (X - \alpha_i)$ of `α : Fin n → Cˣ`. -/
noncomputable def satakeCharPoly {C : Type*} [CommRing C] {n : ℕ}
    (α : Fin n → Cˣ) : Polynomial C :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i : C))
/-- Diagonal spectral matrix $\mathrm{diag}(\alpha_0, \dots, \alpha_{n-1}) \in M_n(C)$. -/
def satakeDiagMatrix {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) : Matrix (Fin n) (Fin n) C :=
  Matrix.diagonal (fun i ↦ (α i : C))
/-- Characteristic and reciprocal Euler determinant formulas for `satakeDiagMatrix α`. -/
theorem det_satakeDiagMatrix_char_and_euler {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) :
    ((Polynomial.X : Polynomial C) • (1 : Matrix (Fin n) (Fin n) (Polynomial C)) -
        (satakeDiagMatrix α).map Polynomial.C).det = satakeCharPoly α ∧
      ((1 : Matrix (Fin n) (Fin n) (Polynomial C)) -
        (Polynomial.X : Polynomial C) • (satakeDiagMatrix α).map Polynomial.C).det =
        ∏ i : Fin n, (1 - Polynomial.C (α i : C) * Polynomial.X) := by
  refine ⟨?_, ?_⟩
  · have hd : (Polynomial.X : Polynomial C) • (1 : Matrix (Fin n) (Fin n) (Polynomial C)) -
        (satakeDiagMatrix α).map Polynomial.C =
        Matrix.diagonal (fun i : Fin n ↦ Polynomial.X - Polynomial.C (α i : C)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [satakeDiagMatrix]
      · simp [satakeDiagMatrix, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    rw [hd, Matrix.det_diagonal]
    rfl
  · have hd : (1 : Matrix (Fin n) (Fin n) (Polynomial C)) -
        (Polynomial.X : Polynomial C) • (satakeDiagMatrix α).map Polynomial.C =
        Matrix.diagonal (fun i : Fin n ↦ 1 - Polynomial.C (α i : C) * Polynomial.X) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [satakeDiagMatrix, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.map_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        rw [mul_comm]
      · simp [satakeDiagMatrix, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    rw [hd, Matrix.det_diagonal]
private theorem satakeCharPoly_eq_multiset {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) :
    satakeCharPoly α = (((Finset.univ : Finset (Fin n)).val.map fun i ↦ (α i : C)).map
      (fun t ↦ Polynomial.X - Polynomial.C t)).prod := by
  unfold satakeCharPoly
  change (Multiset.map (fun i : Fin n ↦ Polynomial.X - Polynomial.C (α i : C))
    (Finset.univ : Finset (Fin n)).val).prod = _
  rw [Multiset.map_map]
  rfl
private theorem poly_coeff_sum {C ι : Type*} [CommRing C] (s : Finset ι)
    (g : ι → Polynomial C) (m : ℕ) : (∑ x ∈ s, g x).coeff m = ∑ x ∈ s, (g x).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
/-- Vieta's formula: for $0 \le k \le n$, `(satakeCharPoly α).coeff (n - k) = (-1)^k e_k(α)`. -/
theorem satakeCharPoly_coeff {C : Type*} [CommRing C] {n k : ℕ} (α : Fin n → Cˣ) (hk : k ≤ n) :
    (satakeCharPoly α).coeff (n - k) = (-1 : C) ^ k * evalLaurentAt α (elemSymLaurent C n k) := by
  rw [evalLaurentAt_elemSymLaurent, satakeCharPoly, Finset.prod_sub, poly_coeff_sum,
    Finset.mul_sum]
  have hfilter : Finset.powersetCard k (Finset.univ : Finset (Fin n)) =
      (Finset.univ : Finset (Fin n)).powerset.filter (fun t ↦ t.card = k) := by
    ext t
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht_le : t.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ t
  have hcompl : (Finset.univ \ t).card = n - t.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin]
  have hterm : (((-1 : Polynomial C) ^ t.card *
        ∏ _i ∈ Finset.univ \ t, (Polynomial.X : Polynomial C)) *
      ∏ i ∈ t, Polynomial.C (α i : C)) =
      Polynomial.C ((-1 : C) ^ t.card * ∏ i ∈ t, (α i : C)) * Polynomial.X ^ (n - t.card) := by
    rw [Finset.prod_const, hcompl, ← map_prod, Polynomial.C_mul]
    simp only [map_pow, map_neg, map_one]
    ring
  rw [hterm, Polynomial.coeff_C_mul_X_pow]
  by_cases htk : t.card = k
  · subst htk
    simp
  · have hne : n - k ≠ n - t.card := by omega
    simp [htk, hne]
private theorem satakeCharPoly_coeff_of_gt {C : Type*} [CommRing C] {n m : ℕ}
    (α : Fin n → Cˣ) (hm : n < m) : (satakeCharPoly α).coeff m = 0 := by
  nontriviality C
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [satakeCharPoly_eq_multiset, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
  simpa using hm
/-- Weyl-orbit relation on spectral tuples: `∃ σ : Equiv.Perm (Fin n), α ∘ σ = β`. -/
def SameSatakeOrbit {C : Type*} [CommRing C] {n : ℕ} (α β : Fin n → Cˣ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), α ∘ σ = β
/-- Reflexivity of `SameSatakeOrbit`. -/
theorem sameSatakeOrbit_refl {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) :
    SameSatakeOrbit α α := ⟨1, rfl⟩
/-- `Setoid` of Weyl-group orbits on `(Fin n → Cˣ)`. -/
def satakeOrbitSetoid (C : Type*) [CommRing C] (n : ℕ) : Setoid (Fin n → Cˣ) where
  r := SameSatakeOrbit
  iseqv :=
    { refl := sameSatakeOrbit_refl
      symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, funext fun i ↦ by simp [← hσ]⟩
      trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ ⟨σ * τ, funext fun i ↦ by simp [← hτ, ← hσ]⟩ }
/-- Reflexivity of `(satakeOrbitSetoid C n).r`. -/
theorem satakeOrbitSetoid_refl {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) :
    (satakeOrbitSetoid C n).r α α := sameSatakeOrbit_refl α
/-- Quotient $(C^\times)^n / S_n$ of unordered Satake parameter classes. -/
def SatakeClass (C : Type*) [CommRing C] (n : ℕ) : Type _ := Quotient (satakeOrbitSetoid C n)
/-- Projection of an ordered spectral tuple `α : Fin n → Cˣ` to `SatakeClass C n`. -/
def toSatakeClass {C : Type*} [CommRing C] {n : ℕ} (α : Fin n → Cˣ) : SatakeClass C n :=
  Quotient.mk (satakeOrbitSetoid C n) α
/-- Equality in `SatakeClass C n` holds iff `SameSatakeOrbit α β`. -/
theorem toSatakeClass_eq_iff {C : Type*} [CommRing C] {n : ℕ} {α β : Fin n → Cˣ} :
    toSatakeClass α = toSatakeClass β ↔ SameSatakeOrbit α β :=
  Quotient.eq (r := satakeOrbitSetoid C n)
/-- Characteristic polynomial attached to an unordered Satake class in `SatakeClass C n`. -/
noncomputable def satakeClassCharPoly {C : Type*} [CommRing C] {n : ℕ} :
    SatakeClass C n → Polynomial C :=
  Quotient.lift satakeCharPoly fun α _ ⟨σ, hσ⟩ ↦
    hσ ▸ (Equiv.prod_comp σ (fun i ↦ Polynomial.X - Polynomial.C (α i : C))).symm
/-- Evaluation of `satakeClassCharPoly` on `toSatakeClass α`. -/
@[scoped simp] theorem satakeClassCharPoly_mk {C : Type*} [CommRing C] {n : ℕ}
    (α : Fin n → Cˣ) : satakeClassCharPoly (toSatakeClass α) = satakeCharPoly α := rfl
/-- Spherical eigencharacter `weylSymSubalgebra C n →ₐ[C] C` attached to `[α] ∈ SatakeClass C n`. -/
noncomputable def sphericalEigenchar {C : Type*} [CommRing C] {n : ℕ} :
    SatakeClass C n → (weylSymSubalgebra C n →ₐ[C] C) :=
  Quotient.lift (fun α ↦ (evalLaurentAt α).comp (weylSymSubalgebra C n).val) fun α β ⟨σ, hσ⟩ ↦ by
    ext f
    simp only [AlgHom.coe_comp, Subalgebra.coe_val, Function.comp_apply]
    rw [← hσ, evalLaurentAt_perm_invariant f.2 α σ]
/-- Evaluation of `sphericalEigenchar (toSatakeClass α)` on `f ∈ weylSymSubalgebra C n`. -/
@[scoped simp] theorem sphericalEigenchar_mk {C : Type*} [CommRing C] {n : ℕ}
    (α : Fin n → Cˣ) (f : weylSymSubalgebra C n) :
    sphericalEigenchar (toSatakeClass α) f = evalLaurentAt α f.1 := rfl
private theorem multiset_univ_fin_succ {n : ℕ} {γ : Type*} (f : Fin (n + 1) → γ) :
    (Finset.univ : Finset (Fin (n + 1))).val.map f =
      f 0 ::ₘ (Finset.univ : Finset (Fin n)).val.map (f ∘ Fin.succ) := by
  rw [Fin.univ_succ]
  simp only [Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
  rfl
private theorem exists_perm_of_multiset_eq :
    ∀ {n : ℕ} {γ : Type*} (α β : Fin n → γ),
      (Finset.univ : Finset (Fin n)).val.map α = (Finset.univ : Finset (Fin n)).val.map β →
      ∃ σ : Equiv.Perm (Fin n), α ∘ σ = β
  | 0, _, _, _, _ => ⟨1, funext fun i ↦ False.elim (Nat.not_lt_zero i.1 i.2)⟩
  | n + 1, _, α, β, h => by
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp
      (h ▸ Multiset.mem_map_of_mem β (Finset.mem_univ (0 : Fin (n + 1))))
    classical
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
    have hτ0 : (α ∘ τ) 0 = β 0 := by simpa [τ] using hj
    have hperm_τ : (Finset.univ : Finset (Fin (n + 1))).val.map (α ∘ τ) =
        (Finset.univ : Finset (Fin (n + 1))).val.map α := by
      simpa only [Finset.map_val, Multiset.map_map, Equiv.coe_toEmbedding] using
        congr_arg (Multiset.map α) (congr_arg Finset.val (Finset.map_univ_equiv τ))
    have hm := hperm_τ.trans h
    rw [multiset_univ_fin_succ (α ∘ τ), multiset_univ_fin_succ β, hτ0] at hm
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_multiset_eq ((α ∘ τ) ∘ Fin.succ) (β ∘ Fin.succ)
      ((Multiset.cons_inj_right (β 0)).mp hm)
    let σ₁ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun k ↦ (σ₀ k).succ)
        invFun := Fin.cases 0 (fun k ↦ (σ₀.symm k).succ)
        left_inv := fun x ↦ Fin.cases rfl (fun _ ↦ by simp) x
        right_inv := fun x ↦ Fin.cases rfl (fun _ ↦ by simp) x }
    exact ⟨τ * σ₁, funext fun x ↦ Fin.cases hτ0 (fun k ↦ congr_fun hσ₀ k) x⟩
/-- Over an integral domain, `SameSatakeOrbit α β ↔ satakeCharPoly α = satakeCharPoly β`. -/
theorem sameSatakeOrbit_iff_satakeCharPoly_eq {C : Type*} [CommRing C] [IsDomain C] {n : ℕ}
    (α β : Fin n → Cˣ) : SameSatakeOrbit α β ↔ satakeCharPoly α = satakeCharPoly β := by
  refine ⟨fun ⟨σ, h⟩ ↦ h ▸ (Equiv.prod_comp σ
    (fun i ↦ Polynomial.X - Polynomial.C (α i : C))).symm, fun hpoly ↦ ?_⟩
  have hroots := congr_arg Polynomial.roots hpoly
  rw [satakeCharPoly_eq_multiset α, satakeCharPoly_eq_multiset β,
    Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_eq (fun i ↦ (α i : C)) (fun i ↦ (β i : C)) hroots
  exact ⟨σ, funext fun i ↦ Units.ext (congr_fun hσ i)⟩
/-- Over an integral domain, `satakeClassCharPoly` is injective on `SatakeClass C n`. -/
theorem satakeClassCharPoly_injective {C : Type*} [CommRing C] [IsDomain C] (n : ℕ) :
    Function.Injective (satakeClassCharPoly (C := C) (n := n)) :=
  Quotient.ind₂ fun α β h ↦
    toSatakeClass_eq_iff.mpr ((sameSatakeOrbit_iff_satakeCharPoly_eq α β).mpr h)
private theorem inv_eq_of_mul_eq_one {C R : Type*} [CommRing C] [CommRing R]
    (φ ψ : R →+* C) {u v : R} (huv : u * v = 1) (hu : φ u = ψ u) : φ v = ψ v := by
  have h1 : φ u * φ v = 1 := by rw [← map_mul, huv, map_one]
  have h2 : ψ u * ψ v = 1 := by rw [← map_mul, huv, map_one]
  calc φ v = φ v * (ψ u * ψ v) := by rw [h2, mul_one]
    _ = (φ u * φ v) * ψ v := by
      rw [← hu]
      ring
    _ = ψ v := by rw [h1, one_mul]
/-- Equality of `satakeCharPoly α` and `satakeCharPoly β` iff all $e_k(\alpha) = e_k(\beta)$
($1 \le k \le n$) and $e_n(\alpha)^{-1} = e_n(\beta)^{-1}$. -/
theorem satakeCharPoly_eq_iff_elemSym_eval_eq {C : Type*} [CommRing C] {n : ℕ}
    (α β : Fin n → Cˣ) :
    satakeCharPoly α = satakeCharPoly β ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        evalLaurentAt α (elemSymLaurent C n k) = evalLaurentAt β (elemSymLaurent C n k)) ∧
        evalLaurentAt α (invDetLaurent C n) = evalLaurentAt β (invDetLaurent C n) := by
  refine ⟨fun hpoly ↦ ?_, fun ⟨helem, _⟩ ↦ ?_⟩
  · have helem : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        evalLaurentAt α (elemSymLaurent C n k) = evalLaurentAt β (elemSymLaurent C n k) := by
      intro k _ hk
      have hc := congr_arg (fun p : Polynomial C ↦ (-1 : C) ^ k * p.coeff (n - k)) hpoly
      rwa [satakeCharPoly_coeff α hk, satakeCharPoly_coeff β hk, ← mul_assoc, ← mul_assoc,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, one_mul] at hc
    refine ⟨helem, inv_eq_of_mul_eq_one (evalLaurentAt α).toRingHom (evalLaurentAt β).toRingHom
      (detLaurent_mul_invDetLaurent C n) ?_⟩
    cases n with
    | zero =>
      change evalLaurentAt α (detLaurent C 0) = evalLaurentAt β (detLaurent C 0)
      rw [← elemSymLaurent_self, elemSymLaurent_zero, map_one, map_one]
    | succ m =>
      change evalLaurentAt α (detLaurent C (m + 1)) = evalLaurentAt β (detLaurent C (m + 1))
      rw [← elemSymLaurent_self]
      exact helem (m + 1) (Nat.succ_pos m) le_rfl
  · ext m
    by_cases hmn : m < n
    · have hkn : n - m ≤ n := Nat.sub_le n m
      have hm_eq : n - (n - m) = m := Nat.sub_sub_self (Nat.le_of_lt hmn)
      rw [← hm_eq, satakeCharPoly_coeff α hkn, satakeCharPoly_coeff β hkn,
        helem (n - m) (by omega) hkn]
    · by_cases hmeq : m = n
      · subst hmeq
        have ha := satakeCharPoly_coeff α (Nat.zero_le m)
        have hb := satakeCharPoly_coeff β (Nat.zero_le m)
        rw [Nat.sub_zero, elemSymLaurent_zero] at ha hb
        rw [ha, hb, map_one, map_one]
      · exact (satakeCharPoly_coeff_of_gt α (by omega)).trans
          (satakeCharPoly_coeff_of_gt β (by omega)).symm
/-- Over an integral domain, `sphericalEigenchar` is injective on `SatakeClass C n`. -/
theorem sphericalEigenchar_injective {C : Type*} [CommRing C] [IsDomain C] (n : ℕ) :
    Function.Injective (sphericalEigenchar (C := C) (n := n)) := by
  refine Quotient.ind₂ fun α β hχ ↦ ?_
  change toSatakeClass α = toSatakeClass β
  rw [toSatakeClass_eq_iff, sameSatakeOrbit_iff_satakeCharPoly_eq,
    satakeCharPoly_eq_iff_elemSym_eval_eq]
  exact ⟨fun k _ _ ↦ AlgHom.congr_fun hχ ⟨elemSymLaurent C n k,
      (elemSym_and_invDet_mem_weylSym C n k).1⟩,
    AlgHom.congr_fun hχ ⟨invDetLaurent C n, (elemSym_and_invDet_mem_weylSym C n 0).2⟩⟩
/-- Over an algebraically closed field, every monic polynomial $P \in C[X]$ of degree $n$ with
$P(0) \ne 0$ arises as `satakeClassCharPoly c` for a unique $c \in (C^\times)^n / S_n$. -/
theorem existsUnique_satakeClass_of_monic (C : Type*) [Field C] [IsAlgClosed C] {n : ℕ}
    (P : Polynomial C) (hmon : P.Monic) (hdeg : P.natDegree = n) (h0 : P.eval 0 ≠ 0) :
    ∃! c : SatakeClass C n, satakeClassCharPoly c = P := by
  have hP_prod : P = (P.roots.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hmon
  have hcard : P.roots.card = n := by
    have hd := congr_arg Polynomial.natDegree hP_prod
    rwa [hdeg, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, eq_comm] at hd
  let L : List C := P.roots.toList
  have hL : L.length = n := by simpa [L] using hcard
  have hr_ne : ∀ i : Fin n, L[i.1]'(hL ▸ i.2) ≠ 0 := fun i hri ↦
    h0 (Polynomial.isRoot_of_mem_roots (Multiset.mem_toList.mp (hri ▸ List.getElem_mem (hL ▸ i.2))))
  let α : Fin n → Cˣ := fun i ↦ Units.mk0 (L[i.1]'(hL ▸ i.2)) (hr_ne i)
  have hofFn : List.ofFn (fun i : Fin n ↦ (α i : C)) = L :=
    List.ext_getElem (by simp [hL]) (fun _ _ _ ↦ by simp [α])
  have hmult : (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n ↦ (α i : C)) = P.roots := by
    have hval : (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n ↦ (α i : C)) =
        ↑(List.ofFn (fun i : Fin n ↦ (α i : C))) := by simp
    rw [hval, hofFn]
    exact Multiset.coe_toList P.roots
  have hchar : satakeClassCharPoly (toSatakeClass α) = P := by
    rw [satakeClassCharPoly_mk, satakeCharPoly_eq_multiset, hmult, ← hP_prod]
  exact ⟨toSatakeClass α, hchar, fun c hc ↦ satakeClassCharPoly_injective n (hc.trans hchar.symm)⟩
/-- Predicate identifying torus-evaluated spherical eigencharacters on `weylSymSubalgebra C n`. -/
def IsGeometricEigenchar {C : Type*} [CommRing C] {n : ℕ}
    (χ : weylSymSubalgebra C n →ₐ[C] C) : Prop :=
  χ ∈ Set.range (sphericalEigenchar (C := C) (n := n))
/-- Every `sphericalEigenchar c` satisfies `IsGeometricEigenchar`. -/
theorem isGeometricEigenchar_sphericalEigenchar {C : Type*} [CommRing C] {n : ℕ}
    (c : SatakeClass C n) : IsGeometricEigenchar (sphericalEigenchar c) := ⟨c, rfl⟩
/-- Canonical Satake parameter bijection between unordered Satake classes `SatakeClass C n` and
spherical Hecke eigensystems `{ χ : weylSymSubalgebra C n →ₐ[C] C // IsGeometricEigenchar χ }`. -/
noncomputable def satakeSpectrumEquiv (C : Type*) [CommRing C] [IsDomain C] (n : ℕ) :
    SatakeClass C n ≃ { χ : weylSymSubalgebra C n →ₐ[C] C // IsGeometricEigenchar χ } :=
  Equiv.ofInjective (sphericalEigenchar (C := C) (n := n)) (sphericalEigenchar_injective n)
/-- Forward and inverse compatibility of `satakeSpectrumEquiv` with `sphericalEigenchar`. -/
theorem satakeSpectrumEquiv_apply_and_symm {C : Type*} [CommRing C] [IsDomain C] {n : ℕ}
    (c d : SatakeClass C n) :
    (satakeSpectrumEquiv C n c).1 = sphericalEigenchar c ∧
      (satakeSpectrumEquiv C n).symm ⟨sphericalEigenchar d,
        isGeometricEigenchar_sphericalEigenchar d⟩ = d :=
  ⟨rfl, (satakeSpectrumEquiv C n).symm_apply_apply d⟩

/-! ### Unramified Local Places, $\mathrm{GL}_2$ / $\mathrm{GL}_3$ Computations, and Sharpness -/

/-- Unramified local place parameters of rank `n` over `C`. -/
structure UnramifiedLocalPlace (C : Type*) [CommRing C] (n : ℕ) where
  /-- Cardinality $q_v$ of the finite local residue field. -/
  residueCard : ℕ
  /-- Invertible half-modulus element $q_{\mathrm{half}} \in C^\times$. -/
  qHalf : Cˣ
  /-- Nonzero spectral parameter tuple $\alpha \in (C^\times)^n$. -/
  spectralParam : Fin n → Cˣ
/-- Extensionality for `UnramifiedLocalPlace C n`. -/
@[scoped ext] theorem unramifiedLocalPlace_ext {C : Type*} [CommRing C] {n : ℕ}
    {P Q : UnramifiedLocalPlace C n} (hq : P.residueCard = Q.residueCard)
    (hh : P.qHalf = Q.qHalf) (hs : P.spectralParam = Q.spectralParam) : P = Q := by
  cases P
  cases Q
  congr
/-- Eigenvalue $\lambda(T_{v, k})$ of the $k$-th normalized minuscule Hecke operator at `P`. -/
noncomputable def placeHeckeEigenvalue {C : Type*} [CommRing C] {n : ℕ}
    (P : UnramifiedLocalPlace C n) (k : ℕ) : C :=
  evalLaurentAt P.spectralParam (minusculeHeckeLaurent P.qHalf n k)
/-- Calibration condition $n \ge 2$, $q_v \ge 2$, and $q_{\mathrm{half}}^2 = q_v$. -/
def IsCalibratedPlace {C : Type*} [CommRing C] {n : ℕ} (P : UnramifiedLocalPlace C n) : Prop :=
  2 ≤ n ∧ 2 ≤ P.residueCard ∧ (P.qHalf : C) ^ 2 = (P.residueCard : C)
/-- Ramanujan-temperedness $|\alpha_i| = 1$ for all $i \in \mathrm{Fin}\,n$ over $\mathbb{C}$. -/
def IsRamanujanTempered {n : ℕ} (P : UnramifiedLocalPlace ℂ n) : Prop :=
  ∀ i : Fin n, ‖(P.spectralParam i : ℂ)‖ = 1
/-- Explicit $\mathrm{GL}_2$ Hecke eigenvalue $\lambda_1 = q_{\mathrm{half}}(\alpha_0 + \alpha_1)$
and determinant eigenvalue $\lambda_2 = \alpha_0 \alpha_1$. -/
theorem gl2_heckeEigenvalue_formulas {C : Type*} [CommRing C] (P : UnramifiedLocalPlace C 2) :
    placeHeckeEigenvalue P 1 =
        (P.qHalf : C) * ((P.spectralParam 0 : C) + (P.spectralParam 1 : C)) ∧
      placeHeckeEigenvalue P 2 = (P.spectralParam 0 : C) * (P.spectralParam 1 : C) := by
  refine ⟨?_, ?_⟩
  · unfold placeHeckeEigenvalue minusculeHeckeLaurent
    rw [AlgHom.map_smul_of_tower, evalLaurentAt_elemSymLaurent]
    have hps1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) = {{0}, {1}} := by decide
    rw [hps1, Finset.sum_pair (by decide)]
    simp [smul_eq_mul]
  · unfold placeHeckeEigenvalue
    rw [(minusculeHeckeLaurent_mem_and_endpoints P.qHalf 2 2).2.2,
      (evalLaurentAt_detLaurent_and_isUnit P.spectralParam).1, Fin.prod_univ_two]
/-- Explicit $\mathrm{GL}_2$ Hecke characteristic polynomial identity
$X^2 - q_{\mathrm{half}}^{-1} \lambda_1 X + \lambda_2 = (X - \alpha_0)(X - \alpha_1)$. -/
theorem gl2_satakeCharPoly_eq_heckePoly {C : Type*} [CommRing C] (P : UnramifiedLocalPlace C 2) :
    satakeCharPoly P.spectralParam =
      Polynomial.X ^ 2 -
        Polynomial.C (((P.qHalf⁻¹ : Cˣ) : C) * placeHeckeEigenvalue P 1) * Polynomial.X +
        Polynomial.C (placeHeckeEigenvalue P 2) := by
  obtain ⟨h1, h2⟩ := gl2_heckeEigenvalue_formulas P
  have hinv_mul : ((P.qHalf⁻¹ : Cˣ) : C) * placeHeckeEigenvalue P 1 =
      (P.spectralParam 0 : C) + (P.spectralParam 1 : C) := by
    rw [h1, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [hinv_mul, h2, satakeCharPoly, Fin.prod_univ_two, map_add, map_mul]
  ring
/-- Ramanujan-tempered $\mathrm{GL}_2$ bound $|\lambda(T_{v, 1})| \le 2 |q_{\mathrm{half}}|$. -/
theorem gl2_tempered_hecke_bound (P : UnramifiedLocalPlace ℂ 2) (hT : IsRamanujanTempered P) :
    ‖placeHeckeEigenvalue P 1‖ ≤ 2 * ‖(P.qHalf : ℂ)‖ := by
  have hsum : ‖(P.spectralParam 0 : ℂ) + (P.spectralParam 1 : ℂ)‖ ≤ 2 := by
    have hle := norm_add_le (P.spectralParam 0 : ℂ) (P.spectralParam 1 : ℂ)
    rw [hT 0, hT 1] at hle
    linarith
  rw [(gl2_heckeEigenvalue_formulas P).1, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
/-- Non-temperedness of the trivial $\mathrm{GL}_2$ representation: $2 r < q + 1$ whenever
$q \ge 2$ and $r^2 = q$. -/
theorem trivial_gl2_exceeds_ramanujan {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr2 : r ^ 2 = (q : ℝ)) :
    2 * r < (q : ℝ) + 1 := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hne : r - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h] at hr2
    linarith
  have hpos : 0 < (r - 1) ^ 2 := pow_two_pos_of_ne_zero hne
  linarith [show (r - 1) ^ 2 = r ^ 2 - 2 * r + 1 by ring]
/-- Tempered $\mathrm{GL}_2$ local place at $q_v = 2$ with $\alpha = (i, -i)$. -/
noncomputable def gl2TemperedPlaceQ2 : UnramifiedLocalPlace ℂ 2 where
  residueCard := 2
  qHalf := Units.mk0 ((Real.sqrt 2 : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  spectralParam :=
    ![Units.mk0 Complex.I Complex.I_ne_zero,
      Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)]
/-- Unramified trivial $\mathrm{GL}_2$ local place at $q_v = 3$ with
$\alpha = (\sqrt{3}, \sqrt{3}^{-1})$. -/
noncomputable def gl2TrivialPlaceQ3 : UnramifiedLocalPlace ℂ 2 :=
  let s3 : ℂˣ := Units.mk0 ((Real.sqrt 3 : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  { residueCard := 3, qHalf := s3
    spectralParam := ![s3, ⟨s3.inv, s3.val, s3.inv_val, s3.val_inv⟩] }
/-- Tempered split $\mathrm{GL}_3$ local place at $q_v = 5$ with $\alpha = (1, -1, 1)$. -/
noncomputable def gl3SplitPlaceQ5 : UnramifiedLocalPlace ℂ 3 where
  residueCard := 5
  qHalf := Units.mk0 ((Real.sqrt 5 : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  spectralParam := ![1, Units.mk0 (-1 : ℂ) (by norm_num), 1]
/-- Calibration and Ramanujan-temperedness of the concrete local places at $q_v = 2, 3, 5$. -/
theorem calibrated_and_tempered_places :
    IsCalibratedPlace gl2TemperedPlaceQ2 ∧ IsCalibratedPlace gl2TrivialPlaceQ3 ∧
      IsCalibratedPlace gl3SplitPlaceQ5 ∧ IsRamanujanTempered gl2TemperedPlaceQ2 := by
  refine ⟨⟨le_rfl, le_rfl, ?_⟩, ⟨le_rfl, ?_, ?_⟩, ⟨by omega, ?_, ?_⟩, fun i ↦ ?_⟩
  · dsimp [gl2TemperedPlaceQ2]
    norm_cast
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · dsimp [gl2TrivialPlaceQ3]
    omega
  · dsimp [gl2TrivialPlaceQ3]
    norm_cast
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · dsimp [gl3SplitPlaceQ5]
    omega
  · dsimp [gl3SplitPlaceQ5]
    norm_cast
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  · fin_cases i
    · exact Complex.norm_I
    · simp [gl2TemperedPlaceQ2]
/-- Explicit Hecke eigenvalues $\lambda_1 = 0$ and $\lambda_2 = 1$ for `gl2TemperedPlaceQ2`. -/
theorem gl2TemperedPlaceQ2_eval :
    placeHeckeEigenvalue gl2TemperedPlaceQ2 1 = 0 ∧
      placeHeckeEigenvalue gl2TemperedPlaceQ2 2 = 1 := by
  obtain ⟨h1, h2⟩ := gl2_heckeEigenvalue_formulas gl2TemperedPlaceQ2
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp [gl2TemperedPlaceQ2]
  · rw [h2]
    simp [gl2TemperedPlaceQ2]
/-- Trivial $\mathrm{GL}_2$ place at $q_v = 3$: $\lambda_1 = 4$, $\lambda_2 = 1$, and
$2 |q_{\mathrm{half}}| < |\lambda_1|$ (violating the Ramanujan bound $2 \sqrt{3}$). -/
theorem gl2TrivialPlaceQ3_eval :
    placeHeckeEigenvalue gl2TrivialPlaceQ3 1 = 4 ∧
      placeHeckeEigenvalue gl2TrivialPlaceQ3 2 = 1 ∧
      2 * ‖(gl2TrivialPlaceQ3.qHalf : ℂ)‖ < ‖placeHeckeEigenvalue gl2TrivialPlaceQ3 1‖ := by
  obtain ⟨h1, h2⟩ := gl2_heckeEigenvalue_formulas gl2TrivialPlaceQ3
  have hs3_sq : (gl2TrivialPlaceQ3.qHalf : ℂ) ^ 2 = 3 :=
    (calibrated_and_tempered_places.2.1).2.2
  have hev1 : placeHeckeEigenvalue gl2TrivialPlaceQ3 1 = 4 := by
    rw [h1]
    have hmul : (gl2TrivialPlaceQ3.qHalf : ℂ) *
        ((gl2TrivialPlaceQ3.spectralParam 0 : ℂ) + (gl2TrivialPlaceQ3.spectralParam 1 : ℂ)) =
        (gl2TrivialPlaceQ3.qHalf : ℂ) ^ 2 +
          ((gl2TrivialPlaceQ3.qHalf * gl2TrivialPlaceQ3.qHalf⁻¹ : ℂˣ) : ℂ) := by
      dsimp [gl2TrivialPlaceQ3]
      ring
    rw [hmul, hs3_sq, mul_inv_cancel, Units.val_one]
    norm_num
  have hev2 : placeHeckeEigenvalue gl2TrivialPlaceQ3 2 = 1 := by
    rw [h2]
    change ((gl2TrivialPlaceQ3.qHalf * gl2TrivialPlaceQ3.qHalf⁻¹ : ℂˣ) : ℂ) = 1
    rw [mul_inv_cancel, Units.val_one]
  refine ⟨hev1, hev2, ?_⟩
  rw [hev1, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hnq : ‖(gl2TrivialPlaceQ3.qHalf : ℂ)‖ = Real.sqrt 3 := by
    dsimp [gl2TrivialPlaceQ3]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  rw [hnq]
  have hlt := trivial_gl2_exceeds_ramanujan (q := 3) (by omega)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  norm_num at hlt
  linarith
/-- Explicit Hecke eigenvalues $\lambda_1 = 5$, $\lambda_2 = -5$, and temperedness for
`gl3SplitPlaceQ5`. -/
theorem gl3SplitPlaceQ5_eval :
    IsRamanujanTempered gl3SplitPlaceQ5 ∧
      placeHeckeEigenvalue gl3SplitPlaceQ5 1 = 5 ∧
      placeHeckeEigenvalue gl3SplitPlaceQ5 2 = -5 := by
  have hT : IsRamanujanTempered gl3SplitPlaceQ5 := fun i ↦ by
    fin_cases i
    · simp [gl3SplitPlaceQ5]
    · simp [gl3SplitPlaceQ5]
    · simp [gl3SplitPlaceQ5]
  have hq5 : (gl3SplitPlaceQ5.qHalf : ℂ) ^ 2 = 5 :=
    (calibrated_and_tempered_places.2.2.1).2.2
  refine ⟨hT, ?_, ?_⟩
  · unfold placeHeckeEigenvalue minusculeHeckeLaurent
    rw [AlgHom.map_smul_of_tower, evalLaurentAt_elemSymLaurent]
    have hps1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)) = {{0}, {1}, {2}} := by decide
    rw [hps1]
    have hsum : (∑ s ∈ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))),
        ∏ i ∈ s, (gl3SplitPlaceQ5.spectralParam i : ℂ)) = 1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
      simp [gl3SplitPlaceQ5]
    have hexp : gl3SplitPlaceQ5.qHalf ^ (((1 : ℕ) : ℤ) * (((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))) =
        gl3SplitPlaceQ5.qHalf ^ 2 := by norm_num
    rw [hsum, smul_eq_mul, hexp, Units.val_pow_eq_pow_val, hq5, mul_one]
  · unfold placeHeckeEigenvalue minusculeHeckeLaurent
    rw [AlgHom.map_smul_of_tower, evalLaurentAt_elemSymLaurent]
    have hps2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
        {{0, 1}, {0, 2}, {1, 2}} := by decide
    rw [hps2]
    have hsum : (∑ s ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
        ∏ i ∈ s, (gl3SplitPlaceQ5.spectralParam i : ℂ)) = -1 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
      simp [gl3SplitPlaceQ5]
    have hexp : gl3SplitPlaceQ5.qHalf ^ (((2 : ℕ) : ℤ) * (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ))) =
        gl3SplitPlaceQ5.qHalf ^ 2 := by norm_num
    rw [hsum, smul_eq_mul, hexp, Units.val_pow_eq_pow_val, hq5]
    ring
/-- Sharpness of Weyl symmetry ($n \ge 2$): the single coordinate monomial $X_0$ is not in
`weylSymSubalgebra C (n + 2)` over any nontrivial commutative ring `C`. -/
theorem single_coord_not_mem_weylSym (C : Type*) [CommRing C] [Nontrivial C] (n : ℕ) :
    AddMonoidAlgebra.single (indicatorWeight ({0} : Finset (Fin (n + 2)))) (1 : C) ∉
      weylSymSubalgebra C (n + 2) := by
  intro hmem
  let e0 : Fin (n + 2) → ℤ := indicatorWeight ({0} : Finset (Fin (n + 2)))
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 1
  have hc := (mem_weylSymSubalgebra_iff_coeff (AddMonoidAlgebra.single e0 (1 : C))).mp hmem σ e0
  have hne : weylActWeight σ e0 ≠ e0 := fun heq ↦ by
    have h0 := congr_fun heq 0
    simp [weylActWeight, σ, e0, indicatorWeight] at h0
  change (Finsupp.single e0 (1 : C)) (weylActWeight σ e0) = (Finsupp.single e0 (1 : C)) e0 at hc
  rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at hc
  exact zero_ne_one hc
/-- Ordered rational spectral pair $(2, 3) \in (\mathbb{Q}^\times)^2$. -/
def pairTwoThree : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
/-- Swapped rational spectral pair $(3, 2) \in (\mathbb{Q}^\times)^2$. -/
def pairThreeTwo : Fin 2 → ℚˣ := ![Units.mk0 3 (by norm_num), Units.mk0 2 (by norm_num)]
/-- Sharpness of unordered Satake quotienting: `pairTwoThree ≠ pairThreeTwo` as ordered tuples,
yet `toSatakeClass pairTwoThree = toSatakeClass pairThreeTwo`. -/
theorem pairTwoThree_ne_yet_same_satakeClass :
    pairTwoThree ≠ pairThreeTwo ∧ toSatakeClass pairTwoThree = toSatakeClass pairThreeTwo := by
  refine ⟨fun h ↦ ?_, toSatakeClass_eq_iff.mpr ⟨Equiv.swap 0 1, ?_⟩⟩
  · have h0 := congr_arg Units.val (congr_fun h 0)
    simp [pairTwoThree, pairThreeTwo] at h0
  · funext i
    fin_cases i
    · rfl
    · rfl
/-- Sharpness of nonvanishing spectral coordinates: if `γ i = 0` for some `i : Fin n` over a
nontrivial commutative ring `C`, then $\prod_{j} \gamma_j$ is not a unit in `C`. -/
theorem not_isUnit_prod_of_zero_coord {C : Type*} [CommRing C] [Nontrivial C] {n : ℕ}
    (γ : Fin n → C) {i : Fin n} (hi : γ i = 0) : ¬ IsUnit (∏ j : Fin n, γ j) := by
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
  exact not_isUnit_zero

end RepresentationTheory.PAdicGroups.SatakeSymAlgebra
