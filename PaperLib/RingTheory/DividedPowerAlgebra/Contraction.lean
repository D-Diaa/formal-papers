module

public import PaperLib.Algebra.MvPolynomial.CommutingEval
public import PaperLib.RingTheory.DividedPowerAlgebra.Basis
public import PaperLib.RingTheory.DividedPowerAlgebra.HopfAlgebra
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Macaulay Contraction Action and Inverse Systems

Characteristic-free Macaulay contraction of multivariate polynomials on `DividedPowerAlgebra R M`,
contraction calculus (monomial formula, degree shift, Waring evaluation, functoriality, linear
substitution), Macaulay inverse systems and annihilator ideals, and characteristic bridges.

## Main declarations

- `DividedPowerAlgebra.contractDeriv`, `DividedPowerAlgebra.contractDerivLinear`,
  `DividedPowerAlgebra.contractDeriv_commute`, `DividedPowerAlgebra.mvContract`: contraction action.
- `DividedPowerAlgebra.contractDeriv_coord_dpMonomial`,
  `DividedPowerAlgebra.mvContract_monomial_dpMonomial`,
  `DividedPowerAlgebra.mvContract_mem_homogeneousSubmodule`,
  `DividedPowerAlgebra.mvContract_eq_zero_of_lt`,
  `DividedPowerAlgebra.mvContract_dp_of_isHomogeneous`,
  `DividedPowerAlgebra.map_mvContract`, `DividedPowerAlgebra.mvContract_linearSubst`: calculus.
- `DividedPowerAlgebra.inverseSystem`, `DividedPowerAlgebra.annihilatorIdeal`,
  `DividedPowerAlgebra.formAnnihilator`, `DividedPowerAlgebra.homogeneousFormAnnihilator`:
  inverse systems and annihilator ideals.
- `DividedPowerAlgebra.toDividedPowerBialgHom_ι_pow`,
  `DividedPowerAlgebra.toDividedPowerBialgHom_prod_ι_pow`,
  `DividedPowerAlgebra.toDividedPowerBialgHom_fintype_prod_ι_pow`,
  `DividedPowerAlgebra.mvContract_zmod_two_witness`: characteristic bridges.
-/

public section
open Module
namespace DividedPowerAlgebra

section ContractionAction
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Contraction derivation on `DividedPowerAlgebra R M` along `ψ : Module.Dual R M`,
sending `dp R 0 m ↦ 0` and `dp R (n + 1) m ↦ ψ m • dp R n m`. -/
@[expose] noncomputable def contractDeriv (ψ : Module.Dual R M) :
    Derivation R (DividedPowerAlgebra R M) (DividedPowerAlgebra R M) :=
  dpDerivation ((Algebra.linearMap R (DividedPowerAlgebra R M)).comp ψ)

theorem contractDeriv_def (ψ : Module.Dual R M) :
    contractDeriv ψ = dpDerivation ((Algebra.linearMap R (DividedPowerAlgebra R M)).comp ψ) := rfl

@[simp, grind =] theorem contractDeriv_dp_zero (ψ : Module.Dual R M) (m : M) :
    contractDeriv ψ (dp R 0 m) = 0 := dpDerivation_dp_zero _ m

@[simp, grind =] theorem contractDeriv_dp_succ (ψ : Module.Dual R M) (n : ℕ) (m : M) :
    contractDeriv ψ (dp R (n + 1) m) = ψ m • dp R n m := by
  rw [contractDeriv_def, dpDerivation_dp_succ, LinearMap.comp_apply, Algebra.linearMap_apply]
  change dp R n m * algebraMap R (DividedPowerAlgebra R M) (ψ m) = ψ m • dp R n m
  rw [mul_comm, Algebra.smul_def]

@[simp, grind =] theorem contractDeriv_embed (ψ : Module.Dual R M) (m : M) :
    contractDeriv ψ (embed R M m) = algebraMap R (DividedPowerAlgebra R M) (ψ m) := by
  rw [contractDeriv_def, dpDerivation_embed, LinearMap.comp_apply, Algebra.linearMap_apply]

@[simp] theorem contractDeriv_zero : contractDeriv (0 : Module.Dual R M) = 0 := by
  rw [contractDeriv_def, LinearMap.comp_zero, dpDerivation_zero]

@[simp] theorem contractDeriv_add (ψ₁ ψ₂ : Module.Dual R M) :
    contractDeriv (ψ₁ + ψ₂) = contractDeriv ψ₁ + contractDeriv ψ₂ := by
  rw [contractDeriv_def, LinearMap.comp_add, dpDerivation_add]; rfl

@[simp] theorem contractDeriv_smul (r : R) (ψ : Module.Dual R M) :
    contractDeriv (r • ψ) = r • contractDeriv ψ := by
  rw [contractDeriv_def, LinearMap.comp_smul, dpDerivation_smul]; rfl

variable (R M) in
/-- The `R`-linear map sending `ψ : Module.Dual R M` to `contractDeriv ψ`. -/
@[expose] noncomputable def contractDerivLinear :
    Module.Dual R M →ₗ[R] Derivation R (DividedPowerAlgebra R M) (DividedPowerAlgebra R M) :=
  { toFun := contractDeriv, map_add' := contractDeriv_add, map_smul' := contractDeriv_smul }

@[simp, grind =] theorem contractDerivLinear_apply (ψ : Module.Dual R M) :
    contractDerivLinear R M ψ = contractDeriv ψ := rfl

private lemma contractDeriv_dp_comm (ψ₁ ψ₂ : Module.Dual R M) (n : ℕ) (m : M) :
    contractDeriv ψ₁ (contractDeriv ψ₂ (dp R n m)) =
      contractDeriv ψ₂ (contractDeriv ψ₁ (dp R n m)) := by
  match n with
  | 0 => simp
  | 1 => rw [show dp R 1 m = embed R M m from rfl]; simp
  | k + 2 => simp only [contractDeriv_dp_succ, Derivation.map_smul, smul_smul, mul_comm]

/-- Contraction derivations along any two linear functionals commute. -/
theorem contractDeriv_commute (ψ₁ ψ₂ : Module.Dual R M) :
    Commute (contractDeriv ψ₁).toLinearMap (contractDeriv ψ₂).toLinearMap := by
  rw [Commute, SemiconjBy]; ext x
  change contractDeriv ψ₁ (contractDeriv ψ₂ x) = contractDeriv ψ₂ (contractDeriv ψ₁ x)
  induction x using DividedPowerAlgebra.induction_on with
  | C r => simp
  | add x y hx hy => simp [hx, hy]
  | dp x n m hx =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hx, contractDeriv_dp_comm]; ring

/-- Pointwise commutativity of two contraction derivations. -/
theorem contractDeriv_comm (ψ₁ ψ₂ : Module.Dual R M) (F : DividedPowerAlgebra R M) :
    contractDeriv ψ₁ (contractDeriv ψ₂ F) = contractDeriv ψ₂ (contractDeriv ψ₁ F) :=
  DFunLike.congr_fun (contractDeriv_commute ψ₁ ψ₂).eq F

private lemma contractDeriv_prod_dp_mem (ψ : Module.Dual R M) :
    ∀ l : List (ℕ × M), ∀ k : ℕ, (l.map Prod.fst).sum = k + 1 →
      contractDeriv ψ (l.map fun nm ↦ dp R nm.1 nm.2).prod ∈
        homogeneousSubmodule (R := R) (M := M) k
  | [], _, hk => by simp at hk
  | (0, m) :: tl, k, hk => by
    simp only [List.map_cons, List.sum_cons, zero_add] at hk
    simp only [List.map_cons, List.prod_cons, dp_zero, one_mul]
    exact contractDeriv_prod_dp_mem ψ tl k hk
  | (n + 1, m) :: tl, k, hk => by
    simp only [List.map_cons, List.sum_cons] at hk
    simp only [List.map_cons, List.prod_cons, Derivation.leibniz, contractDeriv_dp_succ,
      smul_eq_mul]
    have htl := prod_dp_mem_homogeneousSubmodule (R := R) tl
    refine Submodule.add_mem _ ?_ ?_
    · cases hs : (tl.map Prod.fst).sum with
      | zero =>
        rw [hs] at htl; rw [derivation_eq_zero_of_mem_zero (contractDeriv ψ) htl, mul_zero]
        exact Submodule.zero_mem _
      | succ s =>
        simpa [show n + 1 + s = k by omega] using mul_mem_homogeneousSubmodule
          (dp_mem_homogeneousSubmodule (n + 1) m) (contractDeriv_prod_dp_mem ψ tl s hs)
    · rw [mul_smul_comm]; refine Submodule.smul_mem _ (ψ m) ?_
      simpa [show (tl.map Prod.fst).sum + n = k by omega] using
        mul_mem_homogeneousSubmodule htl (dp_mem_homogeneousSubmodule n m)

/-- Contraction along a linear functional lowers homogeneous degree by `1`. -/
theorem contractDeriv_mem_homogeneousSubmodule (ψ : Module.Dual R M) {k : ℕ}
    {F : DividedPowerAlgebra R M} (hF : F ∈ homogeneousSubmodule (R := R) (M := M) (k + 1)) :
    contractDeriv ψ F ∈ homogeneousSubmodule (R := R) (M := M) k :=
  homogeneousSubmodule_induction (fun l hl ↦ contractDeriv_prod_dp_mem ψ l k hl)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ by rw [Derivation.map_smul]; exact Submodule.smul_mem _ r hx) hF

/-- Contraction along a linear functional kills degree-zero elements. -/
theorem contractDeriv_eq_zero_of_mem_zero (ψ : Module.Dual R M) {F : DividedPowerAlgebra R M}
    (hF : F ∈ homogeneousSubmodule (R := R) (M := M) 0) :
    contractDeriv ψ F = 0 := derivation_eq_zero_of_mem_zero (contractDeriv ψ) hF

/-- Multivariate polynomial contraction action
`MvPolynomial σ R →ₐ[R] Module.End R (DividedPowerAlgebra R M)` from `φ : σ → Module.Dual R M`. -/
@[expose] noncomputable def mvContract {σ : Type*} (φ : σ → Module.Dual R M) :
    MvPolynomial σ R →ₐ[R] Module.End R (DividedPowerAlgebra R M) :=
  MvPolynomial.aevalOfCommute fun i j ↦ contractDeriv_commute (φ i) (φ j)

theorem mvContract_def {σ : Type*} (φ : σ → Module.Dual R M) :
    mvContract φ = MvPolynomial.aevalOfCommute fun i j ↦ contractDeriv_commute (φ i) (φ j) := rfl

@[simp, grind =] theorem mvContract_X {σ : Type*} (φ : σ → Module.Dual R M) (i : σ)
    (F : DividedPowerAlgebra R M) : mvContract φ (MvPolynomial.X i) F = contractDeriv (φ i) F := by
  rw [mvContract_def, MvPolynomial.aevalOfCommute_X]; rfl

/-- Contraction by a constant polynomial `C r` acts as scalar multiplication by `r`. -/
@[grind =] theorem mvContract_C {σ : Type*} (φ : σ → Module.Dual R M) (r : R)
    (F : DividedPowerAlgebra R M) : mvContract φ (MvPolynomial.C r) F = r • F := by
  rw [mvContract_def, MvPolynomial.aevalOfCommute_C]; rfl

/-- Contraction by `1` acts as the identity on `DividedPowerAlgebra R M`. -/
@[grind =] theorem mvContract_one {σ : Type*} (φ : σ → Module.Dual R M)
    (F : DividedPowerAlgebra R M) : mvContract φ 1 F = F := by rw [map_one]; rfl

/-- Composition law for multivariate polynomial contraction. -/
theorem mvContract_mul {σ : Type*} (φ : σ → Module.Dual R M) (f g : MvPolynomial σ R)
    (F : DividedPowerAlgebra R M) :
    mvContract φ (f * g) F = mvContract φ f (mvContract φ g F) := by rw [map_mul]; rfl

/-- Commutativity of multivariate polynomial contraction operators. -/
theorem mvContract_commute {σ : Type*} (φ : σ → Module.Dual R M) (f g : MvPolynomial σ R) :
    Commute (mvContract φ f) (mvContract φ g) := MvPolynomial.commute_aevalOfCommute _ f g

/-- Pointwise commutativity of multivariate polynomial contraction operators. -/
theorem mvContract_comm {σ : Type*} (φ : σ → Module.Dual R M) (f g : MvPolynomial σ R)
    (F : DividedPowerAlgebra R M) :
    mvContract φ f (mvContract φ g F) = mvContract φ g (mvContract φ f F) :=
  DFunLike.congr_fun (mvContract_commute φ f g).eq F

end ContractionAction

section ContractionCalculus
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private lemma eq_zero_of_degree_eq_zero {σ : Type*} {α : σ →₀ ℕ} (hα : α.degree = 0) : α = 0 := by
  classical
  by_contra h; obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h
  have hle : α i ≤ α.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi); omega

private lemma contractDeriv_prod_dp_of_forall_eq_zero {ι : Type*} (s : Finset ι)
    {ψ : Module.Dual R M} {v : ι → M} {k : ι → ℕ} (h : ∀ j ∈ s, ψ (v j) = 0) :
    contractDeriv ψ (∏ j ∈ s, dp R (k j) (v j)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)]
    cases k a with
    | zero => simp
    | succ n =>
      rw [contractDeriv_dp_succ, h a (Finset.mem_insert_self a s), zero_smul, smul_zero,
        smul_zero, add_zero]

/-- Contraction by the `i`-th dual coordinate derivation lowers the `i`-th exponent of a divided
power monomial by `1` when positive and kills it otherwise. -/
@[simp] theorem contractDeriv_coord_dpMonomial {σ : Type*} (b : Module.Basis σ R M) (i : σ)
    (β : σ →₀ ℕ) : contractDeriv (b.coord i) (dpMonomial b β) =
      if 0 < β i then dpMonomial b (β - Finsupp.single i 1) else 0 := by
  classical
  have hsplit : ∀ γ : σ →₀ ℕ, dpMonomial (R := R) b γ =
      dp R (γ i) (b i) * (γ.erase i).prod fun j n ↦ dp R n (b j) := fun γ ↦ by
    rw [dpMonomial_def, ← γ.mul_prod_erase' i (fun j n ↦ dp R n (b j)) (fun _ ↦ dp_zero)]
  have herase : contractDeriv (b.coord i) ((β.erase i).prod fun j n ↦ dp R n (b j)) = 0 := by
    rw [Finsupp.prod]; refine contractDeriv_prod_dp_of_forall_eq_zero _ fun j hj ↦ ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (fun h ↦ by subst h; simp at hj)]
  rw [hsplit β, Derivation.leibniz, herase, smul_zero, zero_add, smul_eq_mul]
  cases hbi : β i with
  | zero => simp
  | succ k =>
    rw [contractDeriv_dp_succ, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, one_smul]; simp only [Nat.succ_pos, ↓reduceIte]
    let β' := β - Finsupp.single i 1
    have herase_sub : β'.erase i = β.erase i := by ext j; by_cases hji : j = i <;> simp [β', hji]
    rw [hsplit β', show β' i = k by simp [β', hbi], herase_sub, mul_comm]

private lemma mvContract_X_pow_dpMonomial {σ : Type*} (b : Module.Basis σ R M) (i : σ) (k : ℕ)
    (β : σ →₀ ℕ) : mvContract b.coord (MvPolynomial.X i ^ k) (dpMonomial b β) =
      if k ≤ β i then dpMonomial b (β - Finsupp.single i k) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mvContract_mul, mvContract_X, ih]
    by_cases hk : k ≤ β i <;> by_cases hsk : k + 1 ≤ β i <;> simp only [hk, hsk, ↓reduceIte]
    · have hpos : 0 < (β - Finsupp.single i k) i := by simp; omega
      rw [contractDeriv_coord_dpMonomial]; simp only [hpos, ↓reduceIte]; congr 1; ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji]
    · have hnot : ¬ 0 < (β - Finsupp.single i k) i := by simp; omega
      rw [contractDeriv_coord_dpMonomial]; simp only [hnot, ↓reduceIte]
    · omega
    · simp

/-- Macaulay contraction of `r * X^α` on `dpMonomial b β` equals `r • dpMonomial b (β - α)` when
`α ≤ β` and `0` otherwise. -/
@[simp, grind =] theorem mvContract_monomial_dpMonomial {σ : Type*} (b : Module.Basis σ R M)
    (α β : σ →₀ ℕ) (r : R) : mvContract b.coord (MvPolynomial.monomial α r) (dpMonomial b β) =
      if α ≤ β then r • dpMonomial b (β - α) else 0 := by
  induction α using Finsupp.induction with
  | zero =>
    have h0 : (0 : σ →₀ ℕ) ≤ β := fun _ ↦ Nat.zero_le _
    rw [← MvPolynomial.C_apply, mvContract_C]; simp only [h0, ↓reduceIte, tsub_zero]
  | single_add i k α₀ hi hk ih =>
    rw [show MvPolynomial.monomial (Finsupp.single i k + α₀) r =
      MvPolynomial.X i ^ k * MvPolynomial.monomial α₀ r by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
      mvContract_mul, ih]
    have hα₀_i : α₀ i = 0 := Finsupp.notMem_support_iff.mp hi
    by_cases hα₀ : α₀ ≤ β <;> by_cases hfull : Finsupp.single i k + α₀ ≤ β <;>
      simp only [hα₀, hfull, ↓reduceIte]
    · rw [map_smul, mvContract_X_pow_dpMonomial]
      have hk_le : k ≤ (β - α₀) i := by
        have h1 := hfull i
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply, hα₀_i] at h1 ⊢
        omega
      simp only [hk_le, ↓reduceIte]; congr 2; ext j
      by_cases hji : j = i
      · subst hji; simp [hα₀_i]
      · simp [hji]
    · rw [map_smul, mvContract_X_pow_dpMonomial]
      have hnot : ¬ k ≤ (β - α₀) i := fun hk_le ↦ hfull fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.add_apply, Finsupp.single_eq_same, hα₀_i, add_zero]
          simp only [Finsupp.tsub_apply, hα₀_i, tsub_zero] at hk_le; exact hk_le
        · simp [hji, hα₀ j]
      simp only [hnot, ↓reduceIte, smul_zero]
    · exact False.elim (hα₀ (le_trans le_add_self hfull))
    · simp

private lemma exists_monomial_succ_decomp {σ : Type*} {α : σ →₀ ℕ} {a : ℕ}
    (hα : α.degree = a + 1) : ∃ i : σ, ∃ α' : σ →₀ ℕ, α'.degree = a ∧
      ∀ r : R, MvPolynomial.monomial α r = MvPolynomial.X i * MvPolynomial.monomial α' r := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (fun h0 ↦ by simp [h0] at hα : α ≠ 0)
  have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hsplit : α = Finsupp.single i 1 + (α - Finsupp.single i 1) := by
    ext j; by_cases hji : j = i
    · rw [hji, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji,
        zero_add, Nat.sub_zero]
  refine ⟨i, α - Finsupp.single i 1, ?_, fun r ↦ ?_⟩
  · have hdeg := congrArg Finsupp.degree hsplit
    rw [map_add Finsupp.degree, Finsupp.degree_single, hα] at hdeg; omega
  · conv_lhs => rw [hsplit]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma mvContract_monomial_mem_homogeneousSubmodule {σ : Type*} (φ : σ → Module.Dual R M)
    {a d : ℕ} (α : σ →₀ ℕ) (hα : α.degree = a) (r : R) {F : DividedPowerAlgebra R M}
    (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d) (had : a ≤ d) :
    mvContract φ (MvPolynomial.monomial α r) F ∈
      homogeneousSubmodule (R := R) (M := M) (d - a) := by
  induction a generalizing α with
  | zero =>
    obtain rfl := eq_zero_of_degree_eq_zero hα
    rw [← MvPolynomial.C_apply, mvContract_C, Nat.sub_zero]; exact Submodule.smul_mem _ r hF
  | succ a ih =>
    obtain ⟨i, α', hα', hmul⟩ := exists_monomial_succ_decomp (R := R) hα
    have hprev := ih α' hα' (Nat.le_of_succ_le had)
    rw [hmul, mvContract_mul, mvContract_X, show d - a = (d - (a + 1)) + 1 by omega] at *
    exact contractDeriv_mem_homogeneousSubmodule (φ i) hprev

private lemma mvContract_monomial_eq_zero_of_lt {σ : Type*} (φ : σ → Module.Dual R M)
    {a d : ℕ} (α : σ →₀ ℕ) (hα : α.degree = a) (r : R) {F : DividedPowerAlgebra R M}
    (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d) (hda : d < a) :
    mvContract φ (MvPolynomial.monomial α r) F = 0 := by
  induction a generalizing α with
  | zero => omega
  | succ a ih =>
    obtain ⟨i, α', hα', hmul⟩ := exists_monomial_succ_decomp (R := R) hα
    rw [hmul, mvContract_mul, mvContract_X]
    rcases (Nat.lt_succ_iff.mp hda).lt_or_eq with hlt | rfl
    · rw [ih α' hα' hlt, map_zero]
    · have hm := mvContract_monomial_mem_homogeneousSubmodule φ α' hα' r hF le_rfl
      rw [Nat.sub_self] at hm; exact contractDeriv_eq_zero_of_mem_zero (φ i) hm

/-- Contracting a degree-`d` divided power element by a degree-`a` homogeneous polynomial
(`a ≤ d`) produces a homogeneous element of degree `d - a`. -/
theorem mvContract_mem_homogeneousSubmodule {σ : Type*} (φ : σ → Module.Dual R M) {a d : ℕ}
    {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R a)
    {F : DividedPowerAlgebra R M} (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d)
    (had : a ≤ d) : mvContract φ f F ∈ homogeneousSubmodule (R := R) (M := M) (d - a) := by
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun α hα ↦ mvContract_monomial_mem_homogeneousSubmodule φ α
    (by rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hα))
    (f.coeff α) hF had

/-- Contracting a degree-`d` divided power element by a homogeneous polynomial of degree `a > d`
gives `0`. -/
theorem mvContract_eq_zero_of_lt {σ : Type*} (φ : σ → Module.Dual R M) {a d : ℕ}
    {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R a)
    {F : DividedPowerAlgebra R M} (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d)
    (hda : d < a) : mvContract φ f F = 0 := by
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun α hα ↦ mvContract_monomial_eq_zero_of_lt φ α
    (by rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hα))
    (f.coeff α) hF hda

private lemma mvContract_monomial_dp {σ : Type*} (φ : σ → Module.Dual R M) {a d : ℕ}
    (α : σ →₀ ℕ) (hα : α.degree = a) (r : R) (m : M) (had : a ≤ d) :
    mvContract φ (MvPolynomial.monomial α r) (dp R d m) =
      (MvPolynomial.eval (fun i ↦ φ i m) (MvPolynomial.monomial α r)) • dp R (d - a) m := by
  induction a generalizing α with
  | zero =>
    obtain rfl := eq_zero_of_degree_eq_zero hα
    rw [← MvPolynomial.C_apply, mvContract_C, MvPolynomial.eval_C, Nat.sub_zero]
  | succ a ih =>
    obtain ⟨i, α', hα', hmul⟩ := exists_monomial_succ_decomp (R := R) hα
    rw [hmul, mvContract_mul, mvContract_X, ih α' hα' (Nat.le_of_succ_le had),
      show d - a = (d - (a + 1)) + 1 by omega, Derivation.map_smul, contractDeriv_dp_succ,
      smul_smul, MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_comm]

/-- **Pure divided-power Waring contraction identity**: contracting `dp R d m` by a degree-`a`
homogeneous polynomial `f` (`a ≤ d`) scales `dp R (d - a) m` by `f (φ · m)`. -/
theorem mvContract_dp_of_isHomogeneous {σ : Type*} (φ : σ → Module.Dual R M) {a d : ℕ}
    {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R a)
    (had : a ≤ d) (m : M) :
    mvContract φ f (dp R d m) = (MvPolynomial.eval (fun i ↦ φ i m) f) • dp R (d - a) m := by
  conv_lhs => rw [f.as_sum, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun α hα ↦ mvContract_monomial_dp φ α
    (by rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hα))
    (f.coeff α) m had, ← Finset.sum_smul, ← map_sum, ← f.as_sum]

section Functoriality
variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- Naturality of `contractDeriv` with respect to an `R`-linear map `L : M →ₗ[R] N`. -/
theorem map_contractDeriv (L : M →ₗ[R] N) (ψ : Module.Dual R N) (F : DividedPowerAlgebra R M) :
    DividedPowerAlgebra.map R L (contractDeriv (ψ.comp L) F) =
      contractDeriv ψ (DividedPowerAlgebra.map R L F) := by
  induction F using DividedPowerAlgebra.induction_on with
  | C r => simp
  | add x y hx hy => simp [hx, hy]
  | dp x n m hx =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      map_mul, hx, map_apply_dp, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    congr 1; rw [mul_comm, mul_comm (map R L x)]; congr 1
    cases n with
    | zero => simp
    | succ k => simp only [contractDeriv_dp_succ, LinearMap.comp_apply, map_smul, map_apply_dp]

/-- Naturality of `mvContract` with respect to an `R`-linear map `L : M →ₗ[R] N`. -/
theorem map_mvContract {σ : Type*} (L : M →ₗ[R] N) (ψ : σ → Module.Dual R N)
    (f : MvPolynomial σ R) (F : DividedPowerAlgebra R M) :
    DividedPowerAlgebra.map R L (mvContract (fun i ↦ (ψ i).comp L) f F) =
      mvContract ψ f (DividedPowerAlgebra.map R L F) := by
  induction f using MvPolynomial.induction_on generalizing F with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [mvContract_mul, mvContract_mul, mvContract_X, mvContract_X, hp, map_contractDeriv]

end Functoriality

/-- Contragredient compatibility of `mvContract` with linear changes of variables (`AlgHom`). -/
theorem mvContract_comp_linearSubst {σ : Type*} [Fintype σ] (φ : σ → Module.Dual R M)
    (A : Matrix σ σ R) :
    (mvContract φ).comp (MvPolynomial.linearSubst A) = mvContract (fun i ↦ ∑ j, A i j • φ j) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, MvPolynomial.linearSubst_X, map_sum]; ext F
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_mul, mul_apply_eq_comp, mvContract_C,
    mvContract_X, ← contractDerivLinear_apply, map_sum, map_smul]; simp

/-- Contragredient compatibility of `mvContract` with linear changes of variables. -/
theorem mvContract_linearSubst {σ : Type*} [Fintype σ] (φ : σ → Module.Dual R M)
    (A : Matrix σ σ R) (f : MvPolynomial σ R) (F : DividedPowerAlgebra R M) :
    mvContract φ (MvPolynomial.linearSubst A f) F =
      mvContract (fun i ↦ ∑ j, A i j • φ j) f F :=
  DFunLike.congr_fun (AlgHom.congr_fun (mvContract_comp_linearSubst φ A) f) F

end ContractionCalculus

section InverseSystem
variable {σ R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private lemma mvContract_homogeneousComponent_eq_zero {φ : σ → Module.Dual R M} {d : ℕ}
    {F : DividedPowerAlgebra R M} (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d)
    {f : MvPolynomial σ R} (hf : mvContract φ f F = 0) (t : ℕ) :
    mvContract φ (MvPolynomial.homogeneousComponent t f) F = 0 := by
  rcases lt_or_ge d t with hdt | htd
  · exact mvContract_eq_zero_of_lt φ (MvPolynomial.homogeneousComponent_mem t f) hF hdt
  · by_cases hdeg : f.totalDegree < t
    · rw [MvPolynomial.homogeneousComponent_eq_zero t f hdeg, map_zero, LinearMap.zero_apply]
    · have hsum : ∑ j ∈ Finset.range (f.totalDegree + 1),
          mvContract φ (MvPolynomial.homogeneousComponent j f) F = 0 := by
        rw [← LinearMap.sum_apply, ← map_sum, MvPolynomial.sum_homogeneousComponent, hf]
      have h := congrArg (fun x ↦ (DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) x
          (d - t) : DividedPowerAlgebra R M)) hsum
      rw [DirectSum.decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum,
        DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
        Finset.sum_eq_single t (fun j _ hjt ↦ by
          rcases lt_or_ge d j with hdj | hjd
          · rw [mvContract_eq_zero_of_lt φ (MvPolynomial.homogeneousComponent_mem j f) hF hdj,
              DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
          · rw [DirectSum.decompose_of_mem_ne _ (mvContract_mem_homogeneousSubmodule φ
                (MvPolynomial.homogeneousComponent_mem j f) hF hjd) (by omega)])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)] at h
      simpa [DirectSum.decompose_of_mem_same _ (mvContract_mem_homogeneousSubmodule φ
        (MvPolynomial.homogeneousComponent_mem t f) hF htd)] using h

private lemma mvContract_homogeneousProj_eq_zero_of_isHomogeneous {φ : σ → Module.Dual R M}
    {n : ℕ} {g : MvPolynomial σ R} (hg : g ∈ MvPolynomial.homogeneousSubmodule σ R n)
    {F : DividedPowerAlgebra R M} (h0 : mvContract φ g F = 0) (t : ℕ) :
    mvContract φ g (homogeneousProj R M t F : DividedPowerAlgebra R M) = 0 := by
  classical
  rcases lt_or_ge t n with htn | hnt
  · exact mvContract_eq_zero_of_lt φ hg (homogeneousProj R M t F).2 htn
  · let S := (DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) F).support
    by_cases htS : t ∈ S
    · have hsum : ∑ d ∈ S, mvContract φ g
          (DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) F d :
            DividedPowerAlgebra R M) = 0 := by
        rw [← map_sum, DirectSum.sum_support_decompose, h0]
      have h := congrArg (fun x ↦ (DirectSum.decompose (homogeneousSubmodule (R := R) (M := M)) x
          (t - n) : DividedPowerAlgebra R M)) hsum
      rw [DirectSum.decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum,
        DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
        Finset.sum_eq_single t (fun d _ hdt ↦ by
          rcases lt_or_ge d n with hdn | hnd
          · rw [mvContract_eq_zero_of_lt φ hg (DirectSum.decompose _ F d).2 hdn,
              DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
          · rw [DirectSum.decompose_of_mem_ne _ (mvContract_mem_homogeneousSubmodule φ hg
              (DirectSum.decompose _ F d).2 hnd) (by omega)])
        (fun hnot ↦ absurd htS hnot)] at h
      rw [homogeneousProj_apply]
      simpa [DirectSum.decompose_of_mem_same _
        (mvContract_mem_homogeneousSubmodule φ hg (DirectSum.decompose _ F t).2 hnt)] using h
    · rw [homogeneousProj_apply, DFinsupp.notMem_support_iff.mp htS, ZeroMemClass.coe_zero,
        map_zero]

/-- Macaulay inverse system of an ideal `I ≤ MvPolynomial σ R` inside `DividedPowerAlgebra R M`
relative to `b : Module.Basis σ R M`. -/
@[expose] def inverseSystem (b : Module.Basis σ R M) (I : Ideal (MvPolynomial σ R)) :
    Submodule R (DividedPowerAlgebra R M) where
  carrier := {F | ∀ f ∈ I, mvContract b.coord f F = 0}
  zero_mem' _ _ := map_zero _
  add_mem' h₁ h₂ f hf := by rw [map_add, h₁ f hf, h₂ f hf, add_zero]
  smul_mem' r F hF f hf := by rw [map_smul, hF f hf, smul_zero]

theorem inverseSystem_def (b : Module.Basis σ R M) (I : Ideal (MvPolynomial σ R)) :
    (inverseSystem b I : Set (DividedPowerAlgebra R M)) =
      {F | ∀ f ∈ I, mvContract b.coord f F = 0} := rfl

@[simp, grind =] theorem mem_inverseSystem_iff (b : Module.Basis σ R M)
    {I : Ideal (MvPolynomial σ R)} {F : DividedPowerAlgebra R M} :
    F ∈ inverseSystem b I ↔ ∀ f ∈ I, mvContract b.coord f F = 0 := Iff.rfl

/-- `inverseSystem b I` is closed under contraction by arbitrary polynomials. -/
theorem mvContract_mem_inverseSystem (b : Module.Basis σ R M) {I : Ideal (MvPolynomial σ R)}
    {F : DividedPowerAlgebra R M} (hF : F ∈ inverseSystem b I) (g : MvPolynomial σ R) :
    mvContract b.coord g F ∈ inverseSystem b I := fun f hf ↦ by
  rw [← mvContract_mul]; exact hF (f * g) (I.mul_mem_right g hf)

theorem antitone_inverseSystem (b : Module.Basis σ R M) : Antitone (inverseSystem b) :=
  fun _ _ hIJ _ hF f hf ↦ hF f (hIJ hf)

@[simp] theorem inverseSystem_bot (b : Module.Basis σ R M) : inverseSystem b ⊥ = ⊤ := by ext; simp

@[simp] theorem inverseSystem_top (b : Module.Basis σ R M) : inverseSystem b ⊤ = ⊥ := by
  ext F; simp only [mem_inverseSystem_iff, Submodule.mem_top, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1 trivial, fun h f _ ↦ by rw [h, map_zero]⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The inverse system of a homogeneous ideal is graded (closed under `homogeneousProj`). -/
theorem isHomogeneous_inverseSystem (b : Module.Basis σ R M) {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)) (t : ℕ)
    {F : DividedPowerAlgebra R M} (hF : F ∈ inverseSystem b I) :
    (homogeneousProj R M t F : DividedPowerAlgebra R M) ∈ inverseSystem b I := by
  intro g hg; rw [← MvPolynomial.sum_homogeneousComponent g, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun n _ ↦ mvContract_homogeneousProj_eq_zero_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_mem n g)
    (hF _ (MvPolynomial.homogeneousComponent_mem_of_mem hI hg n)) t

/-- Polynomial annihilator ideal of a submodule `N ≤ DividedPowerAlgebra R M` relative to `b`. -/
@[expose] def annihilatorIdeal (b : Module.Basis σ R M)
    (N : Submodule R (DividedPowerAlgebra R M)) : Ideal (MvPolynomial σ R) where
  carrier := {f | ∀ F ∈ N, mvContract b.coord f F = 0}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ F hF := by
    change mvContract b.coord (_ + _) F = 0
    rw [map_add, LinearMap.add_apply, h₁ F hF, h₂ F hF, add_zero]
  smul_mem' g _ hf F hF := by
    change mvContract b.coord (g * _) F = 0; rw [mvContract_mul, hf F hF, map_zero]

theorem annihilatorIdeal_def (b : Module.Basis σ R M) (N : Submodule R (DividedPowerAlgebra R M)) :
    (annihilatorIdeal b N : Set (MvPolynomial σ R)) = {f | ∀ F ∈ N, mvContract b.coord f F = 0} :=
  rfl

@[simp, grind =] theorem mem_annihilatorIdeal_iff (b : Module.Basis σ R M)
    {N : Submodule R (DividedPowerAlgebra R M)} {f : MvPolynomial σ R} :
    f ∈ annihilatorIdeal b N ↔ ∀ F ∈ N, mvContract b.coord f F = 0 := Iff.rfl

theorem antitone_annihilatorIdeal (b : Module.Basis σ R M) : Antitone (annihilatorIdeal b) :=
  fun _ _ hNM _ hf F hF ↦ hf F (hNM hF)

/-- Galois connection between `inverseSystem b` and `annihilatorIdeal b`. -/
theorem inverseSystem_le_iff_le_annihilatorIdeal (b : Module.Basis σ R M)
    {N : Submodule R (DividedPowerAlgebra R M)} {I : Ideal (MvPolynomial σ R)} :
    N ≤ inverseSystem b I ↔ I ≤ annihilatorIdeal b N :=
  ⟨fun h f hf F hF ↦ (h hF : F ∈ inverseSystem b I) f hf,
    fun h F hF f hf ↦ (h hf : f ∈ annihilatorIdeal b N) F hF⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The annihilator ideal of a graded submodule `N ≤ DividedPowerAlgebra R M` is homogeneous. -/
theorem isHomogeneous_annihilatorIdeal (b : Module.Basis σ R M)
    {N : Submodule R (DividedPowerAlgebra R M)}
    (hN_hom : ∀ t : ℕ, ∀ F ∈ N, (homogeneousProj R M t F : DividedPowerAlgebra R M) ∈ N) :
    (annihilatorIdeal b N).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R) := by
  classical
  intro t f hf
  rw [show (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ R) f t : MvPolynomial σ R) =
    MvPolynomial.homogeneousComponent t f from MvPolynomial.decomposition.decompose'_apply f t]
  intro F hF
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (R := R) (M := M)) F, map_sum]
  exact Finset.sum_eq_zero fun d _ ↦ mvContract_homogeneousComponent_eq_zero
    (DirectSum.decompose _ F d).2 (hf _ (by simpa [homogeneousProj_apply] using hN_hom d F hF)) t

/-- Polynomial annihilator ideal of a single element `F : DividedPowerAlgebra R M`. -/
@[expose] def formAnnihilator (b : Module.Basis σ R M) (F : DividedPowerAlgebra R M) :
    Ideal (MvPolynomial σ R) where
  carrier := {f | mvContract b.coord f F = 0}
  zero_mem' := by simp
  add_mem' h₁ h₂ := by
    change mvContract b.coord (_ + _) F = 0; rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  smul_mem' g _ hf := by change mvContract b.coord (g * _) F = 0; rw [mvContract_mul, hf, map_zero]

theorem formAnnihilator_def (b : Module.Basis σ R M) (F : DividedPowerAlgebra R M) :
    (formAnnihilator b F : Set (MvPolynomial σ R)) = {f | mvContract b.coord f F = 0} := rfl

@[simp, grind =] theorem mem_formAnnihilator_iff (b : Module.Basis σ R M)
    {F : DividedPowerAlgebra R M} {f : MvPolynomial σ R} :
    f ∈ formAnnihilator b F ↔ mvContract b.coord f F = 0 := Iff.rfl

@[simp] theorem colon_singleton_formAnnihilator (b : Module.Basis σ R M)
    (F : DividedPowerAlgebra R M) (g : MvPolynomial σ R) :
    (formAnnihilator b F).colon {g} = formAnnihilator b (mvContract b.coord g F) := by
  ext f; simp [Submodule.mem_colon_singleton]

/-- Colon ideal formula `(formAnnihilator b F).colon (span {g}) =
formAnnihilator b (mvContract b.coord g F)`. -/
theorem colon_span_singleton_formAnnihilator (b : Module.Basis σ R M)
    (F : DividedPowerAlgebra R M) (g : MvPolynomial σ R) :
    (formAnnihilator b F).colon (Ideal.span {g}) = formAnnihilator b (mvContract b.coord g F) := by
  rw [Submodule.colon_span, colon_singleton_formAnnihilator]

@[simp] theorem formAnnihilator_zero (b : Module.Basis σ R M) :
    formAnnihilator b (0 : DividedPowerAlgebra R M) = ⊤ := by ext f; simp

/-- Scaling `F` by a unit of `R` leaves `formAnnihilator b F` unchanged. -/
theorem formAnnihilator_smul_of_isUnit (b : Module.Basis σ R M) {c : R} (hc : IsUnit c)
    (F : DividedPowerAlgebra R M) : formAnnihilator b (c • F) = formAnnihilator b F := by
  obtain ⟨u, rfl⟩ := hc; ext f; simp only [mem_formAnnihilator_iff, map_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  rw [← one_smul R (mvContract b.coord f F), ← Units.inv_mul u, mul_smul, h, smul_zero]

/-- `formAnnihilator b F` coincides with `annihilatorIdeal b (span R {F})`. -/
theorem formAnnihilator_eq_annihilatorIdeal_span (b : Module.Basis σ R M)
    (F : DividedPowerAlgebra R M) :
    formAnnihilator b F = annihilatorIdeal b (Submodule.span R {F}) := by
  ext f; simp only [mem_formAnnihilator_iff, mem_annihilatorIdeal_iff]
  refine ⟨fun h G hG ↦ ?_, fun h ↦ h F (Submodule.mem_span_singleton_self F)⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hG; rw [map_smul, h, smul_zero]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a homogeneous element `F` of degree `d`, `formAnnihilator b F` is a homogeneous ideal. -/
theorem isHomogeneous_formAnnihilator (b : Module.Basis σ R M) {d : ℕ}
    {F : DividedPowerAlgebra R M} (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d) :
    (formAnnihilator b F).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R) := by
  intro t f hf
  rw [show (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ R) f t : MvPolynomial σ R) =
    MvPolynomial.homogeneousComponent t f from MvPolynomial.decomposition.decompose'_apply f t]
  exact mvContract_homogeneousComponent_eq_zero hF hf t

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Bundled `HomogeneousIdeal` of `formAnnihilator b F` for `F ∈ homogeneousSubmodule d`. -/
@[expose] def homogeneousFormAnnihilator (b : Module.Basis σ R M) {d : ℕ}
    {F : DividedPowerAlgebra R M} (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ R) :=
  ⟨formAnnihilator b F, isHomogeneous_formAnnihilator b hF⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
@[simp] theorem toIdeal_homogeneousFormAnnihilator (b : Module.Basis σ R M) {d : ℕ}
    {F : DividedPowerAlgebra R M} (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d) :
    (homogeneousFormAnnihilator b hF).toIdeal = formAnnihilator b F := rfl

/-- Every polynomial homogeneous of degree `t > d` annihilates any `F ∈ homogeneousSubmodule d`. -/
theorem homogeneousSubmodule_le_formAnnihilator_of_lt (b : Module.Basis σ R M) {d t : ℕ}
    {F : DividedPowerAlgebra R M} (hF : F ∈ homogeneousSubmodule (R := R) (M := M) d)
    (hdt : d < t) :
    MvPolynomial.homogeneousSubmodule σ R t ≤ (formAnnihilator b F).restrictScalars R :=
  fun _ hf ↦ mvContract_eq_zero_of_lt b.coord hf hF hdt

end InverseSystem

section FactorialBridgeAndWitness

/-- Factorial scaling law for `SymmetricAlgebra.toDividedPowerBialgHom`:
`toDividedPowerBialgHom R M (ι R M m ^ k) = k! • dp R k m`. -/
@[grind =] theorem toDividedPowerBialgHom_ι_pow {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (m : M) (k : ℕ) :
    SymmetricAlgebra.toDividedPowerBialgHom R M (SymmetricAlgebra.ι R M m ^ k) =
      k.factorial • dp R k m := by
  rw [SymmetricAlgebra.toDividedPowerBialgHom_apply, SymmetricAlgebra.toDividedPowerAlgebra_ι_pow]

/-- Multivariate factorial scaling law for `SymmetricAlgebra.toDividedPowerBialgHom` on
`Finsupp.prod` monomials. -/
theorem toDividedPowerBialgHom_prod_ι_pow {R M σ : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (v : σ → M) (α : σ →₀ ℕ) :
    SymmetricAlgebra.toDividedPowerBialgHom R M
        (α.prod fun i k ↦ SymmetricAlgebra.ι R M (v i) ^ k) =
      (α.prod fun _ k ↦ k.factorial) • dpMonomial v α := by
  rw [Finsupp.prod, map_prod, dpMonomial_def, Finsupp.prod, Finsupp.prod]
  simp_rw [toDividedPowerBialgHom_ι_pow, nsmul_eq_mul, Finset.prod_mul_distrib, Nat.cast_prod]

/-- Multivariate factorial scaling law for `SymmetricAlgebra.toDividedPowerBialgHom` over a
finite index type. -/
theorem toDividedPowerBialgHom_fintype_prod_ι_pow {R M σ : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype σ] (v : σ → M) (α : σ →₀ ℕ) :
    SymmetricAlgebra.toDividedPowerBialgHom R M (∏ i : σ, SymmetricAlgebra.ι R M (v i) ^ α i) =
      (∏ i : σ, (α i).factorial) • dpMonomial v α := by
  rw [← Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    ← Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ Nat.factorial_zero),
    toDividedPowerBialgHom_prod_ι_pow]

/-- Over `ZMod 2`, Macaulay contraction `mvContract b.coord (X 0)` sends `dp (ZMod 2) 2 (b 0)` to
the nonzero element `dp (ZMod 2) 1 (b 0)`, whereas ordinary differentiation vanishes on squares. -/
theorem mvContract_zmod_two_witness :
    let b := Pi.basisFun (ZMod 2) (Fin 1)
    mvContract b.coord (MvPolynomial.X 0) (dp (ZMod 2) 2 (b 0)) = dp (ZMod 2) 1 (b 0) ∧
      dp (ZMod 2) 1 (b 0) ≠ 0 := by
  intro b; refine ⟨?_, ?_⟩
  · rw [mvContract_X, contractDeriv_dp_succ, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, one_smul]
  · rw [← dpMonomial_single (R := ZMod 2) b 0 1, ← basis_apply b (Finsupp.single 0 1)]
    exact (basis b).ne_zero (Finsupp.single 0 1)

end FactorialBridgeAndWitness
end DividedPowerAlgebra
