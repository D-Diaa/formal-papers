module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.RingTheory.Derivation.DifferentialOperator
import Mathlib.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Grothendieck Differential Operators on Multivariate Polynomial Rings

Following Grothendieck (EGA IV, §16.11.2), let `R` be an arbitrary commutative ring and `σ` be a
type of indeterminates. Every multivariate Hasse--Schmidt derivative `MvPolynomial.hasseDeriv α`
defines an `R`-linear Grothendieck differential operator on `R[X_i]_{i ∈ σ}` of order at most
`α.degree`. Taking iterated commutators with left multiplication by the coordinate variables `X_i`
yields dual evaluation functionals on the filtration `TauCeti.differentialOperators` that isolate
individual Hasse--Schmidt coefficients, proving in arbitrary characteristic that `{hasseDeriv α}`
is left `R[X_i]_{i ∈ σ}`-linearly independent for arbitrary `σ` and that, when `[Fintype σ]`, the
subfamily `{hasseDeriv α | α.degree ≤ n}` forms a free `R[X_i]_{i ∈ σ}`-module basis of the
differential operators of order at most `n`.

## Main declarations

* `MvPolynomial.hasseDeriv_mem_differentialOperators`: every Hasse--Schmidt derivative
  `hasseDeriv α` belongs to `TauCeti.differentialOperators` of order `n` whenever `α.degree ≤ n`.
* `MvPolynomial.smulCommutator_X_hasseDeriv`: commutator `[hasseDeriv α, X_i]` equals
  `hasseDeriv (α - single i 1)` when `α i ≠ 0` and `0` otherwise.
* `MvPolynomial.iterSmulCommutatorX`: iterated commutator operator
  `∏_{i ∈ supp(β)} [·, X_i]^{β(i)}` on `Module.End R (MvPolynomial σ R)`.
* `MvPolynomial.iterSmulCommutatorX_def`, `MvPolynomial.iterSmulCommutatorX_zero`,
  `MvPolynomial.iterSmulCommutatorX_single`, `MvPolynomial.iterSmulCommutatorX_add`,
  `MvPolynomial.iterSmulCommutatorX_smul`: algebraic laws for `iterSmulCommutatorX`.
* `MvPolynomial.iterSmulCommutatorX_hasseDeriv`, `MvPolynomial.iterSmulCommutatorX_hasseDeriv_one`:
  action of `iterSmulCommutatorX β` on `hasseDeriv α` and Kronecker-delta pairing at `1`.
* `MvPolynomial.iterSmulCommutatorX_mem_differentialOperators`,
  `MvPolynomial.iterSmulCommutatorX_eq_zero_of_lt_degree`: order drop and vanishing above the
  operator order.
* `MvPolynomial.eq_zero_of_forall_iterSmulCommutatorX_one_eq_zero`: vanishing criterion for
  endomorphisms of `MvPolynomial σ R`.
* `MvPolynomial.degLeFinset`, `MvPolynomial.mem_degLeFinset`: finite set of multi-indices of
  total degree at most `n` when `[Fintype σ]`.
* `MvPolynomial.eq_sum_hasseDeriv_of_mem_differentialOperators`,
  `MvPolynomial.mem_differentialOperators_iff_exists_sum_hasseDeriv`,
  `MvPolynomial.linearIndependent_hasseDeriv`: Grothendieck Hasse--Schmidt basis theorem for
  differential operators on `MvPolynomial σ R`.
* `MvPolynomial.hasseDeriv_two_mem_differentialOperators_zmod_two`,
  `MvPolynomial.hasseDeriv_two_notMem_differentialOperators_one_zmod_two`: characteristic-`2`
  witness showing `hasseDeriv (single 0 2)` has exact differential-operator order `2` over
  `(ZMod 2)[X_0, X_1]`.
-/

public section

namespace MvPolynomial

/-! ### Hasse--Schmidt derivatives as differential operators -/

section HasseDerivMem

variable {R : Type*} {σ : Type*} [CommRing R]

private theorem hasseDeriv_mem_differentialOperators_aux :
    ∀ (n : ℕ) (α : σ →₀ ℕ), α.degree ≤ n →
      hasseDeriv (R := R) α ∈
        TauCeti.differentialOperators R (MvPolynomial σ R) (MvPolynomial σ R)
          (MvPolynomial σ R) n
  | 0, α, hα => by
    have hdeg : α.degree = 0 := Nat.eq_zero_of_le_zero hα
    have hα0 : α = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hdeg
    subst hα0
    rw [hasseDeriv_zero]
    exact (LinearMap.id : MvPolynomial σ R →ₗ[MvPolynomial σ R]
      MvPolynomial σ R).restrictScalars_mem_differentialOperators_zero
  | n + 1, α, hα => by
    classical
    rw [TauCeti.mem_differentialOperators_succ_iff]
    intro f
    have hcomm : TauCeti.smulCommutator R f (hasseDeriv (R := R) α) =
        ∑ x ∈ (Finset.antidiagonal α).erase (0, α),
          hasseDeriv (R := R) x.1 f • hasseDeriv (R := R) x.2 := by
      refine LinearMap.ext fun g ↦ ?_
      rw [TauCeti.smulCommutator_apply_apply, smul_eq_mul, hasseDeriv_mul,
        LinearMap.sum_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, α)).mpr (zero_add α))]
      simp [hasseDeriv_zero]
    rw [hcomm]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    obtain ⟨hx_ne, hx_ad⟩ := Finset.mem_erase.mp hx
    rw [Finset.mem_antidiagonal] at hx_ad
    have hx1_ne : x.1 ≠ 0 := by
      intro h0
      apply hx_ne
      ext <;> simp_all
    have hx2_lt : x.2 < α := by
      rw [← hx_ad]
      exact lt_add_of_pos_left x.2 (pos_iff_ne_zero.mpr hx1_ne)
    have hx2_deg : x.2.degree ≤ n :=
      Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finsupp.degree_strictMono hx2_lt) hα)
    exact TauCeti.smul_mem_differentialOperators (hasseDeriv (R := R) x.1 f)
      (hasseDeriv_mem_differentialOperators_aux n x.2 hx2_deg)

/-- Every multivariate Hasse--Schmidt derivative `hasseDeriv α` is an `R`-linear Grothendieck
differential operator on `MvPolynomial σ R` of order at most `α.degree`. -/
theorem hasseDeriv_mem_differentialOperators (α : σ →₀ ℕ) {n : ℕ} (hα : α.degree ≤ n) :
    hasseDeriv (R := R) α ∈
      TauCeti.differentialOperators R (MvPolynomial σ R) (MvPolynomial σ R)
        (MvPolynomial σ R) n :=
  hasseDeriv_mem_differentialOperators_aux n α hα

/-- Commuting left multiplication by `X i` past `hasseDeriv α` shifts the multi-index `α` down by
`Finsupp.single i 1` when `α i ≠ 0` and annihilates `hasseDeriv α` when `α i = 0`. -/
theorem smulCommutator_X_hasseDeriv (i : σ) (α : σ →₀ ℕ) :
    TauCeti.smulCommutator R (X i : MvPolynomial σ R) (hasseDeriv (R := R) α) =
      if α i = 0 then 0 else hasseDeriv (α - Finsupp.single i 1) := by
  refine LinearMap.ext fun P ↦ ?_
  rw [TauCeti.smulCommutator_apply_apply, smul_eq_mul, smul_eq_mul, mul_comm (X i) P,
    hasseDeriv_mul_X, mul_comm (hasseDeriv α P) (X i), add_sub_cancel_right]
  split_ifs <;> simp

end HasseDerivMem

/-! ### Iterated commutators with coordinate variables -/

section IterSmulCommutator

variable {R : Type*} {σ : Type*} [CommRing R]

private theorem noncommProd_subset_of_eq_one {α M : Type*} [Monoid M]
    {s t : Finset α} (hts : t ⊆ s) (f : α → M)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f))
    (hone : ∀ a ∈ s, a ∉ t → f a = 1) :
    s.noncommProd f comm =
      t.noncommProd f (comm.mono (Finset.coe_subset.mpr hts)) := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    obtain rfl : t = ∅ := Finset.subset_empty.mp hts
    rfl
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hsub : (s : Set α) ⊆ (insert a s : Finset α) :=
      Finset.coe_subset.mpr (Finset.subset_insert a s)
    by_cases hat : a ∈ t
    · have hts' : t.erase a ⊆ s := by
        intro x hx
        rcases Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx)) with rfl | hxs
        · exact absurd rfl (Finset.ne_of_mem_erase hx)
        · exact hxs
      have hone' : ∀ x ∈ s, x ∉ t.erase a → f x = 1 := by
        intro x hxs hxt
        refine hone x (Finset.mem_insert_of_mem hxs) fun hxt' ↦ hxt ?_
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact ha hxs, hxt'⟩
      rw [ih hts' (comm.mono hsub) hone']
      have h_eq : insert a (t.erase a) = t := Finset.insert_erase hat
      have hcomm_ins : (↑(insert a (t.erase a)) : Set α).Pairwise (Function.onFun Commute f) := by
        rw [h_eq]
        exact comm.mono (Finset.coe_subset.mpr hts)
      have h_ins := Finset.noncommProd_insert_of_notMem (t.erase a) a f hcomm_ins
        (Finset.notMem_erase a t)
      have h_congr := Finset.noncommProd_congr h_eq (fun _ _ ↦ rfl) hcomm_ins
      rw [← h_congr, h_ins]
    · have hts' : t ⊆ s := fun x hx ↦
        (Finset.mem_insert.mp (hts hx)).resolve_left (by rintro rfl; exact hat hx)
      rw [hone a (Finset.mem_insert_self a s) hat, one_mul]
      exact ih hts' (comm.mono hsub)
        fun x hxs hxt ↦ hone x (Finset.mem_insert_of_mem hxs) hxt

private theorem noncommProd_mul_distrib {α M : Type*} [Monoid M]
    (s : Finset α) (f g : α → M)
    (comm_f : (s : Set α).Pairwise (Function.onFun Commute f))
    (comm_g : (s : Set α).Pairwise (Function.onFun Commute g))
    (comm_fg : ∀ a ∈ s, ∀ b ∈ s, Commute (f a) (g b))
    (comm_mul : (s : Set α).Pairwise (Function.onFun Commute fun a ↦ f a * g a)) :
    s.noncommProd (fun a ↦ f a * g a) comm_mul =
      s.noncommProd f comm_f * s.noncommProd g comm_g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsub : (s : Set α) ⊆ (insert a s : Finset α) :=
      Finset.coe_subset.mpr (Finset.subset_insert a s)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      ih (comm_f.mono hsub) (comm_g.mono hsub)
        (fun x hx y hy ↦ comm_fg x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
        (comm_mul.mono hsub)]
    have hcomm : Commute (g a) (s.noncommProd f (comm_f.mono hsub)) :=
      Finset.noncommProd_commute s f (comm_f.mono hsub) (g a) fun x hx ↦
        (comm_fg x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s)).symm
    calc
      f a * g a * (s.noncommProd f (comm_f.mono hsub) * s.noncommProd g (comm_g.mono hsub))
        = f a * (g a * s.noncommProd f (comm_f.mono hsub)) *
            s.noncommProd g (comm_g.mono hsub) := by
          simp only [mul_assoc]
      _ = f a * (s.noncommProd f (comm_f.mono hsub) * g a) *
            s.noncommProd g (comm_g.mono hsub) := by
          rw [hcomm.eq]
      _ = f a * s.noncommProd f (comm_f.mono hsub) *
            (g a * s.noncommProd g (comm_g.mono hsub)) := by
          simp only [mul_assoc]

variable (R) in
private theorem commute_smulCommutator_X_pow (i j : σ) (k l : ℕ) :
    Commute
      ((TauCeti.smulCommutator R (X i : MvPolynomial σ R) :
        Module.End R (MvPolynomial σ R →ₗ[R] MvPolynomial σ R)) ^ k)
      ((TauCeti.smulCommutator R (X j : MvPolynomial σ R) :
        Module.End R (MvPolynomial σ R →ₗ[R] MvPolynomial σ R)) ^ l) :=
  ((TauCeti.commute_smulCommutator (X i) (X j)).pow_left k).pow_right l

variable (R) in
/-- Iterated commutator operator `∏_{i ∈ supp(β)} [·, X_i]^{β(i)}` acting `R`-linearly on
`Module.End R (MvPolynomial σ R)`. -/
noncomputable def iterSmulCommutatorX (β : σ →₀ ℕ) :
    Module.End R (Module.End R (MvPolynomial σ R)) :=
  β.support.noncommProd
    (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ β i)
    (fun i _ j _ _ ↦ ((TauCeti.commute_smulCommutator (X i) (X j)).pow_left _).pow_right _)

/-- Definitional expansion of `iterSmulCommutatorX`. -/
theorem iterSmulCommutatorX_def (β : σ →₀ ℕ) :
    iterSmulCommutatorX R β =
      β.support.noncommProd
        (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ β i)
        (fun i _ j _ _ ↦
          ((TauCeti.commute_smulCommutator (X i) (X j)).pow_left _).pow_right _) := by
  unfold iterSmulCommutatorX
  rfl

/-- The zero multi-index induces the identity operator on endomorphisms. -/
@[simp, grind =]
theorem iterSmulCommutatorX_zero :
    iterSmulCommutatorX R (0 : σ →₀ ℕ) = 1 := by
  simp [iterSmulCommutatorX_def]

/-- On a single-variable multi-index `Finsupp.single i k`, `iterSmulCommutatorX` reduces to the
`k`-th iterate of `TauCeti.smulCommutator R (X i)`. -/
@[simp, grind =]
theorem iterSmulCommutatorX_single (i : σ) (k : ℕ) :
    iterSmulCommutatorX R (Finsupp.single i k) =
      (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ k := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [iterSmulCommutatorX_def]
    have hsupp : (Finsupp.single i k).support = {i} := by
      simp [Finsupp.support_single, hk]
    have hcongr :
        (Finsupp.single i k).support.noncommProd
          (fun j ↦ (TauCeti.smulCommutator R (X j : MvPolynomial σ R)) ^ (Finsupp.single i k) j)
          (fun a _ b _ _ ↦ commute_smulCommutator_X_pow R a b _ _) =
        ({i} : Finset σ).noncommProd
          (fun j ↦ (TauCeti.smulCommutator R (X j : MvPolynomial σ R)) ^ (Finsupp.single i k) j)
          (fun a _ b _ _ ↦ commute_smulCommutator_X_pow R a b _ _) :=
      Finset.noncommProd_congr hsupp (fun _ _ ↦ rfl) _
    rw [hcongr, Finset.noncommProd_singleton, Finsupp.single_eq_same]

/-- `iterSmulCommutatorX` converts addition of multi-indices into composition of endomorphisms. -/
theorem iterSmulCommutatorX_add (β γ : σ →₀ ℕ) :
    iterSmulCommutatorX R (β + γ) =
      iterSmulCommutatorX R β * iterSmulCommutatorX R γ := by
  classical
  let s : Finset σ := β.support ∪ γ.support
  have hβ_sub : β.support ⊆ s := Finset.subset_union_left
  have hγ_sub : γ.support ⊆ s := Finset.subset_union_right
  have hβγ_sub : (β + γ).support ⊆ s := Finsupp.support_add
  have h1 : iterSmulCommutatorX R (β + γ) =
      s.noncommProd
        (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ (β + γ) i)
        (fun i _ j _ _ ↦ commute_smulCommutator_X_pow R i j _ _) := by
    rw [iterSmulCommutatorX_def]
    exact (noncommProd_subset_of_eq_one hβγ_sub _ _ fun i _ hi ↦ by
      have hi0 : (β + γ) i = 0 := by
        by_contra hne
        exact hi (Finsupp.mem_support_iff.mpr hne)
      rw [hi0, pow_zero]).symm
  have h2 : iterSmulCommutatorX R β =
      s.noncommProd
        (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ β i)
        (fun i _ j _ _ ↦ commute_smulCommutator_X_pow R i j _ _) := by
    rw [iterSmulCommutatorX_def]
    exact (noncommProd_subset_of_eq_one hβ_sub _ _ fun i _ hi ↦ by
      have hi0 : β i = 0 := by
        by_contra hne
        exact hi (Finsupp.mem_support_iff.mpr hne)
      rw [hi0, pow_zero]).symm
  have h3 : iterSmulCommutatorX R γ =
      s.noncommProd
        (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ γ i)
        (fun i _ j _ _ ↦ commute_smulCommutator_X_pow R i j _ _) := by
    rw [iterSmulCommutatorX_def]
    exact (noncommProd_subset_of_eq_one hγ_sub _ _ fun i _ hi ↦ by
      have hi0 : γ i = 0 := by
        by_contra hne
        exact hi (Finsupp.mem_support_iff.mpr hne)
      rw [hi0, pow_zero]).symm
  have hpow : s.noncommProd
      (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ (β + γ) i)
      (fun i _ j _ _ ↦ commute_smulCommutator_X_pow R i j _ _) =
      s.noncommProd
        (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ β i *
          (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ γ i)
        (fun i _ j _ _ ↦ by
          dsimp only [Function.onFun]
          rw [← pow_add, ← pow_add]
          exact commute_smulCommutator_X_pow R i j _ _) :=
    Finset.noncommProd_congr rfl (fun i _ ↦ by rw [Finsupp.add_apply, pow_add]) _
  rw [h1, h2, h3, hpow]
  exact noncommProd_mul_distrib s
    (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ β i)
    (fun i ↦ (TauCeti.smulCommutator R (X i : MvPolynomial σ R)) ^ γ i)
    (fun i _ j _ _ ↦ commute_smulCommutator_X_pow R i j _ _)
    (fun i _ j _ _ ↦ commute_smulCommutator_X_pow R i j _ _)
    (fun i _ j _ ↦ commute_smulCommutator_X_pow R i j _ _) _

/-- `iterSmulCommutatorX β` commutes with left multiplication by polynomials `g`. -/
theorem iterSmulCommutatorX_smul (β : σ →₀ ℕ) (g : MvPolynomial σ R)
    (D : Module.End R (MvPolynomial σ R)) :
    iterSmulCommutatorX R β (g • D) = g • iterSmulCommutatorX R β D := by
  induction β using Finsupp.induction_linear generalizing D with
  | zero => simp
  | add β γ ihβ ihγ =>
    rw [iterSmulCommutatorX_add, mul_apply_eq_comp, mul_apply_eq_comp, ihγ, ihβ]
  | single i k =>
    rw [iterSmulCommutatorX_single]
    induction k generalizing D with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihk,
        TauCeti.smulCommutator_apply_smul]

/-- Applying `iterSmulCommutatorX β` to `hasseDeriv α` yields `hasseDeriv (α - β)` when `β ≤ α`
and `0` otherwise. -/
theorem iterSmulCommutatorX_hasseDeriv (β α : σ →₀ ℕ) :
    iterSmulCommutatorX R β (hasseDeriv (R := R) α) =
      if β ≤ α then hasseDeriv (α - β) else 0 := by
  induction β using Finsupp.induction_linear generalizing α with
  | zero =>
    simp
  | add β γ ihβ ihγ =>
    rw [iterSmulCommutatorX_add, mul_apply_eq_comp, ihγ]
    by_cases hγ : γ ≤ α
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hγ)), ihβ]
      by_cases hβγ : β + γ ≤ α
      · have hβ_le : β ≤ α - γ := by
          intro i
          have h1 := hγ i
          have h2 := hβγ i
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply] at h2 ⊢
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hβ_le)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hβγ)), tsub_tsub, add_comm γ β]
      · have hβ_not : ¬ β ≤ α - γ := by
          intro hβ_le
          apply hβγ
          intro i
          have h1 := hγ i
          have h2 := hβ_le i
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply] at h2 ⊢
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hβ_not h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hβγ h))]
    · have hβγ : ¬ β + γ ≤ α := fun h ↦ hγ (le_trans le_add_self h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hγ h)), map_zero,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hβγ h))]
  | single i k =>
    rw [iterSmulCommutatorX_single]
    induction k generalizing α with
    | zero =>
      simp
    | succ k ihk =>
      rw [pow_succ', mul_apply_eq_comp, ihk]
      by_cases hle_k : Finsupp.single i k ≤ α
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle_k)), smulCommutator_X_hasseDeriv]
        by_cases hle_k1 : Finsupp.single i (k + 1) ≤ α
        · have hsub_ne : (α - Finsupp.single i k) i ≠ 0 := by
            have hk1 := hle_k1 i
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at hk1 ⊢
            omega
          have hsub_eq : α - Finsupp.single i k - Finsupp.single i 1 =
              α - Finsupp.single i (k + 1) := by
            ext j
            by_cases hji : j = i
            · subst hji
              simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
              omega
            · simp [Finsupp.single_eq_of_ne hji]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsub_ne h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle_k1)), hsub_eq]
        · have hsub_zero : (α - Finsupp.single i k) i = 0 := by
            have hk := hle_k i
            simp only [Finsupp.single_eq_same] at hk
            have hk1 : ¬ k + 1 ≤ α i := by
              intro h
              apply hle_k1
              intro j
              by_cases hji : j = i
              · subst hji
                simpa using h
              · simp [Finsupp.single_eq_of_ne hji]
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
            omega
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsub_zero)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hle_k1 h))]
      · have hle_k1 : ¬ Finsupp.single i (k + 1) ≤ α := fun h ↦
          hle_k (le_trans (Finsupp.single_mono (Nat.le_succ k)) h)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle_k h)), map_zero,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hle_k1 h))]

/-- Evaluating `iterSmulCommutatorX β (hasseDeriv α)` at `1` produces the Kronecker delta
`if α = β then 1 else 0`. -/
theorem iterSmulCommutatorX_hasseDeriv_one [DecidableEq σ] (β α : σ →₀ ℕ) :
    iterSmulCommutatorX R β (hasseDeriv (R := R) α) 1 =
      if α = β then 1 else 0 := by
  rw [iterSmulCommutatorX_hasseDeriv]
  by_cases hle : β ≤ α
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
    split_ifs with h_eq
    · subst h_eq
      simp [hasseDeriv_zero]
    · have hne : α - β ≠ 0 := by
        intro hsub
        apply h_eq
        exact le_antisymm (tsub_eq_zero_iff_le.mp hsub) hle
      rw [hasseDeriv_one hne]
  · have h_ne : α ≠ β := fun h ↦ hle (h ▸ le_rfl)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)), LinearMap.zero_apply]
    split_ifs with h_eq
    · exact absurd h_eq h_ne
    · rfl

/-- Applying `iterSmulCommutatorX β` to a differential operator of order at most `m` lowers the
order bound by `β.degree`. -/
theorem iterSmulCommutatorX_mem_differentialOperators
    {D : Module.End R (MvPolynomial σ R)} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators R (MvPolynomial σ R) (MvPolynomial σ R)
      (MvPolynomial σ R) m)
    (β : σ →₀ ℕ) (hβ : β.degree ≤ m) :
    iterSmulCommutatorX R β D ∈
      TauCeti.differentialOperators R (MvPolynomial σ R) (MvPolynomial σ R)
        (MvPolynomial σ R) (m - β.degree) := by
  induction β using Finsupp.induction_linear generalizing D m with
  | zero =>
    simpa using hD
  | add β γ ihβ ihγ =>
    rw [map_add] at hβ ⊢
    rw [iterSmulCommutatorX_add, mul_apply_eq_comp]
    have hγ_le : γ.degree ≤ m := le_trans (Nat.le_add_left _ _) hβ
    have hβ_le : β.degree ≤ m - γ.degree := Nat.le_sub_of_add_le hβ
    have h1 := ihβ (ihγ hD hγ_le) hβ_le
    rwa [Nat.sub_sub, add_comm γ.degree β.degree] at h1
  | single i k =>
    rw [Finsupp.degree_single] at hβ ⊢
    rw [iterSmulCommutatorX_single]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hβ
    rw [Nat.add_sub_cancel_left]
    have hD' : D ∈ TauCeti.differentialOperators R (MvPolynomial σ R) (MvPolynomial σ R)
        (MvPolynomial σ R) (d + k) := by
      rwa [add_comm] at hD
    exact TauCeti.smulCommutator_pow_mem_differentialOperators hD' (X i : MvPolynomial σ R)

/-- If `D` is a differential operator of order at most `m` and `m < β.degree`, then
`iterSmulCommutatorX β D = 0`. -/
theorem iterSmulCommutatorX_eq_zero_of_lt_degree
    {D : Module.End R (MvPolynomial σ R)} {m : ℕ}
    (hD : D ∈ TauCeti.differentialOperators R (MvPolynomial σ R) (MvPolynomial σ R)
      (MvPolynomial σ R) m)
    {β : σ →₀ ℕ} (hβ : m < β.degree) :
    iterSmulCommutatorX R β D = 0 := by
  induction β using Finsupp.induction_linear generalizing D m with
  | zero =>
    simp at hβ
  | add β γ ihβ ihγ =>
    rw [map_add] at hβ
    rw [iterSmulCommutatorX_add, mul_apply_eq_comp]
    by_cases hγ : m < γ.degree
    · rw [ihγ hD hγ, map_zero]
    · push Not at hγ
      have hβ' : m - γ.degree < β.degree := by omega
      exact ihβ (iterSmulCommutatorX_mem_differentialOperators hD γ hγ) hβ'
  | single i k =>
    rw [Finsupp.degree_single] at hβ
    rw [iterSmulCommutatorX_single]
    exact TauCeti.smulCommutator_pow_eq_zero hD hβ (X i : MvPolynomial σ R)

end IterSmulCommutator

/-! ### Uniqueness, spanning, and linear independence -/

section BasisTheorem

variable {R : Type*} {σ : Type*} [CommRing R]

private theorem apply_monomial_one_eq_zero_aux :
    ∀ (d : ℕ) (γ : σ →₀ ℕ), γ.degree ≤ d →
      ∀ (D : Module.End R (MvPolynomial σ R)),
        (∀ β : σ →₀ ℕ, iterSmulCommutatorX R β D 1 = 0) →
        D (monomial γ 1) = 0
  | 0, γ, hγ, D, hD => by
    have hdeg : γ.degree = 0 := Nat.eq_zero_of_le_zero hγ
    have hγ0 : γ = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hdeg
    subst hγ0
    rw [monomial_zero']
    simpa using hD 0
  | d + 1, γ, hγ, D, hD => by
    classical
    by_cases hγ0 : γ = 0
    · subst hγ0
      rw [monomial_zero']
      simpa using hD 0
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hγ0
      have hi_pos : 0 < γ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      let γ' : σ →₀ ℕ := γ - Finsupp.single i 1
      have hγ_eq : γ' + Finsupp.single i 1 = γ := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [γ', Finsupp.single_eq_of_ne hji]
      have hγ'_lt : γ'.degree < γ.degree := by
        have hlt : γ' < γ := by
          rw [← hγ_eq]
          exact lt_add_of_pos_right γ' (Finsupp.single_ne_zero.mpr one_ne_zero).bot_lt
        exact Finsupp.degree_strictMono hlt
      have hγ'_deg : γ'.degree ≤ d := Nat.lt_succ_iff.mp (lt_of_lt_of_le hγ'_lt hγ)
      have hmon : monomial γ (1 : R) = X i * monomial γ' 1 := by
        rw [← hγ_eq, add_comm]
        change monomial (Finsupp.single i 1 + γ') 1 =
          monomial (Finsupp.single i 1) 1 * monomial γ' 1
        rw [monomial_mul_monomial, one_mul]
      have hcomm_hyp : ∀ β : σ →₀ ℕ,
          iterSmulCommutatorX R β (TauCeti.smulCommutator R (X i : MvPolynomial σ R) D) 1 = 0 := by
        intro β
        have h1 : TauCeti.smulCommutator R (X i : MvPolynomial σ R) =
            iterSmulCommutatorX R (Finsupp.single i 1) := by
          rw [iterSmulCommutatorX_single, pow_one]
        rw [h1, ← mul_apply_eq_comp, ← iterSmulCommutatorX_add]
        exact hD (β + Finsupp.single i 1)
      rw [hmon, ← smul_eq_mul,
        TauCeti.apply_smul_eq_smulCommutator_add (R := R) (X i : MvPolynomial σ R) D,
        apply_monomial_one_eq_zero_aux d γ' hγ'_deg _ hcomm_hyp,
        apply_monomial_one_eq_zero_aux d γ' hγ'_deg D hD,
        smul_zero, add_zero]

/-- If every iterated coordinate commutator `iterSmulCommutatorX β D` annihilates `1`, then `D = 0`
on `MvPolynomial σ R`. -/
theorem eq_zero_of_forall_iterSmulCommutatorX_one_eq_zero
    {D : Module.End R (MvPolynomial σ R)}
    (hD : ∀ β : σ →₀ ℕ, iterSmulCommutatorX R β D 1 = 0) :
    D = 0 := by
  refine LinearMap.ext fun P ↦ ?_
  induction P using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | monomial γ a =>
    have hmon : monomial γ a = a • monomial γ 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul, apply_monomial_one_eq_zero_aux γ.degree γ le_rfl D hD, smul_zero,
      LinearMap.zero_apply]

variable (σ) in
/-- The finite set of multi-indices `α : σ →₀ ℕ` of total degree at most `n`. -/
noncomputable def degLeFinset [Fintype σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  by
    classical
    exact ((Fintype.piFinset fun _ : σ ↦ Finset.range (n + 1)).image
      Finsupp.equivFunOnFinite.symm).filter fun α ↦ α.degree ≤ n

/-- Membership in `degLeFinset σ n` is equivalent to `α.degree ≤ n`. -/
@[simp, grind =]
theorem mem_degLeFinset [Fintype σ] {n : ℕ} {α : σ →₀ ℕ} :
    α ∈ degLeFinset σ n ↔ α.degree ≤ n := by
  classical
  simp only [degLeFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hdeg
  refine ⟨Finsupp.equivFunOnFinite α, fun i ↦ ?_, Finsupp.equivFunOnFinite_symm_coe α⟩
  have hle : α i ≤ α.degree := Finsupp.le_degree i α
  exact Nat.lt_succ_of_le (le_trans hle hdeg)

/-- Every `R`-linear differential operator `D` on `MvPolynomial σ R` of order at most `n` expands
explicitly in the Hasse--Schmidt basis `{hasseDeriv α | α.degree ≤ n}` with coefficients
`iterSmulCommutatorX α D 1`. -/
theorem eq_sum_hasseDeriv_of_mem_differentialOperators [Fintype σ]
    {D : Module.End R (MvPolynomial σ R)} {n : ℕ}
    (hD : D ∈ TauCeti.differentialOperators R (MvPolynomial σ R) (MvPolynomial σ R)
      (MvPolynomial σ R) n) :
    D = ∑ α ∈ degLeFinset σ n, (iterSmulCommutatorX R α D 1) • hasseDeriv (R := R) α := by
  classical
  symm
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_iterSmulCommutatorX_one_eq_zero fun β ↦ ?_
  rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
  have hterm : ∀ α ∈ degLeFinset σ n,
      iterSmulCommutatorX R β ((iterSmulCommutatorX R α D 1) • hasseDeriv (R := R) α) 1 =
        if α = β then iterSmulCommutatorX R β D 1 else 0 := by
    intro α _
    rw [iterSmulCommutatorX_smul, LinearMap.smul_apply, smul_eq_mul,
      iterSmulCommutatorX_hasseDeriv_one]
    split_ifs with hαβ
    · subst hαβ
      ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hβ : β.degree ≤ n
  · have hβ_mem : β ∈ degLeFinset σ n := mem_degLeFinset.mpr hβ
    rw [Finset.sum_ite_eq' (degLeFinset σ n) β (fun _ ↦ iterSmulCommutatorX R β D 1),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hβ_mem)), sub_self]
  · have hβ_notMem : β ∉ degLeFinset σ n := fun h ↦ hβ (mem_degLeFinset.mp h)
    rw [Finset.sum_ite_eq' (degLeFinset σ n) β (fun _ ↦ iterSmulCommutatorX R β D 1),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hβ_notMem h)),
      iterSmulCommutatorX_eq_zero_of_lt_degree hD (Nat.lt_of_not_le hβ),
      LinearMap.zero_apply, sub_self]

/-- Characterization of differential operators of order at most `n` on `MvPolynomial σ R` as
`MvPolynomial σ R`-linear combinations of Hasse--Schmidt derivatives of order at most `n`. -/
theorem mem_differentialOperators_iff_exists_sum_hasseDeriv [Fintype σ]
    {D : Module.End R (MvPolynomial σ R)} {n : ℕ} :
    D ∈ TauCeti.differentialOperators R (MvPolynomial σ R) (MvPolynomial σ R)
      (MvPolynomial σ R) n ↔
      ∃ c : (σ →₀ ℕ) → MvPolynomial σ R,
        D = ∑ α ∈ degLeFinset σ n, c α • hasseDeriv (R := R) α := by
  constructor
  · intro hD
    exact ⟨fun α ↦ iterSmulCommutatorX R α D 1,
      eq_sum_hasseDeriv_of_mem_differentialOperators hD⟩
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    exact TauCeti.smul_mem_differentialOperators (c α)
      (hasseDeriv_mem_differentialOperators α (mem_degLeFinset.mp hα))

/-- The multivariate Hasse--Schmidt derivatives `hasseDeriv α` (`α : σ →₀ ℕ`) are linearly
independent over `MvPolynomial σ R` inside `Module.End R (MvPolynomial σ R)`. -/
theorem linearIndependent_hasseDeriv :
    LinearIndependent (MvPolynomial σ R)
      (fun α : σ →₀ ℕ ↦ (hasseDeriv (R := R) α : Module.End R (MvPolynomial σ R))) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg β hβ
  have h0 : iterSmulCommutatorX R β
      (∑ α ∈ s, g α • (hasseDeriv (R := R) α : Module.End R (MvPolynomial σ R))) 1 = 0 := by
    rw [hg, map_zero, LinearMap.zero_apply]
  rw [map_sum, LinearMap.sum_apply] at h0
  have hterm : ∀ α ∈ s,
      iterSmulCommutatorX R β
        (g α • (hasseDeriv (R := R) α : Module.End R (MvPolynomial σ R))) 1 =
        if α = β then g β else 0 := by
    intro α _
    rw [iterSmulCommutatorX_smul, LinearMap.smul_apply, smul_eq_mul,
      iterSmulCommutatorX_hasseDeriv_one]
    split_ifs with hαβ
    · subst hαβ
      ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s β (fun _ ↦ g β),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hβ))] at h0
  exact h0

end BasisTheorem

/-! ### Characteristic-2 witness -/

section WitnessCharTwo

/-- Over `(ZMod 2)[X_0, X_1]`, the second-order Hasse--Schmidt derivative `hasseDeriv (single 0 2)`
is a Grothendieck differential operator of order at most `2`. -/
theorem hasseDeriv_two_mem_differentialOperators_zmod_two :
    hasseDeriv (R := ZMod 2) (Finsupp.single (0 : Fin 2) 2) ∈
      TauCeti.differentialOperators (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))
        (MvPolynomial (Fin 2) (ZMod 2)) (MvPolynomial (Fin 2) (ZMod 2)) 2 := by
  refine hasseDeriv_mem_differentialOperators (Finsupp.single (0 : Fin 2) 2) ?_
  simp

/-- Over `(ZMod 2)[X_0, X_1]`, `hasseDeriv (single 0 2)` is not a differential operator of order at
most `1` (even though `pderiv 0 ^ 2 = 0` in characteristic `2`). -/
theorem hasseDeriv_two_notMem_differentialOperators_one_zmod_two :
    hasseDeriv (R := ZMod 2) (Finsupp.single (0 : Fin 2) 2) ∉
      TauCeti.differentialOperators (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))
        (MvPolynomial (Fin 2) (ZMod 2)) (MvPolynomial (Fin 2) (ZMod 2)) 1 := by
  intro hmem
  have hzero : iterSmulCommutatorX (ZMod 2) (Finsupp.single (0 : Fin 2) 2)
      (hasseDeriv (R := ZMod 2) (Finsupp.single (0 : Fin 2) 2)) = 0 :=
    iterSmulCommutatorX_eq_zero_of_lt_degree hmem (by simp)
  have hval := congrArg (fun D : Module.End (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) ↦ D 1) hzero
  rw [iterSmulCommutatorX_hasseDeriv_one, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    LinearMap.zero_apply] at hval
  exact one_ne_zero hval

end WitnessCharTwo

end MvPolynomial
