module

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Data.Nat.Prime.Basic

import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import PaperLib.FieldTheory.IsAlgClosed.Ultraproduct.SteinitzAx
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.Nullstellensatz

/-!
# Ultraproduct Polynomial-System Transfer and Algebraic Ax–Lefschetz Principle

This module establishes multivariate polynomial-system transfer across ultraproducts and combines it
with the Hilbert Nullstellensatz (`TauCeti.RingTheory.Nullstellensatz`) and the Steinitz–Ax
isomorphism (`PaperLib.FieldTheory.IsAlgClosed.Ultraproduct.SteinitzAx`) to prove the algebraic
Ax–Lefschetz transfer principle:

1. **Ultraproduct polynomial-system transfer**:
   `Filter.Product.exists_lift_mvPolynomial` lifts any multivariate polynomial over a reduced
   product `l.Product R` with uniformly bounded support, and `Filter.Product.exists_eval_iff`
   transfers solvability of finite polynomial systems `(P = 0, Q ≠ 0)` between an ultraproduct
   `(φ : Filter α).Product R` and `φ`-almost all fibers `R i`.
2. **Nullstellensatz transfer across algebraically closed fields of the same characteristic**:
   `IsAlgClosed.exists_aeval_eq_zero_ne_zero_iff_of_algebra`,
   `IsAlgClosed.exists_aeval_eq_zero_ne_zero_iff_of_charZero`, and
   `IsAlgClosed.exists_aeval_eq_zero_ne_zero_iff_of_charP` establish solvability invariance for
   finite polynomial systems over any common base field, in characteristic zero, and in any fixed
   prime characteristic `p`.
3. **Algebraic Ax–Lefschetz transfer principle**:
   `Complex.exists_aeval_eq_zero_ne_zero_iff_finite_not_algebraicClosure_zmod`,
   `Complex.exists_aeval_eq_zero_ne_zero_iff_infinite_algebraicClosure_zmod`, and the five-way
   equivalence `Complex.exists_aeval_eq_zero_ne_zero_tfae` equate solvability of finite integer
   polynomial systems `(P = 0, Q ≠ 0)` over `ℂ`, over every algebraically closed field of
   characteristic `0`, over some algebraically closed field of characteristic `0`, over
   `AlgebraicClosure (ZMod p)` for cofinitely many primes `p`, and over `AlgebraicClosure (ZMod p)`
   for infinitely many primes `p`.

## Main declarations

- `Filter.Product.exists_lift_mvPolynomial`, `Filter.Product.exists_eval_iff`
- `IsAlgClosed.exists_aeval_eq_zero_ne_zero_iff_of_algebra`,
  `IsAlgClosed.exists_aeval_eq_zero_ne_zero_iff_of_charZero`,
  `IsAlgClosed.exists_aeval_eq_zero_ne_zero_iff_of_charP`
- `Complex.exists_aeval_eq_zero_ne_zero_iff_finite_not_algebraicClosure_zmod`,
  `Complex.exists_aeval_eq_zero_ne_zero_iff_infinite_algebraicClosure_zmod`,
  `Complex.exists_aeval_eq_zero_ne_zero_tfae`
-/

@[expose] public section

open Filter

/-! ### Ultraproduct Polynomial-System Transfer -/

section Lefschetz

namespace Filter.Product

/-- Lift any multivariate polynomial `p : MvPolynomial σ (l.Product R)` to a family
`p_i : ∀ i, MvPolynomial σ (R i)` with uniformly bounded support `p.support` and matching
coefficients in `l.Product R`. -/
theorem exists_lift_mvPolynomial {α : Type*} {R : α → Type*} {l : Filter α} [∀ i, CommRing (R i)]
    {σ : Type*} (p : MvPolynomial σ (l.Product R)) :
    ∃ p_i : ∀ i, MvPolynomial σ (R i),
      (∀ i, (p_i i).support ⊆ p.support) ∧
        ∀ m : σ →₀ ℕ, ((fun i ↦ (p_i i).coeff m : (i : α) → R i) : l.Product R) = p.coeff m := by
  classical
  let c : (σ →₀ ℕ) → (i : α) → R i := fun m ↦ (Quot.exists_rep (p.coeff m)).choose
  refine ⟨fun i ↦ ∑ m ∈ p.support, MvPolynomial.monomial m (c m i), fun i m' hm' ↦ ?_, fun m ↦ ?_⟩
  · by_contra hm_not
    apply MvPolynomial.mem_support_iff.mp hm'
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [MvPolynomial.coeff_monomial, ite_eq_right (by rintro rfl; exact hm_not hm)]
  · by_cases hm : m ∈ p.support
    · have hcoeff : (fun i ↦ (∑ d ∈ p.support, MvPolynomial.monomial d (c d i)).coeff m) = c m :=
        funext fun i ↦ by simp [MvPolynomial.coeff_monomial, hm]
      change ((fun i ↦ (∑ d ∈ p.support, MvPolynomial.monomial d (c d i)).coeff m :
        (i : α) → R i) : l.Product R) = p.coeff m
      rw [hcoeff]
      exact (quot_mk_eq_coe l (c m)).symm.trans (Quot.exists_rep (p.coeff m)).choose_spec
    · have hcoeff : ∀ i, (∑ d ∈ p.support, MvPolynomial.monomial d (c d i)).coeff m = 0 :=
        fun i ↦ by
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero fun d hd ↦ by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (by rintro rfl; exact hm hd)]
      simp only [hcoeff]
      change ((0 : (i : α) → R i) : l.Product R) = p.coeff m
      rw [coe_zero, MvPolynomial.notMem_support_iff.mp hm]

private lemma eval_mvPolynomial_coe {α : Type*} {R : α → Type*} {φ : Ultrafilter α}
    [∀ i, CommRing (R i)] {σ : Type*} (p : MvPolynomial σ ((φ : Filter α).Product R))
    (p_i : ∀ i, MvPolynomial σ (R i)) {s : Finset (σ →₀ ℕ)}
    (hs : ∀ᶠ i in (φ : Filter α), (p_i i).support ⊆ s)
    (hcoeff : ∀ m : σ →₀ ℕ,
      ((fun i ↦ (p_i i).coeff m : (i : α) → R i) : (φ : Filter α).Product R) = p.coeff m)
    (x : σ → (i : α) → R i) :
    MvPolynomial.eval (fun v ↦ (x v : (φ : Filter α).Product R)) p =
      ((fun i ↦ MvPolynomial.eval (fun v ↦ x v i) (p_i i) : (i : α) → R i) :
        (φ : Filter α).Product R) := by
  have hp_supp : p.support ⊆ s := fun m hm ↦ by
    by_contra hm_not
    refine (MvPolynomial.mem_support_iff.mp hm) ?_
    rw [← hcoeff m, ← coe_zero, coe_eq]
    exact hs.mono fun i hi ↦ MvPolynomial.notMem_support_iff.mp fun hmi ↦ hm_not (hi hmi)
  rw [MvPolynomial.eval_eq, Finset.sum_subset hp_supp fun m _ hm ↦ by
    simp [MvPolynomial.notMem_support_iff.mp hm]]
  have hterm : ∀ m : σ →₀ ℕ, p.coeff m * ∏ v ∈ m.support, (x v : (φ : Filter α).Product R) ^ m v =
      ((fun i ↦ (p_i i).coeff m * ∏ v ∈ m.support, x v i ^ m v : (i : α) → R i) :
        (φ : Filter α).Product R) := fun m ↦ by
    have hprod : ∏ v ∈ m.support, (x v : (φ : Filter α).Product R) ^ m v =
        ((fun i ↦ ∏ v ∈ m.support, x v i ^ m v : (i : α) → R i) :
          (φ : Filter α).Product R) := by
      have hpow : ∀ v, (x v : (φ : Filter α).Product R) ^ m v =
          ((fun i ↦ x v i ^ m v : (i : α) → R i) : (φ : Filter α).Product R) :=
        fun v ↦ (coe_pow (x v) (m v)).symm
      simp_rw [hpow, ← coeRingHom_apply, ← map_prod]
      congr 1; ext i; simp [Finset.prod_apply]
    rw [← hcoeff m, hprod, ← coe_mul]; rfl
  simp_rw [hterm, ← coe_sum, coe_eq]
  refine hs.mono fun i hi ↦ ?_
  rw [Finset.sum_apply, MvPolynomial.eval_eq]
  exact (Finset.sum_subset hi fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm]).symm

/-- **Ultraproduct transfer for finite multivariate polynomial systems**: given finite families
`P` and `Q` over `(φ : Filter α).Product R` lifted with uniformly bounded supports, the system
`(P = 0, Q ≠ 0)` has a solution in `(φ : Filter α).Product R` iff `(P_i = 0, Q_i ≠ 0)` has a
solution `φ`-eventually. -/
theorem exists_eval_iff {α : Type*} {R : α → Type*} {φ : Ultrafilter α} {σ ι κ : Type*}
    [Finite ι] [Finite κ] [∀ i, CommRing (R i)]
    (P : ι → MvPolynomial σ ((φ : Filter α).Product R))
    (Q : κ → MvPolynomial σ ((φ : Filter α).Product R))
    (P_i : ∀ i, ι → MvPolynomial σ (R i))
    (Q_i : ∀ i, κ → MvPolynomial σ (R i))
    (hPsupp : ∀ j, ∃ s : Finset (σ →₀ ℕ), ∀ᶠ i in (φ : Filter α), (P_i i j).support ⊆ s)
    (hQsupp : ∀ k, ∃ s : Finset (σ →₀ ℕ), ∀ᶠ i in (φ : Filter α), (Q_i i k).support ⊆ s)
    (hPcoeff : ∀ j m,
      ((fun i ↦ (P_i i j).coeff m : (i : α) → R i) : (φ : Filter α).Product R) = (P j).coeff m)
    (hQcoeff : ∀ k m,
      ((fun i ↦ (Q_i i k).coeff m : (i : α) → R i) : (φ : Filter α).Product R) = (Q k).coeff m) :
    (∃ x : σ → (φ : Filter α).Product R,
        (∀ j, MvPolynomial.eval x (P j) = 0) ∧ (∀ k, MvPolynomial.eval x (Q k) ≠ 0)) ↔
      ∀ᶠ i in (φ : Filter α), ∃ x : σ → R i,
        (∀ j, MvPolynomial.eval x (P_i i j) = 0) ∧ (∀ k, MvPolynomial.eval x (Q_i i k) ≠ 0) := by
  classical
  refine ⟨fun ⟨x, hxP, hxQ⟩ ↦ ?_, fun hev ↦ ?_⟩
  · let y : σ → (i : α) → R i := fun v ↦ (Quot.exists_rep (x v)).choose
    have hy : x = fun v ↦ (y v : (φ : Filter α).Product R) :=
      funext fun v ↦ (Quot.exists_rep (x v)).choose_spec.symm
    have hPev : ∀ j, ∀ᶠ i in (φ : Filter α), MvPolynomial.eval (fun v ↦ y v i) (P_i i j) = 0 :=
      fun j ↦ by
        obtain ⟨_, hs⟩ := hPsupp j
        have hx0 := (eval_mvPolynomial_coe (P j) (fun i ↦ P_i i j) hs (hPcoeff j) y).symm.trans
          (hy ▸ hxP j)
        rwa [← coe_zero, coe_eq] at hx0
    have hQev : ∀ k, ∀ᶠ i in (φ : Filter α), MvPolynomial.eval (fun v ↦ y v i) (Q_i i k) ≠ 0 :=
      fun k ↦ by
        obtain ⟨_, hs⟩ := hQsupp k
        have hx0 : MvPolynomial.eval (fun v ↦ (y v : (φ : Filter α).Product R)) (Q k) ≠ 0 :=
          hy ▸ hxQ k
        rwa [eval_mvPolynomial_coe (Q k) (fun i ↦ Q_i i k) hs (hQcoeff k) y, ← coe_zero, ne_eq,
          coe_eq, ← Ultrafilter.eventually_not] at hx0
    exact ((Filter.eventually_all.mpr hPev).and (Filter.eventually_all.mpr hQev)).mono
      fun i ⟨hiP, hiQ⟩ ↦ ⟨fun v ↦ y v i, hiP, hiQ⟩
  · let y : σ → (i : α) → R i := fun v i ↦ if hi : ∃ x : σ → R i,
        (∀ j, MvPolynomial.eval x (P_i i j) = 0) ∧ (∀ k, MvPolynomial.eval x (Q_i i k) ≠ 0) then
      hi.choose v else 0
    have hy_eq : ∀ i (hi : ∃ x : σ → R i,
        (∀ j, MvPolynomial.eval x (P_i i j) = 0) ∧ (∀ k, MvPolynomial.eval x (Q_i i k) ≠ 0)),
        (fun v ↦ y v i) = hi.choose :=
      fun i hi ↦ funext fun v ↦ by simp only [y, dite_eq_left hi]
    refine ⟨fun v ↦ (y v : (φ : Filter α).Product R), fun j ↦ ?_, fun k h0 ↦ ?_⟩
    · obtain ⟨_, hs⟩ := hPsupp j
      rw [eval_mvPolynomial_coe (P j) (fun i ↦ P_i i j) hs (hPcoeff j) y, ← coe_zero, coe_eq]
      exact hev.mono fun i hi ↦ (hy_eq i hi) ▸ hi.choose_spec.1 j
    · obtain ⟨_, hs⟩ := hQsupp k
      rw [eval_mvPolynomial_coe (Q k) (fun i ↦ Q_i i k) hs (hQcoeff k) y, ← coe_zero, coe_eq] at h0
      obtain ⟨i, hi, hi0⟩ := (hev.and h0).exists
      exact hi.choose_spec.2 k ((hy_eq i hi) ▸ hi0)

end Filter.Product

/-! ### Algebraic Ax–Lefschetz Transfer Principle -/

namespace IsAlgClosed

private lemma aeval_int_eq_aeval_map {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {σ : Type*} (q : MvPolynomial σ ℤ) (x : σ → A) :
    MvPolynomial.aeval (R := ℤ) x q = MvPolynomial.aeval (R := k) x (q.map (algebraMap ℤ k)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def]

private lemma exists_aeval_vars_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {σ ι κ : Type*} (P : ι → MvPolynomial σ k) (Q : κ → MvPolynomial σ k)
    (V : Finset σ) (P' : ι → MvPolynomial V k) (Q' : κ → MvPolynomial V k)
    (hP' : ∀ j, MvPolynomial.rename Subtype.val (P' j) = P j)
    (hQ' : ∀ m, MvPolynomial.rename Subtype.val (Q' m) = Q m) :
    (∃ x : σ → A,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ m, MvPolynomial.aeval x (Q m) ≠ 0)) ↔
      (∃ y : V → A,
        (∀ j, MvPolynomial.aeval y (P' j) = 0) ∧ (∀ m, MvPolynomial.aeval y (Q' m) ≠ 0)) := by
  classical
  refine ⟨fun ⟨x, hxP, hxQ⟩ ↦ ⟨x ∘ Subtype.val,
      fun j ↦ by rw [← MvPolynomial.aeval_rename, hP']; exact hxP j,
      fun m ↦ by rw [← MvPolynomial.aeval_rename, hQ']; exact hxQ m⟩,
    fun ⟨y, hyP, hyQ⟩ ↦ ⟨fun v ↦ if hv : v ∈ V then y ⟨v, hv⟩ else 0,
      fun j ↦ by rw [← hP', MvPolynomial.aeval_rename]; convert hyP j using 2; ext ⟨_, h⟩; simp [h],
      fun m ↦ by
        rw [← hQ', MvPolynomial.aeval_rename]; convert hyQ m using 2; ext ⟨_, h⟩; simp [h]⟩⟩

private lemma rabinowitsch_ideal_ne_top_iff {k A : Type*} [Field k] [Field A] [Algebra k A]
    [IsAlgClosed A] {V ι κ : Type*} [Finite V] [Finite κ]
    (P' : ι → MvPolynomial V k) (Q' : κ → MvPolynomial V k)
    (I : Ideal (MvPolynomial (V ⊕ κ) k))
    (hI : I = Ideal.span ((Set.range fun j : ι ↦ MvPolynomial.rename Sum.inl (P' j)) ∪
      (Set.range fun m : κ ↦
        MvPolynomial.X (Sum.inr m) * MvPolynomial.rename Sum.inl (Q' m) - 1))) :
    (∃ y : V → A,
      (∀ j, MvPolynomial.aeval y (P' j) = 0) ∧ (∀ m, MvPolynomial.aeval y (Q' m) ≠ 0)) ↔
      I ≠ ⊤ := by
  subst hI
  set S := (Set.range fun j : ι ↦ MvPolynomial.rename Sum.inl (P' j)) ∪
    (Set.range fun m : κ ↦ MvPolynomial.X (Sum.inr m) * MvPolynomial.rename Sum.inl (Q' m) - 1)
  have hloc : (∃ y : V → A, (∀ j, MvPolynomial.aeval y (P' j) = 0) ∧
        (∀ m, MvPolynomial.aeval y (Q' m) ≠ 0)) ↔
      (MvPolynomial.zeroLocus A (Ideal.span S)).Nonempty := by
    refine ⟨fun ⟨y, hyP, hyQ⟩ ↦ ⟨Sum.elim y fun m ↦ (MvPolynomial.aeval y (Q' m))⁻¹, ?_⟩,
      fun ⟨z, hz⟩ ↦ ⟨z ∘ Sum.inl, fun j ↦ ?_, fun m h0 ↦ ?_⟩⟩
    · rw [MvPolynomial.zeroLocus_span]
      rintro _ (⟨j, rfl⟩ | ⟨m, rfl⟩)
      · simp [MvPolynomial.aeval_rename, hyP j]
      · simp [MvPolynomial.aeval_rename, inv_mul_cancel₀ (hyQ m)]
    · rw [MvPolynomial.zeroLocus_span] at hz
      simpa [MvPolynomial.aeval_rename] using hz _ (Or.inl ⟨j, rfl⟩)
    · rw [MvPolynomial.zeroLocus_span] at hz
      simpa [MvPolynomial.aeval_rename, h0] using hz _ (Or.inr ⟨m, rfl⟩)
  exact hloc.trans (Set.nonempty_iff_ne_empty.trans
    (not_congr (MvPolynomial.zeroLocus_eq_empty_iff (k := k) (K := A) (I := Ideal.span S))))

/-- **Nullstellensatz transfer over a common base field**: a finite multivariate polynomial system
`(P = 0, Q ≠ 0)` over `k` has a solution in an algebraically closed extension `K / k` iff it has a
solution in any other algebraically closed extension `L / k`. -/
theorem exists_aeval_eq_zero_ne_zero_iff_of_algebra
    {k K L : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [Field L] [Algebra k L] [IsAlgClosed L]
    {σ ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial σ k) (Q : κ → MvPolynomial σ k) :
    (∃ x : σ → K,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ m, MvPolynomial.aeval x (Q m) ≠ 0)) ↔
      (∃ x : σ → L,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ m, MvPolynomial.aeval x (Q m) ≠ 0)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  let V : Finset σ :=
    (Finset.univ.biUnion fun j ↦ (P j).vars) ∪ (Finset.univ.biUnion fun m ↦ (Q m).vars)
  have hrenP : ∀ j : ι, ∃ p' : MvPolynomial V k, MvPolynomial.rename Subtype.val p' = P j :=
    fun j ↦ MvPolynomial.exists_rename_eq_of_vars_subset_range (P j) Subtype.val
      Subtype.val_injective fun v hv ↦ ⟨⟨v, Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩)⟩, rfl⟩
  have hrenQ : ∀ m : κ, ∃ q' : MvPolynomial V k, MvPolynomial.rename Subtype.val q' = Q m :=
    fun m ↦ MvPolynomial.exists_rename_eq_of_vars_subset_range (Q m) Subtype.val
      Subtype.val_injective fun v hv ↦ ⟨⟨v, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hv⟩)⟩, rfl⟩
  let P' : ι → MvPolynomial V k := fun j ↦ (hrenP j).choose
  let Q' : κ → MvPolynomial V k := fun m ↦ (hrenQ m).choose
  let I : Ideal (MvPolynomial (V ⊕ κ) k) := Ideal.span
    ((Set.range fun j : ι ↦ MvPolynomial.rename Sum.inl (P' j)) ∪
      (Set.range fun m : κ ↦ MvPolynomial.X (Sum.inr m) * MvPolynomial.rename Sum.inl (Q' m) - 1))
  exact ((exists_aeval_vars_iff P Q V P' Q' (fun j ↦ (hrenP j).choose_spec)
    (fun m ↦ (hrenQ m).choose_spec)).trans (rabinowitsch_ideal_ne_top_iff P' Q' I rfl)).trans
    ((exists_aeval_vars_iff P Q V P' Q' (fun j ↦ (hrenP j).choose_spec)
      (fun m ↦ (hrenQ m).choose_spec)).trans (rabinowitsch_ideal_ne_top_iff P' Q' I rfl)).symm

/-- **Characteristic-zero completeness**: a finite integer polynomial system `(P = 0, Q ≠ 0)` has
a solution in `K` iff it has a solution in `L` for any algebraically closed `K, L` of
characteristic zero. -/
theorem exists_aeval_eq_zero_ne_zero_iff_of_charZero
    {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [CharZero L] [IsAlgClosed L]
    {σ ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial σ ℤ) (Q : κ → MvPolynomial σ ℤ) :
    (∃ x : σ → K,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ m, MvPolynomial.aeval x (Q m) ≠ 0)) ↔
      (∃ x : σ → L,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ m, MvPolynomial.aeval x (Q m) ≠ 0)) := by
  simp_rw [aeval_int_eq_aeval_map (k := ℚ)]
  exact exists_aeval_eq_zero_ne_zero_iff_of_algebra (k := ℚ) (K := K) (L := L)
    (fun j ↦ (P j).map (algebraMap ℤ ℚ)) (fun m ↦ (Q m).map (algebraMap ℤ ℚ))

/-- **Fixed-prime-characteristic completeness**: a finite integer polynomial system
`(P = 0, Q ≠ 0)` has a solution in `K` iff it has a solution in `L` for any algebraically closed
`K, L` of prime characteristic `p`. -/
theorem exists_aeval_eq_zero_ne_zero_iff_of_charP {p : Nat.Primes}
    {K L : Type*} [Field K] [CharP K (p : ℕ)] [IsAlgClosed K]
    [Field L] [CharP L (p : ℕ)] [IsAlgClosed L]
    {σ ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial σ ℤ) (Q : κ → MvPolynomial σ ℤ) :
    (∃ x : σ → K,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ m, MvPolynomial.aeval x (Q m) ≠ 0)) ↔
      (∃ x : σ → L,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ m, MvPolynomial.aeval x (Q m) ≠ 0)) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  let : Algebra (ZMod p) K := ZMod.algebra K (p : ℕ)
  let : Algebra (ZMod p) L := ZMod.algebra L (p : ℕ)
  simp_rw [aeval_int_eq_aeval_map (k := ZMod p)]
  exact exists_aeval_eq_zero_ne_zero_iff_of_algebra (k := ZMod p) (K := K) (L := L)
    (fun j ↦ (P j).map (algebraMap ℤ (ZMod p))) (fun m ↦ (Q m).map (algebraMap ℤ (ZMod p)))

end IsAlgClosed

namespace Complex

private lemma aeval_ringEquiv_comp {K L : Type*} [CommRing K] [CommRing L] (e : K ≃+* L)
    {σ : Type*} (x : σ → K) (p : MvPolynomial σ ℤ) :
    e (MvPolynomial.aeval x p) = MvPolynomial.aeval (e ∘ x) p := by
  change (e : K →+* L) (MvPolynomial.eval₂ (algebraMap ℤ K) x p) =
    MvPolynomial.eval₂ (algebraMap ℤ L) (e ∘ x) p
  rw [MvPolynomial.hom_eval₂]; congr 1; ext z; simp

private lemma exists_aeval_complex_iff_eventually {σ ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial σ ℤ) (Q : κ → MvPolynomial σ ℤ)
    {φ : Ultrafilter Nat.Primes} (hφ : (φ : Filter Nat.Primes) ≤ cofinite) :
    (∃ x : σ → ℂ,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)) ↔
      ∀ᶠ p : Nat.Primes in (φ : Filter Nat.Primes), ∃ x : σ → AlgebraicClosure (ZMod p),
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0) := by
  obtain ⟨e⟩ := Filter.Product.nonempty_ringEquiv_complex_primes hφ
  have hK : (∃ x : σ → ℂ,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)) ↔
      (∃ x : σ → (φ : Filter Nat.Primes).Product
          (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p)),
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)) :=
    ⟨fun ⟨x, hxP, hxQ⟩ ↦ ⟨e.symm ∘ x,
        fun j ↦ by rw [← aeval_ringEquiv_comp e.symm x (P j), hxP j, map_zero],
        fun k ↦ by
          rw [← aeval_ringEquiv_comp e.symm x (Q k)]
          exact (map_ne_zero_iff e.symm e.symm.injective).mpr (hxQ k)⟩,
      fun ⟨x, hxP, hxQ⟩ ↦ ⟨e ∘ x,
        fun j ↦ by rw [← aeval_ringEquiv_comp e x (P j), hxP j, map_zero],
        fun k ↦ by
          rw [← aeval_ringEquiv_comp e x (Q k)]
          exact (map_ne_zero_iff e e.injective).mpr (hxQ k)⟩⟩
  rw [hK]
  have hcast_eq : ∀ (r : MvPolynomial σ ℤ) (m : σ →₀ ℕ),
      ((fun p : Nat.Primes ↦ (MvPolynomial.map (algebraMap ℤ
          (AlgebraicClosure (ZMod p))) r).coeff m :
          (p : Nat.Primes) → AlgebraicClosure (ZMod p)) :
          (φ : Filter Nat.Primes).Product (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p))) =
        (MvPolynomial.map (algebraMap ℤ ((φ : Filter Nat.Primes).Product
          (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p)))) r).coeff m := fun r m ↦ by
    have hlhs : (fun p : Nat.Primes ↦
          (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure (ZMod p))) r).coeff m) =
        fun p : Nat.Primes ↦ ((r.coeff m : ℤ) : AlgebraicClosure (ZMod p)) :=
      funext fun p ↦ by rw [MvPolynomial.coeff_map, eq_intCast]
    rw [hlhs, MvPolynomial.coeff_map, eq_intCast]
    exact Filter.Product.coe_intCast (r.coeff m)
  have hev := Filter.Product.exists_eval_iff (φ := φ)
    (R := fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p))
    (fun j ↦ (P j).map (algebraMap ℤ ((φ : Filter Nat.Primes).Product
      (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p)))))
    (fun k ↦ (Q k).map (algebraMap ℤ ((φ : Filter Nat.Primes).Product
      (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p)))))
    (fun p j ↦ (P j).map (algebraMap ℤ (AlgebraicClosure (ZMod p))))
    (fun p k ↦ (Q k).map (algebraMap ℤ (AlgebraicClosure (ZMod p))))
    (fun j ↦ ⟨(P j).support, Eventually.of_forall fun _ ↦ MvPolynomial.support_map_subset _ _⟩)
    (fun k ↦ ⟨(Q k).support, Eventually.of_forall fun _ ↦ MvPolynomial.support_map_subset _ _⟩)
    (fun j m ↦ hcast_eq (P j) m) (fun k m ↦ hcast_eq (Q k) m)
  simpa only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] using hev

/-- **Ax–Lefschetz transfer (cofinite-failure form)**: a finite integer multivariate polynomial
system `(P = 0, Q ≠ 0)` has a solution over `ℂ` iff it fails over `AlgebraicClosure (ZMod p)` for
at most finitely many primes `p`. -/
theorem exists_aeval_eq_zero_ne_zero_iff_finite_not_algebraicClosure_zmod
    {σ ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial σ ℤ) (Q : κ → MvPolynomial σ ℤ) :
    (∃ x : σ → ℂ,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)) ↔
      {p : Nat.Primes | ¬ ∃ x : σ → AlgebraicClosure (ZMod p),
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)}.Finite := by
  let S : Set Nat.Primes := {p : Nat.Primes | ∃ x : σ → AlgebraicClosure (ZMod p),
    (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)}
  change (∃ x : σ → ℂ, _) ↔ Sᶜ.Finite
  refine ⟨fun hC ↦ ?_, fun hfin ↦ ?_⟩
  · by_contra hinf
    have : (cofinite ⊓ 𝓟 Sᶜ : Filter Nat.Primes).NeBot :=
      Set.Infinite.cofinite_inf_principal_neBot hinf
    obtain ⟨φ, hφ_le⟩ := Filter.exists_ultrafilter_le (cofinite ⊓ 𝓟 Sᶜ)
    exact Ultrafilter.empty_notMem (f := φ) ((Set.inter_compl_self S) ▸ Filter.inter_mem
      ((exists_aeval_complex_iff_eventually P Q (hφ_le.trans inf_le_left)).mp hC)
      ((hφ_le.trans inf_le_right) (mem_principal_self Sᶜ)))
  · have : (cofinite : Filter Nat.Primes).NeBot := Filter.cofinite_neBot
    obtain ⟨φ, hφ⟩ := Filter.exists_ultrafilter_le (cofinite : Filter Nat.Primes)
    have hS : S ∈ (φ : Filter Nat.Primes) := hφ (compl_compl S ▸ hfin.compl_mem_cofinite)
    exact (exists_aeval_complex_iff_eventually P Q hφ).mpr hS

/-- **Ax–Lefschetz transfer (infinite-prime-solvability form)**: a finite integer multivariate
polynomial system `(P = 0, Q ≠ 0)` has a solution over `ℂ` iff it has a solution over
`AlgebraicClosure (ZMod p)` for infinitely many primes `p`. -/
theorem exists_aeval_eq_zero_ne_zero_iff_infinite_algebraicClosure_zmod
    {σ ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial σ ℤ) (Q : κ → MvPolynomial σ ℤ) :
    (∃ x : σ → ℂ,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)) ↔
      {p : Nat.Primes | ∃ x : σ → AlgebraicClosure (ZMod p),
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧
          (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)}.Infinite := by
  let S : Set Nat.Primes := {p : Nat.Primes | ∃ x : σ → AlgebraicClosure (ZMod p),
    (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)}
  refine ⟨fun hC ↦ ?_, fun hinf ↦ ?_⟩
  · have hfin : Sᶜ.Finite :=
      (exists_aeval_eq_zero_ne_zero_iff_finite_not_algebraicClosure_zmod P Q).mp hC
    simpa only [compl_compl] using hfin.infinite_compl
  · have : (cofinite ⊓ 𝓟 S : Filter Nat.Primes).NeBot := hinf.cofinite_inf_principal_neBot
    obtain ⟨φ, hφ_le⟩ := Filter.exists_ultrafilter_le (cofinite ⊓ 𝓟 S)
    exact (exists_aeval_complex_iff_eventually P Q (hφ_le.trans inf_le_left)).mpr
      ((hφ_le.trans inf_le_right) (mem_principal_self S))

universe u in
/-- **Ax–Lefschetz transfer principle (five-way equivalence)**: for any finite integer
multivariate polynomial system `(P = 0, Q ≠ 0)`, solvability over `ℂ`, over every algebraically
closed field of characteristic `0`, over some algebraically closed field of characteristic `0`,
over all but finitely many `AlgebraicClosure (ZMod p)`, and over infinitely many
`AlgebraicClosure (ZMod p)` are equivalent. -/
theorem exists_aeval_eq_zero_ne_zero_tfae
    {σ ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial σ ℤ) (Q : κ → MvPolynomial σ ℤ) :
    List.TFAE
      [∃ x : σ → ℂ,
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K], ∃ x : σ → K,
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), ∃ x : σ → K,
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∀ᶠ p : Nat.Primes in cofinite, ∃ x : σ → AlgebraicClosure (ZMod p),
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∃ᶠ p : Nat.Primes in cofinite, ∃ x : σ → AlgebraicClosure (ZMod p),
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)] := by
  tfae_have 1 → 2 := fun hC K _ _ _ ↦
    (IsAlgClosed.exists_aeval_eq_zero_ne_zero_iff_of_charZero (K := ℂ) (L := K) P Q).mp hC
  tfae_have 2 → 3 := fun hall ↦ by
    let : CharZero (ULift.{u} ℂ) := RingHom.charZero (ULift.ringEquiv.{0, u}).toRingHom
    let : IsAlgClosed (ULift.{u} ℂ) := (ULift.ringEquiv.{0, u} (R := ℂ)).symm.isAlgClosed
    exact ⟨ULift.{u} ℂ, inferInstance, inferInstance, inferInstance, hall (ULift.{u} ℂ)⟩
  tfae_have 3 → 1 := by
    rintro ⟨K, _, _, _, hK⟩
    exact (IsAlgClosed.exists_aeval_eq_zero_ne_zero_iff_of_charZero (K := K) (L := ℂ) P Q).mp hK
  tfae_have 1 ↔ 4 := by
    rw [exists_aeval_eq_zero_ne_zero_iff_finite_not_algebraicClosure_zmod,
      Filter.eventually_cofinite]
  tfae_have 1 ↔ 5 := by
    rw [exists_aeval_eq_zero_ne_zero_iff_infinite_algebraicClosure_zmod,
      Filter.frequently_cofinite_iff_infinite]
  tfae_finish

end Complex

end Lefschetz

end
