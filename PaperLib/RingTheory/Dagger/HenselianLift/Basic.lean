module

public import TauCeti.RingTheory.Dagger.WeakCompletion.Completion
public import TauCeti.RingTheory.Dagger.WeakCompletion.Map

import Mathlib.Data.Fintype.Order
import TauCeti.RingTheory.Dagger.WeakCompletion.Surjective

/-!
# Universal Extension and Monsky–Washnitzer Quotient Criteria for Weak Completions

This module establishes the universal extension property, Kleisli (monad) composition law,
modulo-`π` reduction `evalOne`, induced quotient map `quotientMap`, and the Monsky–Washnitzer
surjectivity, injectivity, and isomorphism criteria for `TauCeti.Dagger.weakCompletion`.

## Main declarations

- `TauCeti.Dagger.weakCompletion.lift`, `TauCeti.Dagger.weakCompletion.existsUnique_lift`,
  `TauCeti.Dagger.weakCompletion.liftEquiv`, `TauCeti.Dagger.weakCompletion.lift_of_comp`,
  `TauCeti.Dagger.weakCompletion.lift_comp_lift`, `TauCeti.Dagger.weakCompletion.lift_comp_map`.
- `TauCeti.Dagger.weakCompletion.evalOne`, `TauCeti.Dagger.weakCompletion.quotientEquiv`,
  `TauCeti.Dagger.weakCompletion.quotientMap`,
  `TauCeti.Dagger.weakCompletion.surjective_of_quotientMap_surjective`,
  `TauCeti.Dagger.weakCompletion.surjective_of_quotient_surjective`,
  `TauCeti.Dagger.weakCompletion.injective_of_quotientMap_injective`,
  `TauCeti.Dagger.weakCompletion.bijective_of_quotientMap_bijective`,
  `TauCeti.Dagger.weakCompletion.bijective_of_quotient_bijective`,
  `TauCeti.Dagger.weakCompletion.algEquivOfQuotientMapBijective`.
-/

public section

open Finset MvPolynomial

namespace TauCeti.Dagger

/-! ### Auxiliary Degree-Growth and Truncated Polynomial Evaluation Lemmas -/

section DegreeHelpers

private theorem totalDegree_coeff_mul_le {O ι : Type*} [CommSemiring O]
    {H₁ H₂ : Polynomial (MvPolynomial ι O)} {α D₁ D₂ : ℕ}
    (h₁ : ∀ s, (H₁.coeff s).totalDegree ≤ α * s + D₁)
    (h₂ : ∀ s, (H₂.coeff s).totalDegree ≤ α * s + D₂) (s : ℕ) :
    ((H₁ * H₂).coeff s).totalDegree ≤ α * s + (D₁ + D₂) := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun uv huv ↦ ?_)
  rw [mem_antidiagonal] at huv
  refine (totalDegree_mul _ _).trans ((add_le_add (h₁ uv.1) (h₂ uv.2)).trans ?_)
  have : α * uv.1 + α * uv.2 = α * s := by rw [← mul_add, huv]
  omega

private theorem totalDegree_coeff_aeval_le {O ι κ : Type*} [CommSemiring O]
    (G : κ → Polynomial (MvPolynomial ι O)) {α β : ℕ}
    (hG : ∀ j s, ((G j).coeff s).totalDegree ≤ α * s + β) (P : MvPolynomial κ O) (s : ℕ) :
    ((MvPolynomial.aeval G P).coeff s).totalDegree ≤ α * s + β * P.totalDegree := by
  classical
  have hprod (m : κ →₀ ℕ) (t : ℕ) : (((m.prod fun j e ↦ G j ^ e)).coeff t).totalDegree ≤
      α * t + β * (m.sum fun _ e ↦ e) := by
    induction m using Finsupp.induction generalizing t with
    | zero =>
      rw [Finsupp.prod_zero_index, Finsupp.sum_zero_index, mul_zero, add_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | single_add j e m' hjm' he0 ih =>
      have hpow (d r : ℕ) : (((G j) ^ d).coeff r).totalDegree ≤ α * r + β * d := by
        induction d generalizing r with
        | zero => rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
        | succ d ihd =>
          rw [pow_succ]; exact (totalDegree_coeff_mul_le ihd (hG j) r).trans (by rw [Nat.mul_succ])
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun j e ↦ G j ^ e) (pow_zero _),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index (h := fun _ e ↦ e) rfl]
      exact (totalDegree_coeff_mul_le (hpow e) ih t).trans (by rw [mul_add])
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  have halg : algebraMap O (Polynomial (MvPolynomial ι O)) (P.coeff m) =
      Polynomial.C (MvPolynomial.C (P.coeff m)) := by
    rw [IsScalarTower.algebraMap_apply O (MvPolynomial ι O), Polynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq]
  rw [aeval_monomial, halg, Polynomial.coeff_C_mul]
  refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
  exact (hprod m s).trans (Nat.add_le_add_left (Nat.mul_le_mul_left β (le_totalDegree hm)) _)

private theorem coeff_aeval_eq_of_le {O ι κ : Type*} [CommSemiring O]
    {G₁ G₂ : κ → Polynomial (MvPolynomial ι O)} {S : ℕ}
    (hG : ∀ j, ∀ l ≤ S, (G₁ j).coeff l = (G₂ j).coeff l) (P : MvPolynomial κ O) {s : ℕ}
    (hs : s ≤ S) : (MvPolynomial.aeval G₁ P).coeff s = (MvPolynomial.aeval G₂ P).coeff s := by
  induction P using MvPolynomial.induction_on generalizing s with
  | C a => simp
  | add p q hp hq => simp [hp hs, hq hs]
  | mul_X p j hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [mem_antidiagonal] at huv; rw [hp (by omega), hG j uv.2 (by omega)]

private theorem coeff_sum_range_X_pow_mul {R : Type*} [Semiring R] (F : ℕ → Polynomial R)
    {k t : ℕ} (ht : t < k) :
    (∑ j ∈ range k, Polynomial.X ^ j * F j).coeff t = ∑ j ∈ range (t + 1), (F j).coeff (t - j) := by
  rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_X_pow_mul']
  rw [← Finset.sum_subset (range_subset_range.mpr (Nat.succ_le_of_lt ht))
    (fun j _ hj ↦ ite_eq_right (by rw [mem_range] at hj; omega))]
  exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))

private theorem coeff_sum_range_monomial {R : Type*} [Semiring R] (N : ℕ) (f : ℕ → R) (l : ℕ) :
    (∑ s ∈ range (N + 1), Polynomial.monomial s (f s)).coeff l = if l ≤ N then f l else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  by_cases hl : l ≤ N
  · rw [ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hl)), ite_eq_left hl]
  · rw [ite_eq_right (by rw [mem_range]; omega), ite_eq_right hl]

private noncomputable def evalMvPolyAlgHom {O ι R' : Type*} [CommSemiring O] [CommSemiring R']
    [Algebra O R'] (ev : MvPolynomial ι O →ₐ[O] R') (ϖ : R') :
    Polynomial (MvPolynomial ι O) →ₐ[O] R' :=
  ((Polynomial.aeval ϖ).restrictScalars O).comp (Polynomial.mapAlgHom ev)

private theorem evalMvPolyAlgHom_X {O ι R' : Type*} [CommSemiring O] [CommSemiring R']
    [Algebra O R'] (ev : MvPolynomial ι O →ₐ[O] R') (ϖ : R') :
    evalMvPolyAlgHom ev ϖ Polynomial.X = ϖ := by simp [evalMvPolyAlgHom]

private theorem evalMvPolyAlgHom_monomial {O ι R' : Type*} [CommSemiring O] [CommSemiring R']
    [Algebra O R'] (ev : MvPolynomial ι O →ₐ[O] R') (ϖ : R') (s : ℕ) (p : MvPolynomial ι O) :
    evalMvPolyAlgHom ev ϖ (Polynomial.monomial s p) = ϖ ^ s * ev p := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; simp [evalMvPolyAlgHom, mul_comm]

private theorem evalMvPolyAlgHom_aeval {O ι κ R' : Type*} [CommSemiring O] [CommSemiring R']
    [Algebra O R'] (ev : MvPolynomial ι O →ₐ[O] R') (ϖ : R')
    (G : κ → Polynomial (MvPolynomial ι O)) (P : MvPolynomial κ O) :
    evalMvPolyAlgHom ev ϖ (MvPolynomial.aeval G P) =
      MvPolynomial.aeval (fun j ↦ evalMvPolyAlgHom ev ϖ (G j)) P := by
  change (evalMvPolyAlgHom ev ϖ).comp (MvPolynomial.aeval G) P = _; congr 1; ext j; simp

private theorem evalMvPolyAlgHom_eq_sum_range_of_pow_eq_zero {O ι R' : Type*} [CommSemiring O]
    [CommSemiring R'] [Algebra O R'] (ev : MvPolynomial ι O →ₐ[O] R') {ϖ : R'} {k : ℕ}
    (hϖ : ϖ ^ k = 0) (H : Polynomial (MvPolynomial ι O)) :
    evalMvPolyAlgHom ev ϖ H = ∑ s ∈ range k, ϖ ^ s * ev (H.coeff s) := by
  classical
  conv_lhs => rw [H.as_sum_range' (max k (H.natDegree + 1)) (Nat.le_max_right _ _)]
  rw [map_sum]; simp_rw [evalMvPolyAlgHom_monomial]; symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_max_left _ _)) fun s _ hs ↦ ?_
  rw [Finset.mem_range, not_lt] at hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs; rw [pow_add, hϖ, zero_mul, zero_mul]

end DegreeHelpers

/-! ### Universal Extension Property and Monad Composition of Weak Completions -/

namespace weakCompletion

section Lift

variable {O S B C : Type*} [CommRing O] [CommRing S] [CommRing B] [CommRing C]
  [Algebra O S] [Algebra O B] [Algebra O C] (π : O)

private theorem span_le_comap_algHom {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra O R₁] [Algebra O R₂] (f : R₁ →ₐ[O] R₂) :
    Ideal.span {algebraMap O R₁ π} ≤ (Ideal.span {algebraMap O R₂ π}).comap f := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, f.commutes]; exact Ideal.subset_span rfl

private theorem map_span_pow_le [Algebra.FiniteType O S] [Algebra.FiniteType O B]
    (Φ : weakCompletion π S →ₐ[O] weakCompletion π B) (n : ℕ)
    {z : weakCompletion π S} (hz : z ∈ Ideal.span {algebraMap O (weakCompletion π S) π} ^ n) :
    Φ z ∈ Ideal.span {algebraMap O (weakCompletion π B) π} ^ n := by
  have hle : (Ideal.span {algebraMap O (weakCompletion π S) π} ^ n).map Φ.toRingHom ≤
      Ideal.span {algebraMap O (weakCompletion π B) π} ^ n := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Φ.commutes]
  exact hle (Ideal.mem_map_of_mem Φ.toRingHom hz)

variable [Algebra.FiniteType O S] [Algebra.FiniteType O B]

private theorem adicCompletionEquiv_mapₐ_mem_weakCompletion (φ : S →ₐ[O] weakCompletion π B)
    (z : weakCompletion π S) :
    adicCompletionEquiv π B (AdicCompletion.mapₐ φ (span_le_comap_algHom π φ) z) ∈
      weakCompletion π B := by
  classical
  obtain ⟨gS, hgS⟩ := Algebra.FiniteType.out (R := O) (A := S)
  obtain ⟨gB, hgB⟩ := Algebra.FiniteType.out (R := O) (A := B)
  let x : gS → S := (↑); let y : gB → B := (↑)
  have hx : Algebra.adjoin O (Set.range x) = ⊤ := by
    simpa only [x, Subtype.range_coe_subtype, Finset.setOfPred_mem] using hgS
  have hy : Algebra.adjoin O (Set.range y) = ⊤ := by
    simpa only [y, Subtype.range_coe_subtype, Finset.setOfPred_mem] using hgB
  obtain ⟨d, P, hPdeg, hz⟩ := (mem_weakCompletion_iff π hx).mp z.property
  choose c Q hQdeg hQeval using fun i : gS ↦ (mem_weakCompletion_iff π hy).mp (φ (x i)).property
  obtain ⟨C, hC⟩ := Finite.exists_le c
  let G (N : ℕ) (i : gS) : Polynomial (MvPolynomial gB O) :=
    ∑ l ∈ range (N + 1), Polynomial.monomial l (Q i l)
  have hG_coeff (N : ℕ) (i : gS) (l : ℕ) : (G N i).coeff l = if l ≤ N then Q i l else 0 :=
    coeff_sum_range_monomial N (Q i) l
  have hG_deg (N : ℕ) (i : gS) (l : ℕ) : ((G N i).coeff l).totalDegree ≤ C * l + C := by
    rw [hG_coeff]; split_ifs with hl
    · exact (hQdeg i l).trans ((Nat.mul_le_mul_right _ (hC i)).trans_eq (by ring))
    · simp
  let R (t : ℕ) : MvPolynomial gB O :=
    ∑ j ∈ range (t + 1), (MvPolynomial.aeval (G t) (P j)).coeff (t - j)
  have hR_deg (t : ℕ) : (R t).totalDegree ≤ (C * (d + 1)) * (t + 1) := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine (totalDegree_coeff_aeval_le (G t) (hG_deg t) (P j) (t - j)).trans ?_
    have h1 : t - j ≤ t + 1 := by omega
    have h2 : (P j).totalDegree ≤ d * (t + 1) := (hPdeg j).trans (Nat.mul_le_mul_left d (by omega))
    exact (Nat.add_le_add (Nat.mul_le_mul_left C h1) (Nat.mul_le_mul_left C h2)).trans_eq (by ring)
  refine (mem_weakCompletion_iff π hy).mpr ⟨C * (d + 1), R, hR_deg, fun k ↦ ?_⟩
  rw [evalₐ_adicCompletionEquiv, AdicCompletion.evalₐ_mapₐ, hz k, Ideal.quotientMap_mk,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, quotientPowEquiv_mk]
  let IB : Ideal B := Ideal.span {algebraMap O B π}
  let ϖ : B ⧸ IB ^ k := Ideal.Quotient.mk (IB ^ k) (algebraMap O B π)
  have hϖ : ϖ ^ k = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.subset_span rfl) k
  let ev : MvPolynomial gB O →ₐ[O] B ⧸ IB ^ k :=
    (Ideal.Quotient.mkₐ O (IB ^ k)).comp (MvPolynomial.aeval y)
  let H : Polynomial (MvPolynomial gB O) :=
    ∑ j ∈ range k, Polynomial.X ^ j * MvPolynomial.aeval (G k) (P j)
  have hH_coeff (t : ℕ) (ht : t < k) : H.coeff t = R t := by
    dsimp only [H, R]; rw [coeff_sum_range_X_pow_mul _ ht]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact coeff_aeval_eq_of_le (fun i l hl ↦ by
      rw [hG_coeff, hG_coeff, ite_eq_left (hl.trans (Nat.le_of_lt ht)), ite_eq_left hl])
      (P j) (by omega)
  have h_rhs : Ideal.Quotient.mk (IB ^ k) (∑ t ∈ range k, algebraMap O B π ^ t * aeval y (R t)) =
      evalMvPolyAlgHom ev ϖ H := by
    rw [evalMvPolyAlgHom_eq_sum_range_of_pow_eq_zero ev hϖ H, map_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [hH_coeff t (mem_range.mp ht), map_mul, map_pow]; rfl
  rw [h_rhs]; simp only [H, map_sum, map_mul, map_pow, evalMvPolyAlgHom_X, evalMvPolyAlgHom_aeval]
  have hG_eval (i : gS) : evalMvPolyAlgHom ev ϖ (G k i) = eval π k (φ (x i)) := by
    rw [evalMvPolyAlgHom_eq_sum_range_of_pow_eq_zero ev hϖ (G k i), eval_eq, hQeval i k, map_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [hG_coeff, ite_eq_left (Nat.le_of_lt (mem_range.mp hl)), map_mul, map_pow]; rfl
  simp_rw [hG_eval]; simp only [φ.commutes, eval_algebraMap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; change ((eval π k).comp φ).comp (MvPolynomial.aeval x) (P j) = _; congr 1; ext i; simp

/-- The unique `O`-algebra extension `S† →ₐ[O] B†` of `φ : S →ₐ[O] weakCompletion π B`. -/
noncomputable def lift (φ : S →ₐ[O] weakCompletion π B) :
    weakCompletion π S →ₐ[O] weakCompletion π B :=
  ((((adicCompletionEquiv π B).toAlgHom.restrictScalars O).comp
      (AdicCompletion.mapₐ φ (span_le_comap_algHom π φ))).comp
    (weakCompletion π S).val).codRestrict _ (adicCompletionEquiv_mapₐ_mem_weakCompletion π φ)

/-- Defining formula for `TauCeti.Dagger.weakCompletion.lift` on the ambient `π`-adic completion. -/
@[simp, grind =]
theorem coe_lift (φ : S →ₐ[O] weakCompletion π B) (z : weakCompletion π S) :
    (lift π φ z : piAdicCompletion π B) = adicCompletionEquiv π B
      (AdicCompletion.mapₐ φ (by simp [← Ideal.map_le_iff_le_comap, Ideal.map_span])
        (z : piAdicCompletion π S)) := by rfl

/-- `weakCompletion.lift π φ` extends `φ` along `weakCompletion.of π S`. -/
@[simp, grind =]
theorem lift_of (φ : S →ₐ[O] weakCompletion π B) (s : S) : lift π φ (of π S s) = φ s := by
  apply Subtype.ext; rw [coe_lift, coe_of, AdicCompletion.mapₐ_of, adicCompletionEquiv_of]

@[simp, grind =]
theorem lift_comp_of (φ : S →ₐ[O] weakCompletion π B) : (lift π φ).comp (of π S) = φ :=
  AlgHom.ext (lift_of π φ)

/-- Any `O`-algebra homomorphism `Φ : S† →ₐ[O] B†` extending `φ` equals `lift π φ`. -/
theorem eq_lift {Φ : weakCompletion π S →ₐ[O] weakCompletion π B}
    {φ : S →ₐ[O] weakCompletion π B} (h : Φ.comp (of π S) = φ) : Φ = lift π φ :=
  algHom_ext π fun s ↦ AlgHom.congr_fun (h.trans (lift_comp_of π φ).symm) s

@[simp, grind =]
theorem lift_comp_of_self (Φ : weakCompletion π S →ₐ[O] weakCompletion π B) :
    lift π (Φ.comp (of π S)) = Φ := (eq_lift π rfl).symm

/-- Universal extension property of `weakCompletion`: every `φ : S →ₐ[O] weakCompletion π B`
extends uniquely to `S† →ₐ[O] B†` along `of π S`. -/
theorem existsUnique_lift (φ : S →ₐ[O] weakCompletion π B) :
    ∃! Φ : weakCompletion π S →ₐ[O] weakCompletion π B, Φ.comp (of π S) = φ :=
  ⟨lift π φ, lift_comp_of π φ, fun _ h ↦ eq_lift π h⟩

/-- Canonical equivalence `(S →ₐ[O] weakCompletion π B) ≃ (S† →ₐ[O] B†)`. -/
noncomputable def liftEquiv :
    (S →ₐ[O] weakCompletion π B) ≃ (weakCompletion π S →ₐ[O] weakCompletion π B) :=
  ⟨lift π, fun Φ ↦ Φ.comp (of π S), lift_comp_of π, lift_comp_of_self π⟩

/-- Defining equivalence for `TauCeti.Dagger.weakCompletion.liftEquiv`. -/
theorem liftEquiv_def : liftEquiv (O := O) (S := S) (B := B) π =
    ⟨lift π, fun Φ ↦ Φ.comp (of π S), lift_comp_of π, lift_comp_of_self π⟩ := by rfl

@[simp, grind =]
theorem liftEquiv_apply (φ : S →ₐ[O] weakCompletion π B) : liftEquiv π φ = lift π φ := by rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (Φ : weakCompletion π S →ₐ[O] weakCompletion π B) :
    (liftEquiv π).symm Φ = Φ.comp (of π S) := by rfl

@[simp, grind =]
theorem lift_of_self : lift π (of π S) = AlgHom.id O (weakCompletion π S) :=
  (eq_lift π (AlgHom.id_comp (of π S))).symm

/-- Extending `(of π B).comp f` recovers `weakCompletion.map π f`. -/
@[simp, grind =]
theorem lift_of_comp (f : S →ₐ[O] B) : lift π ((of π B).comp f) = map π f :=
  (eq_lift π (AlgHom.ext (map_of π f))).symm

section MonadComp

variable [Algebra.FiniteType O C]

/-- Monad (Kleisli) composition law for `weakCompletion.lift`. -/
theorem lift_comp_lift (ψ : B →ₐ[O] weakCompletion π C) (φ : S →ₐ[O] weakCompletion π B) :
    (lift π ψ).comp (lift π φ) = lift π ((lift π ψ).comp φ) :=
  eq_lift π (by rw [AlgHom.comp_assoc, lift_comp_of])

@[simp, grind =]
theorem lift_lift (ψ : B →ₐ[O] weakCompletion π C) (φ : S →ₐ[O] weakCompletion π B)
    (z : weakCompletion π S) : lift π ψ (lift π φ z) = lift π ((lift π ψ).comp φ) z :=
  DFunLike.congr_fun (lift_comp_lift π ψ φ) z

/-- Compatibility of `weakCompletion.lift` with precomposition by `weakCompletion.map`. -/
theorem lift_comp_map (ψ : B →ₐ[O] weakCompletion π C) (f : S →ₐ[O] B) :
    (lift π ψ).comp (map π f) = lift π (ψ.comp f) :=
  eq_lift π (by ext s; simp)

@[simp, grind =]
theorem lift_map (ψ : B →ₐ[O] weakCompletion π C) (f : S →ₐ[O] B)
    (z : weakCompletion π S) : lift π ψ (map π f z) = lift π (ψ.comp f) z :=
  DFunLike.congr_fun (lift_comp_map π ψ f) z

end MonadComp

end Lift

/-! ### Reduction Modulo `π` and Monsky–Washnitzer Surjectivity / Isomorphism Criteria -/

section QuotientCriterion

variable {O A B C S : Type*} [CommRing O] [CommRing A] [CommRing B] [CommRing C] [CommRing S]
  [Algebra O A] [Algebra O B] [Algebra O C] [Algebra O S] (π : O)

section EvalOne

variable [Algebra.FiniteType O S]

/-- Reduction of a weakly completed element modulo the parameter ideal `(π)`. -/
noncomputable def evalOne : weakCompletion π S →ₐ[O] S ⧸ Ideal.span {algebraMap O S π} :=
  (Ideal.quotientEquivAlgOfEq O (pow_one (Ideal.span {algebraMap O S π}))).toAlgHom.comp (eval π 1)

/-- Defining equation for `TauCeti.Dagger.weakCompletion.evalOne`. -/
theorem evalOne_def : evalOne (O := O) (S := S) π =
    (Ideal.quotientEquivAlgOfEq O (pow_one (Ideal.span {algebraMap O S π}))).toAlgHom.comp
      (eval π 1) := by rfl

@[simp, grind =]
theorem evalOne_of (s : S) : evalOne π (of π S s) = Ideal.Quotient.mk _ s := by simp [evalOne]

/-- The kernel of `evalOne π` on `weakCompletion π S` is
`Ideal.span {algebraMap O (weakCompletion π S) π}`. -/
theorem ker_evalOne :
    RingHom.ker (evalOne π (S := S)) = Ideal.span {algebraMap O (weakCompletion π S) π} := by
  ext z; rw [RingHom.mem_ker, evalOne_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq O (pow_one _)).injective,
    ← RingHom.mem_ker, ker_eval, pow_one]

/-- Reduction `evalOne π : S† →ₐ[O] S ⧸ π S` is surjective. -/
theorem evalOne_surjective : Function.Surjective (evalOne π (S := S)) := fun q ↦ by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨of π S s, evalOne_of π s⟩

/-- Canonical `O`-algebra isomorphism `(S† ⧸ π S†) ≃ₐ[O] (S ⧸ π S)`. -/
noncomputable def quotientEquiv :
    (↥(weakCompletion π S) ⧸ Ideal.span {algebraMap O (weakCompletion π S) π}) ≃ₐ[O]
      (S ⧸ Ideal.span {algebraMap O S π}) :=
  (Ideal.quotientEquivAlgOfEq O
      (pow_one (Ideal.span {algebraMap O (weakCompletion π S) π})).symm).trans
    ((quotientPowEquiv π (S := S) 1).trans
      (Ideal.quotientEquivAlgOfEq O (pow_one (Ideal.span {algebraMap O S π}))))

/-- Defining equation for `TauCeti.Dagger.weakCompletion.quotientEquiv`. -/
theorem quotientEquiv_def : quotientEquiv (O := O) (S := S) π =
    (Ideal.quotientEquivAlgOfEq O
        (pow_one (Ideal.span {algebraMap O (weakCompletion π S) π})).symm).trans
      ((quotientPowEquiv π (S := S) 1).trans
        (Ideal.quotientEquivAlgOfEq O (pow_one (Ideal.span {algebraMap O S π})))) := by rfl

@[simp, grind =]
theorem quotientEquiv_mk (z : weakCompletion π S) :
    quotientEquiv π (Ideal.Quotient.mk _ z) = evalOne π z := by
  rw [quotientEquiv_def, evalOne_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, quotientPowEquiv_mk, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

@[simp, grind =]
theorem quotientEquiv_symm_mk (s : S) :
    (quotientEquiv π).symm (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (of π S s) := by
  rw [quotientEquiv_def, AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply]
  exact (congrArg _ (congrArg _
      (by rw [Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk]))).trans
    ((congrArg _ (quotientPowEquiv_symm_mk π (S := S) 1 s)).trans
      (by rw [Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk]))

end EvalOne

section QuotientMap

variable [Algebra.FiniteType O A] [Algebra.FiniteType O B]

/-- Reduction `(A ⧸ π A) →ₐ[O] (B ⧸ π B)` induced modulo `π` by `Φ : A† →ₐ[O] B†`. -/
noncomputable def quotientMap (Φ : weakCompletion π A →ₐ[O] weakCompletion π B) :
    (A ⧸ Ideal.span {algebraMap O A π}) →ₐ[O] (B ⧸ Ideal.span {algebraMap O B π}) :=
  (quotientEquiv π (S := B)).toAlgHom.comp
    ((Ideal.quotientMapₐ (Ideal.span {algebraMap O (weakCompletion π B) π}) Φ
        (span_le_comap_algHom π Φ)).comp
      (quotientEquiv π (S := A)).symm.toAlgHom)

/-- Defining equation for `TauCeti.Dagger.weakCompletion.quotientMap`. -/
theorem quotientMap_def (Φ : weakCompletion π A →ₐ[O] weakCompletion π B) :
    quotientMap π Φ =
      (quotientEquiv π (S := B)).toAlgHom.comp
        ((Ideal.quotientMapₐ (Ideal.span {algebraMap O (weakCompletion π B) π}) Φ
            (by simp [← Ideal.map_le_iff_le_comap, Ideal.map_span])).comp
          (quotientEquiv π (S := A)).symm.toAlgHom) := by rfl

/-- Action of `TauCeti.Dagger.weakCompletion.quotientMap` on residue classes modulo `(π)`. -/
@[simp, grind =]
theorem quotientMap_mk (Φ : weakCompletion π A →ₐ[O] weakCompletion π B) (a : A) :
    quotientMap π Φ (Ideal.Quotient.mk _ a) = evalOne π (Φ (of π A a)) := by simp [quotientMap]

/-- `quotientMap π Φ` intertwines modulo-`π` reduction `evalOne π`. -/
@[simp, grind =]
theorem quotientMap_evalOne (Φ : weakCompletion π A →ₐ[O] weakCompletion π B)
    (z : weakCompletion π A) :
    quotientMap π Φ (evalOne π z) = evalOne π (Φ z) := by
  rw [← quotientEquiv_mk π z, quotientMap_def, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  simp

@[simp, grind =]
theorem quotientMap_id : quotientMap π (AlgHom.id O (weakCompletion π A)) =
    AlgHom.id O (A ⧸ Ideal.span {algebraMap O A π}) := by
  ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; simp

/-- Functoriality of `quotientMap π` with respect to composition of algebra homomorphisms. -/
theorem quotientMap_comp [Algebra.FiniteType O C]
    (Ψ : weakCompletion π B →ₐ[O] weakCompletion π C)
    (Φ : weakCompletion π A →ₐ[O] weakCompletion π B) :
    quotientMap π (Ψ.comp Φ) = (quotientMap π Ψ).comp (quotientMap π Φ) := by
  ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; simp

/-- Applying `quotientMap π (lift π φ)` to a residue class evaluates `φ` modulo `π`. -/
theorem quotientMap_lift (φ : A →ₐ[O] weakCompletion π B) (a : A) :
    quotientMap π (lift π φ) (Ideal.Quotient.mk _ a) = evalOne π (φ a) := by simp

/-- Applying `quotientMap π (map π f)` to a residue class reduces `f` modulo `π`. -/
theorem quotientMap_map (f : A →ₐ[O] B) (a : A) :
    quotientMap π (map π f) (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := by simp

/-- **Monsky–Washnitzer surjectivity criterion**: over any commutative ring `O`, `π : O`, and
finitely generated `O`-algebras `A, B`, surjectivity of `quotientMap π Φ` implies that of `Φ`. -/
theorem surjective_of_quotientMap_surjective {Φ : weakCompletion π A →ₐ[O] weakCompletion π B}
    (hsurj : Function.Surjective (quotientMap π Φ)) : Function.Surjective Φ := by
  classical
  obtain ⟨gA, hgA⟩ := Algebra.FiniteType.out (R := O) (A := A)
  obtain ⟨gB, hgB⟩ := Algebra.FiniteType.out (R := O) (A := B)
  let x : gA → A := (↑); let y : gB → B := (↑)
  have hx : Algebra.adjoin O (Set.range x) = ⊤ := by
    simpa only [x, Subtype.range_coe_subtype, Finset.setOfPred_mem] using hgA
  have hy : Algebra.adjoin O (Set.range y) = ⊤ := by
    simpa only [y, Subtype.range_coe_subtype, Finset.setOfPred_mem] using hgB
  have hlift0 (i : gB) : ∃ (P₀ : MvPolynomial gA O) (w : weakCompletion π B),
      of π B (y i) = Φ (of π A (aeval x P₀)) + algebraMap O (weakCompletion π B) π * w := by
    obtain ⟨q, hq⟩ := hsurj (Ideal.Quotient.mk _ (y i))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [quotientMap_mk] at hq
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp <|
      show of π B (y i) - Φ (of π A a) ∈ Ideal.span {algebraMap O (weakCompletion π B) π} by
        rw [← ker_evalOne, RingHom.mem_ker, map_sub, evalOne_of, hq, sub_self]
    have ha_top : a ∈ Algebra.adjoin O (Set.range x) := hx.symm ▸ Algebra.mem_top
    rw [Algebra.adjoin_range_eq_range_aeval] at ha_top
    obtain ⟨P₀, rfl⟩ := ha_top; exact ⟨P₀, w, eq_add_of_sub_eq' hw⟩
  choose A₀ w hw_eq using hlift0
  choose cw Q hQdeg hQeval using fun i : gB ↦ (mem_weakCompletion_iff π hy).mp (w i).property
  obtain ⟨c, hc⟩ := Finite.exists_le cw
  obtain ⟨β, hβ⟩ := Finite.exists_le fun i ↦ (A₀ i).totalDegree
  let Gseq : ℕ → gB → Polynomial (MvPolynomial gA O) := fun k ↦
    Nat.rec (fun i ↦ Polynomial.C (A₀ i)) (fun m Gm i ↦ Gm i + Polynomial.monomial (m + 1)
      (∑ l ∈ range (m + 1), (MvPolynomial.aeval Gm (Q i l)).coeff (m - l))) k
  have hG_gt (k : ℕ) : ∀ i s, k < s → (Gseq k i).coeff s = 0 := by
    induction k with
    | zero => intro i s hs; simp [Gseq, Polynomial.coeff_C, hs.ne']
    | succ k ih =>
      intro i s hs; simp only [Gseq, Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
      rw [ih i s (Nat.lt_of_succ_lt hs), ite_eq_right (by omega), add_zero]
  have hG_le : ∀ {k n : ℕ}, k ≤ n → ∀ i, ∀ s ≤ k, (Gseq n i).coeff s = (Gseq k i).coeff s := by
    intro k n hkn; induction n, hkn using Nat.le_induction with
    | base => intro _ _ _; rfl
    | succ n hkn ih =>
      intro i s hs; simp only [Gseq, Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
      rw [ite_eq_right (by omega), add_zero, ih i s hs]
  have hG_deg (k : ℕ) : ∀ i s, ((Gseq k i).coeff s).totalDegree ≤ (c * β) * s + β := by
    induction k with
    | zero =>
      intro i s; rcases Nat.eq_zero_or_pos s with rfl | hs
      · simpa [Gseq] using hβ i
      · simp [hG_gt 0 i s hs]
    | succ k ih =>
      intro i s; by_cases hs : s = k + 1
      · subst hs
        simp only [Gseq, Polynomial.coeff_add, Polynomial.coeff_monomial_apply, ↓reduceIte]
        rw [hG_gt k i (k + 1) (Nat.lt_succ_self k), zero_add]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l hl ↦ ?_)
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
        refine (totalDegree_coeff_aeval_le (Gseq k) ih (Q i l) (k - l)).trans ?_
        have hQl : (Q i l).totalDegree ≤ c * (l + 1) :=
          (hQdeg i l).trans (Nat.mul_le_mul_right _ (hc i))
        calc c * β * (k - l) + β * (Q i l).totalDegree
            ≤ c * β * (k - l) + β * (c * (l + 1)) := by gcongr
          _ = c * β * (k + 1) := by rw [show k + 1 = (k - l) + (l + 1) by omega]; ring
          _ ≤ c * β * (k + 1) + β := Nat.le_add_right _ _
      · simp only [Gseq, Polynomial.coeff_add, Polynomial.coeff_monomial_apply,
          ite_eq_right (Ne.symm hs), add_zero]; exact ih i s
  let F (k : ℕ) (i : gB) : MvPolynomial gA O := (Gseq k i).coeff k
  have hF_deg (i : gB) (k : ℕ) : (F k i).totalDegree ≤ (c * β + β) * (k + 1) :=
    (hG_deg k i k).trans (by nlinarith)
  have hu_ex (i : gB) : ∃ z ∈ weakCompletion π A, ∀ k, AdicCompletion.evalₐ _ k z =
      Ideal.Quotient.mk _ (∑ s ∈ range k, algebraMap O A π ^ s * aeval x (F s i)) := by
    obtain ⟨z, hz_mem, hz_ev⟩ := exists_mem_weakCompletionSet_of_degree_le π x (F · i) (hF_deg i)
    rw [← coe_weakCompletion π x hx, SetLike.mem_coe] at hz_mem; exact ⟨z, hz_mem, hz_ev⟩
  choose u_val hu_mem hu_eval using hu_ex
  let u (i : gB) : weakCompletion π A := ⟨u_val i, hu_mem i⟩
  have hG_eq_sum (n : ℕ) (i : gB) :
      Gseq n i = ∑ s ∈ range (n + 1), Polynomial.monomial s (F s i) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun s ↦ ?_); rw [coeff_sum_range_monomial]
    split_ifs with hs; · exact hG_le hs i s le_rfl
    · exact hG_gt n i s (by omega)
  have hΦu_eval (n : ℕ) : ∀ i : gB, eval π n (Φ (u i)) = eval π n (of π B (y i)) := by
    induction n with
    | zero =>
      intro i; obtain ⟨b₁, hb₁⟩ := Ideal.Quotient.mk_surjective (eval π 0 (Φ (u i)))
      obtain ⟨b₂, hb₂⟩ := Ideal.Quotient.mk_surjective (eval π 0 (of π B (y i)))
      rw [← hb₁, ← hb₂]; apply Ideal.Quotient.eq.mpr; rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      intro i; let IB : Ideal B := Ideal.span {algebraMap O B π}
      let ϖ : B ⧸ IB ^ (n + 1) := Ideal.Quotient.mk (IB ^ (n + 1)) (algebraMap O B π)
      have hϖ : ϖ ^ (n + 1) = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (Ideal.subset_span rfl) (n + 1)
      let ubar (j : gB) : B ⧸ IB ^ (n + 1) := eval π (n + 1) (Φ (u j))
      let ybar (j : gB) : B ⧸ IB ^ (n + 1) := eval π (n + 1) (of π B (y j))
      have hmul_ϖ_eq (P : MvPolynomial gB O) :
          ϖ * MvPolynomial.aeval ubar P = ϖ * MvPolynomial.aeval ybar P := by
        let facAlg : (B ⧸ IB ^ (n + 1)) →ₐ[O] B ⧸ IB ^ n :=
          Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right (Nat.le_succ n))
        have hker : facAlg (MvPolynomial.aeval ubar P - MvPolynomial.aeval ybar P) = 0 := by
          rw [map_sub, sub_eq_zero]
          change (facAlg.comp (MvPolynomial.aeval ubar)) P =
            (facAlg.comp (MvPolynomial.aeval ybar)) P
          congr 1; ext j
          simp only [AlgHom.comp_apply, aeval_X, facAlg, ubar, ybar, Ideal.Quotient.factorₐ_apply]
          rw [eval_eq, eval_eq, AdicCompletion.factor_evalₐ (Nat.le_succ n),
            AdicCompletion.factor_evalₐ (Nat.le_succ n), ← eval_eq, ← eval_eq]; exact ih j
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
          (MvPolynomial.aeval ubar P - MvPolynomial.aeval ybar P)
        have hb_mem : b ∈ IB ^ n := Ideal.Quotient.eq_zero_iff_mem.mp <| by
          rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ n)) b,
            ← Ideal.Quotient.factorₐ_apply O, hb]; exact hker
        have hprod : ϖ * (MvPolynomial.aeval ubar P - MvPolynomial.aeval ybar P) = 0 := by
          rw [← hb, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_succ']
          exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hb_mem
        rwa [mul_sub, sub_eq_zero] at hprod
      let evΦ : MvPolynomial gA O →ₐ[O] B ⧸ IB ^ (n + 1) :=
        (eval π (n + 1)).comp (Φ.comp ((of π A).comp (MvPolynomial.aeval x)))
      have hubar_sum (j : gB) : ubar j = ∑ s ∈ range (n + 1), ϖ ^ s * evΦ (F s j) := by
        have hdiff : u j - of π A (∑ s ∈ range (n + 1), algebraMap O A π ^ s * aeval x (F s j)) ∈
            Ideal.span {algebraMap O (weakCompletion π A) π} ^ (n + 1) := by
          rw [← ker_eval, RingHom.mem_ker, map_sub, eval_of, eval_eq, hu_eval j (n + 1), sub_self]
        have hev_eq : ubar j = eval π (n + 1)
            (Φ (of π A (∑ s ∈ range (n + 1), algebraMap O A π ^ s * aeval x (F s j)))) := by
          rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_eval, ← map_sub]
          exact map_span_pow_le π Φ (n + 1) hdiff
        rw [hev_eq]; simp only [map_sum, map_mul, map_pow, AlgHom.commutes]; rfl
      have hG_eval (j : gB) : evalMvPolyAlgHom evΦ ϖ (Gseq n j) = ubar j := by
        rw [hG_eq_sum n j, map_sum, hubar_sum j]
        exact Finset.sum_congr rfl fun s _ ↦ evalMvPolyAlgHom_monomial evΦ ϖ s (F s j)
      let Hi : Polynomial (MvPolynomial gA O) :=
        ∑ l ∈ range n, Polynomial.X ^ l * MvPolynomial.aeval (Gseq n) (Q i l)
      have hHi_coeff (k : ℕ) (hk : k < n) : Hi.coeff k = F (k + 1) i := by
        have hFk1 : F (k + 1) i =
            ∑ l ∈ range (k + 1), (MvPolynomial.aeval (Gseq k) (Q i l)).coeff (k - l) := by
          simp only [F, Gseq, Polynomial.coeff_add, Polynomial.coeff_monomial_apply, ↓reduceIte]
          rw [hG_gt k i (k + 1) (Nat.lt_succ_self k), zero_add]
        rw [hFk1]; dsimp only [Hi]; rw [coeff_sum_range_X_pow_mul _ hk]
        exact Finset.sum_congr rfl fun l _ ↦ coeff_aeval_eq_of_le
          (fun j s hs ↦ hG_le (Nat.le_of_lt hk) j s (hs.trans (Nat.sub_le k l))) (Q i l) le_rfl
      have htail_eq : ∑ k ∈ range n, ϖ ^ (k + 1) * evΦ (F (k + 1) i) =
          ∑ l ∈ range n, ϖ ^ (l + 1) * MvPolynomial.aeval ubar (Q i l) := by
        have hmul_Hi : ϖ * evalMvPolyAlgHom evΦ ϖ Hi =
            ∑ k ∈ range n, ϖ ^ (k + 1) * evΦ (Hi.coeff k) := by
          rw [evalMvPolyAlgHom_eq_sum_range_of_pow_eq_zero evΦ hϖ Hi, Finset.mul_sum,
            Finset.sum_range_succ]
          simp_rw [← mul_assoc, ← pow_succ']; rw [hϖ, zero_mul, add_zero]
        calc ∑ k ∈ range n, ϖ ^ (k + 1) * evΦ (F (k + 1) i)
            = ∑ k ∈ range n, ϖ ^ (k + 1) * evΦ (Hi.coeff k) :=
              Finset.sum_congr rfl fun k hk ↦ by rw [hHi_coeff k (mem_range.mp hk)]
          _ = ϖ * evalMvPolyAlgHom evΦ ϖ Hi := hmul_Hi.symm
          _ = ∑ l ∈ range n, ϖ ^ (l + 1) * MvPolynomial.aeval ubar (Q i l) := by
              simp only [Hi, map_sum, Finset.mul_sum, map_mul, map_pow, evalMvPolyAlgHom_X,
                evalMvPolyAlgHom_aeval, hG_eval, ← mul_assoc, ← pow_succ']
      have hw_term : ϖ * eval π (n + 1) (w i) =
          ∑ l ∈ range n, ϖ ^ (l + 1) * MvPolynomial.aeval ubar (Q i l) := by
        rw [eval_eq, hQeval i (n + 1), map_sum, Finset.mul_sum, Finset.sum_range_succ]
        simp_rw [map_mul, map_pow]
        have hybar_aeval (l : ℕ) :
            Ideal.Quotient.mk (IB ^ (n + 1)) (aeval y (Q i l)) =
              MvPolynomial.aeval ybar (Q i l) := by
          have h_eq : (Ideal.Quotient.mkₐ O (IB ^ (n + 1))).comp (MvPolynomial.aeval y) =
              MvPolynomial.aeval ybar := MvPolynomial.algHom_ext fun j ↦ by
            rw [AlgHom.comp_apply, aeval_X, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
            exact (eval_of π (n + 1) (y j)).symm
          exact AlgHom.congr_fun h_eq (Q i l)
        have hlast : ϖ * (Ideal.Quotient.mk (IB ^ (n + 1)) (algebraMap O B π) ^ n *
            Ideal.Quotient.mk (IB ^ (n + 1)) (aeval y (Q i n))) = 0 := by
          change ϖ * (ϖ ^ n * _) = 0; rw [← mul_assoc, ← pow_succ', hϖ, zero_mul]
        rw [hlast, add_zero]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hybar_aeval l]; change ϖ * (ϖ ^ l * MvPolynomial.aeval ybar (Q i l)) = _
        rw [mul_left_comm, ← hmul_ϖ_eq (Q i l), ← mul_assoc, ← pow_succ]
      have hybar_eq : ybar i = evΦ (A₀ i) + ϖ * eval π (n + 1) (w i) := by
        dsimp only [ybar]; rw [hw_eq i, map_add, map_mul, eval_algebraMap]; rfl
      calc eval π (n + 1) (Φ (u i))
          = (∑ k ∈ range n, ϖ ^ (k + 1) * evΦ (F (k + 1) i)) + ϖ ^ 0 * evΦ (F 0 i) :=
            (hubar_sum i).trans (Finset.sum_range_succ' _ n)
        _ = evΦ (A₀ i) + ϖ * eval π (n + 1) (w i) := by
            rw [pow_zero, one_mul, show F 0 i = A₀ i by simp [F, Gseq], htail_eq, ← hw_term]
            exact add_comm _ _
        _ = eval π (n + 1) (of π B (y i)) := hybar_eq.symm
  have hΦu (i : gB) : Φ (u i) = of π B (y i) :=
    Subtype.ext (AdicCompletion.ext_evalₐ fun n ↦ by rw [← eval_eq, ← eval_eq]; exact hΦu_eval n i)
  have hcomp : Φ.comp (lift π (MvPolynomial.aeval u)) = map π (MvPolynomial.aeval y) := by
    refine algHom_ext π fun p ↦ ?_; simp only [AlgHom.comp_apply, lift_of, map_of]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [hΦu i] :
      Φ.comp (MvPolynomial.aeval u) = (of π B).comp (MvPolynomial.aeval y)) p
  exact Function.Surjective.of_comp (g := lift π (MvPolynomial.aeval u)) <| by
    change Function.Surjective (Φ.comp (lift π (MvPolynomial.aeval u)))
    rw [hcomp]; exact map_aeval_surjective π y hy

/-- Variant of `surjective_of_quotientMap_surjective` via `Ideal.quotientMap` on `A† ⧸ (π)`. -/
theorem surjective_of_quotient_surjective {Φ : weakCompletion π A →ₐ[O] weakCompletion π B}
    (hsurj : Function.Surjective
      (Ideal.quotientMap (I := Ideal.span {algebraMap O (weakCompletion π A) π})
        (Ideal.span {algebraMap O (weakCompletion π B) π}) Φ.toRingHom
        (by simp [← Ideal.map_le_iff_le_comap, Ideal.map_span]))) : Function.Surjective Φ :=
  surjective_of_quotientMap_surjective π <|
    (quotientEquiv π (S := B)).surjective.comp
      (hsurj.comp (quotientEquiv π (S := A)).symm.surjective)

/-- **Monsky–Washnitzer injectivity criterion**: if `quotientMap π Φ` is injective and `π` is left
regular on `weakCompletion π B`, then `Φ` is injective. -/
theorem injective_of_quotientMap_injective {Φ : weakCompletion π A →ₐ[O] weakCompletion π B}
    (hinj : Function.Injective (quotientMap π Φ))
    (hreg : IsLeftRegular (algebraMap O (weakCompletion π B) π)) : Function.Injective Φ := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  have hstep {z : weakCompletion π A} (hz : Φ z = 0) :
      ∃ w : weakCompletion π A, z = algebraMap O (weakCompletion π A) π * w ∧ Φ w = 0 := by
    obtain ⟨a, ha⟩ := exists_sub_mem_span_pow π z 1; rw [pow_one] at ha
    have hΦa : evalOne π (Φ (of π A a)) = 0 := by
      have hmem := span_le_comap_algHom π Φ ha
      rwa [Ideal.mem_comap, map_sub, hz, zero_sub, neg_mem_iff, ← ker_evalOne,
        RingHom.mem_ker] at hmem
    have hmk0 : Ideal.Quotient.mk (Ideal.span {algebraMap O A π}) a = 0 :=
      hinj (by rw [quotientMap_mk, hΦa, map_zero])
    have hofa : of π A a ∈ Ideal.span {algebraMap O (weakCompletion π A) π} := by
      have hmap : (Ideal.span {algebraMap O A π}).map (of π A).toRingHom =
          Ideal.span {algebraMap O (weakCompletion π A) π} := by simp [Ideal.map_span]
      rw [← hmap]; exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp
      (by simpa only [sub_add_cancel] using Ideal.add_mem _ ha hofa)
    exact ⟨w, rfl, hreg (by dsimp only; rw [mul_zero, ← Φ.commutes, ← map_mul, hz])⟩
  have hpow (n : ℕ) : ∀ z : weakCompletion π A, Φ z = 0 →
      z ∈ Ideal.span {algebraMap O (weakCompletion π A) π} ^ n := by
    induction n with
    | zero => intro _ _; simp [pow_zero]
    | succ n ih =>
      intro z hz; obtain ⟨w, rfl, hw⟩ := hstep hz
      rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (ih w hw)
  intro z hz
  refine IsHausdorff.haus' (I := Ideal.span {algebraMap O (weakCompletion π A) π}) z fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact hpow n z (RingHom.mem_ker.mp hz)

/-- **Monsky–Washnitzer isomorphism criterion**: if `quotientMap π Φ` is bijective and `B†` has no
`π`-torsion, then `Φ` is bijective. -/
theorem bijective_of_quotientMap_bijective {Φ : weakCompletion π A →ₐ[O] weakCompletion π B}
    (hbij : Function.Bijective (quotientMap π Φ))
    (hreg : IsLeftRegular (algebraMap O (weakCompletion π B) π)) : Function.Bijective Φ :=
  ⟨injective_of_quotientMap_injective π hbij.1 hreg, surjective_of_quotientMap_surjective π hbij.2⟩

/-- Variant of `bijective_of_quotientMap_bijective` via `Ideal.quotientMap` on `A† ⧸ (π)`. -/
theorem bijective_of_quotient_bijective {Φ : weakCompletion π A →ₐ[O] weakCompletion π B}
    (hbij : Function.Bijective
      (Ideal.quotientMap (I := Ideal.span {algebraMap O (weakCompletion π A) π})
        (Ideal.span {algebraMap O (weakCompletion π B) π}) Φ.toRingHom
        (by simp [← Ideal.map_le_iff_le_comap, Ideal.map_span])))
    (hreg : IsLeftRegular (algebraMap O (weakCompletion π B) π)) : Function.Bijective Φ :=
  bijective_of_quotientMap_bijective π
    ((quotientEquiv π (S := B)).bijective.comp
      (hbij.comp (quotientEquiv π (S := A)).symm.bijective)) hreg

/-- Upgrade `Φ : A† →ₐ[O] B†` with bijective modulo-`π` reduction over a `π`-torsion-free target to
an `O`-algebra isomorphism. -/
noncomputable def algEquivOfQuotientMapBijective (Φ : weakCompletion π A →ₐ[O] weakCompletion π B)
    (hbij : Function.Bijective (quotientMap π Φ))
    (hreg : IsLeftRegular (algebraMap O (weakCompletion π B) π)) :
    weakCompletion π A ≃ₐ[O] weakCompletion π B :=
  AlgEquiv.ofBijective Φ (bijective_of_quotientMap_bijective π hbij hreg)

/-- Defining equation for `TauCeti.Dagger.weakCompletion.algEquivOfQuotientMapBijective`. -/
theorem algEquivOfQuotientMapBijective_def (Φ : weakCompletion π A →ₐ[O] weakCompletion π B)
    (hbij : Function.Bijective (quotientMap π Φ))
    (hreg : IsLeftRegular (algebraMap O (weakCompletion π B) π)) :
    algEquivOfQuotientMapBijective π Φ hbij hreg =
      AlgEquiv.ofBijective Φ (bijective_of_quotientMap_bijective π hbij hreg) := by rfl

@[simp, grind =]
theorem algEquivOfQuotientMapBijective_apply (Φ : weakCompletion π A →ₐ[O] weakCompletion π B)
    (hbij : Function.Bijective (quotientMap π Φ))
    (hreg : IsLeftRegular (algebraMap O (weakCompletion π B) π)) (z : weakCompletion π A) :
    algEquivOfQuotientMapBijective π Φ hbij hreg z = Φ z := by rfl

@[simp, grind =]
theorem toAlgHom_algEquivOfQuotientMapBijective (Φ : weakCompletion π A →ₐ[O] weakCompletion π B)
    (hbij : Function.Bijective (quotientMap π Φ))
    (hreg : IsLeftRegular (algebraMap O (weakCompletion π B) π)) :
    (algEquivOfQuotientMapBijective π Φ hbij hreg).toAlgHom = Φ := by rfl

end QuotientMap

end QuotientCriterion

end weakCompletion

end TauCeti.Dagger
