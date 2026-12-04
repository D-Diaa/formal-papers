module

public import PaperLib.RingTheory.CyclicCohomology.BarTransferHPL
public import PaperLib.RingTheory.CyclicCohomology.FiniteJacobianHPL
public import PaperLib.RingTheory.CyclicCohomology.PolyBarComplex
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import TauCeti.GroupTheory.Perm.Basic

/-!
# Bar–Koszul Special Contraction and Re-Export Bridge

This module constructs the explicit polynomial Bar–Koszul `LinearSpecialContraction` over any
commutative `ℚ`-algebra `R`, together with its unconditional base change along any
`MvPolynomial (Fin n) R`-algebra `S`, and re-exports the normalized bar complex
(`PolyBarComplex`), the transferred BV/periodic differential and horizontal connection bridge
(`BarTransferHPL`), and the finite-Jacobian downward-splitting / `u`-adic HPL bridge
(`FiniteJacobianHPL`).

## Main declarations

* `TauCeti.PolyKoszulModule`, `TauCeti.polyKoszulFunctional`, `TauCeti.polyKoszulDiff`,
  `TauCeti.polyKoszulDiff_comp_polyKoszulDiff`.
* `TauCeti.polyBarIncl`, `TauCeti.polyBarIncl_basis`, `TauCeti.polyBarDiff_comp_polyBarIncl`.
* `TauCeti.polyMonomialGrad`, `TauCeti.barSuffixDeg`, `TauCeti.barSimplexWeight`,
  `TauCeti.polyBarProj`, `TauCeti.polyBarProj_basis`, `TauCeti.polyBarProj_comp_polyBarDiff`,
  `TauCeti.polyBarProj_comp_polyBarIncl`.
* `TauCeti.polyBarHomotopyWord`, `TauCeti.polyBarHomotopyRaw`,
  `TauCeti.polyBarDiff_comp_polyBarHomotopyRaw_add`.
* `TauCeti.polyBarKoszulContraction`, `TauCeti.polyBarKoszulContraction_incl`,
  `TauCeti.polyBarKoszulContraction_proj`, `TauCeti.polyBarKoszulContractionBaseChange`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators TensorProduct

namespace TauCeti

section PolyBarKoszul

/-- The Koszul complex module `ExteriorAlgebra A (Fin n → A)` for `A = MvPolynomial (Fin n) R`. -/
abbrev PolyKoszulModule (R : Type*) [CommRing R] (n : ℕ) :=
  ExteriorAlgebra (MvPolynomial (Fin n) R) (Fin n → MvPolynomial (Fin n) R)

/-- The radial Koszul functional `∑ i, p_i • e_i* : (Fin n → A) →ₗ[A] A`. -/
def polyKoszulFunctional (R : Type*) [CommRing R] (n : ℕ) :
    Module.Dual (MvPolynomial (Fin n) R) (Fin n → MvPolynomial (Fin n) R) :=
  ∑ i : Fin n,
    (MvPolynomial.X i : MvPolynomial (Fin n) R) •
      LinearMap.proj (R := MvPolynomial (Fin n) R) (φ := fun _ : Fin n ↦ MvPolynomial (Fin n) R) i

@[simp]
theorem polyKoszulFunctional_apply (R : Type*) [CommRing R] {n : ℕ}
    (v : Fin n → MvPolynomial (Fin n) R) :
    polyKoszulFunctional R n v = ∑ i : Fin n, MvPolynomial.X i * v i := by
  simp [polyKoszulFunctional]

/-- The Koszul differential `d_L = ∑ i, p_i ∂_{η_i}` on `PolyKoszulModule R n`. -/
def polyKoszulDiff (R : Type*) [CommRing R] (n : ℕ) :
    Module.End (MvPolynomial (Fin n) R) (PolyKoszulModule R n) :=
  CliffordAlgebra.contractLeft (Q := 0) (polyKoszulFunctional R n)

/-- The Koszul differential squares to zero: `d_L ∘ d_L = 0`. -/
@[simp]
theorem polyKoszulDiff_comp_polyKoszulDiff (R : Type*) [CommRing R] (n : ℕ) :
    polyKoszulDiff R n ∘ₗ polyKoszulDiff R n = 0 :=
  LinearMap.ext fun x ↦ CliffordAlgebra.contractLeft_contractLeft (polyKoszulFunctional R n) x

/-- Antisymmetrization chain map `I : L → C` sending `η_{i₁} ∧ ⋯ ∧ η_{iⱼ}` to
`∑_{σ ∈ S_j} sgn(σ) [p_{i_{σ(1)}} | ⋯ | p_{i_{σ(j)}}]`. -/
def polyBarIncl (R : Type*) [CommRing R] (n : ℕ) :
    PolyKoszulModule R n →ₗ[MvPolynomial (Fin n) R] PolyBarModule R n :=
  (Pi.basisFun (MvPolynomial (Fin n) R) (Fin n)).ExteriorAlgebra.constr
    (MvPolynomial (Fin n) R) fun s : Finset (Fin n) ↦
      ∑ σ : Equiv.Perm (Fin s.card),
        Equiv.Perm.sign σ •
          polyBarBasis R (fun k : Fin s.card ↦ NonzeroExp.single (s.orderEmbOfFin rfl (σ k)))

theorem polyBarIncl_basis (R : Type*) [CommRing R] {n : ℕ} (s : Finset (Fin n)) :
    polyBarIncl R n ((Pi.basisFun (MvPolynomial (Fin n) R) (Fin n)).ExteriorAlgebra s) =
      ∑ σ : Equiv.Perm (Fin s.card),
        Equiv.Perm.sign σ •
          polyBarBasis R (fun k : Fin s.card ↦ NonzeroExp.single (s.orderEmbOfFin rfl (σ k))) := by
  simp [polyBarIncl]

private theorem polyBarIncl_basis_ofCard (R : Type*) [CommRing R] {n j : ℕ}
    (s : Finset (Fin n)) (hs : s.card = j) :
    polyBarIncl R n ((Pi.basisFun (MvPolynomial (Fin n) R) (Fin n)).ExteriorAlgebra s) =
      ∑ σ : Equiv.Perm (Fin j),
        Equiv.Perm.sign σ •
          polyBarBasis R (fun k : Fin j ↦ NonzeroExp.single (s.orderEmbOfFin hs (σ k))) := by
  subst hs
  exact polyBarIncl_basis R s

/-- The antisymmetrization map `I` is a chain map: `b ∘ I = I ∘ d_L`. -/
theorem polyBarDiff_comp_polyBarIncl (R : Type*) [CommRing R] (n : ℕ) :
    polyBarDiff R n ∘ₗ polyBarIncl R n = polyBarIncl R n ∘ₗ polyKoszulDiff R n := by
  let A := MvPolynomial (Fin n) R
  let b := Pi.basisFun A (Fin n)
  apply b.ExteriorAlgebra.ext
  intro s
  simp only [LinearMap.comp_apply]
  rcases Nat.eq_zero_or_pos s.card with hs0 | hspos
  · have hse : s = ∅ := Finset.card_eq_zero.mp hs0
    subst hse
    rw [polyBarIncl_basis_ofCard R ∅ Finset.card_empty, polyKoszulDiff]
    rw [Fintype.sum_unique, show (default : Equiv.Perm (Fin 0)) = 1 from Subsingleton.elim _ _,
      Equiv.Perm.sign_one, one_smul, polyBarBasis_def, polyBarDiff_single_zero]
    have h0 : b.ExteriorAlgebra (∅ : Finset (Fin n)) = 1 := by
      rw [b.exteriorAlgebra_eq_prod_map_sort]; simp
    rw [h0, show (1 : PolyKoszulModule R n) = algebraMap A _ 1 from (map_one _).symm,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hspos)
    rw [polyBarIncl_basis_ofCard R s hk, map_sum]
    simp_rw [map_zsmul_unit, polyBarDiff_basis_succ, smul_add, Finset.sum_add_distrib]
    have hinterior :
        ∑ σ : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign σ •
          ∑ l : Fin k, (-1 : ℤ) ^ (l.1 + 1) •
            polyBarBasis R
              (barWordMerge l (fun m ↦ NonzeroExp.single (s.orderEmbOfFin hk (σ m)))) = 0 := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap l.castSucc l.succ
      have hτne : l.castSucc ≠ l.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
      have hτsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hτne
      have hmerge_τ (σ : Equiv.Perm (Fin (k + 1))) :
          barWordMerge l (fun m ↦ NonzeroExp.single (s.orderEmbOfFin hk ((σ * τ) m))) =
            barWordMerge l (fun m ↦ NonzeroExp.single (s.orderEmbOfFin hk (σ m))) := by
        ext m i
        simp only [barWordMerge_apply, Equiv.Perm.coe_mul, Function.comp_apply]
        split_ifs with h1 h2
        · have hm1 : (⟨m.1, by omega⟩ : Fin (k + 1)) ≠ l.castSucc := Fin.ne_of_lt h1
          have hm2 : (⟨m.1, by omega⟩ : Fin (k + 1)) ≠ l.succ := by
            intro heq; simp [Fin.ext_iff] at heq; omega
          simp [τ, Equiv.swap_apply_of_ne_of_ne hm1 hm2]
        · simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, NonzeroExp.add_val,
            NonzeroExp.single_val, Finsupp.coe_add, Pi.add_apply]
          exact add_comm _ _
        · have hm1 : m.succ ≠ l.castSucc := by
            intro heq; simp [Fin.ext_iff] at heq; omega
          have hm2 : m.succ ≠ l.succ := by
            intro heq; simp [Fin.ext_iff] at heq; omega
          simp [τ, Equiv.swap_apply_of_ne_of_ne hm1 hm2]
      let E₁ : Finset (Equiv.Perm (Fin (k + 1))) :=
        Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ = 1
      let E₂ : Finset (Equiv.Perm (Fin (k + 1))) :=
        Finset.univ.filter fun σ ↦ Equiv.Perm.sign σ = -1
      have hpart : (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))) = E₁ ∪ E₂ := by
        ext σ; simp [E₁, E₂, Int.units_eq_one_or]
      have hdisj : Disjoint E₁ E₂ :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by rw [h1] at h2; exact absurd h2 (by decide)
      rw [hpart, Finset.sum_union hdisj]
      have hbij :
          ∑ σ ∈ E₂, Equiv.Perm.sign σ • ((-1 : ℤ) ^ (l.1 + 1) •
            polyBarBasis R
              (barWordMerge l (fun m ↦ NonzeroExp.single (s.orderEmbOfFin hk (σ m))))) =
          ∑ σ ∈ E₁, -(Equiv.Perm.sign σ • ((-1 : ℤ) ^ (l.1 + 1) •
            polyBarBasis R
              (barWordMerge l (fun m ↦ NonzeroExp.single (s.orderEmbOfFin hk (σ m)))))) := by
        refine Finset.sum_bij (fun σ _ ↦ σ * τ) ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rw [map_mul, hσ, hτsign]; decide
        · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
        · intro σ hσ
          refine ⟨σ * τ, ?_, by simp [τ, mul_assoc]⟩
          simp only [E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          rw [map_mul, hσ, hτsign]; decide
        · intro σ _
          rw [hmerge_τ, map_mul, hτsign, mul_neg_one, Units.neg_smul, neg_neg]
      rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
    rw [hinterior, add_zero]
    have hdL : polyKoszulDiff R n (b.ExteriorAlgebra s) =
        ∑ r : Fin (k + 1),
          (MvPolynomial.X (s.orderEmbOfFin hk r) * ((-1 : A) ^ r.1)) •
            b.ExteriorAlgebra (s.erase (s.orderEmbOfFin hk r)) := by
      have hfun : polyKoszulFunctional R n =
          ∑ i : Fin n, (MvPolynomial.X i : A) • b.coord i := by
        apply LinearMap.ext; intro v; simp [polyKoszulFunctional, b]
      rw [polyKoszulDiff, hfun, map_sum, LinearMap.sum_apply]
      simp_rw [map_smul, LinearMap.smul_apply, TauCeti.ExteriorAlgebra.contractLeft_coord_basis,
        smul_ite, smul_zero]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∈ s) = s := by ext i; simp
      rw [hfilt]
      refine (Finset.sum_bij (fun (r : Fin (k + 1)) _ ↦ s.orderEmbOfFin hk r)
        (fun r _ ↦ Finset.orderEmbOfFin_mem s hk r)
        (fun r₁ _ r₂ _ h ↦ (s.orderEmbOfFin hk).injective h)
        (fun x hx ↦ ⟨(s.orderIsoOfFin hk).symm ⟨x, hx⟩, Finset.mem_univ _,
          congrArg Subtype.val ((s.orderIsoOfFin hk).apply_symm_apply ⟨x, hx⟩)⟩)
        fun r _ ↦ ?_).symm
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
      have hlt : (s.filter fun j ↦ j < s.orderEmbOfFin hk r).card = r.1 := by
        have himg : Finset.image (s.orderEmbOfFin hk) (Finset.Iio r) =
            s.filter fun j ↦ j < s.orderEmbOfFin hk r := by
          ext x; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨Finset.orderEmbOfFin_mem s hk j, (s.orderEmbOfFin hk).strictMono hj⟩
          · rintro ⟨hxs, hxr⟩
            let j : Fin (k + 1) := (s.orderIsoOfFin hk).symm ⟨x, hxs⟩
            have hjx : s.orderEmbOfFin hk j = x :=
              congrArg Subtype.val ((s.orderIsoOfFin hk).apply_symm_apply ⟨x, hxs⟩)
            exact ⟨j, (s.orderEmbOfFin hk).lt_iff_lt.mp (by rw [hjx]; exact hxr), hjx⟩
        rw [← himg, Finset.card_image_of_injective _ (s.orderEmbOfFin hk).injective,
          Fin.card_Iio]
      rw [hlt, mul_comm, mul_smul]
      have hz : ((-1 : ℤˣ) ^ r.1) • b.ExteriorAlgebra (s.erase (s.orderEmbOfFin hk r)) =
          ((-1 : A) ^ r.1) • b.ExteriorAlgebra (s.erase (s.orderEmbOfFin hk r)) := by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul A, Units.val_pow_eq_pow_val,
          Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [hz, smul_comm]
    rw [hdL, map_sum]
    simp_rw [map_smul]
    have hlaplace := TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth
      (g := fun v : Fin (k + 1) → Fin n ↦
        MvPolynomial.monomial (NonzeroExp.single (v 0)).1 (1 : R) •
          polyBarBasis R (Fin.tail fun m : Fin (k + 1) ↦ NonzeroExp.single (v m)))
      (w := fun m : Fin (k + 1) ↦ s.orderEmbOfFin hk m)
    refine hlaplace.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hcard : (s.erase (s.orderEmbOfFin hk r)).card = k := by
      have := Finset.card_erase_add_one (Finset.orderEmbOfFin_mem s hk r)
      omega
    rw [polyBarIncl_basis_ofCard R (s.erase (s.orderEmbOfFin hk r)) hcard,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hrem : ∀ m : Fin k,
        r.removeNth (fun j : Fin (k + 1) ↦ s.orderEmbOfFin hk j) (τ m) =
          (s.erase (s.orderEmbOfFin hk r)).orderEmbOfFin hcard (τ m) := by
      intro m
      have h1 := Finset.orderEmbOfFin_unique (s := s.erase (s.orderEmbOfFin hk r)) hcard
        (f := r.succAboveOrderEmb.trans (s.orderEmbOfFin hk))
        (fun j ↦ Finset.mem_erase.mpr ⟨(s.orderEmbOfFin hk).injective.ne (r.succAbove_ne j),
          Finset.orderEmbOfFin_mem s hk _⟩)
        ((s.orderEmbOfFin hk).strictMono.comp r.succAboveOrderEmb.strictMono)
      exact congrFun h1 (τ m)
    have hfun_tail :
        (Fin.tail fun m : Fin (k + 1) ↦
          NonzeroExp.single (Fin.cons (α := fun _ ↦ Fin n) (s.orderEmbOfFin hk r)
            ((r.removeNth fun j : Fin (k + 1) ↦ s.orderEmbOfFin hk j) ∘ τ) m)) =
        fun m : Fin k ↦
          NonzeroExp.single ((s.erase (s.orderEmbOfFin hk r)).orderEmbOfFin hcard (τ m)) := by
      ext m i
      simp only [Fin.tail, Fin.cons_succ, Function.comp_apply, hrem m]
    have hmon : MvPolynomial.monomial (NonzeroExp.single (s.orderEmbOfFin hk r)).1 (1 : R) =
        MvPolynomial.X (s.orderEmbOfFin hk r) := by
      simp [NonzeroExp.single_val, MvPolynomial.X]
    simp only [Fin.cons_zero, hmon, hfun_tail]
    rw [mul_smul, smul_comm (MvPolynomial.X (s.orderEmbOfFin hk r))]
    rw [← Int.cast_smul_eq_zsmul A, Int.cast_pow, Int.cast_neg, Int.cast_one,
      smul_comm (Equiv.Perm.sign τ)]

/-- Gradient 1-form `d(p^d) = (∂_{p_i}(p^d))_i` of a nonzero monomial exponent `d`. -/
def polyMonomialGrad (R : Type*) [CommRing R] {n : ℕ} (d : NonzeroExp n) :
    Fin n → MvPolynomial (Fin n) R :=
  fun i ↦ MvPolynomial.pderiv i (MvPolynomial.monomial d.1 (1 : R))

private theorem polyKoszulFunctional_polyMonomialGrad (R : Type*) [CommRing R] {n : ℕ}
    (d : NonzeroExp n) :
    polyKoszulFunctional R n (polyMonomialGrad R d) =
      (d.totalDeg : MvPolynomial (Fin n) R) * MvPolynomial.monomial d.1 (1 : R) := by
  rw [polyKoszulFunctional_apply, NonzeroExp.totalDeg_def, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyMonomialGrad, MvPolynomial.pderiv_monomial]
  by_cases hi : d.1 i = 0
  · simp [hi]
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      show Finsupp.single i 1 + (d.1 - Finsupp.single i 1) = d.1 from by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [hj]]
    rw [one_mul, show MvPolynomial.monomial d.1 ((d.1 i : ℕ) : R) =
        MvPolynomial.C ((d.1 i : ℕ) : R) * MvPolynomial.monomial d.1 (1 : R) by
      rw [MvPolynomial.C_mul_monomial, mul_one], map_natCast]

private theorem polyMonomialGrad_add (R : Type*) [CommRing R] {n : ℕ} (d₁ d₂ : NonzeroExp n) :
    polyMonomialGrad R (d₁.add d₂) =
      MvPolynomial.monomial d₁.1 (1 : R) • polyMonomialGrad R d₂ +
        MvPolynomial.monomial d₂.1 (1 : R) • polyMonomialGrad R d₁ := by
  ext i
  simp only [polyMonomialGrad, NonzeroExp.add_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : MvPolynomial.monomial (d₁.1 + d₂.1) (1 : R) =
      MvPolynomial.monomial d₁.1 (1 : R) * MvPolynomial.monomial d₂.1 (1 : R) := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]

private theorem polyMonomialGrad_single (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    polyMonomialGrad R (NonzeroExp.single i) =
      Pi.basisFun (MvPolynomial (Fin n) R) (Fin n) i := by
  ext j
  have hX : (MvPolynomial.monomial (NonzeroExp.single i).1 (1 : R)) = MvPolynomial.X i := rfl
  simp only [polyMonomialGrad, hX, MvPolynomial.pderiv_X, Pi.basisFun_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Suffix sum of total degrees `D_r(w) = ∑_{k ≥ r} |w_k|` of a bar word `w`. -/
def barSuffixDeg {n j : ℕ} (w : Fin j → NonzeroExp n) (r : Fin j) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ r ≤ k), (w k).totalDeg

theorem barSuffixDeg_pos {n j : ℕ} (w : Fin j → NonzeroExp n) (r : Fin j) :
    0 < barSuffixDeg w r := by
  have hmem : r ∈ Finset.univ.filter (fun k : Fin j ↦ r ≤ k) := by simp
  exact lt_of_lt_of_le (w r).totalDeg_pos
    (Finset.single_le_sum (f := fun k : Fin j ↦ (w k).totalDeg)
      (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Exact rational simplex-integral weight `∏_r D_r(w)⁻¹` of a monomial bar word `w`. -/
def barSimplexWeight {n j : ℕ} (w : Fin j → NonzeroExp n) : ℚ :=
  ∏ r : Fin j, ((barSuffixDeg w r : ℚ)⁻¹)

private theorem barSuffixDeg_castSucc_eq {n j : ℕ} (w : Fin (j + 1) → NonzeroExp n) (l : Fin j) :
    barSuffixDeg w l.castSucc = (w l.castSucc).totalDeg + barSuffixDeg w l.succ := by
  simp only [barSuffixDeg]
  have hunion :
      Finset.univ.filter (fun k : Fin (j + 1) ↦ l.castSucc ≤ k) =
        insert l.castSucc (Finset.univ.filter (fun k : Fin (j + 1) ↦ l.succ ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    change l.1 ≤ k.1 ↔ k.1 = l.1 ∨ l.1 + 1 ≤ k.1
    omega
  have hnotmem : l.castSucc ∉ Finset.univ.filter (fun k : Fin (j + 1) ↦ l.succ ≤ k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ¬ l.1 + 1 ≤ l.1
    omega
  rw [hunion, Finset.sum_insert hnotmem]

private theorem barSuffixDeg_last {n j : ℕ} (w : Fin (j + 1) → NonzeroExp n) :
    barSuffixDeg w (Fin.last j) = (w (Fin.last j)).totalDeg := by
  have hfilt : Finset.univ.filter (fun k : Fin (j + 1) ↦ Fin.last j ≤ k) = {Fin.last j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    change j ≤ k.1 ↔ k.1 = j
    omega
  rw [barSuffixDeg, hfilt, Finset.sum_singleton]

private theorem barSimplexWeight_tail {n j : ℕ} (w : Fin (j + 1) → NonzeroExp n) :
    barSimplexWeight (Fin.tail w) =
      barSimplexWeight w * (barSuffixDeg w 0 : ℚ) := by
  have hne : (barSuffixDeg w 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (barSuffixDeg_pos w 0).ne'
  rw [barSimplexWeight, barSimplexWeight, Fin.prod_univ_succ, mul_comm (barSuffixDeg w 0 : ℚ)⁻¹,
    mul_assoc, inv_mul_cancel₀ hne, mul_one]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 2
  simp only [barSuffixDeg]
  refine (Finset.sum_bij (fun (k : Fin j) _ ↦ k.succ) ?_ ?_ ?_ ?_)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact Fin.succ_le_succ_iff.mpr hk
  · intro k₁ _ k₂ _ h; exact Fin.succ_injective _ h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkpos : 0 < k.1 := by
      have : r.1 + 1 ≤ k.1 := hk
      omega
    refine ⟨⟨k.1 - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change r.1 ≤ k.1 - 1
    have : r.1 + 1 ≤ k.1 := hk
    omega
  · intro k _; rfl

private theorem barSimplexWeight_merge {n j : ℕ} (l : Fin j) (w : Fin (j + 1) → NonzeroExp n) :
    barSimplexWeight (barWordMerge l w) =
      barSimplexWeight w * (barSuffixDeg w l.succ : ℚ) := by
  have hne : (barSuffixDeg w l.succ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (barSuffixDeg_pos w l.succ).ne'
  have hdeg : ∀ r : Fin j,
      barSuffixDeg (barWordMerge l w) r = barSuffixDeg w (l.succ.succAbove r) := by
    intro r
    simp only [barSuffixDeg]
    by_cases hr : r.1 ≤ l.1
    · have habove : l.succ.succAbove r = r.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (show r.1 < l.1 + 1 by omega)
      rw [habove]
      have hsplit1 :
          ∑ k ∈ Finset.univ.filter (fun k : Fin (j + 1) ↦ r.castSucc ≤ k), (w k).totalDeg =
            ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ r ≤ k), (barWordMerge l w k).totalDeg := by
        have hsum_part (S : Finset (Fin (j + 1))) (h1 : l.castSucc ∈ S) (h2 : l.succ ∈ S) :
            ∑ k ∈ S, (w k).totalDeg =
              (w l.castSucc).totalDeg + (w l.succ).totalDeg +
                ∑ k ∈ (S.erase l.castSucc).erase l.succ, (w k).totalDeg := by
          have h2' : l.succ ∈ S.erase l.castSucc :=
            Finset.mem_erase.mpr ⟨Fin.castSucc_lt_succ.ne', h2⟩
          rw [← Finset.add_sum_erase S _ h1, ← Finset.add_sum_erase (S.erase l.castSucc) _ h2',
            add_assoc]
        have hmem1 : l.castSucc ∈ Finset.univ.filter (fun k : Fin (j + 1) ↦ r.castSucc ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr
        have hmem2 : l.succ ∈ Finset.univ.filter (fun k : Fin (j + 1) ↦ r.castSucc ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change r.1 ≤ l.1 + 1; omega
        have hmeml : l ∈ Finset.univ.filter (fun k : Fin j ↦ r ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hr
        rw [hsum_part _ hmem1 hmem2, ← Finset.add_sum_erase _ _ hmeml]
        have hml :
            (barWordMerge l w l).totalDeg =
              (w l.castSucc).totalDeg + (w l.succ).totalDeg := by
          rw [barWordMerge_eq rfl, NonzeroExp.totalDeg_add]
        rw [hml]
        congr 1
        refine (Finset.sum_bij (fun (k : Fin j) _ ↦ if k.1 < l.1 then k.castSucc else k.succ)
          ?_ ?_ ?_ ?_).symm
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have hne : k.1 ≠ l.1 := fun h ↦ hk.1 (Fin.ext h)
          have hrk : r.1 ≤ k.1 := hk.2
          split_ifs with hlt
          · refine ⟨Fin.ne_of_lt (show k.1 < l.1 + 1 by omega),
              Fin.ne_of_lt (show k.1 < l.1 by omega), hrk⟩
          · refine ⟨Fin.ne_of_gt (show l.1 + 1 < k.1 + 1 by omega),
              Fin.ne_of_gt (show l.1 < k.1 + 1 by omega),
              show r.1 ≤ k.1 + 1 by omega⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          split_ifs at heq with h1 h2 h2
          · exact Fin.castSucc_injective _ heq
          · have : k₁.1 = k₂.1 + 1 := congrArg Fin.val heq; omega
          · have : k₁.1 + 1 = k₂.1 := congrArg Fin.val heq; omega
          · exact Fin.succ_injective _ heq
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hne1 : k.1 ≠ l.1 + 1 := fun h ↦ hk.1 (Fin.ext h)
          have hne2 : k.1 ≠ l.1 := fun h ↦ hk.2.1 (Fin.ext h)
          have hrk : r.1 ≤ k.1 := hk.2.2
          by_cases hlt : k.1 < l.1
          · refine ⟨⟨k.1, by omega⟩, ?_, by simp only [hlt, ↓reduceIte]; exact Fin.ext rfl⟩
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ hne2 (congrArg Fin.val h), hrk⟩
          · refine ⟨⟨k.1 - 1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                show r.1 ≤ k.1 - 1 by omega⟩
            · simp only [show ¬ k.1 - 1 < l.1 by omega, ↓reduceIte]
              exact Fin.ext (by simp; omega)
        · intro k hk
          simp only [Finset.mem_erase] at hk
          split_ifs with hlt
          · simp only [barWordMerge_apply, hlt, ↓reduceIte]; rfl
          · have hne : k.1 ≠ l.1 := fun h ↦ hk.1 (Fin.ext h)
            simp [barWordMerge_apply, hlt, hne]
      exact hsplit1.symm
    · have habove : l.succ.succAbove r = r.succ :=
        Fin.succAbove_of_le_castSucc _ _ (show l.1 + 1 ≤ r.1 by omega)
      rw [habove]
      refine Finset.sum_bij (fun (k : Fin j) _ ↦ k.succ) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact Fin.succ_le_succ_iff.mpr hk
      · intro k₁ _ k₂ _ h; exact Fin.succ_injective _ h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have : r.1 + 1 ≤ k.1 := hk
        refine ⟨⟨k.1 - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change r.1 ≤ k.1 - 1; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have : r.1 ≤ k.1 := hk
        simp [barWordMerge_apply, show ¬ k.1 < l.1 by omega, show k.1 ≠ l.1 by omega]
  rw [barSimplexWeight, barSimplexWeight]
  simp_rw [hdeg]
  have hprod : ∏ r : Fin (j + 1), (barSuffixDeg w r : ℚ)⁻¹ =
      (barSuffixDeg w l.succ : ℚ)⁻¹ * ∏ r : Fin j, (barSuffixDeg w (l.succ.succAbove r) : ℚ)⁻¹ :=
    Fin.prod_univ_succAbove _ l.succ
  rw [hprod, mul_comm (barSuffixDeg w l.succ : ℚ)⁻¹, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Algebraic simplex-integral projection `Π : C → L` over any commutative `ℚ`-algebra `R`,
sending `[p^{w₀} | ⋯ | p^{w_{j-1}}]` to
`barSimplexWeight w • (d(p^{w₀}) ∧ ⋯ ∧ d(p^{w_{j-1}}))`. -/
def polyBarProj (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PolyBarModule R n →ₗ[MvPolynomial (Fin n) R] PolyKoszulModule R n :=
  Finsupp.lsum (MvPolynomial (Fin n) R) fun s : BarWord n ↦
    LinearMap.toSpanSingleton (MvPolynomial (Fin n) R) (PolyKoszulModule R n)
      ((MvPolynomial.C (algebraMap ℚ R (barSimplexWeight s.2)) : MvPolynomial (Fin n) R) •
        ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) s.1 (fun k ↦ polyMonomialGrad R (s.2 k)))

theorem polyBarProj_basis (R : Type*) [CommRing R] [Algebra ℚ R] {n j : ℕ}
    (w : Fin j → NonzeroExp n) :
    polyBarProj R n (polyBarBasis R w) =
      (MvPolynomial.C (algebraMap ℚ R (barSimplexWeight w)) : MvPolynomial (Fin n) R) •
        ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) j (fun k ↦ polyMonomialGrad R (w k)) := by
  simp [polyBarProj, polyBarBasis_def]

private theorem polyBarProj_merge_exterior (R : Type*) [CommRing R] {n j : ℕ}
    (l : Fin j) (w : Fin (j + 1) → NonzeroExp n) :
    ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) j
        (fun k ↦ polyMonomialGrad R (barWordMerge l w k)) =
      MvPolynomial.monomial (w l.castSucc).1 (1 : R) •
          ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) j
            (l.castSucc.removeNth fun k ↦ polyMonomialGrad R (w k)) +
        MvPolynomial.monomial (w l.succ).1 (1 : R) •
          ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) j
            (l.succ.removeNth fun k ↦ polyMonomialGrad R (w k)) := by
  let A := MvPolynomial (Fin n) R
  let g : Fin (j + 1) → Fin n → A := fun k ↦ polyMonomialGrad R (w k)
  have h1 : (fun k ↦ polyMonomialGrad R (barWordMerge l w k)) =
      Function.update (l.succ.removeNth g) l
        (MvPolynomial.monomial (w l.castSucc).1 (1 : R) • g l.succ +
          MvPolynomial.monomial (w l.succ).1 (1 : R) • g l.castSucc) := by
    funext k
    by_cases hk : k = l
    · subst hk
      rw [Function.update_self, barWordMerge_eq rfl]
      simpa [g] using polyMonomialGrad_add R (w k.castSucc) (w k.succ)
    · rw [Function.update_of_ne hk]
      simp only [barWordMerge_apply, Fin.removeNth_apply, Fin.succAbove]
      by_cases hlt : k.1 < l.1
      · have hcast : k.castSucc < l.succ := show k.1 < l.1 + 1 by omega
        simp only [hlt, ↓reduceIte, hcast, g]
        rfl
      · have hne : k.1 ≠ l.1 := fun h ↦ hk (Fin.ext h)
        have hncast : ¬ k.castSucc < l.succ := show ¬ k.1 < l.1 + 1 by omega
        simp only [hlt, ↓reduceIte, hne, hncast, g]
  have h2 : Function.update (l.succ.removeNth g) l (g l.succ) = l.castSucc.removeNth g := by
    funext k
    by_cases hk : k = l
    · subst hk
      rw [Function.update_self]
      simp [Fin.removeNth_apply, Fin.succAbove]
    · rw [Function.update_of_ne hk]
      simp only [Fin.removeNth_apply, Fin.succAbove]
      by_cases hlt : k.1 < l.1
      · have h1 : k.castSucc < l.succ := show k.1 < l.1 + 1 by omega
        have h2' : k.castSucc < l.castSucc := show k.1 < l.1 by omega
        simp [h1, h2']
      · have hne : k.1 ≠ l.1 := fun h ↦ hk (Fin.ext h)
        have h1 : ¬ k.castSucc < l.succ := show ¬ k.1 < l.1 + 1 by omega
        have h2' : ¬ k.castSucc < l.castSucc := show ¬ k.1 < l.1 by omega
        simp [h1, h2']
  have h3 : Function.update (l.succ.removeNth g) l (g l.castSucc) = l.succ.removeNth g := by
    refine Function.update_eq_self_iff.mpr ?_
    simp only [Fin.removeNth_apply, Fin.succAbove]
    have hlt : l.castSucc < l.succ := Fin.castSucc_lt_succ
    simp [hlt]
  rw [h1, AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul, h2, h3]

/-- The simplex-integral projection `Π` is a chain map: `Π ∘ b = d_L ∘ Π`. -/
theorem polyBarProj_comp_polyBarDiff (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyBarProj R n ∘ₗ polyBarDiff R n = polyKoszulDiff R n ∘ₗ polyBarProj R n := by
  let A := MvPolynomial (Fin n) R
  apply Finsupp.lhom_ext'
  rintro ⟨j, w⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  cases j with
  | zero =>
    rw [polyBarDiff_single_zero, map_zero]
    change 0 = polyKoszulDiff R n (polyBarProj R n (polyBarBasis R w))
    rw [polyBarProj_basis]
    have h0 : ExteriorAlgebra.ιMulti A 0 (fun k ↦ polyMonomialGrad R (w k)) = 1 := rfl
    rw [h0, map_smul, polyKoszulDiff,
      show (1 : PolyKoszulModule R n) = algebraMap A _ 1 from (map_one _).symm,
      CliffordAlgebra.contractLeft_algebraMap, smul_zero]
  | succ j =>
    change polyBarProj R n (polyBarDiff R n (polyBarBasis R w)) =
      polyKoszulDiff R n (polyBarProj R n (polyBarBasis R w))
    rw [polyBarDiff_basis_succ, map_add, map_smul, map_sum, polyBarProj_basis, polyBarProj_basis,
      map_smul, polyKoszulDiff, TauCeti.ExteriorAlgebra.contractLeft_ιMulti, Finset.smul_sum]
    simp_rw [map_zsmul, polyBarProj_basis, polyBarProj_merge_exterior,
      polyKoszulFunctional_polyMonomialGrad]
    let cQ : ℚ → A := fun q ↦ MvPolynomial.C (algebraMap ℚ R q)
    have hcQ_mul (q₁ q₂ : ℚ) : cQ (q₁ * q₂) = cQ q₁ * cQ q₂ := by simp [cQ, map_mul]
    have hcQ_sub (q₁ q₂ : ℚ) : cQ (q₁ - q₂) = cQ q₁ - cQ q₂ := by simp [cQ, map_sub]
    have hcQ_nat (m : ℕ) : cQ (m : ℚ) = (m : A) := by simp [cQ]
    let ω : Fin (j + 1) → PolyKoszulModule R n := fun r ↦
      ExteriorAlgebra.ιMulti A j (r.removeNth (fun k ↦ polyMonomialGrad R (w k)))
    have htail_ω :
        ExteriorAlgebra.ιMulti A j (fun k ↦ polyMonomialGrad R (Fin.tail w k)) = ω 0 := rfl
    have hlhs :
        MvPolynomial.monomial (w 0).1 (1 : R) • (cQ (barSimplexWeight (Fin.tail w)) • ω 0) +
          ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • (cQ (barSimplexWeight (barWordMerge l w)) •
            (MvPolynomial.monomial (w l.castSucc).1 (1 : R) • ω l.castSucc +
              MvPolynomial.monomial (w l.succ).1 (1 : R) • ω l.succ)) =
        ∑ r : Fin (j + 1), cQ (barSimplexWeight w) •
            (((-1 : A) ^ r.1 *
              (((w r).totalDeg : A) * MvPolynomial.monomial (w r).1 1)) • ω r) := by
      have hterm (r : Fin (j + 1)) :
          cQ (barSimplexWeight w) •
            (((-1 : A) ^ r.1 * (((w r).totalDeg : A) * MvPolynomial.monomial (w r).1 1)) • ω r) =
          ((-1 : A) ^ r.1 * cQ (barSimplexWeight w * barSuffixDeg w r) *
              MvPolynomial.monomial (w r).1 1) • ω r -
          (if h : r.1 < j then
            ((-1 : A) ^ r.1 * cQ (barSimplexWeight w * barSuffixDeg w ⟨r.1 + 1, by omega⟩) *
              MvPolynomial.monomial (w r).1 1) • ω r
          else 0) := by
        rw [smul_smul]
        by_cases h : r.1 < j
        · rw [dite_eq_left h]
          let l : Fin j := ⟨r.1, h⟩
          have hr : r = l.castSucc := Fin.ext rfl
          have hdeg : ((w r).totalDeg : ℚ) =
              (barSuffixDeg w r : ℚ) - (barSuffixDeg w ⟨r.1 + 1, by omega⟩ : ℚ) := by
            have := barSuffixDeg_castSucc_eq w l
            rw [← hr] at this
            have hsucc : l.succ = ⟨r.1 + 1, by omega⟩ := Fin.ext rfl
            rw [hsucc] at this
            have hq : (barSuffixDeg w r : ℚ) =
                (w r).totalDeg + barSuffixDeg w ⟨r.1 + 1, by omega⟩ := by
              exact_mod_cast this
            linarith
          rw [← sub_smul]
          congr 1
          rw [← hcQ_nat, hdeg, hcQ_sub, hcQ_mul, hcQ_mul]
          ring
        · rw [dite_eq_right h, sub_zero]
          have hr : r = Fin.last j := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hr, barSuffixDeg_last]
          congr 1
          rw [hcQ_mul, hcQ_nat]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [Fin.sum_univ_succ (n := j)]
      rw [Fin.sum_univ_castSucc (n := j) (f := fun r : Fin (j + 1) ↦
        if h : r.1 < j then
          ((-1 : A) ^ r.1 * cQ (barSimplexWeight w * barSuffixDeg w ⟨r.1 + 1, by omega⟩) *
            MvPolynomial.monomial (w r).1 1) • ω r
        else 0)]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc,
        Fin.is_lt, ↓reduceDIte, Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
      rw [← barSimplexWeight_tail w, smul_smul, mul_comm (MvPolynomial.monomial (w 0).1 1)]
      rw [add_sub_assoc]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hls : (⟨l.1 + 1, by omega⟩ : Fin (j + 1)) = l.succ := Fin.ext rfl
      rw [hls, ← barSimplexWeight_merge l w, smul_add, smul_add, smul_smul, smul_smul,
        ← Int.cast_smul_eq_zsmul A, ← Int.cast_smul_eq_zsmul A, smul_smul, smul_smul,
        Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hneg : ((-1 : A) ^ (l.1 + 1) * (cQ (barSimplexWeight (barWordMerge l w)) *
            MvPolynomial.monomial (w l.castSucc).1 1)) =
          -((-1 : A) ^ l.1 * cQ (barSimplexWeight (barWordMerge l w)) *
            MvPolynomial.monomial (w l.castSucc).1 1) := by
        rw [pow_succ]; ring
      rw [hneg, neg_smul, ← mul_assoc, add_comm, sub_eq_add_neg]
    rw [htail_ω]
    exact hlhs

/-- The simplex-integral projection retracts the antisymmetrization inclusion: `Π ∘ I = 1`. -/
@[simp]
theorem polyBarProj_comp_polyBarIncl (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyBarProj R n ∘ₗ polyBarIncl R n = LinearMap.id := by
  let A := MvPolynomial (Fin n) R
  let b := Pi.basisFun A (Fin n)
  apply b.ExteriorAlgebra.ext
  intro s
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [polyBarIncl_basis, map_sum]
  simp_rw [map_zsmul_unit, polyBarProj_basis]
  have hterm (σ : Equiv.Perm (Fin s.card)) :
      Equiv.Perm.sign σ •
        ((MvPolynomial.C (algebraMap ℚ R (barSimplexWeight
            (fun k : Fin s.card ↦ NonzeroExp.single (s.orderEmbOfFin rfl (σ k))))) : A) •
          ExteriorAlgebra.ιMulti A s.card
            (fun k ↦ polyMonomialGrad R (NonzeroExp.single (s.orderEmbOfFin rfl (σ k))))) =
      (MvPolynomial.C (algebraMap ℚ R ((s.card.factorial : ℚ)⁻¹)) : A) • b.ExteriorAlgebra s := by
    have hweight :
        barSimplexWeight (fun k : Fin s.card ↦ NonzeroExp.single (s.orderEmbOfFin rfl (σ k))) =
          (s.card.factorial : ℚ)⁻¹ := by
      rw [barSimplexWeight]
      have hdeg (r : Fin s.card) :
          barSuffixDeg (fun k : Fin s.card ↦ NonzeroExp.single (s.orderEmbOfFin rfl (σ k))) r =
            s.card - r.1 := by
        simp only [barSuffixDeg, NonzeroExp.totalDeg_single, Finset.sum_const, smul_eq_mul, mul_one]
        have heq : Finset.univ.filter (fun k : Fin s.card ↦ r ≤ k) = Finset.Ici r := by
          ext k; simp
        rw [heq, Fin.card_Ici]
      simp_rw [hdeg]
      rw [Finset.prod_inv_distrib]
      congr 1
      have hprod_Ioc : ∏ m ∈ Finset.Ioc 0 s.card, m = s.card.factorial := by
        induction s.card with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_Ioc_succ_top (Nat.zero_le m), ih, Nat.factorial_succ, mul_comm]
      rw [← hprod_Ioc, Nat.cast_prod]
      refine Finset.prod_bij (fun (r : Fin s.card) _ ↦ s.card - r.1) ?_ ?_ ?_ ?_
      · intro r _; simp only [Finset.mem_Ioc]; omega
      · intro r₁ _ r₂ _ h; ext; omega
      · intro m hm
        simp only [Finset.mem_Ioc] at hm
        exact ⟨⟨s.card - m, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro r _; rfl
    rw [hweight]
    simp_rw [polyMonomialGrad_single]
    have hiota :
        ExteriorAlgebra.ιMulti A s.card (fun k ↦ b (s.orderEmbOfFin rfl (σ k))) =
          Equiv.Perm.sign σ • b.ExteriorAlgebra s := by
      have hperm := AlternatingMap.map_perm (ExteriorAlgebra.ιMulti A s.card)
        (fun k ↦ b (s.orderEmbOfFin rfl k)) σ
      rw [show (fun k ↦ b (s.orderEmbOfFin rfl (σ k))) =
          (fun k ↦ b (s.orderEmbOfFin rfl k)) ∘ σ from rfl, hperm]
      congr 1
      exact (ExteriorAlgebra.basis_apply b s).symm
    have hsign_sq : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hiota, smul_comm (MvPolynomial.C _), smul_smul, hsign_sq, one_smul]
  have hsum :
      ∑ σ : Equiv.Perm (Fin s.card),
        Equiv.Perm.sign σ •
          ((MvPolynomial.C (algebraMap ℚ R (barSimplexWeight
              (fun k : Fin s.card ↦ NonzeroExp.single (s.orderEmbOfFin rfl (σ k))))) : A) •
            ExteriorAlgebra.ιMulti A s.card
              (fun k ↦ polyMonomialGrad R (NonzeroExp.single (s.orderEmbOfFin rfl (σ k))))) =
      ∑ _σ : Equiv.Perm (Fin s.card),
        (MvPolynomial.C (algebraMap ℚ R ((s.card.factorial : ℚ)⁻¹)) : A) • b.ExteriorAlgebra s :=
    Finset.sum_congr rfl fun σ _ ↦ hterm σ
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul A, smul_smul]
  have hfac : (s.card.factorial : A) *
      (MvPolynomial.C (algebraMap ℚ R ((s.card.factorial : ℚ)⁻¹)) : A) = 1 := by
    rw [show (s.card.factorial : A) = MvPolynomial.C (algebraMap ℚ R (s.card.factorial : ℚ)) by
      simp, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s.card)), map_one, map_one]
  rw [hfac, one_smul]

/-- Recursive `A`-linear comparison homotopy `h_j` on bar words of length `j`, defined by
`h_0 = 0` and `h_{j+1}(e) = s(e - I Π(e) - h_j(b e))` on each basis word `e`. -/
def polyBarHomotopyWord (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    ∀ j : ℕ, (Fin j → NonzeroExp n) → PolyBarModule R n
  | 0, _ => 0
  | j + 1, w =>
    polyBarExtraDeg R n
      (polyBarBasis R w - polyBarIncl R n (polyBarProj R n (polyBarBasis R w)) -
        (MvPolynomial.monomial (w 0).1 (1 : R) • polyBarHomotopyWord R n j (Fin.tail w) +
          ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • polyBarHomotopyWord R n j (barWordMerge l w)))

/-- The unnormalized `A`-linear comparison homotopy `h : C → C` built recursively from the
extra degeneracy `s`. -/
def polyBarHomotopyRaw (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Module.End (MvPolynomial (Fin n) R) (PolyBarModule R n) :=
  Finsupp.lsum (MvPolynomial (Fin n) R) fun s : BarWord n ↦
    LinearMap.toSpanSingleton (MvPolynomial (Fin n) R) (PolyBarModule R n)
      (polyBarHomotopyWord R n s.1 s.2)

theorem polyBarHomotopyRaw_basis (R : Type*) [CommRing R] [Algebra ℚ R] {n j : ℕ}
    (w : Fin j → NonzeroExp n) :
    polyBarHomotopyRaw R n (polyBarBasis R w) = polyBarHomotopyWord R n j w := by
  simp [polyBarHomotopyRaw, polyBarBasis_def]

private theorem polyBarExtraDeg_support_length (R : Type*) [CommRing R] {n k : ℕ}
    (x : PolyBarModule R n) (hx : ∀ t ∈ x.support, t.1 = k) :
    ∀ t ∈ (polyBarExtraDeg R n x).support, t.1 = k + 1 := by
  have hsingle (t₀ : BarWord n) (ht₀ : t₀.1 = k) (a : MvPolynomial (Fin n) R) :
      ∀ t ∈ (polyBarExtraDeg R n (Finsupp.single t₀ a)).support, t.1 = k + 1 := by
    induction a using MvPolynomial.induction_on' with
    | monomial d r =>
      rw [polyBarExtraDeg_single_monomial]
      split_ifs with hd
      · simp
      · intro t ht
        rw [polyBarBasis_def, Finsupp.smul_single] at ht
        have hteq : t = ⟨t₀.1 + 1, Fin.cons ⟨d, hd⟩ t₀.2⟩ :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
        exact (congrArg Sigma.fst hteq).trans (congrArg (· + 1) ht₀)
    | add p q hp hq =>
      intro t ht
      rw [Finsupp.single_add, map_add] at ht
      rcases Finset.mem_union.mp (Finsupp.support_add ht) with h1 | h2
      · exact hp t h1
      · exact hq t h2
  intro t ht
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum] at ht
  obtain ⟨t₀, ht₀, htmem⟩ := Finsupp.mem_support_finsetSum t ht
  exact hsingle t₀ (hx t₀ ht₀) (x t₀) t htmem

private theorem polyBarDiff_polyBarExtraDeg_add_of_pos (R : Type*) [CommRing R] {n : ℕ}
    (x : PolyBarModule R n) (hx : ∀ t ∈ x.support, 0 < t.1) :
    polyBarDiff R n (polyBarExtraDeg R n x) + polyBarExtraDeg R n (polyBarDiff R n x) = x := by
  conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum]
  conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum]
  rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rcases t with ⟨j, w⟩
  cases j with
  | zero => exact absurd (hx ⟨0, w⟩ ht) (Nat.lt_irrefl 0)
  | succ j => exact polyBarDiff_polyBarExtraDeg_add_succ R w (x ⟨j + 1, w⟩)

private theorem polyBarIncl_polyBarProj_support_length (R : Type*) [CommRing R] [Algebra ℚ R]
    {n j : ℕ} (w : Fin j → NonzeroExp n) :
    ∀ t ∈ (polyBarIncl R n (polyBarProj R n (polyBarBasis R w))).support, t.1 = j := by
  let A := MvPolynomial (Fin n) R
  let b := Pi.basisFun A (Fin n)
  rw [polyBarProj_basis, map_smul]
  intro t ht
  have ht' := Finsupp.support_smul ht
  have hexp : ExteriorAlgebra.ιMulti A j (fun k ↦ polyMonomialGrad R (w k)) ∈
      Submodule.span A (Set.range fun s : {s : Finset (Fin n) // s.card = j} ↦
        b.ExteriorAlgebra s.1) := by
    have hmem : ExteriorAlgebra.ιMulti A j (fun k ↦ polyMonomialGrad R (w k)) ∈
        ⋀[A]^j (Fin n → A) :=
      (exteriorPower.ιMulti A j (fun k ↦ polyMonomialGrad R (w k))).2
    have htop := (b.exteriorPower j).span_eq
    have hmem_span : (⟨ExteriorAlgebra.ιMulti A j (fun k ↦ polyMonomialGrad R (w k)), hmem⟩ :
        ⋀[A]^j (Fin n → A)) ∈ Submodule.span A (Set.range (b.exteriorPower j)) := by
      rw [htop]; trivial
    have hmapped := Submodule.apply_mem_span_image_of_mem_span
      (⋀[A]^j (Fin n → A)).subtype hmem_span
    refine Submodule.span_mono ?_ hmapped
    rintro y ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨⟨s.1, s.2⟩, ExteriorAlgebra.basis_eq_coe_basis b s⟩
  have hmap : ∀ y ∈ Submodule.span A (Set.range fun s : {s : Finset (Fin n) // s.card = j} ↦
      b.ExteriorAlgebra s.1), ∀ t ∈ (polyBarIncl R n y).support, t.1 = j := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨⟨s, hs⟩, rfl⟩ t ht
      rw [polyBarIncl_basis_ofCard R s hs] at ht
      obtain ⟨σ, _, hσ⟩ := Finsupp.mem_support_finsetSum t ht
      rw [polyBarBasis_def, Finsupp.smul_single] at hσ
      have hteq := Finset.mem_singleton.mp (Finsupp.support_single_subset hσ)
      rw [hteq]
    · intro t ht; simp at ht
    · intro x y _ _ hx hy t ht
      rw [map_add] at ht
      rcases Finset.mem_union.mp (Finsupp.support_add ht) with h1 | h2
      · exact hx t h1
      · exact hy t h2
    · intro a x _ hx t ht
      rw [map_smul] at ht
      exact hx t (Finsupp.support_smul ht)
  exact hmap _ hexp t ht'

/-- The raw recursive homotopy satisfies the contracting homotopy equation `b h + h b = 1 - I Π`. -/
theorem polyBarDiff_comp_polyBarHomotopyRaw_add (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    polyBarDiff R n ∘ₗ polyBarHomotopyRaw R n + polyBarHomotopyRaw R n ∘ₗ polyBarDiff R n =
      LinearMap.id - polyBarIncl R n ∘ₗ polyBarProj R n := by
  apply Finsupp.lhom_ext'
  rintro ⟨j, w⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, Finsupp.lsingle_apply]
  change polyBarDiff R n (polyBarHomotopyRaw R n (polyBarBasis R w)) +
      polyBarHomotopyRaw R n (polyBarDiff R n (polyBarBasis R w)) =
    polyBarBasis R w - polyBarIncl R n (polyBarProj R n (polyBarBasis R w))
  induction j with
  | zero =>
    rw [polyBarHomotopyRaw_basis, polyBarHomotopyWord, map_zero, zero_add,
      polyBarBasis_def, polyBarDiff_single_zero, map_zero]
    symm
    rw [sub_eq_zero, ← polyBarBasis_def, polyBarProj_basis]
    have hw : barSimplexWeight w = 1 := by simp [barSimplexWeight]
    have hi : ExteriorAlgebra.ιMulti (MvPolynomial (Fin n) R) 0
        (fun k ↦ polyMonomialGrad R (w k)) = 1 := rfl
    have h0 : (Pi.basisFun (MvPolynomial (Fin n) R) (Fin n)).ExteriorAlgebra
        (∅ : Finset (Fin n)) = 1 := by
      rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp
    rw [hw, hi, map_one, map_one, one_smul, ← h0, polyBarIncl_basis_ofCard R ∅ Finset.card_empty]
    rw [Fintype.sum_unique, show (default : Equiv.Perm (Fin 0)) = 1 from Subsingleton.elim _ _,
      Equiv.Perm.sign_one, one_smul]
    congr 1; ext k; exact k.elim0
  | succ j ih =>
    have hb_raw : polyBarHomotopyRaw R n (polyBarDiff R n (polyBarBasis R w)) =
        MvPolynomial.monomial (w 0).1 (1 : R) • polyBarHomotopyWord R n j (Fin.tail w) +
          ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) • polyBarHomotopyWord R n j (barWordMerge l w) := by
      rw [polyBarDiff_basis_succ, map_add, map_smul, map_sum, polyBarHomotopyRaw_basis]
      simp_rw [map_zsmul, polyBarHomotopyRaw_basis]
    set r : PolyBarModule R n :=
      polyBarBasis R w - polyBarIncl R n (polyBarProj R n (polyBarBasis R w)) -
        polyBarHomotopyRaw R n (polyBarDiff R n (polyBarBasis R w))
    have hraw : polyBarHomotopyRaw R n (polyBarBasis R w) = polyBarExtraDeg R n r := by
      rw [polyBarHomotopyRaw_basis, polyBarHomotopyWord, ← hb_raw]
    have hr_pos : ∀ t ∈ r.support, 0 < t.1 := by
      have hsupp_h : ∀ (m : ℕ) (u : Fin m → NonzeroExp n),
          ∀ t ∈ (polyBarHomotopyWord R n m u).support, t.1 = m + 1 := by
        intro m
        induction m with
        | zero => intro u t ht; simp [polyBarHomotopyWord] at ht
        | succ m ihm =>
          intro u t ht
          rw [polyBarHomotopyWord] at ht
          refine polyBarExtraDeg_support_length R _ (fun q hq ↦ ?_) t ht
          rcases Finset.mem_union.mp (Finsupp.support_sub hq) with h1 | h2
          · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h1a | h1b
            · rw [polyBarBasis_def] at h1a
              rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1a)]
            · exact polyBarIncl_polyBarProj_support_length R u q h1b
          · rcases Finset.mem_union.mp (Finsupp.support_add h2) with h2a | h2b
            · exact ihm (Fin.tail u) q (Finsupp.support_smul h2a)
            · obtain ⟨l, _, hl⟩ := Finsupp.mem_support_finsetSum q h2b
              exact ihm (barWordMerge l u) q (Finsupp.support_smul hl)
      intro t ht
      have hlen : t.1 = j + 1 := by
        rcases Finset.mem_union.mp (Finsupp.support_sub ht) with h1 | h2
        · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h1a | h1b
          · rw [polyBarBasis_def] at h1a
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1a)]
          · exact polyBarIncl_polyBarProj_support_length R w t h1b
        · rw [hb_raw] at h2
          rcases Finset.mem_union.mp (Finsupp.support_add h2) with h2a | h2b
          · exact hsupp_h j (Fin.tail w) t (Finsupp.support_smul h2a)
          · obtain ⟨l, _, hl⟩ := Finsupp.mem_support_finsetSum t h2b
            exact hsupp_h j (barWordMerge l w) t (Finsupp.support_smul hl)
      omega
    have hbr : polyBarDiff R n r = 0 := by
      have hih_b :
          polyBarDiff R n (polyBarHomotopyRaw R n (polyBarDiff R n (polyBarBasis R w))) +
            polyBarHomotopyRaw R n (polyBarDiff R n (polyBarDiff R n (polyBarBasis R w))) =
          polyBarDiff R n (polyBarBasis R w) -
            polyBarIncl R n (polyBarProj R n (polyBarDiff R n (polyBarBasis R w))) := by
        rw [polyBarDiff_basis_succ]
        simp only [map_add, map_smul, map_sum, map_zsmul]
        rw [add_add_add_comm, ← smul_add, ih (Fin.tail w), ← Finset.sum_add_distrib]
        have hsum_ih :
            ∑ l : Fin j,
              ((-1 : ℤ) ^ (l.1 + 1) •
                  polyBarDiff R n (polyBarHomotopyRaw R n (polyBarBasis R (barWordMerge l w))) +
                (-1 : ℤ) ^ (l.1 + 1) •
                  polyBarHomotopyRaw R n (polyBarDiff R n (polyBarBasis R (barWordMerge l w)))) =
            ∑ l : Fin j, (-1 : ℤ) ^ (l.1 + 1) •
              (polyBarBasis R (barWordMerge l w) -
                polyBarIncl R n (polyBarProj R n (polyBarBasis R (barWordMerge l w)))) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [← smul_add, ih (barWordMerge l w)]
        rw [hsum_ih]
        simp only [smul_sub, Finset.sum_sub_distrib]
        abel
      have hb2 : polyBarDiff R n (polyBarDiff R n (polyBarBasis R w)) = 0 :=
        LinearMap.congr_fun (polyBarDiff_comp_polyBarDiff R n) (polyBarBasis R w)
      have hchain : polyBarDiff R n (polyBarIncl R n (polyBarProj R n (polyBarBasis R w))) =
          polyBarIncl R n (polyBarProj R n (polyBarDiff R n (polyBarBasis R w))) := by
        have h1 := LinearMap.congr_fun (polyBarDiff_comp_polyBarIncl R n)
          (polyBarProj R n (polyBarBasis R w))
        have h2 := LinearMap.congr_fun (polyBarProj_comp_polyBarDiff R n) (polyBarBasis R w)
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, ← h2]
      rw [hb2, map_zero, add_zero] at hih_b
      simp only [r, map_sub, hih_b, hchain]
      abel
    have hextra := polyBarDiff_polyBarExtraDeg_add_of_pos R r hr_pos
    rw [hbr, map_zero, add_zero] at hextra
    rw [hraw, hextra]
    simp only [r]
    abel

/-- Explicit Bar–Koszul special contraction for `A = MvPolynomial (Fin n) R` over any commutative
`ℚ`-algebra `R`: normalizing the recursive `A`-linear comparison homotopy via
`TauCeti.LinearContraction.normalize` (`k = Q h Q`, `h' = k b k`) produces a
`LinearSpecialContraction` from the normalized bar resolution
`(PolyBarModule R n, polyBarDiff R n)` onto the Koszul resolution
`(PolyKoszulModule R n, polyKoszulDiff R n)`. -/
def polyBarKoszulContraction (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    LinearSpecialContraction (polyBarDiff R n) (polyKoszulDiff R n) :=
  ({ incl := polyBarIncl R n
     proj := polyBarProj R n
     homotopy := polyBarHomotopyRaw R n
     dM_comp_incl := polyBarDiff_comp_polyBarIncl R n
     proj_comp_dM := polyBarProj_comp_polyBarDiff R n
     proj_comp_incl := polyBarProj_comp_polyBarIncl R n
     dM_comp_homotopy_add_homotopy_comp_dM :=
       polyBarDiff_comp_polyBarHomotopyRaw_add R n } :
      LinearContraction (polyBarDiff R n) (polyKoszulDiff R n)).normalize
    (polyBarDiff_comp_polyBarDiff R n)

@[simp, grind =]
theorem polyBarKoszulContraction_incl (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (polyBarKoszulContraction R n).incl = polyBarIncl R n :=
  LinearContraction.normalize_incl _ _

@[simp, grind =]
theorem polyBarKoszulContraction_proj (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (polyBarKoszulContraction R n).proj = polyBarProj R n :=
  LinearContraction.normalize_proj _ _

/-- Base-changed Bar–Koszul special contraction along any `MvPolynomial (Fin n) R`-algebra `S`
(such as a graph specialization `R_f` sending `p_i ↦ ∂_{x_i} f`). -/
def polyBarKoszulContractionBaseChange (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (S : Type*) [CommRing S] [Algebra (MvPolynomial (Fin n) R) S] :
    LinearSpecialContraction ((polyBarDiff R n).baseChange S) ((polyKoszulDiff R n).baseChange S) :=
  (polyBarKoszulContraction R n).baseChange S

end PolyBarKoszul

end TauCeti
